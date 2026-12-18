import Conjectures.Goldbach.AlreadRationalRadical.WittElimination
import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveRankSlices
import Conjectures.Goldbach.AlreadRationalRadical.FrobeniusLimitMaps

/-! 在完美域的弗罗贝尼乌斯变换下比较模型的不等式，并研究极值条件的传递。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M79506 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T:Finset (OnePoint K)} {z z':OnePoint K → OneFil M} {n n':ℝ} {w w':MonotoneZero p M}
/-- 要求OneTopCon含topA及范数 -/
structure OneTopCon (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (n:ℝ):Prop where
  topA: ∀ a ∈ N, ∀ b ∈ N,a ≠ b → L2F.IsOpp (z a) (z b)
  norm: ∀ a ∈ N,radius (z a) = n
omit [Infinite K] in
/-- 推出OneTopCon T z n -/
theorem OneTopCon.mono (h:OneTopCon N z n) (hT:T ⊆ N):OneTopCon T z n :=
  ⟨fun a ha b hb => h.topA a (hT ha) b (hT hb),fun a ha => h.norm a (hT ha)⟩
/-- 逐项时用(N.card-2)*n控制半径 -/
theorem OneTopCon.cardBd34 (h:OneTopCon N z n) (h2:2 ≤ N.card):radius (sm34 p N z) ≤ (N.card-2)*n:= by
  classical
  obtain ⟨a,ha,b,hb,hab⟩:= Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub:({a,b}:Finset (OnePoint K)) ⊆ N:= by simp [Finset.insert_subset_iff,ha,hb]
  set u:OnePoint K → OneFil M:= fun v => if v ∈ ({a,b}:Finset (OnePoint K)) then z v else 0 with hu
  have zero:frobLim p N u a = 0:= by
    rw [offRangeEq p u a sub fun v _ hvAux => ite_eq_right hvAux,injInjEq p u a hab]
    simpa [hu,L2F.IsOpp] using h.topA a ha b hb hab
  have evalBd:= distBd8 p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at evalBd
  have h₁: ∑ v ∈ N \ {a,b},dist (z v) (u v) = (N.card-2)*n:= by
    rw [Finset.sum_congr rfl (g:= fun _ => n) fun v hvAux => ?_,Finset.sum_const,Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab,nsmul_eq_mul,Nat.cast_sub h2,Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at hvAux
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right hvAux.2)).trans (h.norm v hvAux.1)
  have h₂: ∑ v ∈ ({a,b}:Finset (OnePoint K)),dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v hvAux => dist_eq_zero.2 (ite_eq_left hvAux).symm
  rw [smId7 p N z a]
  change dist _ _ ≤ _
  linarith
/-- 用ξ.rHEqSupp控制和 -/
theorem addBd427 {a b:OnePoint K} (hab:a ≠ b) {x y:OneFil M} (h:L2F.IsOpp x y) {ξ:MonotoneZero p M}
    (hξ:ξ.MatEnd):monEnd.intSubr a x ξ+monEnd.intSubr b y ξ ≤ ξ.rHEqSupp:= by
  have h₁:= addLeMat p hab x y hξ
  have h₀:monEnd.coeffEqSupp (Frobenius.ofPerfectRing K p) (0:OneFil M) = 0:= by
    simpa using monEnd.matCongrEq (Λ:= Frobenius.ofPerfectRing K p) (0:OneFil M) 0
  rw [show (APF.RMA.box x y) = 0 from h,h₀,matEqZero] at h₁
  linarith
/-- 用radius x*radius ξ控制intSubr -/
theorem mulBd159 (s:OnePoint K) (x:OneFil M) (ξ:MonotoneZero p M):monEnd.intSubr s x ξ ≤ radius x*radius ξ :=
  (monEnd.matBd3 ξ s x).trans ((le_abs_self _).trans (monEnd.matMatEq ξ s ▸ matLeMul _ _))
/-- 将rHEqSupp值化为a*ξ.rHEqSupp -/
theorem star5 (a:ℝ≥0) (ξ:MonotoneZero p M):monEnd.rHEqSupp (a • ξ) = a*ξ.rHEqSupp:= by
  rw [monEnd.rHEqSupp,monEnd.mat64,ENNReal.toReal_mul,ENNReal.coe_toReal,monEnd.rHEqSupp]
/-- 要求sm80含fin及范数 -/
structure sm80 (N:Finset (OnePoint K)) (z:OnePoint K → OneFil M) (n:ℝ) (w:MonotoneZero p M):Prop where
  fin:w.MatEnd
  norm:radius w = n
  con: ∀ v ∈ N,monEnd.intSubr v (z v) w = n^2
  dg:w.rHEqSupp = 2*n^2
/-- 点与超平面中有sm80 T z n w -/
theorem sm80.mono (h:sm80 N z n w) (hT:T ⊆ N):sm80 T z n w :=
  ⟨h.fin,h.norm,fun v hvAux => h.con v (hT hvAux),h.dg⟩
/-- 将TotalTop值化为(N.card-2)*n^2 -/
theorem sm80.idlEqP (h:sm80 N z n w):monEnd.TotalTop N z w = (N.card-2)*n^2:= by
  rw [monEnd.TotalTop,Finset.sum_congr rfl h.con,Finset.sum_const,nsmul_eq_mul,h.dg]
  ring
/-- 多项式估算得w.rHBd v=z v -/
theorem sm80.rHBd (h:sm80 N z n w) {v} (hvAux:v ∈ N) (hn:radius (z v) = n):w.rHBd v = z v:= by
  have h₁:= monEnd.matBd3 w v (z v)
  have h₂:= intIoi (z v) (w.rHBd v)
  rw [h.con v hvAux] at h₁
  rw [monEnd.matMatEq,hn,h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x:= z v) (y:= w.rHBd v)])).symm
/-- 将monEnd.intSubr化为积 -/
private theorem OneTopCon.sub13 (h:OneTopCon N z n) (h3:3 ≤ N.card) (hS:radius (sm34 p N z) = (N.card-2)*n)
    {v} (hvAux:v ∈ N):monEnd.intSubr v (z v) (sm34 p N z) = n*radius (sm34 p N z):= by
  classical
  have H:= sm52 p N z
  obtain ⟨a,ha,b,hb,hab⟩:= Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem hvAux]; omega)
  have haN:= Finset.mem_of_mem_erase ha
  have isIntAdj72:= Finset.mem_of_mem_erase hb
  have sub:({a,b}:Finset (OnePoint K)) ⊆ N:= by simp [Finset.insert_subset_iff,haN,isIntAdj72]
  have le: ∀ u ∈ N \ {a,b},monEnd.intSubr u (z u) (sm34 p N z) ≤ n*radius (sm34 p N z):= fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ mulBd159 u (z u) _
  have pair:= addBd427 hab (h.topA a haN b isIntAdj72 hab) H.fin
  have eq:= H.eq
  rw [monEnd.TotalTop, ← Finset.sum_sdiff sub,Finset.sum_pair hab] at eq
  have card:((N \ {a,b}).card:ℝ) = N.card-2:= by
    rw [Finset.card_sdiff_of_subset sub,Finset.card_pair hab,Nat.cast_sub (by omega),Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const,nsmul_eq_mul,card, ← mul_assoc, ← hS]
    nlinarith
  · simp [hvAux,(Finset.ne_of_mem_erase ha).symm,(Finset.ne_of_mem_erase hb).symm]
/-- 选取w使sm80 N z n w -/
theorem OneTopCon.smGtSetoid (h:OneTopCon N z n) (h3:3 ≤ N.card) (hS:(N.card-2)*n ≤ radius (sm34 p N z)) :
    ∃ w:MonotoneZero p M,sm80 N z n w:= by
  have H:= sm52 p N z
  have eSA:= le_antisymm (h.cardBd34 (p:= p) (by omega)) hS
  have pos:(0:ℝ) < N.card-2:= by
    have:(3:ℝ) ≤ N.card:= by exact_mod_cast h3
    linarith
  have con:= fun v hvAux => h.sub13 h3 eSA (v:= v) hvAux
  have dg:(sm34 p N z).rHEqSupp = 2*n*radius (sm34 p N z):= by
    have eq:= H.eq
    rw [monEnd.TotalTop,Finset.sum_congr rfl con,Finset.sum_const,nsmul_eq_mul,eSA] at eq
    rw [eSA]
    linarith
  obtain ⟨c,hc⟩: ∃ c:ℝ≥0,(c:ℝ) = ((N.card:ℝ)-2)⁻¹:= ⟨⟨_,inv_nonneg.2 pos.le⟩,rfl⟩
  refine ⟨c • sm34 p N z,H.fin.smul c, ?_,fun v hvAux => ?_, ?_⟩
  · rw [val3,eSA,hc]; field_simp
  · rw [monEnd.mul37,con v hvAux,eSA,hc]; field_simp
  · rw [star5,dg,eSA,hc]; field_simp
/-- 推出c^2*r≤radius (sm34 p N z)^2 -/
theorem powLeSm5 {ξ:MonotoneZero p M} (hξ:ξ.MatEnd) (c:ℝ≥0) {r:ℝ} (h₁:radius ξ^2 ≤ r)
    (h₂:c*r ≤ monEnd.TotalTop N z ξ):c^2*r ≤ radius (sm34 p N z)^2:= by
  have h:= (sm52 p N z).powLeDist (hξ.smul c)
  rw [monEnd.mul38,val3] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c:ℝ)),
    sq_nonneg (dist (c • ξ) (sm34 p N z))]
/-- 多项式估算，将sm34化为数乘 -/
theorem sm80.smEqCard2 (hw:sm80 N z n w) (h:OneTopCon N z n) (h2:2 ≤ N.card) :
    sm34 p N z = ((N.card-2:ℕ):ℝ≥0) • w:= by
  have hc:(((N.card-2:ℕ):ℝ≥0):ℝ) = N.card-2:= by rw [NNReal.coe_natCast,Nat.cast_sub h2,Nat.cast_ofNat]
  refine ((sm52 p N z).sId3 (hw.fin.smul _) ?_).symm
  rw [monEnd.mul38,val3,hc,hw.idlEqP,hw.norm]
  nlinarith [h.cardBd34 (p:= p) h2,valNN (sm34 p N z)]
/-- 用差控制乘(1-θ)的积 -/
theorem sm80.mvPEqLam (hw:sm80 N z n w) {v} (hvAux:v ∈ N) (hn:radius (z v) = n) (h0:0 < n) {θ:ℝ≥0}
    (hθ:θ ≤ 1) (η:MonotoneZero p M):(1-θ)*cPair w η ≤ monEnd.intSubr v (z v) η-monEnd.intSubr v (θ • z v) η:= by
  have hIcoMem:(θ:ℝ) ≤ 1:= hθ
  have hd:dist (θ • z v) (z v) = (1-θ)*n:= by
    have:= dist_smul_smul_eq_abs_sub θ 1 (z v)
    rwa [one_smul,NNReal.coe_one,abs_sub_comm,abs_of_nonneg (by linarith), ← radius,hn] at this
  have h₁:= mulBd159 v (θ • z v) w
  rw [val3,hn,hw.norm] at h₁
  have h₂:= monEnd.matLeGam w η v (θ • z v) (z v) (by rw [hd,hw.norm,hw.con v hvAux]; linarith)
  rw [hd,hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0
/-- 用积控制monEnd.TotalTop -/
theorem sm80.cardBd183 (hw:sm80 N z n w) (h:OneTopCon N z n) (h2:2 ≤ N.card) (h0:0 < n) {θ:ℝ≥0}
    (hθ:θ ≤ 1) {η:MonotoneZero p M} (hη:η.MatEnd) :
    monEnd.TotalTop N (fun v => θ • z v) η ≤ (N.card*θ-2)*cPair w η:= by
  have h₁:= (sm52 p N z).le η hη
  rw [hw.smEqCard2 h h2,matE2,NNReal.coe_natCast,Nat.cast_sub h2,Nat.cast_ofNat,matE] at h₁
  have h₂:= Finset.sum_le_sum fun v hvAux => hw.mvPEqLam hvAux (h.norm v hvAux) h0 hθ η
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_sub_distrib] at h₂
  rw [monEnd.TotalTop] at h₁ ⊢
  linarith
/-- 双向比较证半径为零 -/
theorem OneTopCon.smEqZero7 (h:OneTopCon N z n) (h3:3 ≤ N.card) (hS:(N.card-2)*n ≤ radius (sm34 p N z))
    {θ:ℝ≥0} (hθ:(N.card:ℝ)*θ = 2):radius (sm34 p N fun v => θ • z v) = 0:= by
  obtain ⟨a,ha⟩:= Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ valNN (z a):0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (valNN _)
    rw [smId7 p N _ a]
    refine (sumBd5 p N _ a).trans (Finset.sum_eq_zero fun v hvAux => ?_).le
    rw [val3,h.norm v hvAux, ← h0,mul_zero]
  obtain ⟨w,hw⟩:= h.smGtSetoid h3 hS
  have hOneLeExp:θ ≤ 1:= by
    have:(3:ℝ) ≤ N.card:= by exact_mod_cast h3
    have:(θ:ℝ) ≤ 1:= by nlinarith [θ.2]
    exact_mod_cast this
  have H:= sm52 p N fun v => θ • z v
  have h₁:= hw.cardBd183 h (by omega) h0 hOneLeExp H.fin
  rw [H.eq,hθ,sub_self,zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
/-- 改写证整数运算证cPair非负 -/
theorem sm80.matNonneg44 (hw:sm80 N z n w) (h:OneTopCon N z n) (h3:3 ≤ N.card) {y:OneFil M}
    (hy:0 ≤ ∑ v ∈ N,cPair (z v) y):0 ≤ cPair (monEnd.coeffEqSupp _ y) w:= by
  have h₁:= (sm52 p N z).le (monEnd.coeffEqSupp _ y) (by rw [monEnd.MatEnd,monEnd.matEqZero9]; exact ENNReal.zero_ne_top)
  rw [monEnd.mat49,hw.smEqCard2 h (by omega),matE2] at h₁
  have pos:(0:ℝ) < ((N.card-2:ℕ):ℝ≥0):= by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos
/-- 用TotalTop控制(N.card-2)*n^2 -/
private theorem sm80.cardBd151 (hw:sm80 N z n w) (h:OneTopCon N z n) (h3:3 ≤ N.card)
    (h0: ∀ a ∈ N, ∀ b ∈ N,cPair (z a) (z' b) = 0) :
    (N.card-2)*n^2 ≤ monEnd.TotalTop N (fun v => (APF.RMA.box (z v) (z' v))) w:= by
  rw [← hw.idlEqP,monEnd.TotalTop,monEnd.TotalTop]
  refine sub_le_sub_right (Finset.sum_le_sum fun v hvAux => ?_) _
  have h₁:= hw.matNonneg44 h h3 (y:= z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v hvAux).ge
  linarith [monEnd.addBd8 w v (z v) (z' v)]
/-- 用幂控制积 -/
theorem sm80.cardLeSm2 (hw:sm80 N z n w) (hw':sm80 N z' n' w') (h:OneTopCon N z n) (h':OneTopCon N z' n')
    (h3:3 ≤ N.card) (h0: ∀ a ∈ N, ∀ b ∈ N,cPair (z a) (z' b) = 0) :
    ((N.card:ℝ)-2)^2*(n^2+n'^2) ≤ radius (sm34 p N fun v => (APF.RMA.box (z v) (z' v)))^2:= by
  obtain ⟨a,ha⟩:= Finset.card_pos.1 (show 0 < N.card by omega)
  have hc:(((N.card-2:ℕ):ℝ≥0):ℝ) = N.card-2:= by
    rw [NNReal.coe_natCast,Nat.cast_sub (by omega),Nat.cast_ofNat]
  rw [← hc]
  refine powLeSm5 (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁:= monEnd.matBd5 w w' a
    rw [hw.rHBd ha (h.norm a ha),hw'.rHBd ha (h'.norm a ha),h0 a ha a ha] at h₁
    rw [powEqMat,hw.norm,hw'.norm]
    linarith
  · have h₁:= hw.cardBd151 h h3 h0
    have h₂:= hw'.cardBd151 h' h3 fun a ha b hb => (matE _ _).trans (h0 b hb a ha)
    simp only [boxMidEqL (z' _)] at h₂
    rw [hc]
    linarith [monEnd.addBd18 N (fun v => (APF.RMA.box (z v) (z' v))) hw.fin hw'.fin]
end APF.ResGeo
end
end

/- P.M17400 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
/-- 对t归纳证最终满足和条件 -/
theorem ComputableIrr.finLeInfPlace (P:ComputableIrr p M): ∀ᶠ n:ℕ in atTop,
    ((n+2).choose 2:ℕ)*M.mass-(n+1)*(onePt11 P.c.z P.c.R + ∑ j, ∑ a,onePt11 (P.z j a) P.c.R) -
      p*(onePt10 P.c.z P.c.R + ∑ j, ∑ a,onePt10 (P.z j a) P.c.R) +
      (∑ j,onePt10 (P.oneOnePt j) ((p+1)*P.c.R) + ∑ a, ∑ b,onePt10 (P.oneInfty2 a b) ((p+1)*P.c.R)) ≤
    FMS.rank (P.E n):= by
  let z:SubVecMulTh.IsAlgZero p → M.F:= fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz: ∀ l,IntStep (z l) P.c.R:= fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star: ∀ j,(onePt6 p fun t => z (SubVecMulTh.oneMod17 (.inl j) t)) = onePt12 P.c.z P.z j:= fun j =>
    congrArg (onePt6 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off: ∀ a b,(onePt6 p fun t => z (SubVecMulTh.oneMod17 (.inr (a,b)) t)) = onePt13 P.z a b:= fun a b =>
    congrArg (onePt6 p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [SubVecMulTh.finLeInfPlace hz] with n hn
  simp only [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,iInf_option,iInf_prod,star,off] at hn
  exact hn
end APF.ResGeo
end
end

/- P.M62790 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
namespace CoeffEval
open RMA BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 把配对展开为求和 -/
theorem mat819 {N:Finset (OnePoint K)} {z:OnePoint K → M.F} {n n':M.F} (hn:L2F.IsOpp n n')
    (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (s:OnePoint K):cPair (frobLim p N z s) n' = ∑ v ∈ N,cPair (z v) n':= by
  have sum: ∑ v ∈ N,cPair (z v) n + ∑ v ∈ N,cPair (z v) n' = 0:= by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hvAux => (hn.sEqStep _).1 (hk v hvAux)
  linarith [matBd6 p N z s n,matBd6 p N z s n',hn.matNonpos (frobLim p N z s)]
/-- 由powEqMat推得pow346 -/
theorem pow346 {N:Finset (OnePoint K)} {z:OnePoint K → M.F} {n n':M.F} (hn:L2F.IsOpp n n')
    (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (a:ℝ≥0) (s s':OnePoint K) :
    radius (APF.RMA.box (frobLim p N z s) (a • n'))^2 = radius (APF.RMA.box (frobLim p N z s') (a • n'))^2:= by
  rw [powEqMat,powEqMat,matE2,matE2,mat819 hn hk,mat819 hn hk,
    sqEqNonnegEq p N z s s']
section Continuity
variable {T:Type} [TopologicalSpace T]
/-- 点与超平面中函数连续 -/
theorem contGtPow {X:Type*} [MetricSpace X] [RMA X]:Continuous fun x:X => radius x^2 :=
  (continuous_id.dist continuous_const).pow 2
/-- 化简证函数连续 -/
theorem contOnePt3 (N:Finset (OnePoint K)):Continuous fun z:OnePoint K → M.F => sm34 p N z:= by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_dist_tendsto_zero.2 ?_
  have lim:Continuous fun z':OnePoint K → M.F => ∑ v ∈ N,dist (z' v) (z v):= by fun_prop
  refine squeeze_zero (fun _ => dist_nonneg) (fun z' => (sm52 p N z').filterLeDist (sm52 p N z)) ?_
  simpa using lim.tendsto z
/-- 点与超平面中函数连续 -/
theorem contGt7 (s:OnePoint K):Continuous fun ξ:MonotoneZero p M => ξ.rHBd s :=
  (LipschitzWith.mk_one fun ξ η => monEnd.distBd21 ξ η s).continuous
/-- 点与超平面中函数连续 -/
theorem contGt19 (f:ℕ) (s:OnePoint K) (c:TSmul M):Continuous fun ξ:MonotoneZero p M => ξ.sub12 f s c :=
  (LipschitzWith.mk_one fun ξ η => monEnd.distBd68 ξ η f s c).continuous
/-- 化简证函数连续 -/
theorem contOnePt2 (N:Finset (OnePoint K)) (s:OnePoint K) :
    Continuous fun z:OnePoint K → M.F => frobLim p N z s:= by
  simp only [← smId2]
  exact (contGt7 s).comp (contOnePt3 N)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 证明y x连续 -/
theorem contGtOnePt [Algebra (ZMod p) K] {y:T → OnePoint (ZMod p) → M.F} (h: ∀ t,Continuous (y · t)) :
    Continuous fun x => onePt6 p (y x):= continuous_pi fun _ => h _
end Continuity
variable [Algebra (ZMod p) K]
/-- 用求和定义lhs -/
def lhs (z₀:M.F) (z:OnePoint (ZMod p) → ZMod p → M.F):ℝ :=
  ∑ j,radius (sm34 p (onePt7 p K) (onePt12 z₀ z j))^2 + ∑ a, ∑ b,radius (sm34 p (onePt7 p K) (onePt13 z a b))^2 -
    p*(radius z₀^2 + ∑ j, ∑ a,radius (z j a)^2)
/-- 用sub12定义oneValBd -/
def oneValBd (f:ℕ) (c:TSmul M) (z:OnePoint (ZMod p) → ZMod p → M.F) (j:OnePoint (ZMod p)):M.F :=
  (sm34 p (onePt7 p K) (onePt12 (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z j)).sub12 f OnePoint.infty c
/-- 用幂定义rhs -/
def rhs (f:ℕ) (c:TSmul M) (z:OnePoint (ZMod p) → ZMod p → M.F) (s:OnePoint K):ℝ :=
  radius (APF.RMA.box (frobLim p (onePt7 p K) (onePt6 p (oneValBd f c z)) s) ((p:ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'))^2
/-- 分情形证函数连续 -/
theorem onePtGt (z₀:M.F) (j:OnePoint (ZMod p)) :
    Continuous fun z:OnePoint (ZMod p) → ZMod p → M.F => sm34 p (onePt7 p K) (onePt12 z₀ z j) :=
  (contOnePt3 _).comp (contGtOnePt fun t => by cases t; exacts [continuous_const,continuous_apply_apply _ _])
/-- 分情形证函数连续 -/
theorem onePtGt2 (a b:ZMod p) :
    Continuous fun z:OnePoint (ZMod p) → ZMod p → M.F => sm34 p (onePt7 p K) (onePt13 z a b) :=
  (contOnePt3 _).comp (contGtOnePt fun t => by cases t <;> exact continuous_apply_apply _ _)
/-- 点与超平面中lhs连续 -/
theorem contLhs (z₀:M.F):Continuous (lhs (p:= p) z₀) :=
  ((continuous_finsetSum _ fun j _ => contGtPow.comp (onePtGt z₀ j)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      contGtPow.comp (onePtGt2 a b))).sub
    (continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun a _ =>
      contGtPow.comp (continuous_apply_apply j a))))
/-- 点与超平面中rhs连续 -/
theorem contRhs (f:ℕ) (c:TSmul M) (s:OnePoint K):Continuous (rhs (p:= p) f c · s):= by
  have h:Continuous fun z => frobLim p (onePt7 p K) (onePt6 p (oneValBd f c z)) s:= (contOnePt2 _ s).comp
    (contGtOnePt fun j => (contGt19 f _ c).comp (onePtGt _ j))
  have box:= contGt.comp
    (h.prodMk (continuous_const (y:= (p:ℝ≥0) • ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z')))
  exact contGtPow.comp box
/-- 化简得rhs f c z s=rhs f c z s' -/
theorem rhsE2 (f:ℕ) (c:TSmul M) (z:OnePoint (ZMod p) → ZMod p → M.F) (s s':OnePoint K) :
    rhs f c z s = rhs f c z s':= by
  simp only [rhs,smul_smul]
  exact pow346 c.topA (fun v _ => monEnd.sMonBd _ f _ c) _ s s'
section StepLog
variable {y:OnePoint (ZMod p) → M.F} {R:ℕ} (hy: ∀ t,IntStep (y t) R) (e:ℕ)
include hy
/-- 将frobLim化为数乘 -/
theorem powEqIm (s:OnePoint K):frobLim p (onePt7 p K) (onePt6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) s =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • onePtD (onePt7 p K) (onePt6 p y) R (pNeDeg p e s):= by
  have hQ:(Frobenius.ofPerfectRing K p).Q e = (p:ℝ≥0)^e:= Nat.cast_pow p e
  have ne:= ((Frobenius.ofPerfectRing K p).starPos e).ne'
  have fr:= pow16 p (onePt6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) s Finset.univ e
  simp only [← hQ,onePt6,smul_inv_smul₀ ne] at fr
  rw [← rangeCondDEq p _ (onePt6 p y) _ fun v _ => hy _,eq_inv_smul_iff₀ ne]
  exact fr.symm
/-- 按定义，将sm34化为数乘 -/
theorem oneEqBd2:sm34 p (onePt7 p K) (onePt6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t) =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • (dPoints (onePt7 p K) (onePt6 p y) R).saturatedFil.sMonEnd3 (Frobenius.ofPerfectRing K p) e :=
  monEnd.sMonStepEq _ _ fun s => by rw [smId2,powEqIm hy,monEnd.matMatIdEq]; rfl
/-- 按定义，将radius化为积 -/
theorem oneEqBd:radius (sm34 p (onePt7 p K) (onePt6 p fun t => ((Frobenius.ofPerfectRing K p).Q e)⁻¹ • y t)) =
    ((Frobenius.ofPerfectRing K p).Q e)⁻¹*radius (onePtD (onePt7 p K) (onePt6 p y) R OnePoint.infty):= by
  rw [smId7 p _ _ OnePoint.infty,powEqIm hy,val3]
  rfl
end StepLog
omit [Algebra (ZMod p) K] in
/-- 将sub12值化为ξ.sub12 f s c -/
theorem add366 {Λ:Frobenius K} (ξ:monEnd Λ M) (f:ℕ) (s:OnePoint K) (c:TSmul M) (i:ℕ) (c':TSmul M)
    (hz:c'.z = Λ.Q i • c.z) (hz':c'.z' = Λ.Q i • c.z'):ξ.sub12 (f+i) s c' = ξ.sub12 f s c:= by
  induction i generalizing c' with
  | zero => exact ξ.sMonIsomorphicEq f s c c' 0 (by simpa [Frobenius.Q] using hz) (by simpa [Frobenius.Q] using hz')
  | succ i ih =>
    have step: ∀ x:M.F,Λ.Q (i+1) • x = (Λ.q:ℝ≥0) • ((Λ.q^i:ℕ):ℝ≥0) • x:= fun x => by
      rw [smul_smul,Frobenius.Q,pow_succ',Nat.cast_mul]
    rw [← ih (c.smul (Λ.q^i)) rfl rfl, ← ξ.smul10 (f+i)]
    refine ξ.sMonIsomorphicEq _ s _ c' 0 ?_ ?_
    · simpa [TSmul.smul,step] using hz
    · simpa [TSmul.smul,step] using hz'
section Plane
variable {f i:ℕ} {c:TSmul M} {P:ComputableIrr p M} (hz:P.c.z = (Frobenius.ofPerfectRing K p).Q i • c.z)
  (hz':P.c.z' = (Frobenius.ofPerfectRing K p).Q i • c.z')
omit [Infinite K] [Algebra (ZMod p) K] in
/-- 由smul_smul推得xE67 -/
private theorem xE67 (f i:ℕ) (x:M.F) :
    ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • x = ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ • (Frobenius.ofPerfectRing K p).Q i • x:= by
  rw [smul_smul,show (Frobenius.ofPerfectRing K p).Q (f+i) = (Frobenius.ofPerfectRing K p).Q f*(Frobenius.ofPerfectRing K p).Q i by
    simp [Frobenius.Q,pow_add],mul_inv,inv_mul_cancel_right₀ ((Frobenius.ofPerfectRing K p).starPos i).ne']
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 逐点，将onePt12化为数乘 -/
private theorem onePt36 (t:ℝ≥0) (z₀:M.F) (z:OnePoint (ZMod p) → ZMod p → M.F) (j:OnePoint (ZMod p)) :
    onePt12 (t • z₀) (fun j a => t • z j a) j = onePt6 p fun u => t • u.elim z₀ (z j) :=
  congrArg (onePt6 p) (funext fun u => by cases u <;> rfl)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 逐点，将onePt13化为数乘 -/
private theorem onePt42 (t:ℝ≥0) (z:OnePoint (ZMod p) → ZMod p → M.F) (a b:ZMod p) :
    onePt13 (fun j a => t • z j a) a b = onePt6 p fun u => t • u.elim (z OnePoint.infty b) fun s => z s (a+s*b) :=
  congrArg (onePt6 p) (funext fun u => by cases u <;> rfl)
omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 分情形验证IntStep -/
private theorem elim111 (P:ComputableIrr p M) (j t:OnePoint (ZMod p)):IntStep (t.elim P.c.z (P.z j)) P.c.R:= by
  cases t
  exacts [P.c.int,P.int j _]
include hz in
/-- 环化简，将lhs化为积 -/
theorem lhsEqBd:lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) (fun j a => ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ • P.z j a) =
    (((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹:ℝ≥0)^2*(∑ j,radius (P.oneOnePt j)^2 + ∑ a, ∑ b,radius (P.oneInfty2 a b)^2 -
      p*(radius P.c.z^2 + ∑ j, ∑ a,radius (P.z j a)^2)):= by
  have star:= fun j => (congrArg (radius <| sm34 p (onePt7 p K) ·) (onePt36 _ P.c.z P.z j)).trans
    (oneEqBd (elim111 P j) (f+i))
  have off:= fun a b => (congrArg (radius <| sm34 p (onePt7 p K) ·) (onePt42 _ P.z a b)).trans
    (oneEqBd (R:= P.c.R) (fun t => by cases t <;> exact P.int _ _) (f+i))
  rw [xE67 f i, ← hz,lhs]
  simp only [star,off,val3,mul_pow, ← Finset.mul_sum,ComputableIrr.oneOnePt,ComputableIrr.oneInfty2]
  simp only [onePt12,onePt13,NNReal.coe_inv]
  ring
include hz hz' in
/-- 按定义，将oneValBd化为数乘 -/
theorem valBdE35 (j:OnePoint (ZMod p)):oneValBd f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ • P.z j a) j =
    ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ • P.H j:= by
  rw [oneValBd,xE67 f i, ← hz,onePt36,oneEqBd2 (elim111 P j),monEnd.sMonBdEq,
    ← add366 _ f _ c i P.c hz hz',SaturatedFil.oneNeZeroE]
  rfl
include hz hz' in
/-- 逐点，将rhs化为积 -/
theorem rhsEqBd (hH: ∀ j,IntStep (P.H j) ((p+1)*P.c.R)) :
    rhs f c (fun j a => ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ • P.z j a) OnePoint.infty =
      (((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹:ℝ≥0)^2*radius P.AddIsFm^2:= by
  rw [rhs,funext (valBdE35 hz hz'),powEqIm hH,xE67 f i, ← hz',smul_comm, ← boxE,val3,mul_pow]
  rfl
end Plane
omit [Infinite K] [Algebra (ZMod p) K] in
/-- 由add_zero推得tendstoGtDist7 -/
theorem tendstoGtDist7 (f A:ℕ) (x:M.F):Tendsto (fun i => ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ •
    roundedTruncation (p^(f+i)*(A+i)) ((Frobenius.ofPerfectRing K p).Q (f+i) • x)) atTop (𝓝 x):= by
  have clip:Tendsto (fun i:ℕ => dist x (x.truncate (A+i:ℕ))) atTop (𝓝 0) :=
    (L2F.tendstoGtDist2 x).comp (tendsto_atTop_mono (Nat.le_add_left · A) tendsto_id)
  have cellA:Tendsto (fun i:ℕ => ((p:ℝ)^(f+i))⁻¹ * √M.mass) atTop (𝓝 0):= by
    have one_lt:(1:ℝ) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
    simpa using ((tendsto_pow_atTop_atTop_of_one_lt one_lt).comp
      (tendsto_atTop_mono (Nat.le_add_left · f) tendsto_id)).inv_tendsto_atTop.mul_const √M.mass
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (by simpa only [add_zero] using cellA.add clip))
  have ne:= ((Frobenius.ofPerfectRing K p).starPos (f+i)).ne'
  have round:= L2F.distLeMul (θ:= 0) one_pos ((Frobenius.ofPerfectRing K p).Q (f+i) • x.truncate (A+i:ℕ))
  refine (dist_triangle _ (x.truncate (A+i:ℕ)) x).trans (add_le_add ?_ (dist_comm _ _).le)
  rw [roundedTruncation,Nat.cast_mul,show ((p^(f+i):ℕ):ℝ≥0) = (Frobenius.ofPerfectRing K p).Q (f+i) from rfl,L2F.mul66 ne,
    ← inv_smul_smul₀ ne (x.truncate (A+i:ℕ)),RMA.distE,inv_smul_smul₀ ne,dist_comm]
  simp only [Frobenius.Q,Frobenius.ofPerfectRing,NNReal.coe_inv,Nat.cast_pow,NNReal.coe_pow,NNReal.coe_natCast] at round ⊢
  exact mul_le_mul_of_nonneg_left (round.trans_eq (one_mul _)) (by positivity)
/-- 由c和a构造approx -/
def approx (f:ℕ) (c:TSmul M) (z:OnePoint (ZMod p) → ZMod p → M.F) (i:ℕ):ComputableIrr p M where
  c:= ⟨(c.smul (p^i)).z,(c.smul (p^i)).z',p^(f+i)*(c.R+i),(c.smul (p^i)).topA,
    (c.smul (p^i)).int.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out:p.Prime).pos (Nat.le_add_left i f))
      (Nat.le_add_right c.R i))⟩
  z j a:= roundedTruncation (p^(f+i)*(c.R+i)) ((Frobenius.ofPerfectRing K p).Q (f+i) • z j a)
  int _ _:= rangeStep _ _
/-- 用rhs f c z s控制lhs -/
theorem lhsLeRhs (count: ∀ P:ComputableIrr p M, ∑ j,radius (P.oneOnePt j)^2 + ∑ a, ∑ b,radius (P.oneInfty2 a b)^2 -
      p*(radius P.c.z^2 + ∑ j, ∑ a,radius (P.z j a)^2) ≤ radius P.AddIsFm^2)
    (hH: ∀ (P:ComputableIrr p M) j,IntStep (P.H j) ((p+1)*P.c.R))
    (f:ℕ) (c:TSmul M) (z:OnePoint (ZMod p) → ZMod p → M.F) (s:OnePoint K) :
    lhs (((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z) z ≤ rhs f c z s:= by
  have lim:Tendsto (fun i j a => ((Frobenius.ofPerfectRing K p).Q (f+i))⁻¹ • (approx f c z i).z j a) atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => tendstoGtDist7 f c.R (z j a)
  rw [rhsE2 f c z s OnePoint.infty]
  refine le_of_tendsto_of_tendsto' (((contLhs _).tendsto z).comp lim)
    (((contRhs f c _).tendsto z).comp lim) fun i => ?_
  refine ((lhsEqBd (P:= approx f c z i) rfl).trans_le ?_).trans_eq (rhsEqBd rfl rfl (hH _)).symm
  exact mul_le_mul_of_nonneg_left (count _) (sq_nonneg _)
end CoeffEval
end APF.ResGeo
end
end

/- P.M25398 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
/-- 将P.AddIsFm.mom1化为和 -/
theorem ComputableIrr.sum158 (P:ComputableIrr p M):P.AddIsFm.mom1 = P.c.z.mom1 + ∑ j, ∑ a,(P.z j a).mom1 :=
  CoeffEval.sum158 P P.oneInfty5
/-- 把求和化为积 -/
theorem ComputableIrr.sum128 (P:ComputableIrr p M): ∑ j,(P.oneOnePt j).mom1 + ∑ a, ∑ b,(P.oneInfty2 a b).mom1 =
    (p+1)*(P.c.z.mom1 + ∑ j, ∑ a,(P.z j a).mom1):= CoeffEval.sum128 P
/-- 用幂控制和式 -/
theorem ComputableIrr.countA (P:ComputableIrr p M): ∑ j,radius (P.oneOnePt j)^2 + ∑ a, ∑ b,radius (P.oneInfty2 a b)^2 -
    p*(radius P.c.z^2 + ∑ j, ∑ a,radius (P.z j a)^2) ≤ radius P.AddIsFm^2:= by
  obtain ⟨n,h₁,h₂⟩:= (P.finLeInfPlace.and P.logLeRk3).exists
  have h:= h₁.trans h₂
  have hc:(Fintype.card (OnePoint (ZMod p)):ℝ) = p+1:= by
    have:Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)):= Fintype.card_congr (Equiv.refl _)
    rw [this,Fintype.card_option,ZMod.card]; push_cast; ring
  have hT:= P.sum158
  have hP:= P.sum128
  simp only [onePt11,onePt10, ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,hc,hT] at h
  have e: ∑ a, ∑ b,(P.oneInfty2 a b).mom1 =
      (p+1)*(P.c.z.mom1 + ∑ j, ∑ a,(P.z j a).mom1) - ∑ j,(P.oneOnePt j).mom1:= by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
/-- 验证finsuppEqAdd -/
theorem finsuppEqAdd (f:ℕ) (c:TSmul M) (z:OnePoint (ZMod p) → ZMod p → M.F) (s:OnePoint K) :
    let z₀:M.F:= ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z
    let valBd151:M.F:= ((Frobenius.ofPerfectRing K p).Q f)⁻¹ • c.z'
    ∑ j,radius (sm34 p (onePt7 p K) (onePt12 z₀ z j))^2 + ∑ a, ∑ b,radius (sm34 p (onePt7 p K) (onePt13 z a b))^2 -
        p*(radius z₀^2 + ∑ j, ∑ a,radius (z j a)^2) ≤
      radius (APF.RMA.box (frobLim p (onePt7 p K) (onePt6 p fun j => (sm34 p (onePt7 p K) (onePt12 z₀ z j)).sub12 f OnePoint.infty c) s) ((p:ℝ≥0) • valBd151))^2:= CoeffEval.lhsLeRhs ComputableIrr.countA ComputableIrr.oneInfty5 f c z s
end APF.ResGeo
end
end

/- P.M43184 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ZeroNeOneOnePt
open RMA CAT0 BinFm
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N:Finset (OnePoint K)} {x y z₀:OnePoint K → OneFil M} {d m:ℝ} {φ w η:MonotoneZero p M}
/-- 用差控制cPair ξ η -/
theorem matLeSub5 {s:OnePoint K} {z z':OneFil M} {ξ:MonotoneZero p M}
    (h:dist z z'^2+radius ξ^2 ≤ 2*(monEnd.intSubr s z' ξ-monEnd.intSubr s z ξ)) (η:MonotoneZero p M) :
    cPair ξ η ≤ monEnd.intSubr s z' η-monEnd.intSubr s z η:= by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using monEnd.matLeSub ξ η s z z'
/-- 化简证monEnd.TotalTop非正 -/
theorem sMonNonpos (h₀:radius (sm34 p N z₀) = 0) (hη:η.MatEnd):monEnd.TotalTop N z₀ η ≤ 0:= by
  simpa [iffEqZeroDist.1 h₀] using (sm52 p N z₀).le η hη
/-- 环化简，将差展开为有限和 -/
theorem subEqSum2 (N:Finset (OnePoint K)) (x y:OnePoint K → OneFil M) (η:MonotoneZero p M) :
    monEnd.TotalTop N x η-monEnd.TotalTop N y η = ∑ v ∈ N,(monEnd.intSubr v (x v) η-monEnd.intSubr v (y v) η):= by
  rw [Finset.sum_sub_distrib,monEnd.TotalTop,monEnd.TotalTop]
  ring
/-- 用intSubr控制m^2-dist (y v) z*m -/
theorem distBd218 (hw:sm80 N y m w) {v} (hvAux:v ∈ N) (z:OneFil M) :
    m^2-dist (y v) z*m ≤ monEnd.intSubr v z w:= by
  have:= monEnd.subLeDist w v (y v) z
  rw [hw.con v hvAux,hw.norm] at this
  linarith
/-- 用monEnd.intSubr控制θ*cPair w η -/
theorem matBd157 (hw:sm80 N y m w) {v} (hvAux:v ∈ N) (hn:radius (y v) = m) {θ:ℝ≥0} (hθ:θ ≤ 1)
    (η:MonotoneZero p M):θ*cPair w η ≤ monEnd.intSubr v (θ • y v) η:= by
  have hIcoMem:(θ:ℝ) ≤ 1:= hθ
  have hd:dist (y v) (θ • y v) = (1-θ)*m:= by
    have:= dist_smul_smul_eq_abs_sub 1 θ (y v)
    rwa [one_smul,NNReal.coe_one,abs_of_nonneg (by linarith), ← radius,hn] at this
  have h₁:= mul_le_mul_of_nonneg_left (hd ▸ distBd218 hw hvAux (θ • y v)) θ.coe_nonneg
  have h₂:= matLeSub5 (s:= v) (z:= 0) (z':= θ • y v) (ξ:= θ • w) (by
    rw [dist_comm, ← radius,val3,val3,hn,hw.norm,monEnd.valEqZero29,monEnd.mul37]
    nlinarith) η
  rwa [mat4,monEnd.valEqZero29,sub_zero] at h₂
/-- 要求OneAbs含htIffRoot及signE -/
structure OneAbs (N:Finset (OnePoint K)) (z₀ x:OnePoint K → OneFil M) (d:ℝ) (φ:MonotoneZero p M):Prop where
  htIffRoot:radius (sm34 p N z₀) = 0
  signE: ∀ v ∈ N,dist (z₀ v) (x v) = d
  fin:φ.MatEnd
  norm:radius φ = d
  deg:monEnd.TotalTop N z₀ φ = 0
  slope: ∀ v ∈ N,monEnd.intSubr v (x v) φ-monEnd.intSubr v (z₀ v) φ = d^2
/-- 选取φ满足OneAbs -/
theorem evalNeZero15 (hN:0 < N.card) (h₀:radius (sm34 p N z₀) = 0) (hd: ∀ v ∈ N,dist (z₀ v) (x v) = d)
    (hS:radius (sm34 p N x) = N.card*d): ∃ φ:MonotoneZero p M,OneAbs N z₀ x d φ:= by
  have hk:(N.card:ℝ) ≠ 0:= Nat.cast_ne_zero.2 hN.ne'
  have H:= sm52 p N x
  set φ:= (N.card:ℝ≥0)⁻¹ • sm34 p N x with hφ
  have fin:φ.MatEnd:= H.fin.smul _
  have norm:radius φ = d:= by
    rw [hφ,val3,hS]
    push_cast
    field_simp
  have top:monEnd.TotalTop N x φ = N.card*d^2:= by
    rw [hφ,monEnd.mul38,H.eq,hS]
    push_cast
    field_simp
  have le: ∀ v ∈ N,monEnd.intSubr v (x v) φ-monEnd.intSubr v (z₀ v) φ ≤ d^2:= fun v hvAux => by
    simpa only [dist_comm (x v),hd v hvAux,norm, ← pow_two] using monEnd.subLeDist φ v (x v) (z₀ v)
  have sum:= Finset.sum_le_sum le
  have low:= sMonNonpos h₀ fin
  have diff:= subEqSum2 N x z₀ φ
  have const: ∑ _v ∈ N,d^2 = N.card*d^2:= by rw [Finset.sum_const,nsmul_eq_mul]
  exact ⟨φ,h₀,hd,fin,norm,by linarith,(Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩
namespace OneAbs
variable (h:OneAbs N z₀ x d φ)
include h
/-- 用差控制cPair φ η -/
theorem mvPEqLam {v} (hvAux:v ∈ N) (η:MonotoneZero p M):cPair φ η ≤ monEnd.intSubr v (x v) η-monEnd.intSubr v (z₀ v) η :=
  matLeSub5 (by rw [h.signE v hvAux,h.norm,h.slope v hvAux,two_mul]) η
/-- 逐项，将sm34化为数乘 -/
theorem card86 {θ:ℝ≥0} (hθ:θ ≤ 1):sm34 p N (fun v => geodesicPt (z₀ v) (x v) θ) = (N.card*θ) • φ:= by
  have mem:(θ:ℝ) ∈ Set.Icc (0:ℝ) 1:= ⟨θ.2,hθ⟩
  have H:= sm52 p N fun v => geodesicPt (z₀ v) (x v) θ
  have norm:= H.filterLeDist (sm52 p N z₀)
  rw [iffEqZeroDist.1 h.htIffRoot, ← radius,Finset.sum_congr rfl (g:= fun _ => θ*d) fun v hvAux => by
    rw [dist_comm,dist13 _ _ mem,h.signE v hvAux],Finset.sum_const,nsmul_eq_mul] at norm
  have deg:= subEqSum2 N (fun v => geodesicPt (z₀ v) (x v) θ) z₀ φ
  have subCard:= Finset.sum_le_sum (s:= N) (f:= fun _ => θ*d^2)
    (g:= fun v => monEnd.intSubr v (geodesicPt (z₀ v) (x v) θ) φ-monEnd.intSubr v (z₀ v) φ) fun v hvAux => by
      have:= monEnd.leConstMul φ v (z₀ v) (x v) θ mem
      rw [← h.slope v hvAux]
      linarith
  rw [← deg,h.deg,sub_zero,Finset.sum_const,nsmul_eq_mul] at subCard
  refine (H.sId3 (h.fin.smul _) ?_).symm
  rw [monEnd.mul38,val3,h.norm]
  push_cast
  have h₁:= mul_le_mul_of_nonneg_left subCard (show 0 ≤ (N.card:ℝ)*θ by positivity)
  have h₂:= pow_le_pow_left₀ (valNN _) norm 2
  nlinarith
/-- 用和控制α^2*m^2+d^2-r -/
theorem powLeMat26 (hN:0 < N.card) (hw:sm80 N y m w) {α r:ℝ} (hα:0 < α) (hk:N.card*α = N.card-2)
    (hy: ∀ v ∈ N,dist (y v) (z₀ v) = α*m) (hr: ∀ v ∈ N,dist (y v) (x v)^2 = r) {θ:ℝ≥0}
    (h0:0 < θ) (hθ:θ ≤ 1):α^2*m^2+d^2-r ≤ 2*α*cPair w φ+θ*d^2:= by
  have mem:(θ:ℝ) ∈ Set.Icc (0:ℝ) 1:= ⟨θ.2,hθ⟩
  have up:= (sm52 p N fun v => geodesicPt (z₀ v) (x v) θ).le w hw.fin
  rw [h.card86 hθ,matE2,monEnd.TotalTop,hw.dg] at up
  have low:= Finset.sum_le_sum (s:= N)
    (f:= fun _ => 2*α*m^2-2*α^2*m^2+θ*(α^2*m^2+d^2-r-θ*d^2))
    (g:= fun v => 2*α*monEnd.intSubr v (geodesicPt (z₀ v) (x v) θ) w) fun v hvAux => by
      have h₁:= mul_le_mul_of_nonneg_left (distBd218 hw hvAux (geodesicPt (z₀ v) (x v) θ)) hα.le
      have h₂:= distle (z₀ v) (x v) (y v) mem
      rw [hy v hvAux,hr v hvAux,h.signE v hvAux] at h₂
      nlinarith [sq_nonneg (dist (y v) (geodesicPt (z₀ v) (x v) θ)-α*m)]
  rw [Finset.sum_const,nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos:(0:ℝ) < N.card*θ:= by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up':= mul_le_mul_of_nonneg_left up (show 0 ≤ 2*α by positivity)
  have e:N.card*(2*α*m^2-2*α^2*m^2) = 2*α*(2*m^2):= by
    linear_combination (-2*α*m^2)*hk
  nlinarith
/-- 以乘2的积约束和 -/
theorem rkBd24 (hN:0 < N.card) (hw:sm80 N y m w) {α r:ℝ} (hα:0 < α) (hk:N.card*α = N.card-2)
    (hy: ∀ v ∈ N,dist (y v) (z₀ v) = α*m) (hr: ∀ v ∈ N,dist (y v) (x v)^2 = r) :
    α^2*m^2+d^2-r ≤ 2*α*cPair w φ:= by
  have lim:Tendsto (fun θ:ℝ≥0 => 2*α*cPair w φ+θ*d^2) (𝓝[>] 0) (𝓝 (2*α*cPair w φ)):= by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α:= ℝ≥0))] with θ hθ
  exact h.powLeMat26 hN hw hα hk hy hr hθ.1 hθ.2
end OneAbs
/-- 用cPair控制和 -/
theorem addLeMat9 {a b:OnePoint K} (hab:a ≠ b) (u u':OneFil M) (hη:η.MatEnd) (c:OnePoint K) :
    monEnd.intSubr a u η+monEnd.intSubr b u' η-η.rHEqSupp ≤ cPair (η.rHBd c) (APF.RMA.box u u'):= by
  simpa only [monEnd.zId3] using (addLeMat p hab u u' hη).trans (monEnd.matBd5 η _ c)
section Order
variable {f t:ℝ} {β:ℝ≥0} (h:OneAbs N (fun v => β • y v) x d φ) (hw:sm80 N y m w)
  (hy: ∀ v ∈ N,radius (y v) = m) (hx: ∀ v ∈ N,radius (x v)^2 = f) (ht: ∀ v ∈ N,cPair (y v) (x v) = t)
include hy in
omit [Infinite K] in
/-- 改写求dist的值 -/
private theorem distEqMul8 {v} (hvAux:v ∈ N):dist (y v) (β • y v) = |1-(β:ℝ)| * m:= by
  have:= dist_smul_smul_eq_abs_sub 1 β (y v)
  rwa [one_smul,NNReal.coe_one, ← radius,hy v hvAux] at this
include h hy hx ht
/-- 环化简得d^2=β^2*m^2+f-2*β*t -/
private theorem OneAbs.pow241 {v} (hvAux:v ∈ N):d^2 = β^2*m^2+f-2*β*t:= by
  rw [← h.signE v hvAux,intIoi,val3,mat4,hy v hvAux,hx v hvAux,ht v hvAux]
  ring
include hw
/-- 用cPair控制(1-β)*(t-β*m^2) -/
private theorem OneAbs.powLeMat19 {v} (hvAux:v ∈ N) (hα:0 < |1-(β:ℝ)|) (hk:N.card * |1-(β:ℝ)| = N.card-2) :
    (1-β)*(t-β*m^2) ≤ |1-(β:ℝ)| * cPair w φ:= by
  have h₁:= h.rkBd24 (Finset.card_pos.2 ⟨v,hvAux⟩) hw hα hk (fun v hvAux => distEqMul8 hy hvAux) (r:= m^2+f-2*t)
    fun v hvAux => by rw [intIoi,hy v hvAux,hx v hvAux,ht v hvAux]
  rw [sq_abs,h.pow241 hy hx ht hvAux] at h₁
  linarith
/-- 用cPair控制m^2-t -/
theorem OneAbs.finLeInfPlace (hk:N.card*(β:ℝ) = 2*N.card-2) (hβ:1 < β) {a b c} (ha:a ∈ N) (hb:b ∈ N)
    (hc:c ∈ N) (hab:a ≠ b):m^2-t ≤ cPair (y c) (APF.RMA.box (x a) (y b)):= by
  have pos:0 < (β:ℝ)-1:= sub_pos.2 hβ
  have abs: |1-(β:ℝ)| = β-1:= by rw [abs_sub_comm,abs_of_pos pos]
  have prod:= h.powLeMat19 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have prodCard:β*m^2-t ≤ cPair w φ:= le_of_mul_le_mul_left (by linarith) pos
  have existsValuationSubringAlgebraic_2:= distBd218 hw ha (β • y a)
  rw [distEqMul8 hy ha,abs] at existsValuationSubringAlgebraic_2
  have mvPEqLam:= h.mvPEqLam ha w
  have two:= addLeMat9 hab (x a) (y b) hw.fin c
  rw [hw.con b hb,hw.dg,hw.rHBd hc (hy c hc)] at two
  rw [matE] at mvPEqLam
  linarith
/-- 用cPair控制f-t -/
theorem OneAbs.logLeRk3 (hk:N.card*(β:ℝ) = 2) (hβ:β < 1) {a b c} (ha:a ∈ N) (hb:b ∈ N)
    (hc:c ∈ N) (hab:a ≠ b):f-t ≤ cPair (x c) (APF.RMA.box (y a) (x b)):= by
  have pos:0 < 1-(β:ℝ):= sub_pos.2 hβ
  have abs: |1-(β:ℝ)| = 1-β:= abs_of_pos pos
  have existsValuationSubringAlgebraic_2: ∀ v ∈ N,β*m^2 ≤ monEnd.intSubr v (β • y v) w:= fun v hvAux => by
    simpa only [matEqPow,hw.norm] using matBd157 hw hvAux (hy v hvAux) hβ.le w
  have prod:cPair w φ = t-β*m^2:= by
    have low:= h.powLeMat19 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up:= h.mvPEqLam ha w
    have fib:= monEnd.matBd3 w a (x a)
    rw [hw.rHBd ha (hy a ha),matE,ht a ha] at fib
    rw [matE] at up
    exact le_antisymm (by linarith [existsValuationSubringAlgebraic_2 a ha]) (le_of_mul_le_mul_left low pos)
  have sq:= h.pow241 hy hx ht ha
  set Φ:= (APF.RMA.box φ (β • w))
  have fin:Φ.MatEnd:= h.fin.box (hw.fin.smul β)
  have norm:radius Φ^2 = f:= by
    rw [powEqMat,val3,matE2,matE,prod,h.norm,hw.norm,sq]
    ring
  have hMatEq12:t ≤ cPair w Φ:= by
    have:= matBd w φ (β • w)
    rw [matE2,matEqPow,hw.norm] at this
    linarith
  have hMatEq30:f-β*t ≤ cPair φ Φ:= by
    have:= matBd φ φ (β • w)
    rw [matE2,matEqPow,h.norm,matE φ w,prod,sq] at this
    linarith
  have le: ∀ v ∈ N,2*cPair (x v) (Φ.rHBd v) = 2*f-dist (x v) (Φ.rHBd v)^2:= fun v hvAux => by
    rw [intIoi,monEnd.matMatEq,norm,hx v hvAux]
    ring
  have low: ∀ v ∈ N,f ≤ monEnd.intSubr v (x v) Φ:= fun v hvAux => by
    linarith [h.mvPEqLam hvAux Φ,matBd157 hw hvAux (hy v hvAux) hβ.le Φ,mul_le_mul_of_nonneg_left hMatEq12 β.coe_nonneg]
  have fib:Φ.rHBd c = x c:= by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc,low c hc,monEnd.matBd3 Φ c (x c)]
  have dg:Φ.rHEqSupp ≤ 2*t:= by
    have h₁:= monEnd.addBd18 N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂:= Finset.sum_le_sum existsValuationSubringAlgebraic_2
    have h₃:= Finset.sum_le_sum (s:= N) (f:= fun v => monEnd.intSubr v (β • y v) Φ) (g:= fun _ => β*t) fun v hvAux => by
      linarith [h.mvPEqLam hvAux Φ,le v hvAux,monEnd.matBd3 Φ v (x v),sq_nonneg (dist (x v) (Φ.rHBd v))]
    rw [Finset.sum_const,nsmul_eq_mul, ← mul_assoc,hk] at h₂ h₃
    rw [h.deg,monEnd.mul38,monEnd.TotalTop,monEnd.TotalTop,hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top:= matBd157 hw ha (hy a ha) le_rfl Φ
  have two:= addLeMat9 hab (y a) (x b) fin c
  rw [one_smul,NNReal.coe_one,one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order
end APF.ResGeo.ZeroNeOneOnePt
end
end

/- P.M73663 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm
/-- 用配对展开半径平方 -/
theorem powEqMat7 {X:Type*} [MetricSpace X] [RMA X] [CAT0 X] {n n' x:X} (h:(APF.RMA.box n n') = 0)
    (hx:BindD n n' x) (a b:ℝ≥0) :
    radius (APF.RMA.box (APF.RMA.box x (a • n)) (b • n'))^2 = radius x^2+2*(a-b)*cPair x n+(a-b)^2*radius n^2:= by
  have hn:BindD n n' (a • n):= (matSmul h).smul a
  have h₁:cPair (APF.RMA.box x (a • n)) n+cPair (APF.RMA.box x (a • n)) n' = 0:= BindD.box h hx hn
  have h₂:= BindD.matE15 h hx hn
  rw [matE2,matEqPow,matE,matE n x] at h₂
  rw [powEqMat,powEqMat,val3,val3,matE2,matE2,(mat21 h).1,
    show cPair (APF.RMA.box x (a • n)) n' = -(cPair x n+a*radius n^2) by linarith]
  ring
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} {p:ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N:Finset (OnePoint K)} {z y:OnePoint K → OneFil M} {n n':OneFil M}
omit [Infinite K] in
/-- 用BindD n n' x刻画L2F.stepCan -/
theorem iffStepComm (h:L2F.IsOpp n n') {x:OneFil M}:L2F.stepCan n n' x ↔ BindD n n' x:= h.sEqStep x
omit [Infinite K] in
/-- 推出L2F.IsOpp n' n -/
theorem evalIffSmul4 (h:L2F.IsOpp n n'):L2F.IsOpp n' n:= (boxMidEqL _ _).trans h
/-- 把配对展开为求和 -/
theorem mat468 (h:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (s) :
    cPair (frobLim p N z s) n = ∑ v ∈ N,cPair (z v) n:= by
  have h₁:= matBd6 p N z s n
  have h₂:= matBd6 p N z s n'
  have h₃:= h.matNonpos (frobLim p N z s)
  have h₄: ∑ v ∈ N,cPair (z v) n + ∑ v ∈ N,cPair (z v) n' = 0:= by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hvAux => (h.sEqStep _).1 (hk v hvAux)
  linarith
/-- 用配对展开半径平方 -/
theorem powEqMat6 (h:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (a b:OnePoint K → ℝ≥0) (s) :
    radius (frobLim p N (fun v => (APF.RMA.box (APF.RMA.box (z v) (a v • n)) (b v • n'))) s)^2 = radius (frobLim p N z s)^2 +
      2*((∑ v ∈ N,a v:ℝ≥0)-(∑ v ∈ N,b v:ℝ≥0)) * ∑ v ∈ N,cPair (z v) n +
      ((∑ v ∈ N,a v:ℝ≥0)-(∑ v ∈ N,b v:ℝ≥0))^2*radius n^2:= by
  have hk': ∀ v ∈ N,L2F.stepCan n' n (APF.RMA.box (z v) (a v • n)):= fun v hvAux => (iffStepComm (evalIffSmul4 h)).2
    (BindD.box h ((iffStepComm h).1 (hk v hvAux)) ((matSmul h).smul _)).symm
  rw [sum6 p N _ s (evalIffSmul4 h) hk' b,sum6 p N z s h hk a,
    powEqMat7 h ((iffStepComm h).1 (oneLab p N z s h hk)),mat468 h hk]
section cardEraseOfMem
open Classical
variable {a:OnePoint K}
omit [Field K] [Infinite K] in
/-- 化简证有限和为一 -/
private theorem sumEqOne6 (ha:a ∈ N): ∑ v ∈ N,(if v = a then 1 else 0:ℝ≥0) = 1:= by simp [ha]
omit [Field K] [Infinite K] in
/-- 由add_sum_erase推得oneEqSum -/
private theorem oneEqSum (ha:a ∈ N) (c:ℝ≥0) :
    ((∑ v ∈ N,(if v = a then 0 else c):ℝ≥0):ℝ) = (N.card-1)*c:= by
  rw [← Finset.add_sum_erase _ _ ha,ite_eq_left rfl,zero_add,
    Finset.sum_congr rfl (g:= fun _ => c) fun v hvAux => ite_eq_right (Finset.ne_of_mem_erase hvAux),Finset.sum_const,
    Finset.card_erase_of_mem ha,nsmul_eq_mul,NNReal.coe_mul,NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a,ha⟩),Nat.cast_one]
/-- 逐项时用和式控制半径 -/
theorem eraseBd2 (h:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (ha:a ∈ N) (hza:z a = n)
    {c:ℝ≥0} (hc:(N.card-1:ℝ)*c = 1) (s) :
    radius (frobLim p N z s) ≤ ∑ v ∈ N.erase a,radius (APF.RMA.box (z v) (c • n)):= by
  set u:OnePoint K → OneFil M:= fun v => if v = a then 0 else (APF.RMA.box (z v) (c • n)) with hu
  have hku: ∀ v ∈ N,L2F.stepCan n n' (u v):= fun v hvAux => (iffStepComm h).2 <| by
    simp only [hu]
    split_ifs
    exacts [evalIff_2 _ _,BindD.box h ((iffStepComm h).1 (hk v hvAux)) ((matSmul h).smul _)]
  have e: ∀ v ∈ N,z v = (APF.RMA.box (APF.RMA.box (u v) ((if v = a then 1 else 0:ℝ≥0) • n)) ((if v = a then 0 else c) • n')):= by
    intro v hvAux
    by_cases hva:v = a
    · simp [hu,hva,hza]
    · simpa [hu,hva] using
        (BindD.equivEqZero (valEqZero12 h c) (x:= z v) (((iffStepComm h).1 (hk v hvAux)).stepH c)).symm
  have h₁:= powEqMat6 (p:= p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← rangeOnePtEq p N z _ s e,sumEqOne6 ha,oneEqSum ha,hc] at h₁
  have h₂:radius (frobLim p N z s) = radius (frobLim p N u s) :=
    (sq_eq_sq₀ (valNN _) (valNN _)).1 (by simpa using h₁)
  refine h₂.trans_le ((sumBd5 p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha,show u a = 0 from ite_eq_left rfl,valEqZero8,zero_add]
  exact Finset.sum_congr rfl fun v hvAux => congrArg radius (ite_eq_right (Finset.ne_of_mem_erase hvAux))
/-- 清分母时用和控制幂 -/
theorem powBd325 {q:ℕ} (hq:N.card = q+1) (h0:0 < q) {m t:ℝ} (hm: ∀ v ∈ N,radius (z v)^2 = m)
    (ht: ∀ v ∈ N, ∀ v' ∈ N,v ≠ v' → cPair (z v) (z v') = t) (s) :
    radius (frobLim p N z s)^2 ≤ (q^2+1)*m+2*q*t:= by
  obtain ⟨a,ha⟩:= Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M',d,V',hd⟩:= FMS.exExTriv M (z a)
  have hq':(q:ℝ) ≠ 0:= Nat.cast_ne_zero.2 h0.ne'
  have h₁:= eraseBd2 (p:= p) (z:= fun v => d.mapF (z v)) hd.topA (fun v _ => hd.comapBdL _) ha rfl
    (c:= (q:ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r:= √(m+m/q^2+2*t/q) with hr
  have powNeZero: ∀ v ∈ N.erase a,radius (APF.RMA.box (d.mapF (z v)) ((q:ℝ≥0)⁻¹ • d.mapF (z a)))^2 = m+m/q^2+2*t/q:= by
    intro v hvAux
    have hNMem:= Finset.mem_of_mem_erase hvAux
    rw [powEqMat,val3,matE2,hd.lowE,matWithEq,matWithEq,mul_pow,hm v hNMem,hm a ha,
      ht v hNMem a ha (Finset.ne_of_mem_erase hvAux)]
    push_cast
    ring
  obtain ⟨b,hb⟩:= Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have hr2Aux:r^2 = m+m/q^2+2*t/q:= Real.sq_sqrt (powNeZero b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g:= fun _ => r) fun v hvAux => by rw [hr, ← powNeZero v hvAux,Real.sqrt_sq (valNN _)],
    Finset.sum_const,Finset.card_erase_of_mem ha,hq,Nat.add_sub_cancel,nsmul_eq_mul] at h₁
  calc radius (frobLim p N z s)^2 ≤ (q*r)^2 :=
        pow_le_pow_left₀ (valNN _) ((smulContLe p N z s d s).trans h₁) 2
    _ = (q^2+1)*m+2*q*t:= by rw [mul_pow,hr2Aux]; field_simp
/-- 环化简，把幂化为和 -/
theorem powEqCard6 (h:L2F.IsOpp n n') (hk: ∀ v ∈ N,L2F.stepCan n n' (z v)) (h0: ∀ v ∈ N,cPair (z v) n = 0)
    (ha:a ∈ N) (hya:y a = (APF.RMA.box (z a) n)) (hy: ∀ v ∈ N,v ≠ a → y v = (APF.RMA.box (z v) n')) (s) :
    radius (frobLim p N y s)^2 = radius (frobLim p N z s)^2+(N.card-2)^2*radius n^2:= by
  have e: ∀ v ∈ N,y v = (APF.RMA.box (APF.RMA.box (z v) ((if v = a then 1 else 0:ℝ≥0) • n)) ((if v = a then 0 else 1:ℝ≥0) • n')):= by
    intro v hvAux
    by_cases hva:v = a
    · simp [hva,hya]
    · simp [hva,hy v hvAux hva]
  rw [rangeOnePtEq p N y _ s e,powEqMat6 h hk,sumEqOne6 ha,oneEqSum ha,Finset.sum_eq_zero h0]
  push_cast
  ring
end cardEraseOfMem
omit [Infinite K] in
/-- 选取M满足FMS.TopSuccLe -/
theorem exSub11 (hM:M.mass = 1) {b b':OneFil M} (h:L2F.IsOpp b b') :
    ∃ (M':FMS.{0} K) (φ:M.toSMS.Hom M'.toSMS) (hφ: ∀ A:M.Sub Unit,FMS.rank (M:= M') (φ.app Unit A) = FMS.rank A)
      (c:FMS.LaxHom M M'),FMS.TopSuccLe c b (FMS.mapF φ hφ b') ∧
        ∀ x,L2F.stepCan b b' x → c.mapF x = FMS.mapF φ hφ x:= by
  let a:Action PUnit.{1} M :=
    { hom _:= { app ι _:= BoundedLatticeHom.id _,app_map _ _:= rfl,app_comap _ _:= rfl }
      one _ _ _:= rfl,mul _ _ _ _ _:= rfl,rank_hom_app _ _ _ _:= rfl }
  obtain ⟨T,E,c,h₁,h₂, -⟩:= exExtSrc (FamInter.dAt ⟨M,a,hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M,E.i.hom,E.i.logAbs Unit,c.toLaxHom,h₁,h₂⟩
/-- 用和控制幂 -/
theorem powLeCard4 (hM:M.mass = 1) {m:ℝ} (hy:OneTopCon N y m) (h2:2 ≤ N.card)
    (h0: ∀ v ∈ N, ∀ v' ∈ N,cPair (z v) (y v') = 0) (s) :
    radius (frobLim p N (fun v => (APF.RMA.box (z v) (y v))) s)^2 ≤ radius (frobLim p N z s)^2+(N.card-2)^2*m^2:= by
  obtain ⟨a,ha,b,hb,hab⟩:= Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho:= hy.topA a ha b hb hab
  obtain ⟨M',φ,hφ,c,hc,hi⟩:= exSub11 hM ho
  have mulLeCast: ∀ v ∈ N,L2F.stepCan (y a) (y b) (z v):= fun v hvAux =>
    (ho.sEqStep _).2 (by rw [h0 v hvAux a ha,h0 v hvAux b hb,add_zero])
  have caA:c.mapF (y a) = FMS.mapF φ hφ (y a):= hi _ ((iffStepComm ho).2 (matSmul ho))
  have comapIffVal: ∀ v ∈ N,v ≠ a → c.mapF (y v) = FMS.mapF φ hφ (y b):= fun v hvAux hva => by
    have hav:= hy.topA a ha v hvAux hva.symm
    have h₁:= (topDist hc hav ((iffStepComm hav).2 (matSmul hav))).1
    exact hc.topA.equivEqZero (hc.comapBdL _) ((iffStepComm hc.topA).2 (matSmul (evalIffSmul4 hc.topA)).symm)
      (Eq.trans (evalIffSmul4 h₁) (Eq.symm (evalIffSmul4 hc.topA)))
  have box: ∀ v ∈ N, ∀ u ∈ N,c.mapF (y v) = FMS.mapF φ hφ (y u) →
      c.mapF (APF.RMA.box (z v) (y v)) = (APF.RMA.box (FMS.mapF φ hφ (z v)) (FMS.mapF φ hφ (y u))):= fun v hvAux u hu e => by
    rw [antisymmBdEq c (by rw [hi _ (mulLeCast v hvAux),e,mat20,h0 v hvAux u hu,h0 v hvAux v hvAux]),hi _ (mulLeCast v hvAux),e]
  have h₁:= powEqCard6 (p:= p) (z:= fun v => FMS.mapF φ hφ (z v)) (y:= fun v => c.mapF (APF.RMA.box (z v) (y v)))
    ((cone5 φ hφ).2 ho) (fun v hvAux => (cone4 φ hφ).2 (mulLeCast v hvAux))
    (fun v hvAux => (mat20 φ hφ _ _).trans (h0 v hvAux a ha)) ha (box a ha a ha caA)
    (fun v hvAux hva => box v hvAux b hb (comapIffVal v hvAux hva)) s
  rw [appRange,coneE4,coneE4,hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (valNN _) (smulContLe p N _ s c s) 2
end APF.ResGeo
end
end

/- P.M89266 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] [IsAlgClosed K] {M:FMS.{0} K}
/-- 核对fiber与APF.RMA.box相等 -/
theorem SpecOne.univE5 (S:SpecOne M) {m:ℕ} (hS:S.toSASupp2.lam5 m) {k:ℕ} (D D':Data M k) (b:Fin k → K)
    (l:Fin k → OnePoint K) (n:Fin k → ℕ) (hg: ∀ v,D.g v = toZeroMat (b v:OnePoint K)) (hg':D'.g = D.g)
    (hy: ∀ v a,S.DerMid ((D.z v).step a)) (hz: ∀ v,D'.z v = (APF.RMA.box (((2*n v:ℕ):ℝ≥0) • S.isWtIffFilter (l v)) (D.z v)))
    {f g:K[X]} (hfg:IsCoprime f g)
    (hbest: ∀ f' g',IsCoprime f' g' → stepOnePt (fun v => 2*n v) Finset.univ (fun v => (b v:OnePoint K)) l f' g' ≤
      stepOnePt (fun v => 2*n v) Finset.univ (fun v => (b v:OnePoint K)) l f g) (s:K) :
    D'.saturatedFil.fiber (s,1) = (APF.RMA.box (((stepOnePt (fun v => 2*n v) Finset.univ (fun v => (b v:OnePoint K)) l f g).toNat:ℝ≥0) •
      S.isWtIffFilter (onePt4 f g s)) (D.saturatedFil.fiber (s,1))):= by
  have hb:Set.InjOn (fun v => (b v:OnePoint K)) (Finset.univ:Finset (Fin k)):= fun _ _ _ _ h =>
    RatOnePt.inj23 hg (OnePoint.coe_injective h)
  obtain ⟨G,x,y,x',y',hG,h,h',hd⟩:= sum46 n Finset.univ (fun v => (b v:OnePoint K)) l hb
  have split:= @RatOnePt.onePt19 _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have completionE:= mulBd33 hb hG h h' hd hfg
  by_cases hparA:f*y = g*x
  · rw [completionE.1 hparA,split hfg hparA s]
    congr 3
  ·
    obtain ⟨f',g',hc,hTopEqBox⟩:= RatOnePt.natEqMap (x:= x) (y:= y) <| by
      by_contra! h₀
      rw [h₀.1,h₀.2,RatOnePt.univEqMul2,zero_mul,zero_mul,sub_zero] at hd
      exact mul_ne_zero (RatOnePt.valNeZero62 b n) (RatOnePt.valNeZero62 b n) hd.symm
    have powMemO:= hbest f' g' hc
    rw [(mulBd33 hb hG h h' hd hc).1 hTopEqBox] at powMemO
    have low:= completionE.2 hparA
    obtain rfl:G = 0:= by omega
    rw [split hc hTopEqBox s,Int.toNat_eq_zero.2 (by omega)]
    simp
end APF.ResGeo
end
end

/- P.M14438 -/
section
open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace APF.ResGeo.MatNumFld
open RMA BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 改写得IntStep (saStep u x) R -/
theorem leTopSubmSys (u:M.toSMS.saEndˣ) {x:M.F} {R:ℕ} (h:IntStep x R):IntStep (saStep u x) R:= by
  refine ⟨fun a => by rw [stepE6,stepE6, ← h.1], ?_, ?_⟩
  · rw [stepE6,h.2.1]
    exact FMS.aEqB4 le_top (appEnd u _).ge
  · rw [stepE6,h.2.2,SMS.Sub.subEqBot5]
/-- 用leTopSubmSys推出IntStep -/
theorem mulGe2 {S:SpecOne M} {m:ℕ} (hS:S.toSASupp2.lam5 m) (n:ℕ) (l:OnePoint K) :
    IntStep (((2*n:ℕ):ℝ≥0) • S.isWtIffFilter l) (2*n*m):= by
  rw [SpecOne.isWtIffFilter, ← saMatEq]
  exact leTopSubmSys _ (hS.mulGeVal n)
/-- 比较radius第1个输入 -/
theorem val52 (S:SpecOne M) (l:OnePoint K):radius (S.isWtIffFilter l) = radius S.toSASupp2.valA2:= by
  rw [← sq_eq_sq₀ (valNN _) (valNN _), ← matEqPow, ← matEqPow,SpecOne.isWtIffFilter,mat219]
variable (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]
/-- 按定义求frobLim的值 -/
theorem backOnePtEq [DecidableEq K] (C:Finset (OnePoint (ZMod p))) {γ:GL (Fin 2) K}
    {b:OnePoint (ZMod p) → K} (hb: ∀ v,γ • (b v:OnePoint K) = ptEmb p v) (z:OnePoint K → OneFil M)
    (D:Data M C.card) (hg: ∀ v,D.g v = toZeroMat (b (C.equivFin.symm v):OnePoint K))
    (hz: ∀ v,D.z v = z (ptEmb p (C.equivFin.symm v))) (s:OnePoint (ZMod p)) :
    frobLim p (C.map (ptEmb p)) z (ptEmb p s) = D.saturatedFil.fiber (b s,1):= by
  classical
  have back: ∀ v,γ⁻¹ • ptEmb p v = (b v:OnePoint K):= fun v => by rw [← hb,inv_smul_smul]
  rw [← imE p _ z _ γ⁻¹,back]
  refine singleLeZeroLeEq p _ _ _ D (fun v => (b (C.equivFin.symm v):OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image,Finset.mem_map,Set.mem_range]
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨C.equivFin ⟨u,hu⟩,by rw [Equiv.symm_apply_apply,back]⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨_,(C.equivFin.symm u).2,rfl⟩,back _⟩
  · simp [Data.degNeEval,hg,toZeroMat,homCoords]
  · rw [hz,inv_inv,hb]
omit [CharP K p] [IsAlgClosed K] in
/-- 化简证使D.g v与toZeroMat相等 -/
theorem equivFinE (C:Finset (OnePoint (ZMod p))) {b:OnePoint (ZMod p) → K} (hb:Function.Injective b)
    (z:OnePoint K → OneFil M) (hz: ∀ v ∈ C, ∃ R,IntStep (z (ptEmb p v)) R): ∃ D:Data M C.card,
      (∀ v,D.g v = toZeroMat (b (C.equivFin.symm v):OnePoint K)) ∧ ∀ v,D.z v = z (ptEmb p (C.equivFin.symm v)):= by
  choose R hR using fun v:Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => toZeroMat (b (C.equivFin.symm v):OnePoint K),fun v => ?_,fun v w h => ?_,_,R,hR⟩,
    fun _ => rfl,fun _ => rfl⟩
  · rw [matEqOne2]; exact one_ne_zero
  · simpa [toZeroMat,hb.eq_iff,Subtype.val_inj,eq_comm] using h
/-- 逐点，把frobLim化为APF.RMA.box -/
theorem toNatE {S:SpecOne M} {m:ℕ} (hS:S.toSASupp2.lam5 m) (C:Finset (OnePoint (ZMod p)))
    {n:OnePoint (ZMod p) → ℕ} {f g:(ZMod p)[X]} (powMemO:IsMaxSet (fun v => 2*n v) C f g)
    {z z':OnePoint K → OneFil M} (int: ∀ v ∈ C, ∃ R,IntStep (z (ptEmb p v)) R)
    (hy: ∀ v ∈ C, ∀ a,S.DerMid ((z (ptEmb p v)).step a))
    (hz: ∀ v ∈ C,z' (ptEmb p v) = (APF.RMA.box (((2*n v:ℕ):ℝ≥0) • S.isWtIffFilter (ptEmb p v)) (z (ptEmb p v)))) (s:OnePoint (ZMod p)) :
    frobLim p (C.map (ptEmb p)) z' (ptEmb p s) = (APF.RMA.box (((matOnePt (fun v => 2*n v) C f g).toNat:ℝ≥0) •
      S.isWtIffFilter (ptEmb p (onePt4 f g s))) (frobLim p (C.map (ptEmb p)) z (ptEmb p s))):= by
  classical
  obtain ⟨γ,b,hb⟩:= onePtE20 (algebraMap (ZMod p) K)
  have inj:Function.Injective b:= fun v w h => (ptEmb (K:= K) p).injective (by
    rw [← show γ • (b v:OnePoint K) = ptEmb p v from hb v,h]; exact hb w)
  obtain ⟨F,G,co,completionE,val,max⟩:= isCoprimeE (algebraMap (ZMod p) K) powMemO γ (fun v => b v) hb
  obtain ⟨D,hg,hD⟩:= equivFinE p C inj z int
  obtain ⟨D',hg',hD'⟩:= equivFinE p C inj z' fun v hvAux => by
    obtain ⟨R,hR⟩:= int v hvAux
    exact ⟨_,hz v hvAux ▸ (mulGe2 hS _ _).box hR⟩
  have idx:= equivFinE3 (fun v => 2*n v) C (fun v => (b v:OnePoint K)) (ptEmb p)
  have:= S.univE5 hS D D' (fun v => b (C.equivFin.symm v)) (fun v => ptEmb p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg,hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD,hD',hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx,idx]; exact (max F' G' h).trans completionE.ge) (b s)
  rw [backOnePtEq p C hb z D hg hD,backOnePtEq p C hb z' D' hg' hD',this,idx,val]
  exact congrArg (fun t:ℤ => (APF.RMA.box ((t.toNat:ℝ≥0) • _) _)) completionE
end APF.ResGeo.MatNumFld
end
end

/- P.M04596 -/
section
open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace APF.ResGeo.MatNumFld
open RMA BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用dist y y'控制距离 -/
theorem distBd18 (x y y':OneFil M):dist (APF.RMA.box x y) (APF.RMA.box x y') ≤ dist y y':= by simpa using distBd x y x y'
/-- S.DerMid对阶梯值的封闭性 -/
theorem stepA15 {S:SAZeroStab M} {y:OneFil M} (hy: ∀ a,S.DerMid (y.step a)) {c:ℝ≥0} (hc:c ≠ 0) (R:ℕ)
    (a:ℝ):S.DerMid ((roundedTruncation R (c • y)).step a):= by
  rw [roundedTruncation,L2F.inlEqStep,L2F.stepE,L2F.stepBd hc]
  split_ifs
  · exact ⟨fun _ => le_top,fun _ => ⟨le_top,le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (SMS.Sub.subEqBot5 _).le,fun _ => ⟨(SMS.Sub.subEqBot5 _).le,(SMS.Sub.subEqBot5 _).le⟩⟩
/-- 以平方根项估计距离 -/
theorem distLeAdd19 (z:OneFil M): ∀ᶠ R:ℕ in atTop,dist z (roundedTruncation R z) ≤ 1 + √M.mass:= by
  have lim:= (z.tendstoGeTop.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  have hdist:dist (z.truncate R) z ≤ 1:= hR
  rw [dist_comm] at hdist
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add hdist ?_)
  exact (L2F.distLeMul one_pos _).trans_eq (one_mul _)
variable (p:ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
/-- 用2控制两项之差 -/
theorem nLeCoe (ω:OnePoint (ZMod p) → ℝ≥0) (e:ℕ) (v:OnePoint (ZMod p)) :
    |(((p:ℝ≥0)^e*ω v:ℝ≥0):ℝ)-(wt p ω e v:ℝ≥0)| ≤ 2:= by
  obtain ⟨t,ht⟩: ∃ t,t = (p:ℝ≥0)^e*ω v:= ⟨_,rfl⟩
  have h₁:((⌊t/2⌋₊ : ℝ≥0):ℝ) ≤ (t/2:ℝ≥0):= NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂:((t/2:ℝ≥0):ℝ) < (⌊t/2⌋₊ + 1:ℝ≥0):= NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht,abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith
/-- 由cast推得tendstoGtNat -/
theorem tendstoGtNat {X:Type*} [MetricSpace X] [RMA X] (x:OnePoint (ZMod p) → X) {r:ℝ}
    (hx: ∀ l,radius (x l) = r) (C:Finset (OnePoint (ZMod p))) (ω:OnePoint (ZMod p) → ℝ≥0)
    {f g:ℕ → (ZMod p)[X]} (powMemO: ∀ e,IsMaxSet (wt p ω e) C (f e) (g e)) (s:OnePoint (ZMod p)) :
    Tendsto (fun e => (((p:ℝ≥0)^e)⁻¹*((matOnePt (wt p ω e) C (f e) (g e)).toNat:ℝ≥0)) •
      x (onePt4 (f e) (g e) s)) atTop (𝓝 (oneMod7 C ω • x (oneMod14 C ω s))):= by
  obtain ⟨completionE,val⟩:= tendstoTop3 C ω f g powMemO
  have coef:Tendsto (fun e => ((p:ℝ≥0)^e)⁻¹*((matOnePt (wt p ω e) C (f e) (g e)).toNat:ℝ≥0)) atTop
      (𝓝 (oneMod7 C ω)):= by
    refine NNReal.tendsto_coe.1 (completionE.congr fun e => ?_)
    obtain ⟨f₀,g₀,hEvenTwoMul,nonneg⟩:= isMaxBd (wt p ω e) (fun v => even_two_mul _) C
    have cast:((matOnePt (wt p ω e) C (f e) (g e)).toNat:ℝ) = matOnePt (wt p ω e) C (f e) (g e):= by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((powMemO e).2 f₀ g₀ hEvenTwoMul.1))
    push_cast
    rw [cast,div_eq_inv_mul]
  rcases (zero_le (a:= oneMod7 C ω)).eq_or_lt with zero | pos
  · rw [← zero,RMA.valEqZero3,tendsto_iff_dist_tendsto_zero]
    have:= (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero,NNReal.coe_zero,zero_mul] at this
    exact this.congr fun e => by rw [← hx (onePt4 (f e) (g e) s), ← val3,radius]
  · have:= (RMA.contGe.tendsto (oneMod7 C ω,x (oneMod14 C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he,Function.comp_apply])
variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S:SpecOne M} {m:ℕ} (hS:S.toSASupp2.lam5 m)
  (C:Finset (OnePoint (ZMod p))) {y:OnePoint K → OneFil M} (hy: ∀ v ∈ C, ∀ a,S.DerMid ((y (ptEmb p v)).step a))
  {ω:OnePoint (ZMod p) → ℝ≥0} {w:OnePoint K → ℝ≥0} (hw: ∀ v ∈ C,w (ptEmb p v) = ω v) (s:OnePoint (ZMod p))
include hS hy hw
/-- 以平方根项估计距离 -/
theorem distLeCard36 (e:ℕ) {f g:(ZMod p)[X]} (powMemO:IsMaxSet (wt p ω e) C f g) :
    dist ((p:ℝ≥0)^e • frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • S.isWtIffFilter v) (y v))) (ptEmb p s))
      (APF.RMA.box (((matOnePt (wt p ω e) C f g).toNat:ℝ≥0) • S.isWtIffFilter (ptEmb p (onePt4 f g s))) ((p:ℝ≥0)^e • frobLim p (C.map (ptEmb p)) y (ptEmb p s))) ≤
      C.card*(2*radius S.toSASupp2.valA2+2*(1 + √M.mass)):= by
  have LatticeSubmoduleCondition:(p:ℝ≥0)^e ≠ 0:= pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  obtain ⟨R,hR⟩:= (((C.map (ptEmb p)).eventually_all).2 fun v _ =>
    distLeAdd19 ((p:ℝ≥0)^e • y v)).exists
  obtain ⟨z,hz⟩: ∃ z:OnePoint K → OneFil M,z = fun v => roundedTruncation R ((p:ℝ≥0)^e • y v):= ⟨_,rfl⟩
  obtain ⟨a,ha⟩: ∃ a:OnePoint K → ℕ, ∀ v,a (ptEmb p v) = wt p ω e v :=
    ⟨Function.extend (ptEmb p) (wt p ω e) 0,(ptEmb p).injective.extend_apply _ _⟩
  have exact:= toNatE p hS C powMemO (z:= z) (z':= fun v => (APF.RMA.box ((a v:ℝ≥0) • S.isWtIffFilter v) (z v)))
    (fun v _ => ⟨R,hz ▸ rangeStep R _⟩) (fun v hvAux => hz ▸ stepA15 (hy v hvAux) LatticeSubmoduleCondition R)
    (fun v _ => by rw [ha,wt]) s
  have scale: ∀ x:OnePoint K → OneFil M,(p:ℝ≥0)^e • frobLim p (C.map (ptEmb p)) x (ptEmb p s) =
      frobLim p (C.map (ptEmb p)) (fun v => (p:ℝ≥0)^e • x v) (ptEmb p s):= fun x => by
    rw [← pow16,(inftyPow p e s).1]
  have opTgt: ∀ v ∈ C,dist ((p:ℝ≥0)^e • y (ptEmb p v)) (z (ptEmb p v)) ≤ 1 + √M.mass:= fun v hvAux =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ hvAux)
  have h₁:= distBd8 p (C.map (ptEmb p)) (fun v => (p:ℝ≥0)^e • (APF.RMA.box (w v • S.isWtIffFilter v) (y v)))
    (fun v => (APF.RMA.box ((a v:ℝ≥0) • S.isWtIffFilter v) (z v))) (ptEmb p s)
  have h₂:= distBd8 p (C.map (ptEmb p)) (fun v => (p:ℝ≥0)^e • y v) z (ptEmb p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂:= h₂.trans (Finset.sum_le_card_nsmul C _ _ opTgt)
  replace h₁:= h₁.trans (Finset.sum_le_card_nsmul C _ (2*radius S.toSASupp2.valA2+(1 + √M.mass)) fun v hvAux => by
    rw [boxE, ← mul_smul,hw v hvAux,ha]
    refine (distBd _ _ _ _).trans (add_le_add ?_ (opTgt v hvAux))
    rw [dist_smul_smul_eq_abs_sub, ← radius,val52]
    exact mul_le_mul_of_nonneg_right (nLeCoe p ω e v) (valNN _))
  rw [exact,nsmul_eq_mul] at h₁
  rw [scale,scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (distBd18 _ _ _)).trans ?_)
  rw [nsmul_eq_mul,dist_comm] at h₂
  linarith
/-- 转换数域证frobLim与box换序 -/
theorem evenStarGt:frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • S.isWtIffFilter v) (y v))) (ptEmb p s) =
    (APF.RMA.box (oneMod7 C ω • S.isWtIffFilter (ptEmb p (oneMod14 C ω s))) (frobLim p (C.map (ptEmb p)) y (ptEmb p s))):= by
  choose f g powMemO _ using fun e => isMaxBd (wt p ω e) (fun v => even_two_mul _) C
  have star:= tendstoGtNat p (fun l => S.isWtIffFilter (ptEmb p l)) (fun l => val52 S _) C ω powMemO s
  have sum:= (contGt.tendsto (_,frobLim p (C.map (ptEmb p)) y (ptEmb p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small:Tendsto (fun e:ℕ => ((p:ℝ)^e)⁻¹*(C.card*(2*radius S.toSASupp2.valA2+2*(1 + √M.mass)))) atTop
      (𝓝 0):= by
    have one:(1:ℝ) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have LatticeSubmoduleCondition:(p:ℝ≥0)^e ≠ 0:= pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  have:= mul_le_mul_of_nonneg_left (distLeCard36 p hS C hy hw s e (powMemO e)) (((p:ℝ≥0)^e)⁻¹).coe_nonneg
  rw [← RMA.distE,boxE,inv_smul_smul₀ LatticeSubmoduleCondition,inv_smul_smul₀ LatticeSubmoduleCondition, ← mul_smul,dist_comm] at this
  simpa using this
end APF.ResGeo.MatNumFld
end
end

/- P.M34042 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
/-- frobLim与box换序 -/
theorem SpecOne.evenStarGt (S:SpecOne M) {m:ℕ} (hS:S.toSASupp2.lam5 m) (C:Finset (OnePoint (ZMod p)))
    (y:OnePoint K → OneFil M) (hy: ∀ v ∈ C, ∀ a,S.DerMid ((y (ptEmb p v)).step a)) (ω:OnePoint (ZMod p) → ℝ≥0)
    (w:OnePoint K → ℝ≥0) (hw: ∀ v ∈ C,w (ptEmb p v) = ω v) (s:OnePoint (ZMod p)) :
    frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • S.isWtIffFilter v) (y v))) (ptEmb p s) =
      (APF.RMA.box (oneMod7 C ω • S.isWtIffFilter (ptEmb p (oneMod14 C ω s))) (frobLim p (C.map (ptEmb p)) y (ptEmb p s))) :=
  MatNumFld.evenStarGt p hS C hy hw s
omit [IsAlgClosed K] in
/-- 由单调性证极限为零 -/
private theorem tendstoGtTop94 {O:ℕ → OneCoordSub M} (hO:Tendsto (fun n => FMS.rank (O n)) atTop (𝓝 0)) {F:OneCoordSub M → ℝ}
    (h₀: ∀ O,0 ≤ F O) (h: ∀ {ε:ℝ},0 < ε → ∃ δ > 0, ∀ O,FMS.rank O ≤ δ → F O ≤ ε) :
    Tendsto (fun n => F (O n)) atTop (𝓝 0):= by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ _),fun ε hε => ?_⟩
  obtain ⟨δ,hδ,small⟩:= h (half_pos hε)
  exact (hO.eventually_le_const hδ).mono fun n hn => (small _ hn).trans_lt (half_lt_self hε)
/-- 化简证frobLim与box换序 -/
theorem SpecOne.rangeCondGt (S:SpecOne M) (C:Finset (OnePoint (ZMod p)))
    (y:OnePoint K → OneFil M) (hy: ∀ v ∈ C, ∀ a,S.DerMid ((y (ptEmb p v)).step a)) (ω:OnePoint (ZMod p) → ℝ≥0)
    (w:OnePoint K → ℝ≥0) (hw: ∀ v ∈ C,w (ptEmb p v) = ω v) (s:OnePoint (ZMod p)) :
    frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • S.isWtIffFilter v) (y v))) (ptEmb p s) =
      (APF.RMA.box (oneMod7 C ω • S.isWtIffFilter (ptEmb p (oneMod14 C ω s))) (frobLim p (C.map (ptEmb p)) y (ptEmb p s))):= by
  choose O m midNumbers short h₁ h₂ using fun n:ℕ => S.isFinMes (Nat.one_div_pos_of_nat (n:= n))
  have hO:Tendsto (fun n => FMS.rank (O n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => FMS.valNonneg5 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨x,hx⟩: ∃ x,x = oneMod7 C ω • S.isWtIffFilter (ptEmb p (oneMod14 C ω s)):= ⟨_,rfl⟩
  have quot: ∀ n,frobLim p (C.map (ptEmb p))
      (fun v => (APF.RMA.box (constRange ⊤ (O n) le_top (w v • S.isWtIffFilter v)) (constRange ⊤ (O n) le_top (y v)))) (ptEmb p s) =
      (APF.RMA.box (constRange ⊤ (O n) le_top x) (frobLim p (C.map (ptEmb p)) (fun v => constRange ⊤ (O n) le_top (y v)) (ptEmb p s))):= fun n => by
    obtain ⟨S',bdd,isWtIffFilter,keep⟩:= S.aevalDistinct_4 (midNumbers n) (h₁ n) (h₂ n)
    simp only [hx,stepApplyIteEq, ← isWtIffFilter]
    exact S'.evenStarGt p bdd C _ (fun v hvAux a => keep _ (hy v hvAux a)) ω w hw s
  rw [← hx]
  generalize C.map (ptEmb (K:= K) p) = N,ptEmb (K:= K) p s = t at quot ⊢
  obtain ⟨z,hz⟩: ∃ z,z = fun v => (APF.RMA.box (w v • S.isWtIffFilter v) (y v)):= ⟨_,rfl⟩
  rw [← hz]
  have e₀:= tendstoGtTop94 hO (F:= fun O => dist (frobLim p N z t) (APF.RMA.box x (frobLim p N y t)) -
    dist (constRange ⊤ O le_top (frobLim p N z t)) (constRange ⊤ O le_top (APF.RMA.box x (frobLim p N y t))))
    (fun O => sub_nonneg.2 (distBd96 _ _ _ _ _)) fun hε => by
      simpa only [sub_le_iff_le_add'] using subLeDist21 _ _ hε
  have e₁:= tendstoGtTop94 hO (fun _ => dist_nonneg) (distBd143 p N z t)
  have e₂:= tendsto_finsetSum N fun v _ =>
    tendstoGtTop94 hO (fun _ => dist_nonneg) (subLeDist22 (w v • S.isWtIffFilter v) (y v))
  have e₃:= tendstoGtTop94 hO (fun _ => dist_nonneg) (distBd143 p N y t)
  have e₄:= tendstoGtTop94 hO (fun _ => dist_nonneg) (subLeDist22 x (frobLim p N y t))
  have all:= (((e₀.add e₁).add e₂).add e₃).add e₄
  simp only [Finset.sum_const_zero,add_zero] at all
  refine dist_le_zero.1 (ge_of_tendsto' all fun n => ?_)
  have evalBd:= distBd8 p N (fun v => constRange ⊤ (O n) le_top (z v))
    (fun v => (APF.RMA.box (constRange ⊤ (O n) le_top (w v • S.isWtIffFilter v)) (constRange ⊤ (O n) le_top (y v)))) t
  have box:= MatNumFld.distBd18 (constRange ⊤ (O n) le_top x) (frobLim p N (fun v => constRange ⊤ (O n) le_top (y v)) t)
    (constRange ⊤ (O n) le_top (frobLim p N y t))
  rw [quot] at evalBd
  have t₁:= dist_triangle_left (constRange ⊤ (O n) le_top (frobLim p N z t)) (constRange ⊤ (O n) le_top (APF.RMA.box x (frobLim p N y t)))
    (frobLim p N (fun v => constRange ⊤ (O n) le_top (z v)) t)
  have t₂:= dist_triangle_right (frobLim p N (fun v => constRange ⊤ (O n) le_top (z v)) t)
    (constRange ⊤ (O n) le_top (APF.RMA.box x (frobLim p N y t))) (APF.RMA.box (constRange ⊤ (O n) le_top x) (constRange ⊤ (O n) le_top (frobLim p N y t)))
  have t₃:= dist_triangle (frobLim p N (fun v => constRange ⊤ (O n) le_top (z v)) t)
    (APF.RMA.box (constRange ⊤ (O n) le_top x) (frobLim p N (fun v => constRange ⊤ (O n) le_top (y v)) t))
    (APF.RMA.box (constRange ⊤ (O n) le_top x) (constRange ⊤ (O n) le_top (frobLim p N y t)))
  subst hz
  linarith
end APF.ResGeo
end
end

/- P.M93192 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.OneFlag
open RMA CAT0 BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
section CoprimeCardCondition
omit [CharP K p] [IsAlgClosed K]
/-- 将ptEmb值化为0:K -/
theorem zEqOnePt:ptEmb (K:= K) p (0:ZMod p) = (0:K):= congrArg OnePoint.some (map_zero (algebraMap (ZMod p) K))
/-- 将ptEmb值化为1:K -/
theorem eval34:ptEmb (K:= K) p (1:ZMod p) = (1:K):= congrArg OnePoint.some (map_one (algebraMap (ZMod p) K))
/-- 将ptEmb值化为OnePoint.infty -/
theorem onePtE4:ptEmb (K:= K) p OnePoint.infty = OnePoint.infty:= rfl
open Classical in
/-- 构造有限集rangeBd -/
def rangeBd:Finset (OnePoint (ZMod p)):= {((0:ZMod p):OnePoint _),((1:ZMod p):OnePoint _),OnePoint.infty}
/-- 由同余性得(rangeBd p).card=3 -/
theorem onePtE:(rangeBd p).card = 3:= by
  classical
  exact Finset.card_eq_three.2 ⟨(0:ZMod p),(1:ZMod p),_,by simp,OnePoint.coe_ne_infty _,
    OnePoint.coe_ne_infty _,by unfold rangeBd; congr⟩
open Classical in
/-- 核对映射与OnePoint相等 -/
theorem rangeBd61:(rangeBd p).map (ptEmb (K:= K) p) =
    {((0:K):OnePoint K),((1:K):OnePoint K),OnePoint.infty}:= by
  ext v
  simp only [rangeBd,Finset.mem_map,Finset.mem_insert,Finset.mem_singleton,exists_eq_or_imp,exists_eq_left,
    zEqOnePt,eval34,onePtE4,eq_comm]
end CoprimeCardCondition
/-- 选取S满足S.DerMid -/
theorem stepEqOnePt {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (ha:OnePt2 p L) (j:ℕ) :
    ∃ S:SpecOne M,(∀ y,OneInfty L y → ∀ a,S.DerMid (y.step a)) ∧
      (∀ i:ℤ,S.toSASupp2.oneLeRk i = (L (0:K)).step (i/p^j)) ∧
      (∀ i:ℤ,(S.toSASupp2.oneLeRk i).sub3 (S.u 1) = (L (1:K)).step (i/p^j)) ∧
      ∀ i:ℤ,S.toSASupp2.valStrictBd2 i = (L OnePoint.infty).step (-(i/p^j)):= by
  have pos:(0:ℝ) < p^j:= pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) j
  have finIdx14:L2F.IsOpp (L (0:K)) (L OnePoint.infty) :=
    zEqOnePt (K:= K) p ▸ hL.topA (0:ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁:L2F.IsOpp (L (1:K)) (L OnePoint.infty) :=
    eval34 (K:= K) p ▸ hL.topA (1:ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₂:L2F.IsOpp (L (1:K)) (L (0:K)) :=
    eval34 (K:= K) p ▸ zEqOnePt (K:= K) p ▸ hL.topA (1:ZMod p) (0:ZMod p) (by simp)
  have a₀: ∀ a,(L (0:K)).rankMes {a} = 0:= zEqOnePt (K:= K) p ▸ ha (0:ZMod p)
  have a₁: ∀ a,(L (1:K)).rankMes {a} = 0:= eval34 (K:= K) p ▸ ha (1:ZMod p)
  obtain ⟨G,ge,lt,adjLeSm⟩:= exStepStab finIdx14 (inv_pos.2 pos)
  simp only [← div_eq_mul_inv,a₀,forall_const] at ge lt
  have ge': ∀ i:ℤ,G.oneLeRk (-i) = (L (0:K)).step (-(i/p^j)):= fun i => by rw [ge,Int.cast_neg,neg_div]
  let P:ℤ → OneCoordSub M:= fun i => (L (1:K)).step (i/p^j)
  have anti:Antitone P:= fun i i' h => (L (1:K)).anti (div_le_div_of_nonneg_right (Int.cast_le.2 h) pos.le)
  obtain ⟨k₁,k₂⟩:= subBd24 G P anti fun n i => by
    simpa only [P,Int.cast_sub,Int.cast_natCast,sub_div] using
      hL.stepBd2 p ha j G (fun i => ⟨ge i,lt i⟩) n (i/p^j)
  obtain ⟨S,rfl,flag,midNumbers⟩:= exStab G P anti (fun i => lt i ▸ o₁.isComplMap (a₁ _))
    (fun i => ge' i ▸ o₂.isComplMap (a₁ _)) k₁ k₂
  obtain ⟨S,rfl⟩:= S.stepLePow
  refine ⟨S,fun y hy a => midNumbers _ (adjLeSm _ (hy.2.1 a)) (fun i => ?_) fun i => ?_,ge,flag,lt⟩
  · rw [lt]
    exact (o₁.sEqStep2 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge']
    exact (o₂.sEqStep2 _).1 (hy.1 a).symm _ (a₁ _)
/-- 以平方根项估计距离 -/
theorem distLeMul57 {L:Type*} [CRL L] {x w:L2F L} {Q:ℝ≥0} (hQ:0 < Q)
    (h: ∀ a,w.step a = x.step ((⌈a-1/2⌉ : ℤ)/Q)):dist (Q⁻¹ • w) x ≤ 1/2 * √(totalRank L)/Q:= by
  have pos:(0:ℝ) < Q:= hQ
  have step: ∀ a,(Q⁻¹ • w).step a = x.step ((⌈a*Q-1/2⌉ : ℤ)/Q):= fun a => by
    rw [L2F.stepBd (inv_ne_zero hQ.ne'),h,NNReal.coe_inv,div_inv_eq_mul]
  rw [mul_div_right_comm]
  refine L2F.distLeMul4 (by positivity) (fun a => ?_) fun a => ?_
  · rw [step,L2F.natAbsEqStep]
    refine x.anti ?_
    rw [le_div_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    exact Int.le_ceil _
  · rw [L2F.natAbsEqStep,step]
    refine x.anti ?_
    rw [div_le_iff₀ pos,sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith [Int.ceil_lt_add_one (a*Q-1/2-1/2)]
omit [IsAlgClosed K] in
/-- 验证阶梯值满足S.DerMid -/
theorem stepA13 (S:SAZeroStab M) (a:ℝ):S.DerMid ((0:OneFil M).step a):= by
  rw [L2F.stepEqBot]
  split_ifs
  · exact ⟨fun _ => le_top,fun _ => ⟨le_top,le_top⟩⟩
  · exact ⟨fun _ => (SMS.Sub.subEqBot5 _).le,fun _ => ⟨(SMS.Sub.subEqBot5 _).le,(SMS.Sub.subEqBot5 _).le⟩⟩
/-- 按定义求frobLim的值 -/
theorem rangeBdE8 (S:SpecOne M) (s:OnePoint (ZMod p)) :
    frobLim p ((rangeBd p).map (ptEmb p)) S.isWtIffFilter (ptEmb p s) = S.isWtIffFilter (ptEmb p s):= by
  obtain ⟨completionE,line⟩:= cardA21 (rangeBd p) 1 (by norm_num [onePtE]) le_rfl
  have one:oneMod10 (rangeBd p) 1 = 1:= NNReal.eq (by rw [completionE,onePtE]; norm_num)
  have:= S.rangeCondGt p (rangeBd p) (fun _ => 0) (fun _ _ => stepA13 _) (fun _ => 1) (fun _ => 1) (fun _ _ => rfl) s
  rw [show oneMod7 _ _ = 1 from one,show oneMod14 _ _ = id from line (one_pos.trans_eq one.symm),valEqZero45] at this
  simpa using this
/-- 将frobLim化为数乘 -/
theorem rangeBdEqPow (S:SpecOne M) (j:ℕ) (s:OnePoint (ZMod p)) :
    frobLim p ((rangeBd p).map (ptEmb p)) (fun v => ((p:ℝ≥0)^j)⁻¹ • S.isWtIffFilter v) (ptEmb p s) =
      ((p:ℝ≥0)^j)⁻¹ • S.isWtIffFilter (ptEmb p s):= by
  have ne:(p:ℝ≥0)^j ≠ 0:= pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  have:= pow16 p (fun v => ((p:ℝ≥0)^j)⁻¹ • S.isWtIffFilter v) (ptEmb p s) (rangeBd p) j
  simp only [(inftyPow p j s).1,smul_smul,mul_inv_cancel₀ ne,one_smul] at this
  rw [← rangeBdE8 p S s,this,smul_smul,inv_mul_cancel₀ ne,one_smul]
/-- 选取S控制距离 -/
theorem stepLePow {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (ha:OnePt2 p L) (j:ℕ) :
    ∃ S:SpecOne M,(∀ y,OneInfty L y → ∀ a,S.DerMid (y.step a)) ∧
      ∀ s,dist (((p:ℝ≥0)^j)⁻¹ • S.isWtIffFilter (ptEmb p s)) (L (ptEmb p s)) ≤ 3/2 * √M.mass/p^j:= by
  obtain ⟨S,midNumbers,f₀,f₁,f₂⟩:= stepEqOnePt p hL ha j
  have pos:(0:ℝ≥0) < p^j:= pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) j
  have opTgt: ∀ v ∈ (rangeBd p).map (ptEmb (K:= K) p),
      dist (((p:ℝ≥0)^j)⁻¹ • S.isWtIffFilter v) (L v) ≤ 1/2 * √M.mass/p^j:= fun v hvAux => by
    refine (distLeMul57 pos fun a => ?_).trans_eq (by simp [FMS.matEqRange])
    simp only [rangeBd61,Finset.mem_insert,Finset.mem_singleton] at hvAux
    push_cast
    rcases hvAux with rfl | rfl | rfl
    · rw [S.val37,SASupp2.valEqSub,f₀]
    · rw [S.stepEqSub4,f₁]
    · rw [S.onePtE13,SASupp2.stepEqSub,f₂,Int.cast_neg,neg_div,neg_neg]
  refine ⟨S,midNumbers,fun s => ?_⟩
  rw [← rangeBdEqPow, ← hL.placeA s, ← rangeBd61 p]
  refine (distBd8 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ opTgt).trans_eq ?_)
  rw [Finset.card_map,onePtE,nsmul_eq_mul]
  push_cast
  ring
end APF.ResGeo.OneFlag
end
end

/- P.M57972 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
/-- 选取M满足OneTopPlace -/
theorem OneTopPlace.exSub4 (hM:M.mass = 1) {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) {ε:ℝ} (hε:0 < ε) :
    ∃ (M':FMS.{0} K) (φ:M.toSMS.Hom M'.toSMS)
      (hφ: ∀ A:M.Sub Unit,FMS.rank (M:= M') (φ.app Unit A) = FMS.rank A) (L':OnePoint K → OneFil M'),
      OneTopPlace p L' ∧ OnePt2 p L' ∧ (∀ s,dist (L' (ptEmb p s)) (FMS.mapF φ hφ (L (ptEmb p s))) ≤ ε) ∧
      ∀ y,OneInfty L y → OneInfty L' (FMS.mapF φ hφ y):= by
  have one_lt:(1:ℝ) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
  obtain ⟨i₀,hi⟩:= exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ one_lt)
  have small: ∀ n,DiracFin.saGt p i₀ 0-DiracFin.saGt p i₀ n ≤ (⟨ε,hε.le⟩:ℝ≥0):= fun n => by
    have:DiracFin.saGt p i₀ 0 < ε:= by simpa [DiracFin.saGt] using hi
    exact (sub_le_self _ (DiracFin.saGtPos i₀ n).le).trans this.le
  obtain ⟨M',φ,hφ,L',setoidGt,evalIdEqZero2,opTgt,comapBd⟩:= DiracFin.valuedLeMul (𝒰:= hyperfilter ℕ)
    (fun n => (DiracFin.saGt3 hM hL i₀ n).some) small (fun n => ⟨_,mul_pos two_pos (DiracFin.saGtPos i₀ n),
      Nat.hyperfilter_le_atTop <| (eventually_ge_atTop n).mono fun _ =>
        DiracFin.mesAux13 (fun j => (DiracFin.saGtPos i₀ j).le) (DiracFin.saGtBd i₀)⟩) hM
  exact ⟨M',φ,hφ,L',setoidGt,evalIdEqZero2,fun s => opTgt _,comapBd⟩
end APF.ResGeo
end
end

/- P.M35418 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]
/-- 选取S控制距离 -/
theorem OneTopPlace.stepLePow {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (ha:OnePt2 p L) (j:ℕ) :
    ∃ S:SpecOne M,(∀ y,OneInfty L y → ∀ a,S.DerMid (y.step a)) ∧
      ∀ s,dist (((p:ℝ≥0)^j)⁻¹ • S.isWtIffFilter (ptEmb p s)) (L (ptEmb p s)) ≤ 3/2 * √M.mass/p^j :=
  OneFlag.stepLePow p hL ha j
/-- 构造OneFlag.OneFibre所需见证 -/
private theorem stepA19 (S:SpecOne M):OneFlag.OneFibre p S.isWtIffFilter {y | ∀ a,S.DerMid (y.step a)} :=
  ⟨S.rangeCondGt p,fun _ hy _ _ ne => have ne':= (ptEmb p).injective.ne ne
    (S.valSub ne').iffStepComm.1 fun a => S.matStab (hy a) ne'⟩
/-- 构造OneFlag.OneFibre所需见证 -/
private theorem oneLtOut {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (ha:OnePt2 p L) :
    OneFlag.OneFibre p L {y | OneInfty L y}:= by
  refine .algMap20 fun ε hε => ?_
  have one_lt:(1:ℝ) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
  have lim:= (tendsto_pow_atTop_atTop_of_one_lt one_lt).const_div_atTop (3/2 * √M.mass)
  obtain ⟨j,hj⟩:= (lim.eventually_le_const hε).exists
  obtain ⟨S,midNumbers,opTgt⟩:= hL.stepLePow p ha j
  exact (((stepA19 p S).mono (fun {y} hy => midNumbers y hy)).smulInv j).approx fun s => (opTgt s).trans hj
/-- 构造OneFlag.OneFibre所需见证 -/
private theorem hLMono (hM:M.mass = 1) {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) :
    OneFlag.OneFibre p L {y | OneInfty L y}:= by
  refine .algMap20 fun ε hε => ?_
  obtain ⟨M',φ,hφ,L',hL',ha,opTgt,comapBd⟩:= hL.exSub4 p hM hε
  have hCone16:OneFlag.OneFibre p L' (FMS.mapF φ hφ '' {y | OneInfty L y}) :=
    (oneLtOut p hL' ha).mono (Set.forall_mem_image.2 comapBd)
  exact (hCone16.approx (L:= fun v => FMS.mapF φ hφ (L v)) opTgt).appOnePt2
/-- frobLim与box换序 -/
theorem hLFibreGt (hM:M.mass = 1) {L:OnePoint K → OneFil M} (hL:OneTopPlace p L) (C:Finset (OnePoint (ZMod p)))
    (y:OnePoint K → OneFil M) (hy: ∀ v ∈ C,OneInfty L (y (ptEmb p v))) (ω:OnePoint (ZMod p) → ℝ≥0)
    (w:OnePoint K → ℝ≥0) (hw: ∀ v ∈ C,w (ptEmb p v) = ω v) (s:OnePoint (ZMod p)) :
    frobLim p (C.map (ptEmb p)) (fun v => (APF.RMA.box (w v • L v) (y v))) (ptEmb p s) =
      (APF.RMA.box (oneMod7 C ω • L (ptEmb p (oneMod14 C ω s))) (frobLim p (C.map (ptEmb p)) y (ptEmb p s))) :=
  (hLMono p hM hL).fibre C y hy ω w hw s
end APF.ResGeo
end
end

/- P.M99512 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
open Classical in
/-- 由frobLim构造frobFp -/
def frobFp (z:OnePoint (ZMod p) → M.F) (t:OnePoint K):M.F :=
  frobLim p (Finset.univ.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) t
/-- 用半径定义mat54 -/
def mat54 (z:OnePoint (ZMod p) → M.F):ℝ:= radius (frobFp z OnePoint.infty)
namespace PHM
/-- 由frobFp构造star -/
def star (X:PHM a) (l:ℝ≥0) (t:OnePoint K):M.F:= frobFp (fun s => l • X.ptFil s) t
/-- 用半径定义S -/
def S (X:PHM a):ℝ:= radius (X.star 1 OnePoint.infty)
/-- 将radius化为积 -/
def IsStarExtremal (X:PHM a):Prop :=
  radius (X.star 1 OnePoint.infty) = (p-1)*radius (X.ptFil OnePoint.infty)
/-- 由frobFp构造oneInfty3 -/
def oneInfty3 (X:PHM a):M.F:= frobFp (fun s => X.F (ptVec s)) OnePoint.infty
/-- 取值为radius X.oneInfty3^2 -/
def eval4 (X:PHM a):ℝ:= radius X.oneInfty3^2
/-- 用距离定义completionE -/
def completionE (X L:PHM a):ℝ :=
  dist (((p:ℝ≥0)+1) • X.ptFil OnePoint.infty) ((2:ℝ≥0) • L.ptFil OnePoint.infty)
/-- 要求ExpSym含compat及placeA -/
structure ExpSym (X P:PHM a):Prop where
  compat:Compatible X P
  placeA:P.IsStarExtremal
  eq:X.S = completionE X P
end PHM
section CoprimeCardCondition
omit [Infinite K] [CharP K p] [PerfectRing K p]
/-- 将invFun值化为s -/
theorem invEqU (s:OnePoint (ZMod p)):Function.invFun (ptEmb (K:= K) p) (ptEmb p s) = s :=
  Function.leftInverse_invFun (ptEmb p).injective s
/-- 把基数化为和 -/
theorem univ11:(Finset.univ.map (ptEmb (K:= K) p)).card = p+1:= by
  rw [Finset.card_map,Finset.card_univ,onePtE]
/-- 把有限和化为求和 -/
theorem sumUniv {A:Type*} [AddCommMonoid A] (f:OnePoint (ZMod p) → A) :
    ∑ v ∈ Finset.univ.map (ptEmb (K:= K) p),f (Function.invFun (ptEmb p) v) = ∑ s,f s:= by
  simp only [Finset.sum_map,invEqU]
/-- 用基数控制3 -/
private theorem univBd8:3 ≤ (Finset.univ.map (ptEmb (K:= K) p)).card:= by
  have:= (Fact.out:p.Prime).two_le
  rw [univ11]; omega
/-- 环化简证核对差与p-1相等 -/
private theorem rangeBdEqAdd:((Finset.univ.map (ptEmb (K:= K) p)).card:ℝ)-2 = p-1:= by
  rw [univ11]; push_cast; ring
/-- 构造OneTopCon所需见证 -/
private theorem univGtInvFun {z:OnePoint (ZMod p) → M.F} (ho: ∀ s t,s ≠ t → L2F.IsOpp (z s) (z t)) {n:ℝ}
    (hn: ∀ s,radius (z s) = n):OneTopCon (Finset.univ.map (ptEmb p)) (fun v => z (Function.invFun (ptEmb p) v)) n:= by
  refine ⟨fun a ha b hb hab => ho _ _ ?_,fun _ _ => hn _⟩
  obtain ⟨s, -, rfl⟩:= Finset.mem_map.1 ha
  obtain ⟨t, -, rfl⟩:= Finset.mem_map.1 hb
  rw [invEqU,invEqU]
  exact fun e => hab (congrArg _ e)
/-- 验证点与超平面的OneTopCon -/
private theorem PHM.univGtSetoid (X:PHM a):OneTopCon (Finset.univ.map (ptEmb p))
    (fun v => X.ptFil (Function.invFun (ptEmb p) v)) (radius (X.ptFil OnePoint.infty)) :=
  univGtInvFun (fun _ _ h => X.setoid4 h) fun s => X.setoidE4 s _
end CoprimeCardCondition
/-- 把mat54 z化为半径 -/
theorem matEqSubm2 (z:OnePoint (ZMod p) → M.F) :
    mat54 z = radius (sm34 p (Finset.univ.map (ptEmb p)) fun v => z (Function.invFun (ptEmb p) v)):= (smId7 p _ _ _).symm
/-- 由同余性证映射后mat54不变 -/
theorem appOnePt (φ:M.toSMS.Hom N.toSMS) (h: ∀ A:M.Sub Unit,FMS.rank (M:= N) (φ.app Unit A) = FMS.rank A)
    (z:OnePoint (ZMod p) → M.F):mat54 (fun s => FMS.mapF φ h (z s)) = mat54 z :=
  (congrArg radius (appRange p _ _ _ φ h)).trans (coneE4 φ h _)
/-- 将mat54值化为mat54 z -/
theorem mat216 (γ:GL (Fin 2) (ZMod p)) (z:OnePoint (ZMod p) → M.F):mat54 (fun s => z (γ • s)) = mat54 z:= by
  classical
  set γ':GL (Fin 2) K:= γ.map (algebraMap (ZMod p) K) with hγ
  have move: ∀ s,γ' • ptEmb p s = ptEmb p (γ • s):= fun s => (OnePoint.map_smul _ γ s).symm
  have nodes:(Finset.univ.map (ptEmb p)).image (γ' • ·) = Finset.univ.map (ptEmb (K:= K) p):= by
    ext v
    simp only [Finset.mem_image,Finset.mem_map,Finset.mem_univ,true_and,exists_exists_eq_and,move]
    exact ⟨fun ⟨s,h⟩ => ⟨_,h⟩,fun ⟨s,h⟩ => ⟨γ⁻¹ • s,by rwa [smul_inv_smul]⟩⟩
  have h:= imE p (Finset.univ.map (ptEmb p)) (fun v => z (γ • Function.invFun (ptEmb p) v)) OnePoint.infty γ'
  rw [nodes,rangeOnePtEq p _ _ (fun v => z (Function.invFun (ptEmb p) v)) _ fun v hvAux => ?_] at h
  · exact (congrArg radius h).symm.trans (sqEqNonnegEq p _ _ _ _)
  · obtain ⟨s, -, rfl⟩:= Finset.mem_map.1 hvAux
    rw [inv_smul_eq_iff.2 ((move (γ⁻¹ • s)).trans (by rw [smul_inv_smul])).symm,invEqU,invEqU,
      smul_inv_smul]
/-- 将mat54值化为p*mat54 z -/
theorem mat799 (z:OnePoint (ZMod p) → M.F):mat54 (fun s => (p:ℝ≥0) • z s) = p*mat54 z:= by
  have h:= pow16 p (fun v:OnePoint K => z (Function.invFun (ptEmb p) v)) OnePoint.infty Finset.univ 1
  rw [pow_one] at h
  exact (sqEqNonnegEq p _ _ _ _).trans ((congrArg radius h).trans (val3 _ _))
/-- 化简得X.S=mat54 X.ptFil -/
theorem PHM.mat178 (X:PHM a):X.S = mat54 X.ptFil:= by simp only [S,star,one_smul,mat54]
/-- 用积刻画X.IsStarExtremal -/
theorem PHM.setoidIff3 (X:PHM a):X.IsStarExtremal ↔ X.S = (p-1)*radius (X.ptFil OnePoint.infty):= Iff.rfl
variable [IsAlgClosed K]
omit [IsAlgClosed K] in
/-- 用mat54控制mat54 z -/
theorem matBd16 (_hM:M.mass = 1) (d:FMS.LaxHom M N) (z:OnePoint (ZMod p) → M.F) :
    mat54 z ≤ mat54 fun s => d.mapF (z s):= smulContLe p _ _ _ d _
omit [IsAlgClosed K] in
/-- 用和式控制mat54 z -/
theorem matBd82 (_hM:M.mass = 1) (z z':OnePoint (ZMod p) → M.F) :
    mat54 z ≤ mat54 z' + ∑ s,dist (z s) (z' s):= by
  have h:= distBd8 p (Finset.univ.map (ptEmb p)) (fun v:OnePoint K => z (Function.invFun (ptEmb p) v))
    (fun v => z' (Function.invFun (ptEmb p) v)) OnePoint.infty
  rw [sumUniv fun s => dist (z s) (z' s)] at h
  exact (dist_triangle _ (frobFp z' OnePoint.infty) 0).trans ((add_le_add_left h _).trans_eq (add_comm _ _))
omit [IsAlgClosed K] in
/-- 改写得mat54 z^2≤(p^2+1)*n+2*p*t -/
theorem matLePow8 (_hM:M.mass = 1) (z:OnePoint (ZMod p) → M.F) {n t:ℝ} (hn: ∀ s,radius (z s)^2 = n)
    (ht: ∀ s s',s ≠ s' → cPair (z s) (z s') = t):mat54 z^2 ≤ (p^2+1)*n+2*p*t:= by
  refine powBd325 univ11 (Fact.out:p.Prime).pos (fun _ _ => hn _) (fun v hvAux v' hv' h => ht _ _ ?_) _
  obtain ⟨s, -, rfl⟩:= Finset.mem_map.1 hvAux
  obtain ⟨s', -, rfl⟩:= Finset.mem_map.1 hv'
  rw [invEqU,invEqU]
  exact fun e => h (congrArg _ e)
omit [IsAlgClosed K] in
/-- 把幂化为和 -/
theorem mat366 (_hM:M.mass = 1) (z:OnePoint (ZMod p) → M.F) {n n':M.F} (h:L2F.IsOpp n n')
    (hk: ∀ s,L2F.stepCan n n' (z s)) (h0: ∑ s,cPair (z s) n = 0) :
    mat54 (fun s => (APF.RMA.box (z s) n))^2 = mat54 z^2+(p+1)^2*radius n^2:= by
  have h₁:= powEqMat6 (p:= p) (N:= Finset.univ.map (ptEmb p))
    (z:= fun v:OnePoint K => z (Function.invFun (ptEmb p) v)) h (fun _ _ => hk _) (fun _ => 1) (fun _ => 0)
    OnePoint.infty
  rw [sumUniv fun s => cPair (z s) n,h0] at h₁
  simpa [onePtE,mat54,frobFp] using h₁
omit [IsAlgClosed K] in
/-- 清分母证mat54为零 -/
theorem matEqZero60 (_hM:M.mass = 1) (z:OnePoint (ZMod p) → M.F) (ho: ∀ s t,s ≠ t → L2F.IsOpp (z s) (z t)) {n:ℝ}
    (hn: ∀ s,radius (z s) = n) (h:(p-1)*n ≤ mat54 z):mat54 (fun s => (2/((p:ℝ≥0)+1)) • z s) = 0:= by
  rw [matEqSubm2] at h ⊢
  refine (univGtInvFun ho hn).smEqZero7 univBd8 (by rwa [rangeBdEqAdd]) ?_
  rw [univ11]
  push_cast
  field_simp
namespace PHM
variable {X Y Z L:PHM a} (hM:M.mass = 1)
include hM
omit [IsAlgClosed K] hM in
/-- 化简得X.star l t=(l•X).star 1 t -/
theorem star9 (_hM:M.mass = 1) (X:PHM a) (l:ℝ≥0) (t):X.star l t = (l • X).star 1 t:= by
  simp only [star,smulEqSetoid,one_smul]
omit [IsAlgClosed K] in
/-- 推出radius (X.star l t)=(l•X).S -/
theorem star11 (X:PHM a) (l:ℝ≥0) (t):radius (X.star l t) = (l • X).S:= by
  rw [star9 hM]
  exact sqEqNonnegEq p _ _ _ _
omit [IsAlgClosed K] hM in
/-- 化简得X.star l t=Y.star l t -/
theorem Eqv.star (_hM:M.mass = 1) (h:Eqv X Y) (l t):X.star l t = Y.star l t:= by simp only [PHM.star,h.setoidA]
omit [IsAlgClosed K] in
/-- 由同余性得X.S=Y.S -/
theorem Eqv.S (h:Eqv X Y):X.S = Y.S:= congrArg radius (h.star hM 1 _)
omit [IsAlgClosed K] hM in
/-- 把star化为i.lmIff -/
theorem star17 (_hM:M.mass = 1) (i:ZApp a b) (X:PHM a) (l t):(X.topNull i).star l t = i.lmIff (X.star l t):= by
  simp only [star,frobFp,setoidE5,ZApp.lmIff, ← cone2,appRange]
omit [IsAlgClosed K] in
/-- 由同余性得(X.topNull i).S=X.S -/
theorem starConeEq (i:ZApp a b) (X:PHM a):(X.topNull i).S = X.S :=
  (congrArg radius (star17 hM i X 1 _)).trans (coneE4 _ _ _)
omit [IsAlgClosed K] hM in
/-- 逐点得X.evalE3.S=X.S -/
theorem evalId16L (_hM:M.mass = 1) (X:PHM a):X.evalE3.S = X.S:= by
  obtain ⟨γ,h⟩:= evalEqSetoid (K:= K) (p:= p)
  rw [mat178,mat178,funext (h X),mat216]
omit [IsAlgClosed K] hM in
/-- 逐点得(X.rkBd ι).S=X.S -/
theorem rkBd9 (_hM:M.mass = 1) (X:PHM a) (ι):(X.rkBd ι).S = X.S:= by
  obtain ⟨g,h⟩:= rkEqSetoid (a:= a) ι
  rw [mat178,mat178,funext (h X)]
  exact appOnePt _ _ _
omit [IsAlgClosed K] in
/-- 逐点得X.S≤X'.S -/
theorem matSetoidLe {d:ZCom a b} {X':PHM b} (h:d.NullH X X'):X.S ≤ X'.S:= by
  rw [mat178,mat178,funext h.setoidA]
  exact matBd16 hM d.toLaxHom _
omit [IsAlgClosed K] in
/-- 环化简，将X.eval4化为和 -/
theorem red5 (X:PHM a):X.eval4 = (p+1)^2*radius (X.f 0)^2/2+X.S^2:= by
  have ho:L2F.IsOpp ((1/2:ℝ≥0) • X.V) ((1/2:ℝ≥0) • X.V'):= valEqZero12 X.zeroNeOneSub _
  have h:= mat366 hM X.ptFil ho (fun s => (iffStepComm ho).2
    (((iffStepComm X.zeroNeOneSub).1 (X.topSmul.setoid5 s).1).stepH _))
    (Finset.sum_eq_zero fun s _ => X.matEqZero28 s)
  simp only [(X.setoid2 _).1] at h
  rw [val3,mul_pow,pow82, ← mat178] at h
  refine h.trans ?_
  push_cast
  ring
omit [IsAlgClosed K] hM in
/-- 以乘(p-1)的积约束X.S -/
theorem setoidBd (_hM:M.mass = 1) (X:PHM a):X.S ≤ (p-1)*radius (X.ptFil OnePoint.infty):= by
  rw [mat178,matEqSubm2, ← rangeBdEqAdd (K:= K)]
  exact X.univGtSetoid.cardBd34 (Nat.le_of_succ_le univBd8)
omit [IsAlgClosed K] in
/-- 逐项时用和控制X.S -/
theorem distBd116 (X Y:PHM a):X.S ≤ Y.S+(p+1)*dist (X.ptFil OnePoint.infty) (Y.ptFil OnePoint.infty):= by
  have h:= matBd82 hM X.ptFil Y.ptFil
  rw [Finset.sum_congr rfl fun s _ => dist45 X Y s OnePoint.infty,Finset.sum_const,Finset.card_univ,onePtE,
    nsmul_eq_mul,Nat.cast_succ] at h
  rwa [mat178,mat178]
omit [IsAlgClosed K] hM in
/-- 逐点，把S化为积 -/
theorem mul673 (_hM:M.mass = 1) (X:PHM a):((p:ℝ≥0) • X).S = p*X.S:= by
  rw [mat178,mat178,funext (smulEqSetoid _ X),mat799]
omit [IsAlgClosed K] hM in
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 转换数域，把幂化为商 -/
theorem completionEqPow (h:Compatible X L):completionE X L^2 =
    ((p+1)^2*radius (X.f 0)^2-4*(p+1)*pairing X L+4*radius (L.f 0)^2)/2:= by
  rw [completionE,intIoi,val3,val3,mat9,mul_pow,mul_pow,setoidEqPow,setoidEqPow,h.mat115]
  push_cast
  ring
omit [IsAlgClosed K] in
/-- 逐点证S为零 -/
theorem IsStarExtremal.addEqZero2 (h:L.IsStarExtremal):((2/((p:ℝ≥0)+1)) • L).S = 0:= by
  rw [mat178,funext (smulEqSetoid _ L)]
  exact matEqZero60 hM L.ptFil (fun _ _ h => L.setoid4 h) (fun s => L.setoidE4 s _) (mat178 L ▸ (setoidIff3 L).1 h).ge
omit [IsAlgClosed K] in
/-- 改写得X.S≤completionE X L -/
theorem completionBd (X:PHM a) (h:L.IsStarExtremal):X.S ≤ completionE X L:= by
  have h₁:= distBd116 hM X ((2/((p:ℝ≥0)+1)) • L)
  have h₂:= RMA.distE ((p:ℝ≥0)+1) (X.ptFil OnePoint.infty) ((2/((p:ℝ≥0)+1)) • L.ptFil OnePoint.infty)
  rw [← mul_smul,mul_div_cancel₀ _ (by positivity),NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] at h₂
  rwa [h.addEqZero2 hM,zero_add,smulEqSetoid, ← h₂] at h₁
omit [IsAlgClosed K] hM in
/-- 选取w满足sm80 -/
private theorem IsStarExtremal.smGtSetoid (h:X.IsStarExtremal): ∃ w:MonotoneZero p M,sm80 (Finset.univ.map (ptEmb p))
    (fun v => X.ptFil (Function.invFun (ptEmb p) v)) (radius (X.ptFil OnePoint.infty)) w :=
  X.univGtSetoid.smGtSetoid univBd8 (by rw [rangeBdEqAdd, ← matEqSubm2, ← mat178]; exact ((setoidIff3 X).1 h).ge)
omit [IsAlgClosed K] in
/-- 双向比较得X.IsStarExtremal -/
theorem leBd (h:(p-1)*radius (X.ptFil OnePoint.infty) ≤ X.S):X.IsStarExtremal:= le_antisymm (setoidBd hM X) h
omit [IsAlgClosed K] in
/-- 改写验证X.IsStarExtremal -/
theorem leLePow (h:(p-1)^2*radius (X.ptFil OnePoint.infty)^2 ≤ X.S^2):X.IsStarExtremal :=
  leBd hM (le_of_sq_le_sq (by rwa [mul_pow]) (valNN _))
open Classical in
omit [IsAlgClosed K] hM in
/-- 将frobLim值化为X.ptFil s -/
theorem IsStarExtremal.eval8 (h:X.IsStarExtremal) (T:Finset (OnePoint (ZMod p))) (hT:T.card = 3) (s) :
    frobLim p (T.map (ptEmb p)) (fun v => X.ptFil (Function.invFun (ptEmb p) v)) (ptEmb p s) = X.ptFil s:= by
  obtain ⟨w,hw⟩:= h.smGtSetoid
  have sub:T.map (ptEmb (K:= K) p) ⊆ Finset.univ.map (ptEmb p):= Finset.map_subset_map.2 T.subset_univ
  rw [← smId2,(hw.mono sub).smEqCard2 (X.univGtSetoid.mono sub) (by simp [hT]),Finset.card_map,hT,
    show ((3-2:ℕ):ℝ≥0) = 1 by norm_num,one_smul,
    hw.rHBd (Finset.mem_map_of_mem _ (Finset.mem_univ s)) (X.setoidE4 _ _),invEqU]
omit [IsAlgClosed K] in
/-- 改写验证Y.IsStarExtremal -/
theorem IsStarExtremal.congr (h:X.IsStarExtremal) (e:Eqv X Y):Y.IsStarExtremal:= by
  rwa [setoidIff3, ← e.S hM, ← e.setoidA]
omit [IsAlgClosed K] in
/-- 由setoidIff3推得iffNeZeroOut -/
theorem iffNeZeroOut:((p:ℝ≥0) • X).IsStarExtremal ↔ X.IsStarExtremal:= by
  have hp:(p:ℝ) ≠ 0:= Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  rw [setoidIff3,setoidIff3,mul673 hM,smulEqSetoid,val3,NNReal.coe_natCast,mul_left_comm,
    mul_right_inj' hp]
omit [IsAlgClosed K] in
/-- 由induction_on推得powGe2 -/
theorem IsStarExtremal.powGe2 (h:X.IsStarExtremal) (n:ℤ):(((p:ℝ≥0)^n) • X).IsStarExtremal:= by
  have hp:(p:ℝ≥0) ≠ 0:= Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have step: ∀ n:ℤ,(((p:ℝ≥0)^(n+1)) • X).IsStarExtremal ↔ (((p:ℝ≥0)^n) • X).IsStarExtremal:= fun n => by
    rw [zpow_add_one₀ hp,mul_comm, ← PHM.mul29,iffNeZeroOut hM]
  induction n using Int.induction_on with
  | zero => rwa [zpow_zero,PHM.xId5]
  | succ n ih => exact (step n).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])
omit [IsAlgClosed K] in
/-- 改写核对IsStarExtremal条件 -/
theorem mulZeroNonnegGe (X:PHM a):((0:ℝ≥0) • X).IsStarExtremal:= leBd hM <| by
  rw [smulEqSetoid,RMA.valEqZero3,valEqZero8,mul_zero]
  exact valNN _
omit [IsAlgClosed K] in
/-- 用leBd推出Y.IsStarExtremal -/
theorem IsStarExtremal.ecA {X:ℕ → PHM a} (h: ∀ n,(X n).IsStarExtremal)
    (hf:Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0))) (hh:Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0))) :
    Y.IsStarExtremal:= by
  have lim:Tendsto (fun n => dist ((X n).ptFil OnePoint.infty) (Y.ptFil OnePoint.infty)) atTop (𝓝 0):= by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => distBd115 (X n) Y _) ?_
    simpa using ((tendsto_iff_dist_tendsto_zero.1 hf).add (tendsto_iff_dist_tendsto_zero.1 hh)).div_const 2
  have h₁:= ((tendsto_iff_dist_tendsto_zero.2 lim).dist (tendsto_const_nhds (x:= (0:M.F)))).const_mul ((p:ℝ)-1)
  have h₂:= (lim.const_mul ((p:ℝ)+1)).const_add Y.S
  rw [mul_zero,add_zero] at h₂
  exact leBd hM (le_of_tendsto_of_tendsto' h₁ h₂ fun n =>
    ((setoidIff3 _).1 (h n)).ge.trans (distBd116 hM (X n) Y))
omit [IsAlgClosed K] in
/-- 改写验证X'.IsStarExtremal -/
theorem IsStarExtremal.nullH {d:ZCom a b} {X':PHM b} (h:X.IsStarExtremal) (hd:d.NullH X X') :
    X'.IsStarExtremal:= by
  have hN:N.mass = 1:= (subAppEq2 d.toLaxHom).trans hM
  refine leBd hN (le_trans ?_ (matSetoidLe hM hd))
  rw [hd.setoidA,ZCom.lmIff,matWithEq,(setoidIff3 X).1 h]
omit [IsAlgClosed K] in
/-- 由setoidIff3推得iffIffSetoid -/
theorem iffIffSetoid (i:ZApp a b):(X.topNull i).IsStarExtremal ↔ X.IsStarExtremal:= by
  rw [setoidIff3,setoidIff3,starConeEq hM,setoidE5,ZApp.lmIff,coneE4]
omit [IsAlgClosed K] in
/-- 改写得X.evalE3.IsStarExtremal -/
theorem IsStarExtremal.evalE3 (h:X.IsStarExtremal):X.evalE3.IsStarExtremal:= by
  obtain ⟨γ,hγ⟩:= evalEqSetoid (K:= K) (p:= p)
  rwa [setoidIff3,evalId16L hM,hγ,setoidE4 X _ OnePoint.infty]
omit [IsAlgClosed K] in
/-- 改写得(X.rkBd ι).IsStarExtremal -/
theorem IsStarExtremal.rkBd (h:X.IsStarExtremal) (ι):(X.rkBd ι).IsStarExtremal:= by
  obtain ⟨g,hg⟩:= rkEqSetoid (a:= a) ι
  rwa [setoidIff3,rkBd9 hM,hg,Action.smul,coneE4]
omit [IsAlgClosed K] hM [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 把幂化为和 -/
private theorem IsBoxSum.setoidEqPow (h:IsBoxSum X Y Z) (h0:PHM.pairing X Y = 0) (s) :
    radius (Z.ptFil s)^2 = radius (X.ptFil s)^2+radius (Y.ptFil s)^2:= by
  rw [h.setoidA,powEqMat,h.1.matEqZero12 h0,mul_zero,add_zero]
omit [IsAlgClosed K] in
/-- 用cardLeSm2推出Z.IsStarExtremal -/
theorem IsStarExtremal.mprA (h:IsBoxSum X Y Z) (h0:pairing X Y = 0) (hX:X.IsStarExtremal) (hY:Y.IsStarExtremal) :
    Z.IsStarExtremal:= by
  obtain ⟨w,hw⟩:= hX.smGtSetoid
  obtain ⟨w',hw'⟩:= hY.smGtSetoid
  refine leLePow hM ?_
  rw [h.setoidEqPow h0,mat178,funext h.setoidA,matEqSubm2, ← rangeBdEqAdd (K:= K)]
  exact hw.cardLeSm2 hw' X.univGtSetoid Y.univGtSetoid univBd8 fun _ _ _ _ => h.1.matEqZero12 h0 _ _
omit [IsAlgClosed K] in
/-- 用leLePow推出X.IsStarExtremal -/
theorem IsStarExtremal.zRange (h:IsBoxSum X Y Z) (h0:pairing X Y = 0) (hZImpl:Z.IsStarExtremal):X.IsStarExtremal:= by
  have h₁:mat54 (fun s => (APF.RMA.box (X.ptFil s) (Y.ptFil s)))^2 ≤ mat54 X.ptFil^2+_ :=
    powLeCard4 hM Y.univGtSetoid (Nat.le_of_succ_le univBd8) (fun _ _ _ _ => h.1.matEqZero12 h0 _ _) _
  rw [← funext h.setoidA, ← mat178, ← mat178,(setoidIff3 Z).1 hZImpl,mul_pow,h.setoidEqPow h0,rangeBdEqAdd] at h₁
  exact leLePow hM (by linarith)
omit [IsAlgClosed K] in
/-- 线性组合得X.IsStarExtremal -/
theorem redNull (h:(p^2+1)*radius (X.f 0)^2 ≤ X.eval4):X.IsStarExtremal:= by
  rw [red5 hM] at h
  refine leLePow hM ?_
  rw [setoidEqPow]
  linarith
omit [IsAlgClosed K] in
/-- 改写证双向比较得ExpSym X' P' -/
theorem ExpSym.nullH {d:ZCom a b} {P:PHM a} {X' P':PHM b} (h:ExpSym X P) (hX:d.NullH X X')
    (hP:d.NullH P P'):ExpSym X' P':= by
  have hN:N.mass = 1:= (subAppEq2 d.toLaxHom).trans hM
  obtain ⟨hc,hip⟩:= hX.topBoxH hP h.compat
  have hu:= h.placeA.nullH hM hP
  have hg:completionE X' P' = completionE X P:= (sq_eq_sq₀ dist_nonneg dist_nonneg).1 <| by
    change completionE X' P'^2 = completionE X P^2
    rw [completionEqPow hc,completionEqPow h.compat,hip,hX.1,hP.1,ZCom.lmIff,ZCom.lmIff,matWithEq,matWithEq]
  exact ⟨hc,hu,le_antisymm (completionBd hN X' hu) (by rw [hg, ← h.eq]; exact matSetoidLe hM hX)⟩
end PHM
end APF.ResGeo
end
end

/- P.M98951 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ZeroNeOneOnePt
open RMA CAT0 BinFm PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {X P L:PHM a}
/-- 用映射定义rangeBd -/
private abbrev rangeBd (K:Type) [Field K] (p:ℕ) [Fact p.Prime] [Algebra (ZMod p) K]:Finset (OnePoint K) :=
  Finset.univ.map (ptEmb p)
/-- 由X.ptFil构造lab -/
private abbrev lab (X:PHM a) (v:OnePoint K):M.F:= X.ptFil (Function.invFun (ptEmb p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 推出ptEmb p s∈rangeBd K p -/
private theorem algMapMem2 (s:OnePoint (ZMod p)):ptEmb p s ∈ rangeBd K p:= Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
/-- 把基数化为和 -/
private theorem rangeBdEqAdd:((rangeBd K p).card:ℝ) = p+1:= by rw [univ11,Nat.cast_succ]
/-- 把X.S化为半径 -/
private theorem sm154 (X:PHM a):X.S = radius (sm34 p (rangeBd K p) (lab X)):= by rw [mat178,matEqSubm2]
/-- 选取w满足sm80 -/
private theorem smGtSetoid (h:L.IsStarExtremal) :
    ∃ w:MonotoneZero p M,sm80 (rangeBd K p) (lab L) (radius (L.ptFil OnePoint.infty)) w:= by
  have star:OneTopCon (rangeBd K p) (lab L) (radius (L.ptFil OnePoint.infty)):= by
    refine ⟨fun u hu v hvAux ne => L.setoid4 ?_,fun _ _ => L.setoidE4 _ _⟩
    obtain ⟨s, -, rfl⟩:= Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩:= Finset.mem_map.1 hvAux
    rw [invEqU,invEqU]
    exact fun e => ne (congrArg _ e)
  refine star.smGtSetoid ?_ ?_
  · have:= (Fact.out:p.Prime).two_le
    rw [univ11]
    omega
  · rw [← sm154,(setoidIff3 L).1 h,rangeBdEqAdd]
    exact le_of_eq (by ring)
variable [IsAlgClosed K] (hM:M.mass = 1)
include hM
omit [IsAlgClosed K] in
/-- 选取d满足OneAbs -/
private theorem rangeGtLab (h:ExpSym X P): ∃ (d:ℝ) (φ:MonotoneZero p M),
    OneAbs (rangeBd K p) (fun v => (2/((p:ℝ≥0)+1)) • lab P v) (lab X) d φ:= by
  have htIffRoot:= h.placeA.addEqZero2 hM
  rw [sm154] at htIffRoot
  simp only [← smulEqSetoid]
  refine ⟨_,evalNeZero15 (by simp [onePtE]) htIffRoot (fun _ _ => dist45 _ _ _ OnePoint.infty) ?_⟩
  have h₂:= RMA.distE ((p:ℝ≥0)+1) (X.ptFil OnePoint.infty) ((2/((p:ℝ≥0)+1)) • P.ptFil OnePoint.infty)
  rw [← mul_smul,mul_div_cancel₀ _ (by positivity),NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] at h₂
  rw [← sm154,h.eq,completionE,h₂,rangeBdEqAdd,smulEqSetoid,dist_comm]
omit [IsAlgClosed K] in
/-- 清分母时用商控制相反数 -/
theorem matLeSub2 (h:ExpSym X P) {s t:OnePoint (ZMod p)} (hst:s ≠ t) (u) :
    -cPair (X.ptFil u) (APF.RMA.box (P.ptFil s) (X.ptFil t)) ≤ (pairing P X-pairing X X)/2:= by
  obtain ⟨d,φ,hφ⟩:= rangeGtLab hM h
  obtain ⟨w,hw⟩:= smGtSetoid h.placeA
  have hp:(1:ℝ≥0) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
  have key:= hφ.logLeRk3 hw (fun _ _ => P.setoidE4 _ _) (fun _ _ => X.setoidEqPow _)
    (fun _ _ => h.compat.symm.mat115 _) (by rw [rangeBdEqAdd]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (algMapMem2 s) (algMapMem2 t) (algMapMem2 u)
    ((ptEmb p).injective.ne hst)
  simp only [lab,invEqU] at key
  rw [pairing,pairing,matEqPow]
  linarith
omit [IsAlgClosed K] in
/-- 清分母时用商控制相反数 -/
theorem matLeSub4 (h:ExpSym X ((p:ℝ≥0) • L)) (hc:Compatible L X) {s t:OnePoint (ZMod p)} (hst:s ≠ t) (u) :
    -cPair (L.ptFil u) (APF.RMA.box (X.ptFil s) (L.ptFil t)) ≤ (pairing X L-pairing L L)/2:= by
  obtain ⟨d,φ,hφ⟩:= rangeGtLab hM h
  obtain ⟨w,hw⟩:= smGtSetoid ((iffNeZeroOut hM).1 h.placeA)
  have hp:(1:ℝ) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
  simp only [smulEqSetoid, ← mul_smul] at hφ
  have key:= hφ.finLeInfPlace hw (fun _ _ => L.setoidE4 _ _) (fun _ _ => X.setoidEqPow _)
    (fun _ _ => hc.mat115 _) (by rw [rangeBdEqAdd]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (algMapMem2 s) (algMapMem2 t) (algMapMem2 u)
    ((ptEmb p).injective.ne hst)
  simp only [lab,invEqU] at key
  rw [setoidEqPow] at key
  rw [pairing,pairing,matEqPow,matE (X.f 0)]
  linarith
end APF.ResGeo.ZeroNeOneOnePt
end
end

/- P.M66966 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ZeroNeOneOnePt
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N:FMS.{0} K} {a:Action (evGL p) M} {b:Action (evGL p) N}
namespace PHM
/-- 用相反数定义sMon7 -/
def sMon7 (A B Y:PHM a):ℝ :=
  -cPair (Y.ptFil (1:ZMod p)) (APF.RMA.box (A.ptFil (0:ZMod p)) (B.ptFil OnePoint.infty))
variable {X Y Z L A B:PHM a}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 线性组合得0≤pairing X Y -/
theorem Compatible.valNonneg57 (h:Compatible X Y):0 ≤ pairing X Y:= by
  have:= (Y.setoid4 zNeOnePt).matNonpos (X.ptFil (1:ZMod p))
  rw [mat161 h zero_ne_one'.symm,mat161 h oneNeMod.symm] at this
  linarith
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写得pairing X Z≤pairing Y Z -/
theorem Le.leNonnegRightNonnegLe (h:Le X Y) (hX:Compatible X Z) (hY:Compatible Y Z):pairing X Z ≤ pairing Y Z:= by
  obtain ⟨W,hW⟩:= h
  have conj6:= hW.topBox2 hX hY
  rw [hW.tendstoGtTop4 hX conj6]
  exact le_add_of_nonneg_right conj6.valNonneg57
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 将sMon7化为相反数 -/
theorem sMonEqMat (A B Y:PHM a) {s t u} (h₁:s ≠ t) (h₂:s ≠ u) (h₃:t ≠ u) :
    sMon7 A B Y = -cPair (Y.ptFil u) (APF.RMA.box (A.ptFil s) (B.ptFil t)):= by
  obtain ⟨g,hg⟩:= setoidE10 (a:= a) zNeOnePt zero_ne_one' oneNeMod h₁ h₂ h₃
  rw [sMon7, ← mat145 (a:= a) g,contContEq,(hg A).1,(hg B).2.1,(hg Y).2.2]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写得sMon7 A B Y=sMon7 B A Y -/
theorem sMonE (A B Y:PHM a):sMon7 A B Y = sMon7 B A Y:= by
  rw [sMonEqMat B A Y zNeOnePt.symm oneNeMod zero_ne_one',boxMidEqL,sMon7]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 改写得sMon7 A' B' Y=sMon7 A B Y -/
theorem sMon3 {A' B' C:PHM a} (hA:IsBoxSum A C A') (hB:IsBoxSum B C B') (_hAB:Compatible A B) (Y) :
    sMon7 A' B' Y = sMon7 A B Y:= by
  rw [sMon7,hA.setoidA,hB.setoidA,BindD.hnEq (C.setoid4 zNeOnePt) (setoid6 hA.1 zNeOnePt)
    (setoid10 hB.1 zNeOnePt),sMon7]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 环化简，将sMon7化为积 -/
theorem sMon6 (s t:ℝ≥0) (A B Y:PHM a):sMon7 (s • A) (s • B) (t • Y) = s*t*sMon7 A B Y:= by
  rw [sMon7,sMon7,smulEqSetoid,smulEqSetoid,smulEqSetoid, ← boxE,mat9]
  ring
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 环化简得sMon7 A B Y=pairing Z Y/2 -/
theorem sMon2 (h:IsBoxSum B Z A) (hZImpl:Compatible Z Y):sMon7 A B Y = pairing Z Y/2:= by
  rw [sMon7,h.symm.setoidA,BindD.equivEqZero (B.setoid4 zNeOnePt) (setoid6 h.1.symm zNeOnePt),matE,
    mat161 hZImpl zero_ne_one']
  ring
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 用和控制sMon7 A B Y -/
theorem submonBd {A₁ A₂ B₁ B₂} (hA:IsBoxSum A₁ A₂ A) (hB:IsBoxSum B₁ B₂ B) (_h₁₁:Compatible A₁ B₁)
    (h₁₂:Compatible A₁ B₂) (h₂₁:Compatible A₂ B₁) (h₂₂:Compatible A₂ B₂) (Y) :
    sMon7 A B Y ≤ sMon7 A₁ B₁ Y+sMon7 A₂ B₂ Y:= by
  have ne:= zNeOnePt (p:= p)
  rw [sMon7,sMon7,sMon7,hA.setoidA,hB.setoidA,BindD.elimBoxEq2 (A₂.setoid4 ne) (B₂.setoid4 ne.symm) (setoid6 hA.1 ne)
    (setoid10 h₂₁.symm ne) (setoid10 h₁₂ ne.symm) (setoid6 hB.1 ne.symm) (setoid10 h₂₂ ne.symm)]
  linarith [matBd (Y.ptFil (1:ZMod p)) (APF.RMA.box (A₁.ptFil (0:ZMod p)) (B₁.ptFil OnePoint.infty))
    (APF.RMA.box (A₂.ptFil (0:ZMod p)) (B₂.ptFil OnePoint.infty))]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 用和控制sMon7 A B Y -/
theorem sMonBd3 {Y₁ Y₂} (h:IsBoxSum Y₁ Y₂ Y) (A B):sMon7 A B Y ≤ sMon7 A B Y₁+sMon7 A B Y₂:= by
  rw [sMon7,sMon7,sMon7,h.setoidA,matE,matE (Y₁.ptFil _),matE (Y₂.ptFil _)]
  linarith [matBd (APF.RMA.box (A.ptFil (0:ZMod p)) (B.ptFil OnePoint.infty)) (Y₁.ptFil (1:ZMod p)) (Y₂.ptFil (1:ZMod p))]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 分情形得Le X Z -/
theorem setoidEqOrNe (h:Compatible X Z) (hN:sMon7 Z X X ≤ (pairing Z X-pairing X X)/2):Le X Z:= by
  refine Setoid3.le (fun s t u hst hsuAux => ?_) h.symm
  rcases eq_or_ne t u with rfl | htu
  · rfl
  · exact setoidE14 h.symm hst hsuAux (sMonEqMat Z X X hst hsuAux htu ▸ hN)
variable [IsAlgClosed K] (hM:M.mass = 1)
include hM
omit [IsAlgClosed K] in
/-- 构造Le所需见证 -/
theorem ExpSym.le {P:PHM a} (h:ExpSym X P):Le X P ∧ Le P ((p:ℝ≥0) • X):= by
  refine ⟨setoidEqOrNe h.compat (matLeSub2 hM h zNeOnePt _), ?_⟩
  have hp:(p:ℝ≥0) ≠ 0:= Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have e:(p:ℝ≥0) • (p:ℝ≥0)⁻¹ • P = P:= by rw [PHM.mul29,mul_inv_cancel₀ hp,PHM.xId5]
  have hc:Compatible ((p:ℝ≥0)⁻¹ • P) X:= by simpa only [PHM.xId5] using h.compat.symm.smul (p:ℝ≥0)⁻¹ 1
  simpa only [e] using (setoidEqOrNe hc (matLeSub4 hM (e.symm ▸ h) hc zNeOnePt _)).smul p
end PHM
end APF.ResGeo
end
end

/- P.M36819 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CosDist
open RMA CAT0 BinFm PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime]
variable {M:FMS.{0} K} {a:Action (evGL p) M}
/-- 将card值化为p+1 -/
theorem onePtE:Fintype.card (OnePoint (ZMod p)) = p+1:= by
  have h:Fintype.card (Option (ZMod p)) = p+1:= by rw [Fintype.card_option,ZMod.card p]
  exact h
/-- 用p控制2:ℝ -/
theorem pBound:(2:ℝ) ≤ p:= by exact_mod_cast (Fact.out:p.Prime).two_le
/-- 整数运算得∃u,s≠u∧t≠u -/
theorem sNe4 (s t:OnePoint (ZMod p)): ∃ u,s ≠ u ∧ t ≠ u:= by
  classical
  have h:({s,t}:Finset (OnePoint (ZMod p))).card < (Finset.univ:Finset (OnePoint (ZMod p))).card:= by
    have:= (Fact.out:p.Prime).two_le
    have:= Finset.card_le_two (a:= s) (b:= t)
    rw [Finset.card_univ,onePtE]
    omega
  obtain ⟨u, -, hu⟩:= Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu
  exact ⟨u,Ne.symm hu.1,Ne.symm hu.2⟩
/-- 推出∃t u,s≠t∧s≠u∧t≠u -/
theorem encodeIff (s:OnePoint (ZMod p)): ∃ t u,s ≠ t ∧ s ≠ u ∧ t ≠ u:= by
  obtain ⟨t,ht, -⟩:= sNe4 s s
  obtain ⟨u,hu,hu'⟩:= sNe4 s t
  exact ⟨t,u,ht,hu,hu'⟩
/-- 转换数域，将求和化为(p+1)*x -/
theorem coeffEqRange (x:ℝ): ∑ _s:OnePoint (ZMod p),x = (p+1)*x:= by
  rw [Finset.sum_const,Finset.card_univ,onePtE,nsmul_eq_mul]
  push_cast
  rfl
variable {X Y Z L:PHM a}
/-- pairing的对称性 -/
theorem matIdEq4 (X Y:PHM a):pairing X Y = pairing Y X:= matE _ _
/-- 将pairing化为积 -/
theorem mul323 (s t:ℝ≥0) (X Y:PHM a):pairing (s • X) (t • Y) = s*t*pairing X Y:= mat9 _ _ _ _
/-- 推出pairing (s•X) Y=s*pairing X Y -/
theorem mul49 (s:ℝ≥0) (X Y:PHM a):pairing (s • X) Y = s*pairing X Y:= mat4 _ _ _
/-- 推出pairing X (t•Y)=t*pairing X Y -/
theorem mul86 (t:ℝ≥0) (X Y:PHM a):pairing X (t • Y) = t*pairing X Y:= matE2 _ _ _
/-- 推出pairing X X=radius (X.f 0)^2 -/
theorem tendstoGtTop9 (X:PHM a):pairing X X = radius (X.f 0)^2:= matEqPow _
/-- 将cPair值化为pairing X Y/2 -/
theorem mat193 (h:Compatible X Y) (s):cPair (X.ptFil s) (Y.ptFil s) = pairing X Y/2:= by
  classical
  rw [h.mat87,ite_eq_left rfl]
/-- 将cPair值化为-pairing X Y/2 -/
theorem mat161 (h:Compatible X Y) {s t} (hst:s ≠ t):cPair (X.ptFil s) (Y.ptFil t) = -pairing X Y/2:= by
  classical
  rw [h.mat87,ite_eq_right hst]
/-- 用配对展开半径平方 -/
theorem setoidEqPow (X:PHM a) (s):radius (X.ptFil s)^2 = pairing X X/2:= by
  rw [← matEqPow,mat193 X.topSmul]
/-- 验证点与超平面的BindD -/
theorem setoid6 (h:Compatible X Y) {s t} (hst:s ≠ t):BindD (Y.ptFil s) (Y.ptFil t) (X.ptFil s) :=
  ((Y.setoid4 hst).sEqStep _).1 (h.setoidA9 hst).1
/-- 用配对展开距离平方 -/
theorem dist57 (h:Compatible X Y) (s) :
    dist (X.ptFil s) (Y.ptFil s)^2 = (pairing X X+pairing Y Y-2*pairing X Y)/2:= by
  rw [intIoi,setoidEqPow,setoidEqPow,mat193 h]
  ring
/-- 将dist化为距离 -/
theorem dist45 (h:Compatible X Y) (s t):dist (X.ptFil s) (Y.ptFil s) = dist (X.ptFil t) (Y.ptFil t):= by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,dist57 h,dist57 h]
variable [Algebra (ZMod p) K]
/-- 由X.ptFil构造lab -/
def lab (X:PHM a) (v:OnePoint K):M.F:= X.ptFil (Function.invFun (ptEmb p) v)
/-- 改写得lab X (ptEmb p s)=X.ptFil s -/
theorem labEqSetoid (X:PHM a) (s):lab X (ptEmb p s) = X.ptFil s:= by
  rw [lab,Function.leftInverse_invFun (ptEmb p).injective]
variable [Infinite K] [CharP K p] [PerfectRing K p]
/-- 由sm34构造evalEqMap -/
def evalEqMap (X:PHM a):MonotoneZero p M:= sm34 p (Finset.univ.map (ptEmb p)) (lab X)
/-- 通过TotalTop构造idlEqP -/
def idlEqP (X:PHM a) (η:MonotoneZero p M):ℝ:= monEnd.TotalTop (Finset.univ.map (ptEmb p)) (lab X) η
/-- 将idlEqP X η展开为求和 -/
theorem finsupp4 (X:PHM a) (η:MonotoneZero p M):idlEqP X η = ∑ s,monEnd.intSubr (ptEmb p s) (X.ptFil s) η-η.rHEqSupp:= by
  simp only [idlEqP,monEnd.TotalTop,Finset.sum_map,labEqSetoid]
/-- 推出(evalEqMap X).rHBd t=X.star 1 t -/
theorem star7 (X:PHM a) (t):(evalEqMap X).rHBd t = X.star 1 t:= by
  simp only [evalEqMap,smId2,PHM.star,frobFp,one_smul]
  rfl
/-- 改写得radius (evalEqMap X)=X.S -/
theorem powEqCard (X:PHM a):radius (evalEqMap X) = X.S:= by
  rw [S, ← star7,monEnd.matMatEq]
/-- 验证点与超平面的monEnd.DegMat -/
theorem univLab (X:PHM a):monEnd.DegMat (Finset.univ.map (ptEmb p)) (lab X) (evalEqMap X):= sm52 p _ _
/-- 用cPair控制idlEqP X η -/
theorem rkPos (X:PHM a) {η:MonotoneZero p M} (h:η.MatEnd):idlEqP X η ≤ cPair η (evalEqMap X):= (univLab X).le η h
/-- 改写得idlEqP X (evalEqMap X)=X.S^2 -/
theorem pow55 (X:PHM a):idlEqP X (evalEqMap X) = X.S^2:= by
  rw [← powEqCard]; exact (univLab X).eq
/-- 以乘2的积约束差 -/
theorem powLeDist2 {R:PHM a} (h:Compatible X R):X.S^2-R.S^2-2*(idlEqP X (evalEqMap R)-idlEqP R (evalEqMap R)) ≤
    2*((p+1)*dist (X.ptFil OnePoint.infty) (R.ptFil OnePoint.infty))^2:= by
  have h₁:= ((univLab R).powLeDist2 (univLab X)).2
  have h₂: ∑ v ∈ Finset.univ.map (ptEmb p),dist (lab R v) (lab X v) =
      (p+1)*dist (X.ptFil OnePoint.infty) (R.ptFil OnePoint.infty):= by
    simp only [Finset.sum_map,labEqSetoid]
    rw [← coeffEqRange]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm,dist45 h]
  rwa [h₂,powEqCard,powEqCard] at h₁
end APF.ResGeo.CosDist
end
end

/- P.M06106 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.CosDist
open RMA CAT0 BinFm PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M:FMS.{0} K} {a:Action (evGL p) M} {G B L Z:PHM a} {w η:MonotoneZero p M}
/-- 要求ArFm28含fin及powEqRk -/
structure ArFm28 (L G:PHM a) (η:MonotoneZero p M):Prop where
  fin:η.MatEnd
  powEqRk:radius η^2 = pairing G G/2
  full: ∀ s,monEnd.intSubr (ptEmb p s) (G.ptFil s) η = pairing G G/2
  con: ∀ s,monEnd.intSubr (ptEmb p s) (L.ptFil s) η = pairing L G/2
  dg:η.rHEqSupp = pairing L G
namespace ArFm28
/-- 改写验证Frame -/
theorem fldE (h:ArFm28 L G η) {s t u} (hst:s ≠ t) (hsuAux:s ≠ u) (htu:t ≠ u) :
    Frame η (ptEmb p s) (ptEmb p t) (ptEmb p u) (L.ptFil s) (L.ptFil t) (G.ptFil u) where
  differentiableOnE:= (ptEmb p).injective.ne hst
  ac:= (ptEmb p).injective.ne hsuAux
  toAffPt:= (ptEmb p).injective.ne htu
  topA:= L.setoid4 hst
  fin:= h.fin
  dg:= by rw [h.con,h.con,h.dg,add_halves]
  full:= by rw [setoidEqPow,h.powEqRk,h.full,two_mul]
/-- 推出η.rHBd (ptEmb p s)=G.ptFil s -/
theorem rHBd (h:ArFm28 L G η) (s):η.rHBd (ptEmb p s) = G.ptFil s :=
  zE19 (by rw [setoidEqPow,h.powEqRk,h.full,two_mul])
/-- 将monEnd.intSubr化为差 -/
theorem sub13 (h:ArFm28 L G η) (hZImpl:Compatible Z L) (s) :
    monEnd.intSubr (ptEmb p s) (Z.ptFil s) η = pairing L G/2-sMon7 Z L G:= by
  obtain ⟨t,u,hst,hsuAux,htu⟩:= encodeIff s
  rw [(h.fldE hst hsuAux htu).sub13 (setoid6 hZImpl hst),h.con,sMonEqMat Z L G hst hsuAux htu]
  ring
/-- 环化简，将idlEqP化为差 -/
theorem finsupp4 (h:ArFm28 L G η) (hZImpl:Compatible Z L) :
    idlEqP Z η = (p-1)*pairing L G/2-(p+1)*sMon7 Z L G:= by
  simp only [CosDist.finsupp4,h.sub13 hZImpl,coeffEqRange,h.dg]
  ring
end ArFm28
/-- 线性组合得(∀s,x s=n)∧D=2*n -/
theorem mul709 {x:OnePoint (ZMod p) → ℝ} {n D:ℝ} (hx: ∀ s,x s ≤ n) (hD: ∀ s t,s ≠ t → x s+x t ≤ D)
    (h:(p-1)*n ≤ ∑ s,x s-D):(∀ s,x s = n) ∧ D = 2*n:= by
  classical
  have h₁: ∀ s,x s = n:= fun s => by
    obtain ⟨t,u,hst,hsuAux,htu⟩:= encodeIff s
    have h₂: ∑ v ∈ {s,t,u},(n-x v) ≤ ∑ v,(n-x v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sub_nonneg.2 (hx v)
    rw [Finset.sum_insert (by simp [hst,hsuAux]),Finset.sum_pair htu,Finset.sum_sub_distrib,coeffEqRange] at h₂
    linarith [hD t u htu,hx s]
  obtain ⟨t,u,hst, -, -⟩:= encodeIff (OnePoint.infty:OnePoint (ZMod p))
  have h₃:= hD _ _ hst
  simp only [h₁,coeffEqRange] at h h₃
  exact ⟨h₁,by linarith⟩
/-- 选取w满足ArFm28 -/
theorem polyEqZero2 (hL:L.IsStarExtremal): ∃ w:MonotoneZero p M,ArFm28 L L w ∧ ((p:ℝ≥0)-1) • w = evalEqMap L:= by
  have hp:(1:ℝ≥0) < p:= by exact_mod_cast (Fact.out:p.Prime).one_lt
  have hm:((p:ℝ≥0)-1) ≠ 0:= (tsub_pos_of_lt hp).ne'
  have hm':(((p:ℝ≥0)-1:ℝ≥0):ℝ) = p-1:= by rw [NNReal.coe_sub hp.le]; simp
  have hp':(p:ℝ)-1 ≠ 0:= by rw [← hm']; exact_mod_cast hm
  set w:MonotoneZero p M:= ((p:ℝ≥0)-1)⁻¹ • evalEqMap L with hw
  have hS:L.S = (p-1)*radius (L.ptFil OnePoint.infty):= hL
  have hfin:w.MatEnd:= (univLab L).fin.smul _
  have sqrtLog_7:radius w^2 = pairing L L/2:= by
    rw [hw,val3,powEqCard,hS,NNReal.coe_inv,hm',inv_mul_cancel_left₀ hp',setoidEqPow]
  have hdegAux:idlEqP L w = (p-1)*(pairing L L/2):= by
    have h₁:idlEqP L w = (((p:ℝ≥0)-1)⁻¹:ℝ≥0)*idlEqP L (evalEqMap L):= monEnd.mul38 _ _ _ _
    rw [h₁,pow55,hS,mul_pow,setoidEqPow,NNReal.coe_inv,hm']
    field_simp
  rw [finsupp4] at hdegAux
  obtain ⟨h₁,h₂⟩:= mul709 (x:= fun s => monEnd.intSubr (ptEmb p s) (L.ptFil s) w) (n:= pairing L L/2) (D:= w.rHEqSupp)
    (fun s => by
      have:= sMonLePow (ptEmb p s) (L.ptFil s) w
      rw [setoidEqPow,sqrtLog_7] at this
      linarith)
    (fun s t hst => sMonBd10 ((ptEmb p).injective.ne hst) (L.setoid4 hst) hfin) hdegAux.ge
  exact ⟨w,⟨hfin,sqrtLog_7,h₁,h₁,by linarith⟩,by rw [hw, ← mul_smul,mul_inv_cancel₀ hm,one_smul]⟩
section
variable (hw:ArFm28 L L w) (h:IsBoxSum G B L)
include h
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 验证和满足pairing -/
theorem add383:pairing L G = pairing G G+pairing B G ∧ pairing L B = pairing B G+pairing B B ∧ pairing L L = pairing L G+pairing L B:= by
  have hG:= h.tendstoGtTop4 G.topSmul h.1.symm
  have hB:= h.tendstoGtTop4 h.1 B.topSmul
  have hL:= h.tendstoGtTop4 (h.topBoxH G.topSmul h.1.symm).symm (h.topBoxH h.1 B.topSmul).symm
  exact ⟨hG,by rw [hB,matIdEq4 G],by rw [hL,matIdEq4 G,matIdEq4 B]⟩
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
/-- 把G.ptFil c化为APF.RMA.box -/
theorem setoid24 {c e} (hce:c ≠ e):G.ptFil c = (APF.RMA.box (L.ptFil c) (B.ptFil e)):= by
  rw [h.setoidA,BindD.equivEqZero (B.setoid4 hce) (setoid6 h.1 hce)]
include hw
/-- 将cPair值化为-pairing L B/2 -/
theorem fldEq (e):cPair w (monEnd.coeffEqSupp _ (B.ptFil e)) = -pairing L B/2:= by
  have hB:Compatible L B:= h.topBoxH h.1 B.topSmul
  obtain ⟨t,u,het,heuAux,htu⟩:= encodeIff e
  rw [(hw.fldE het heuAux htu).mat67 (setoid6 hB.symm het),mat161 hB heuAux.symm]
/-- 用配对展开半径平方 -/
theorem sMonEnd18 (e):radius (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e)))^2 = pairing G G/2:= by
  obtain ⟨h₁,h₂,h₃⟩:= add383 h
  rw [powEqMat,hw.powEqRk, ← matEqPow,monEnd.mat67,mat193 B.topSmul,fldEq hw h]
  linarith
/-- 构造Frame所需见证 -/
theorem frame74 {s e c} (constantZeroNumberField:s ≠ e) (hscAux:s ≠ c) (qIdentity:e ≠ c) :
    Frame (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))) (ptEmb p s) (ptEmb p e) (ptEmb p c) (L.ptFil s) (L.ptFil e) (G.ptFil c):= by
  obtain ⟨h₁,h₂,h₃⟩:= add383 h
  have hB:Compatible L B:= h.topBoxH h.1 B.topSmul
  have hfin:monEnd.MatEnd (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))):= hw.fin.box (sMonEndBd _)
  have hdegAux:= sMonBd6 ((ptEmb p).injective.ne constantZeroNumberField) ((ptEmb p).injective.ne hscAux) ((ptEmb p).injective.ne qIdentity)
    (L.ptFil s) (L.ptFil e) (G.ptFil c) (B.ptFil e) hw.fin
  rw [hw.con,hw.con,hw.dg,mat161 hB constantZeroNumberField,mat193 hB,mat161 h.1 qIdentity.symm,matIdEq4 G B] at hdegAux
  have hcon:= monEnd.addBd8 w (ptEmb p c) (L.ptFil c) (B.ptFil e)
  rw [← setoid24 h qIdentity.symm,hw.con,matE,fldEq hw h] at hcon
  have htwo:= sMonBd10 ((ptEmb p).injective.ne constantZeroNumberField) (L.setoid4 constantZeroNumberField) hfin
  have hle:= sMonLePow (ptEmb p c) (G.ptFil c) (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e)))
  rw [setoidEqPow,sMonEnd18 hw h] at hle
  refine ⟨(ptEmb p).injective.ne constantZeroNumberField,(ptEmb p).injective.ne hscAux,(ptEmb p).injective.ne qIdentity,L.setoid4 constantZeroNumberField,hfin, ?_, ?_⟩
  · linarith
  · rw [setoidEqPow,sMonEnd18 hw h]
    linarith
/-- 用cPair控制商 -/
theorem matBd220 (e):pairing L G/2 ≤ cPair w (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))):= by
  obtain ⟨-, -, h₃⟩:= add383 h
  have h₄:= matBd w w (monEnd.coeffEqSupp _ (B.ptFil e))
  rw [matEqPow,hw.powEqRk,fldEq hw h] at h₄
  linarith
/-- 核对coeffEqSupp对box的影响 -/
theorem frameEq (s e):(APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil s))) = (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))):= by
  by_cases constantZeroNumberField:s = e
  · rw [constantZeroNumberField]
  obtain ⟨h₁,h₂,h₃⟩:= add383 h
  have hB:Compatible L B:= h.topBoxH h.1 B.topSmul
  obtain ⟨c,hscAux,qIdentity⟩:= sNe4 s e
  have h₄:= (frame74 hw h constantZeroNumberField hscAux qIdentity).mat67 (setoid6 hB.symm constantZeroNumberField)
  rw [mat161 h.1 hscAux.symm,matIdEq4 G B] at h₄
  have h₅:= matBd (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))) w (monEnd.coeffEqSupp _ (B.ptFil s))
  have h₆:= matBd220 hw h e
  rw [matE] at h₆
  refine (xEqY ?_).symm
  rw [sMonEnd18 hw h,sMonEnd18 hw h]
  linarith
/-- 用setoidEqPow推出ArFm28 -/
theorem finBox (e):ArFm28 L G (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))):= by
  have hG:Compatible L G:= h.topBoxH G.topSmul h.1.symm
  have hfin:monEnd.MatEnd (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))):= hw.fin.box (sMonEndBd _)
  have hfull: ∀ s,monEnd.intSubr (ptEmb p s) (G.ptFil s) (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))) = pairing G G/2:= fun s => by
    obtain ⟨t,u,hst,hsuAux,htu⟩:= encodeIff s
    have h₁:= (frame74 hw h htu hst.symm hsuAux.symm).full
    have h₂:= sMonLePow (ptEmb p s) (G.ptFil s) (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil u)))
    rw [setoidEqPow,sMonEnd18 hw h,frameEq hw h u e] at h₁ h₂
    linarith
  have hcon: ∀ s,monEnd.intSubr (ptEmb p s) (L.ptFil s) (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))) = pairing L G/2:= fun s => by
    have h₁:= monEnd.matBd3 (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))) (ptEmb p s) (L.ptFil s)
    rw [zE19 (z:= G.ptFil s) (by rw [setoidEqPow,sMonEnd18 hw h,hfull,two_mul]),mat193 hG] at h₁
    have h₂:= monEnd.matLeSub w (APF.RMA.box w (monEnd.coeffEqSupp _ (B.ptFil e))) (ptEmb p s) 0 (L.ptFil s)
    have h₃:dist (0:M.F) (L.ptFil s)^2 = pairing L L/2:= by rw [dist_comm]; exact setoidEqPow L s
    rw [h₃,hw.powEqRk,hw.con,monEnd.valEqZero29,monEnd.valEqZero29] at h₂
    rw [show pairing L L/2+pairing L L/2-2*(pairing L L/2-0) = 0 by ring,Real.sqrt_zero] at h₂
    linarith [matBd220 hw h e]
  refine ⟨hfin,sMonEnd18 hw h e,hfull,hcon,le_antisymm ?_ ?_⟩
  · obtain ⟨t,u,het,heuAux,htu⟩:= encodeIff e
    have h₁:= (frame74 hw h het.symm htu heuAux).dg
    rw [hcon,hcon] at h₁
    linarith
  · obtain ⟨t,het, -⟩:= sNe4 e e
    have h₁:= sMonBd10 ((ptEmb p).injective.ne het) (L.setoid4 het) hfin
    rw [hcon,hcon] at h₁
    linarith
end
end APF.ResGeo.CosDist
end
end

/- P.M31256 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由同余性证明valNeZero4 -/
theorem valNeZero4 (s:K):((s,1):K × K) ≠ 0:= fun h => one_ne_zero (congrArg Prod.snd h)
/-- 线性组合得0≤𝔟.degree -/
theorem valNonneg262 (𝔟:BinFm.SatF M) (h:𝔟.HasDeg):0 ≤ 𝔟.degree:= by
  refine le_ciSup_of_le h 0 ?_
  have top:FMS.rank (⊤ : M.Sub (Fin 0)) = 0:= by simp [FMS.rankmass]
  have:= FMS.strictrank.monotone (le_top:𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero,zero_mul]
  linarith
/-- 幺幂平均中有0≤c.rHEqSupp -/
theorem valNonneg59 (c:BinFm.SaturatedFil M):0 ≤ c.rHEqSupp:= integral_nonneg fun a => valNonneg262 _ (c.deg a)
/-- 化简证(0:M.F) 0满足BinFm.IntStep -/
theorem ceilNonpos:BinFm.IntStep (0:M.F) 0:= by
  refine ⟨fun a => ?_,L2F.constEqTop2 (by norm_num),L2F.constEqBot3 (by norm_num)⟩
  have h₀:((⌈a⌉ : ℤ):ℝ) ≤ 0 ↔ a ≤ 0:= by rw [← Int.ceil_nonpos (a:= a)]; norm_cast
  simp only [L2F.stepEqBot,h₀]
variable [Infinite K] (hM:M.mass = 1) {k:ℕ} {c:Fin k → K} (hc:Function.Injective c) (U:Fin k → M.Sub Unit)
end APF.ResGeo.ExpectConst
end
end
