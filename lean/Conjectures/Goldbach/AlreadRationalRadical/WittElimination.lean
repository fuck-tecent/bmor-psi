import Conjectures.Goldbach.AlreadRationalRadical.FrobeniusFiltrations

/-! 从维特多项式的消失条件推导理想中的首一多项式及生成空间的幂次界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M13801 -/
section
open Finset
namespace APF
namespace GridNetworks
variable {g:ℕ} {Q:Type} [Fintype Q] [DecidableEq Q]
/-- 证明algMap15与数乘相容 -/
theorem prod30 (c:DenseD g → ℚ) (B:DenseD g → (curveSubm → Q) → ℚ) :
    algMap15 (fun s => c s • B s) = (∏ s, c s) • algMap15 B := by
  funext x
  simp [algMap15, prod_mul_distrib, mul_sum]
/-- 逐项证交换两重求和次序 -/
theorem sum392 {ι:DenseD g → Type} [∀ s, Fintype (ι s)] (B: ∀ s, ι s → (curveSubm → Q) → ℚ) (x:mvMat g → Q) :
    algMap15 (fun s z => ∑ i, B s i z) x = ∑ i: ∀ s, ι s, algMap15 (fun s => B s (i s)) x := by
  simp only [algMap15, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp
/-- 用求和定义last4 -/
def last4 (a:DenseD g → curveSubm → Q → ℤ) (x:mvMat g → Q) (j:MesProd g):ℤ :=
  ∑ t:Q, if ∀ p, lastA p = j → t = x p then ∏ s, ∏ l, if succSucc s l = j then a s l t else 1 else 0
/-- 逐项证交换两重连乘次序 -/
theorem prod90 (a:DenseD g → curveSubm → Q → ℤ) (x:mvMat g → Q) :
    algMap15 (fun s z => ∏ l, (a s l (z l):ℚ)) x = ∏ j, (last4 a x j:ℚ) := by
  simp only [← Int.cast_prod, last4, prod_univ_sum, Fintype.piFinset_univ, algMap15, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ:Finset (MesProd g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ:Finset (MesProd g)))]
  simp
/-- 逐项得last4 a x j=last4 a' x' j -/
theorem sumCongrCongrEq {a a':DenseD g → curveSubm → Q → ℤ} {x x':mvMat g → Q} {j:MesProd g}
    (ha: ∀ s l, succSucc s l = j → a s l = a' s l) (hx: ∀ p, lastA p = j → x p = x' p) :
    last4 a x j = last4 a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl
/-- 由y和w构造elimCard9 -/
noncomputable def elimCard9 {E:Type} (sz:DenseD g → E → ℕ) :
    (∀ w:DenseD g × E ⊕ mvMat g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (mvMat g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)
/-- 用hy推出MaxH -/
theorem pushLog2 {Λ E:Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en:E → Bool → curveSubm) (R:DenseD g → (curveSubm → Q) → ℚ) (sz:DenseD g → E → ℕ) (htLeRk: ∀ s i, 0 < sz s i)
    (hR: ∀ s, MaxH (R s) (logE en fun i => Fin (sz s i))) (π:MesProd g → Λ) (hm:mvMat g → Λ) :
    MaxH (push hm (algMap15 R))
      (logE (E := DenseD g × E ⊕ mvMat g)
        (Sum.elim (fun w b => π (succSucc w.1 (en w.2 b))) fun e b => cond b (hm e) (π (lastA e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).xMemC
  have: ∀ w:DenseD g × E ⊕ mvMat g, Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, htLeRk _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine MaxH.logE11 (F := MesProd g ⊕ mvMat g) (Sum.elim π hm)
    (fun f x y => f.elim (last4 (fun s l t => a s l t ((elimCard9 (Q := Q) sz y).1 s)) (elimCard9 sz y).2)
      fun p => if (elimCard9 sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine sumCongrCongrEq (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (elimCard9 (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      sum392]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← prod90]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))
end GridNetworks
end APF
end

/- P.M93783 -/
section
noncomputable section
namespace APF.PPM.WCP.RestrictRestrict
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {K:Type} [Field K] {N:ℝ}
/-- 改写证线性组合得D p K I Q=0 -/
theorem valEqZero377 {I:ProjH dep} (hI:N ≤ idlEqP p 1 I) (Q:smDep5 p dep K N):D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := add12 ha
  have h1:idlEqP p 1 b = idlEqP p 1 (a+I) := by rw [dep19, dep19, hab, add15]
  have h2 := depIffSupp4.1 Q.2 b hb
  have h3 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [mLeAdd] at h1
  linarith
/-- 用idlEqP p 1 I控制p -/
theorem castPosOutLe {I:ProjH dep} {l:ι} (h:p^dep l ≤ domDeg p I l):(p:ℝ) ≤ idlEqP p 1 I := by
  have hp:(0:ℝ) < p := Nat.cast_pos.2 (Fact.out:p.Prime).pos
  rw [depE]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h':(p:ℝ)^dep l ≤ domDeg p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le
section image
variable {A:Type} [CommRing A] [Algebra K A] {T:psIdl A dep} {ν:ι → ℕ → A}
/-- 把映射化为natEqPoly -/
theorem restrictEqDep (h:DepConstDep p T) (hν: ∀ l i, ν l i ∈ sm113 p K T (Pi.single l (p^i)))
    (hT:IsLocalIdeal p K ν T) (ε:A →ₗ[K] DualCarrier p dep K N) (hε: ∀ I, ε (T.coeff I) = prodGt p K N I) (S:(ι → ℕ) → Prop) :
    (restrictSupport K {a:ProjH dep | S (mapDom p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      natEqPoly p dep K N (restrictSupport K {a:ProjH dep | ¬ S (domDeg p a)}) := by
  rw [depEqSm]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, genMem4 h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, hSubEqMul⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show mapDom p a = domDeg p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, hSubEqMul, hε]
end image
variable (p K N) in
/-- 通过llcomp构造endDep -/
def endDep:Module.End K (smDep5 p dep K N) →ₗ[K] DualCarrier p dep K N := LinearMap.llcomp K _ _ _ (prodGt p K N 0)
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 按定义，把endDep化为u'.dualMap -/
theorem endEqMap (u u':Module.End K (smDep5 p dep K N)) :
    endDep p K N (u*u') = u'.dualMap (endDep p K N u) := rfl
/-- 使映射与natEqPoly相等 -/
theorem smEqDep [CharP K p] [Infinite K] {c:ℕ → ℕ} (hc:WittMod p c) (hN:N ≤ p) :
    ∃ π:psIdl K dep →ₗ[K] DualCarrier p dep K N,
      (∀ S:(ι → ℕ) → Prop, (restrictSupport K {a:ProjH dep | S (mapDom p a)}).map π =
        natEqPoly p dep K N (restrictSupport K {a:ProjH dep | ¬ S (domDeg p a)})) ∧
      ∀ (z:ι → ℤ) (B M:Submodule K (psIdl K dep)), B.map π = natEqPoly p dep K N M →
        (B.map (LinearMap.mulLeft K (dep23 p dep c K z))).map π =
          natEqPoly p dep K N (M.comap (algIndepEqZero dep K (wittVec2 p K z)).toLinearMap) := by
  obtain ⟨t, ht, hRangeEqBy, htrAux⟩ := fNeSA (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hAlgEqEval2, hvalAux⟩ := ht.inj3
  have hp:(p:A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1:1 ≤ p := (Fact.out:p.Prime).pos
  have hzeroA: ∀ I l i, dep l ≤ i → p^i ≤ domDeg p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [hAlgEqEval2, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [hRangeEqBy]
    exact valEqZero377 (hN.trans (castPosOutLe ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM: ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprodA⟩ := hT.appE2 hc K (Finset.univ.sup dep) fun I l => hzeroA I l _ (hM l)
  have real32: ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzeroA I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr:IsLocalIdeal p K ν T := hprodA ▸ prodRange hp real32 _
  have hε: ∀ I, ((endDep p K N).comp f.toLinearMap) (T.coeff I) = prodGt p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hAlgEqEval2, prodGtEqDep, ← constEqCoeff (p := p), ← hRangeEqBy]
    rfl
  refine ⟨_, restrictEqDep hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he:f (gen dep K ν (dep23 p dep c K z)) = val t (wittVec2 p K z) := by
    rw [genEqDep hc.zero real32 hM, ← hprodA, ← hvalAux, Pt.wittVecE4]
  have hinv: ∀ y y':Pt p ι K, y+y' = 0 → ∀ Q, val (E := Module.End K (smDep5 p dep K N)) t y (val (E := Module.End K (smDep5 p dep K N)) t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [htrAux, htrAux, ← trdeg2, h, depEqHom, AlgHom.id_apply]
  rw [← dep28 (htrAux (wittVec2 p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, endEqMap]
end APF.PPM.WCP.RestrictRestrict
end
end

/- P.M92145 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
open RestrictRestrict in
/-- 选取π满足DepSurjDep -/
theorem exDep {c:ℕ → ℕ} (hc:WittMod p c) (K:Type) [Field K] [CharP K p] [Infinite K] :
    ∃ π, DepSurjDep p dep K π (dep23 p dep c K) := by
  classical
  choose π₀ hmapAux htrAux using fun (N:ℝ) (hN:N ≤ p) => smEqDep (dep := dep) (K := K) hc hN
  have hgeAux: ∀ N hN τ γ, (smDep9 p dep K τ γ).map (π₀ N hN) = natEqPoly p dep K N (smDep6 p dep K τ γ) := fun N hN τ γ => by
    simpa only [smDep9, smDep6, dep30, dep19, not_le] using hmapAux N hN fun w => γ ≤ dep15 p dep τ w
  have hle: ∀ N hN τ γ, (smDep10 p dep K τ γ).map (π₀ N hN) = natEqPoly p dep K N (smDep7 p dep K τ γ) := fun N hN τ γ => by
    simpa only [smDep10, smDep7, dep30, dep19, not_le] using hmapAux N hN fun w => dep15 p dep τ w ≤ γ
  have hlt: ∀ N hN, (smDep13 p dep K 1 N).map (π₀ N hN) = ⊤ := fun N hN => by
    rw [← depEqTop]
    simpa only [smDep13, smDep3, dep30, dep19, not_lt] using hmapAux N hN fun w => dep15 p dep 1 w < N
  refine ⟨fun N => if hN:N ≤ p then π₀ N hN else 0, fun N hN => ?_, fun N hN => ?_, constEqOne hc.zero,
    fun N hN z T θ => ?_, fun N hN τ _ γ => ?_⟩ <;> simp only [dite_eq_left hN]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hlt N hN]
    exact LinearMap.map_le_range
  · exact linEqDep _ (hlt N hN) ((hgeAux N hN 1 N).trans depEqBot)
  · exact htrAux N hN z _ _ (hle N hN _ θ)
  · exact hgeAux N hN τ γ
end APF.PPM.WCP
end
end

/- P.M39986 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {c:ℕ → ℕ} {S:Type} [CommRing S]
/-- 反证证有限和为一 -/
theorem iccLePow (h0:c 0 = 1) {N:ℕ} (hN:N ≠ 0): ∑ i ∈ Finset.range N, (c i:S)*0^i = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [h0]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hN)) h
/-- 形式指数中p^n非零 -/
theorem powNeZero4 (n:ℕ):p^n ≠ 0 := pow_ne_zero _ (Fact.out:p.Prime).ne_zero
/-- 改写证rangeCoeff3为一 -/
theorem wittEqOne2 (h0:c 0 = 1) (n:ℕ) (ν:S):rangeCoeff3 c n (0:WittVector p S) ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [WittVector.zero_coeff, zero_mul]
  exact iccLePow h0 (powNeZero4 n)
/-- 改写得rangeCoeff3 c n ξ 0=1 -/
theorem one47 (h0:c 0 = 1) (n:ℕ) (ξ:WittVector p S):rangeCoeff3 c n ξ 0 = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (powNeZero4 k), mul_zero]
  exact iccLePow h0 (powNeZero4 n)
/-- n'换成n不改变rangeCoeff3 -/
theorem outPrEq (h0:c 0 = 1) {n n':ℕ} (hn:n ≤ n') (ξ:WittVector p S) {ν:S} (hν:ν^p^n = 0) :
    rangeCoeff3 c n' ξ ν = rangeCoeff3 c n ξ ν := by
  have hp:1 ≤ p := (Fact.out:p.Prime).one_le
  have hz: ∀ i, p^n ≤ i → ν^i = 0 := fun i hi => pow_eq_zero_of_le hi hν
  unfold rangeCoeff3
  symm
  refine Finset.prod_subset_one_on_sdiff (Finset.range_mono hn) (fun k hk => ?_) (fun k _ => ?_)
  · have hk':n ≤ k := by simpa using (Finset.mem_sdiff.1 hk).2
    rw [hz _ (Nat.pow_le_pow_right hp hk'), mul_zero]
    exact iccLePow h0 (powNeZero4 n')
  · refine Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right hp hn)) fun i _ hi => ?_
    have hi':p^n ≤ i := by simpa using hi
    rw [mul_pow, ← pow_mul, hz _ (hi'.trans (Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero (powNeZero4 k))))]
    simp
/-- 改写证积为一 -/
theorem mulEqOne36 (hc:WittMod p c) (hp:(p:S) = 0) {n:ℕ} {ν:S} (hν:ν^p^n = 0) (ξ:WittVector p S) :
    rangeCoeff3 c n ξ ν*rangeCoeff3 c n (-ξ) ν = 1 := by
  rw [← hc.add S hp n ν hν, add_neg_cancel, wittEqOne2 hc.zero]
/-- 将rangeCoeff3展开为系数和 -/
theorem range59 (h0:c 0 = 1) {n j:ℕ} (hj:j < n) {ξ:WittVector p S} (hξ: ∀ k ≠ j, ξ.coeff k = 0)
    (ν:S):rangeCoeff3 c n ξ ν = ∑ i ∈ Finset.range (p^n), (c i:S)*(ξ.coeff j*ν^p^j)^i := by
  unfold rangeCoeff3
  rw [Finset.prod_eq_single j]
  · intro k _ hk
    rw [hξ k hk, zero_mul]
    exact iccLePow h0 (powNeZero4 n)
  · intro h
    exact absurd (Finset.mem_range.2 hj) h
variable {K:Type} [CommRing K] [Algebra K S]
/-- 使维特映射与代数求值相等 -/
theorem toRHId (h0:c 0 = 1) (n:ℕ) (ξ:WittVector p K) (ν:S) :
    ∃ g:Polynomial K, g.coeff 0 = 1 ∧
      rangeCoeff3 c n (WittVector.map (algebraMap K S) ξ) ν = Polynomial.aeval ν g := by
  refine ⟨rangeCoeff3 c n (WittVector.map Polynomial.C ξ) Polynomial.X, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    have := rangeCoeff c n (Polynomial.evalRingHom (0:K)) (WittVector.map Polynomial.C ξ) Polynomial.X
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at this
    rw [this, one47 h0]
  · have := rangeCoeff c n (Polynomial.aeval ν:Polynomial K →ₐ[K] S).toRingHom
      (WittVector.map Polynomial.C ξ) Polynomial.X
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at this
    rw [this]
    congr 1
    ext k
    simp [WittVector.map_coeff]
/-- 改写得Polynomial.aeval ν g∈N -/
theorem evalAdj {N:Submodule K S} {ν:S} (h: ∀ s, ν^s ∈ N) (g:Polynomial K) :
    Polynomial.aeval ν g ∈ N := by
  rw [Polynomial.aeval_eq_sum_range]
  exact N.sum_mem fun s _ => N.smul_mem _ (h s)
/-- 改写得Polynomial.aeval ν g-1∈N -/
theorem polyN {N:Submodule K S} {ν:S} (h: ∀ s, ν^(s+1) ∈ N) {g:Polynomial K}
    (hg:g.coeff 0 = 1):Polynomial.aeval ν g-1 ∈ N := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ', hg, pow_zero, one_smul, add_sub_cancel_right]
  exact N.sum_mem fun s _ => N.smul_mem _ (h s)
/-- 改写证rangeCoeff3属于N -/
theorem wittN (h0:c 0 = 1) {N:Submodule K S} {ν:S} (h: ∀ s, ν^s ∈ N) (n:ℕ) (z:ℤ) :
    rangeCoeff3 c n (z:WittVector p S) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := toRHId h0 n (z:WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ evalAdj h g
/-- 改写证差属于N -/
theorem wittN2 (h0:c 0 = 1) {N:Submodule K S} {ν:S} (h: ∀ s, ν^(s+1) ∈ N) (n:ℕ) (z:ℤ) :
    rangeCoeff3 c n (z:WittVector p S) ν-1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := toRHId h0 n (z:WittVector p K) ν
  rw [map_intCast] at hg
  exact hg ▸ polyN h hg0
/-- 将rangeCoeff3展开为有限和 -/
theorem wittEqRange (K:Type) [CommRing K] [CharP K p] [Algebra K S] (h0:c 0 = 1) {n j:ℕ} (hj:j < n) (ν:S) :
    rangeCoeff3 c n ((((p:ℤ)^j:ℤ)):WittVector p S) ν = ∑ i ∈ Finset.range (p^n), (c i:S)*(ν^p^j)^i := by
  have hz:((((p:ℤ)^j:ℤ)):WittVector p S) = WittVector.map (algebraMap K S) ((p:WittVector p K)^j) := by
    simp
  rw [hz, range59 h0 hj]
  · simp only [WittVector.map_coeff, WittVector.coeff_p_pow, map_one, one_mul]
  · intro k hk
    rw [WittVector.map_coeff, WittVector.coeff_p_pow_eq_zero p K hk, map_zero]
/-- 把系数化为幂 -/
theorem wittFrob (hp:(p:S) = 0) (ξ:WittVector p S) (i k:ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k^p^i := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact Subsingleton.elim _ _
  · have:CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
    exact WittVector.iterate_frobenius_coeff ξ i k
/-- 将幂写作z值 -/
theorem wittFrob2 (z:ℤ) (i:ℕ) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[i] (z:WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M39887 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {c:ℕ → ℕ}
  {A:Type} [CommRing A]
/-- 以(l为首项构造inrGt3 -/
def inrGt3 (l:ι) (k:ℕ) (h:k < dep l):inrE dep := ⟨(l, k), h⟩
omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- 将系数写作X值 -/
theorem evalEqInr (l:ι) {k:ℕ} (h:k < dep l):(aevalId p dep A l).coeff k = X (inrGt3 l k h) := dite_eq_left h
omit [Fintype ι] [DecidableEq ι] in
/-- 逐项证连乘保持DepConstDep -/
theorem prodMem3 {α:Type} (s:Finset α) {T:α → psIdl A dep} (h: ∀ i ∈ s, DepConstDep p (T i)) :
    DepConstDep p (∏ i ∈ s, T i) where
  zero := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (h i hi).zero
  add S _ _ x y := by
    simp only [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => (h i hi).add S x y
omit [Fact p.Prime] in
/-- ξ换成η不改变rangeCoeff3 -/
theorem prodRangeEq {n:ℕ} {ξ η:WittVector p A} (h: ∀ k < n, ξ.coeff k = η.coeff k) (ν:A) :
    rangeCoeff3 c n ξ ν = rangeCoeff3 c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
omit [Fintype ι] [DecidableEq ι] in
/-- 把系数化为幂 -/
theorem valEqInrGt (hp:(p:A) = 0) (l:ι) (i:ℕ) {k:ℕ} (hk:k < dep l) :
    (Pt.valBd3 (fun _ => i) (aevalId p dep A) l).coeff k = X (inrGt3 l k hk)^p^i := by
  have hp':(p:psIdl A dep) = 0 := by rw [← map_natCast (C:A →+* psIdl A dep), hp, map_zero]
  rw [Pt.valBd3, wittFrob hp', evalEqInr l hk]
omit [Fintype ι] [DecidableEq ι] in
/-- 改写证核对φ与rangeCoeff3相等 -/
theorem dep49 {S:Type} [CommRing S] [Algebra A S] (φ:psIdl A dep →ₐ[A] S) (l:ι) (i:ℕ) (ν:A) :
    φ (cardEqMap p dep c l i ν) = rangeCoeff3 c (dep l)
      (WittVector.map (φ:psIdl A dep →+* S) (Pt.valBd3 (fun _ => i) (aevalId p dep A) l)) (algebraMap A S ν) := by
  have := rangeCoeff c (dep l) (φ:psIdl A dep →+* S) (Pt.valBd3 (fun _ => i) (aevalId p dep A) l) (C ν)
  rw [RingHom.coe_coe, MvPolynomial.algHom_C] at this
  exact this
omit [Fintype ι] [DecidableEq ι] in
/-- 把ev化为rangeCoeff3 -/
theorem dep16 (hp:(p:A) = 0) (z:ι → ℤ) (l:ι) (i:ℕ) (ν:A) :
    ev A dep (wittVec2 p A z) (cardEqMap p dep c l i ν) = rangeCoeff3 c (dep l) (z l:WittVector p A) ν := by
  rw [dep49]
  refine prodRangeEq (fun k hk => ?_) ν
  rw [WittVector.map_coeff, valEqInrGt hp l i hk, RingHom.coe_coe, map_pow, depEqCoeff,
    ← wittFrob hp]
  exact congrArg (·.coeff k) (wittFrob2 (p := p) (S := A) (z l) i)
/-- 归纳，将系数写作Q.coeff值 -/
theorem evalEqCoeff11 {σ:Type} [DecidableEq σ] (v:σ) (e:ℕ) (Q:MvPolynomial σ A) :
    (aeval (fun u => if u = v then (Polynomial.X:Polynomial A) else 0) Q).coeff e =
      Q.coeff (Finsupp.single v e) := by
  induction Q using MvPolynomial.induction_on' with
  | add Q Q' h h' => simp [h, h']
  | monomial a r =>
    rw [aeval_monomial, coeff_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    by_cases ha: ∃ u, u ≠ v ∧ a u ≠ 0
    · obtain ⟨u, hu, hau⟩ := ha
      have hz:(a.prod fun i k => (if i = v then (Polynomial.X:Polynomial A) else 0)^k) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hau) (by simp [hu, hau])
      rw [hz, ite_eq_right, Polynomial.coeff_zero, mul_zero]
      rintro rfl
      exact hau (Finsupp.single_eq_of_ne hu)
    · have hs:a = Finsupp.single v (a v) := by
        ext u
        by_cases hu:u = v
        · simp [hu]
        · rw [Finsupp.single_eq_of_ne hu]
          by_contra h
          exact ha ⟨u, hu, h⟩
      rw [hs, Finsupp.prod_single_index (by simp), ite_eq_left rfl, Polynomial.coeff_X_pow]
      simp [(Finsupp.single_injective v).eq_iff, eq_comm]
omit [Fintype ι] in
/-- 反证，把系数化为ν -/
theorem dep66 (hc:WittMod p c) (hp:(p:A) = 0) {l:ι} (hl:0 < dep l) (i:ℕ) (ν:A) :
    (cardEqMap p dep c l i ν).coeff (Finsupp.single (inrGt3 l 0 hl) (p^i)) = ν := by
  rw [← evalEqCoeff11, dep49, range59 hc.zero hl]
  · rw [WittVector.map_coeff, valEqInrGt hp l i hl, RingHom.coe_coe, map_pow (aeval _), aeval_X, ite_eq_left rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single 1]
    · simp [hc.one]
    · intro s _ hs
      have:p^i ≠ p^i*s := fun e => hs (Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_ne_zero (powNeZero4 (p := p) i)) (e.symm.trans (mul_one _).symm))
      rw [Polynomial.algebraMap_eq, mul_pow, ← pow_mul, ← map_pow, ← map_pow, Polynomial.coeff_natCast_mul,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right this, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.one_lt_pow hl.ne' (Fact.out:p.Prime).one_lt)) h
  · intro k hk
    rw [WittVector.map_coeff]
    by_cases hk':k < dep l
    · have:inrGt3 l k hk' ≠ inrGt3 l 0 hl := fun e => hk (congrArg (·.1.2) e)
      rw [valEqInrGt hp l i hk', RingHom.coe_coe, map_pow, aeval_X, ite_eq_right this, zero_pow (powNeZero4 i)]
    · have hp':(p:psIdl A dep) = 0 := by rw [← map_natCast (C:A →+* psIdl A dep), hp, map_zero]
      have h0:(aevalId p dep A l).coeff k =   0 := dite_eq_right hk'
      rw [Pt.valBd3, wittFrob              hp', h0, zero_pow (powNeZero4 i), map_zero]
omit [Fact p.Prime] [Fintype ι] in
/-- 逐点证domDeg保持加法 -/
theorem add15 (I J:ProjH dep):domDeg p (I+J) = domDeg p I+domDeg p J := funext fun _ => map_add _ _ _
omit [Fact p.Prime] [Fintype ι] in
/-- 逐点证domDeg为零 -/
theorem depEqZero:domDeg p (0:ProjH dep) = 0 := funext fun _ => map_zero _
omit [Fact p.Prime] [Fintype ι] in
/-- 逐点，把domDeg化为Pi.single -/
theorem finsuppEqSingle (v:inrE dep) (e:ℕ):domDeg p (Finsupp.single v e) = Pi.single v.1.1 (p^v.1.2*e) := by
  funext l
  simp only [domDeg, Finsupp.weight_single, Pi.single_apply, smul_eq_mul, eq_comm (a := l)]
  split_ifs <;> simp [mul_comm]
omit [Fact p.Prime] [Fintype ι] in
/-- 将domDeg值化为Pi.single l e -/
theorem finsuppEqSingle4 {l:ι} (hl:0 < dep l) (e:ℕ):domDeg p (Finsupp.single (inrGt3 l 0 hl) e) = Pi.single l e := by
  simpa [inrGt3] using finsuppEqSingle (p := p) (inrGt3 l 0 hl) e
omit [Fintype ι] in
/-- 化简证domDeg p I非零 -/
theorem valNeZero259 {I:ProjH dep} (hI:I ≠ 0):domDeg p I ≠ 0 := by
  obtain ⟨v, hvAux⟩ := Finsupp.ne_iff.1 hI
  intro h
  rw [← Finsupp.single_add_erase v I, add15, finsuppEqSingle] at h
  have := congrFun h v.1.1
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, add_eq_zero, mul_eq_zero] at this
  exact this.1.elim (powNeZero4 _) hvAux
section smE
variable {K W:Type} [CommRing K] [Algebra K A] [AddCommMonoid W] {F:FamA K A W} {R R':(ι → ℕ) → W → Prop}
omit [Fact p.Prime] [Fintype ι] in
/-- 用zero推出AddCommMon -/
theorem depGt3 (hR:AddCommMon R):AddCommMon fun I:ProjH dep => R (domDeg p I) :=
  ⟨by rw [depEqZero]; exact hR.zero, fun a b w w' h h' => by rw [add15]; exact hR.add _ _ _ _ h h'⟩
omit [Fintype ι] in
/-- 用zero_mem推出F.IsLocalIdeal -/
theorem dep45 (hp:(p:A) = 0) (hR:AddCommMon R) {l:ι} {i:ℕ} {ν:A}
    (hν:ν ∈ F.G (R (Pi.single l (p^i)))):F.IsLocalIdeal (fun I => R (domDeg p I)) (cardEqMap p dep c l i ν) := by
  intro I
  by_cases hI:(cardEqMap p dep c l i ν).coeff I = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := single34 c hp l i ν I hI
  have := F.sfDep (F.comapLinMap hR hν s) z
  rwa [← Pi.single_smul, smul_eq_mul, mul_comm s, ← hs, ← hz] at this
omit [Fintype ι] in
/-- 反证证差属于F.G -/
theorem depSingle2 (hc:WittMod p c) (hp:(p:A) = 0) (hR:AddCommMon R)
    (hR': ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u+u') (w+w')) {l l':ι} (hl:0 < dep l)
    (i:ℕ) {i':ℕ} {ν:A} (hν:ν ∈ F.G (R (Pi.single l' (p^i')))) :
    (cardEqMap p dep c l' i' ν).coeff (Finsupp.single (inrGt3 l 0 hl) (p^i))-(if l' = l ∧ i' = i then ν else 0) ∈
      F.G (R' (Pi.single l (p^i))) := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [dep66 hc hp, sub_self]
    exact zero_mem _
  rw [sub_zero]
  by_cases hI:(cardEqMap p dep c l' i' ν).coeff (Finsupp.single (inrGt3 l 0 hl) (p^i)) = 0
  · rw [hI]; exact zero_mem _
  obtain ⟨s, z, hs, hz⟩ := single34 c hp l' i' ν _ hI
  rw [finsuppEqSingle4] at hs
  have hll:l' = l := by
    by_contra hNeA
    have := congrFun hs l
    rw [Pi.single_eq_same, Pi.single_eq_of_ne' hNeA] at this
    exact powNeZero4 i this
  subst hll
  have hi:p^i = p^i'*s := by simpa using congrFun hs l'
  have hNeA: ∀ n:ℕ, n ≠ 0 → (Pi.single l' n:ι → ℕ) ≠ 0 := fun n hn e => hn (by simpa using congrFun e l')
  obtain _ | _ | s := s
  · exact absurd hi (powNeZero4 i)
  · refine absurd ⟨rfl, ?_⟩ h
    exact (Nat.pow_right_injective (Fact.out:p.Prime).two_le (by simpa using hi)).symm
  · rw [hz, hi, pow_succ, mul_add, mul_one, Pi.single_add]
    refine F.sfDep (F.mul (fun w w' => hR' _ _ w w' (hNeA _ ?_) (hNeA _ (powNeZero4 _))) ?_ hν) z
    · exact mul_ne_zero (powNeZero4 _) s.succ_ne_zero
    · have := F.comapLinMap hR hν (s+1)
      rwa [← Pi.single_smul, smul_eq_mul, mul_comm] at this
omit [Fintype ι] in
/-- 化简证差属于F.G -/
theorem depMemSingle (hc:WittMod p c) (hp:(p:A) = 0) (hR:AddCommMon R)
    (hR': ∀ u u' w w', u ≠ 0 → u' ≠ 0 → R u w → R u' w' → R' (u+u') (w+w')) {α:Type} (s:Finset α)
    {L:α → ι} {e:α → ℕ} {ν:α → A} (hν: ∀ a ∈ s, ν a ∈ F.G (R (Pi.single (L a) (p^e a))))
    (hn: ∀ a ∈ s, ν a^p^dep (L a) = 0) {l:ι} (hl:0 < dep l) (i:ℕ) :
    (∏ a ∈ s, cardEqMap p dep c (L a) (e a) (ν a)).coeff (Finsupp.single (inrGt3 l 0 hl) (p^i)) -
      ∑ a ∈ s, (if L a = l ∧ e a = i then ν a else 0) ∈ F.G (R' (Pi.single l (p^i))) := by
  have h1 := FamA.IsLocalIdeal.coeffMem5 (P' := fun I => R' (domDeg p I)) (depGt3 hR)
    (fun I J w w' hI hJA h h' => by rw [add15]; exact hR' _ _ _ _ (valNeZero259 hI) (valNeZero259 hJA) h h') s
    (fun a ha => dep45 (c := c) hp hR (hν a ha)) (fun a ha => (depA39 hc hp _ _ (hn a ha)).zero)
    (I := Finsupp.single (inrGt3 l 0 hl) (p^i)) (by simpa using powNeZero4 (p := p) i)
  have h2 := Submodule.sum_mem _ fun a (ha:a ∈ s) => depSingle2 hc hp hR hR' hl i (hν a ha)
  rw [finsuppEqSingle4] at h1
  rw [Finset.sum_sub_distrib] at h2
  simpa using add_mem h1 h2
end smE
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M14463 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {c:ℕ → ℕ}
  {K A:Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
variable (p) in
/-- 要求InrD含mem及nil -/
structure InrD (F:FamA K A (inrE dep → ℕ)) (D:ℕ) (n:inrE dep → ℕ → A):Prop where
  mem: ∀ β i, n β i ∈ F.G (· = Pi.single β (p^i))
  nil: ∀ β i, n β i^p^(β.1.2+1) = 0
  cut: ∀ β:inrE dep, ∀ x ∈ F.G fun w => p^(D+β.1.2+1) ≤ w β, x = 0
omit [Fact p.Prime] in
/-- 改写证p:A为零 -/
theorem valEqZero53 (K:Type) [Field K] [CharP K p] {A:Type} [CommRing A] [Algebra K A]:(p:A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
variable {F:FamA K A (inrE dep → ℕ)} {D:ℕ} {n:inrE dep → ℕ → A}
omit [Fact p.Prime] [Fintype ι] [CharP K p] in
/-- 改写证n β i^s属于F.G -/
theorem InrD.comapLinMap (h:InrD p F D n) (β:inrE dep) (i s:ℕ):n β i^s ∈ F.G (· = Pi.single β (s*p^i)) := by
  have := F.comapLinMap aE44 (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this
omit [Fintype ι] [CharP K p] in
/-- 由单调性得n β i^p^k=0 -/
theorem InrD.zEqZero (h:InrD p F D n) (β:inrE dep) {i k:ℕ} (hi:D+β.1.2+1 ≤ k+i) :
    n β i^p^k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.comapLinMap β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out:p.Prime).pos hi
variable (p c) in
/-- 用连乘定义rangeWittVec -/
def rangeWittVec (D:ℕ) (n:inrE dep → ℕ → A) (β:inrE dep) (z:ℤ):A :=
  ∏ i ∈ Finset.range D, rangeCoeff3 c (β.1.2+1) ((-z:ℤ):WittVector p A) (n β i)
omit [Fintype ι] [CharP K p] in
/-- 验证积满足rangeWittVec -/
theorem InrD.powNe3 (h:InrD p F D n) (hc:WittMod p c) (β:inrE dep) (z:ℤ) :
    rangeWittVec p c D n β z ∈ F.G fun w => w β ≤ 2*p^(D+β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR:AddCommMon fun (m:ℕ) (w:inrE dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (rangeLePow5 D β.1.2), hw.2⟩) (F.prodDep2 hR _ fun i _ => ?_)
  refine wittN hc.zero (fun s => ?_) _ _
  by_cases hs:p^(β.1.2+1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.comapLinMap β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩
omit [Fintype ι] in
/-- 整数运算，将积展开为连乘 -/
theorem InrD.range47 (h:InrD p F D n) (hc:WittMod p c) (β:inrE dep) (z:ℤ) {M:ℕ}
    (hM:D+β.1.2+1 ≤ M) :
    (∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2+1) (z:WittVector p A) (n β i))*rangeWittVec p c D n β z =
      ∏ k ∈ Finset.range (β.1.2+1), rangeCoeff3 c (β.1.2+1) (z:WittVector p A) (n β (D+k)) := by
  have h1: ∏ i ∈ Finset.range (D+(β.1.2+1)), rangeCoeff3 c (β.1.2+1) (z:WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2+1) (z:WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0:n β i^p^0 = 0 := h.zEqZero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, one47 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, rangeWittVec, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact mulEqOne36 hc (valEqZero53 K) (h.nil β i) _
omit [Fintype ι] in
/-- 使幂乘积与代数求值相等 -/
theorem InrD.coeffEqRange5 (h:InrD p F D n) (hc:WittMod p c) (β:inrE dep) :
    ∃ f:Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2+1),
      rangeCoeff3 c (β.1.2+1) (((p:ℤ)^β.1.2:ℤ):WittVector p A) (n β (D+k)) =
        Polynomial.aeval (n β D^p^β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p^(β.1.2+1)), (c i:Polynomial K)*Polynomial.X^i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using iccLePow (S := K) hc.zero (powNeZero4 (p := p) (β.1.2+1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, wittEqRange K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [wittEqRange K hc.zero (Nat.lt_succ_self _), h.zEqZero β (by omega)]
      exact iccLePow hc.zero (powNeZero4 _)
variable (p) in
/-- 用积定义shift -/
def shift (D:ℕ):ProjH dep →+ (inrE dep → ℕ) where
  toFun s β := p^D*s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]
variable (dep) in
/-- 通过sigma构造mvPLeCard -/
def mvPLeCard:Finset (Σ _:inrE dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2+1)
omit [DecidableEq ι] in
/-- 化简证属于mvPLeCard的判据 -/
theorem liftIff2 {a:Σ _:inrE dep, ℕ}:a ∈ mvPLeCard dep ↔ a.2 ≤ a.1.1.2 := by
  simp [mvPLeCard]
variable (p c) in
/-- 用连乘定义charIsRing -/
def charIsRing (D:ℕ) (n:inrE dep → ℕ → A):psIdl A dep :=
  ∏ a ∈ mvPLeCard dep, cardEqMap p dep c a.1.1.1 (dep a.1.1.1-1-a.2) (n a.1 (D+(a.1.1.2-a.2)))
omit [Fact p.Prime] [Fintype ι] [CharP K p] in
/-- 逐点证n β (D+e)属于G -/
theorem InrD.addSm (h:InrD p F D n) (β:inrE dep) (e:ℕ) :
    n β (D+e) ∈ (F.comapSm (shift p D)).G (· = Finsupp.single β (p^e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ:γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]
omit [Fintype ι] [CharP K p] in
/-- 由单调性证n属于G -/
theorem InrD.addSm2 (h:InrD p F D n) (β:inrE dep) {k:ℕ} (hk:k ≤ β.1.2) :
    n β (D+(β.1.2-k)) ∈ (F.comapSm (shift p D)).G (DepCondL p (Pi.single β.1.1 (p^(dep β.1.1-1-k)))) :=
  (F.comapSm _).mono (fun _ hs => hs ▸ depSingle β hk) (h.addSm β _)
omit [Fintype ι] [CharP K p] in
/-- 推出n β i^p^dep β.1.1=0 -/
theorem InrD.nil' (h:InrD p F D n) (β:inrE dep) (i:ℕ):n β i^p^dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out:p.Prime).pos β.2) (h.nil β i)
/-- 验证形式指数的DepConstDep -/
theorem InrD.nilA (h:InrD p F D n) (hc:WittMod p c):DepConstDep p (charIsRing p c D n) :=
  prodMem3 _ fun a _ => depA39 hc (valEqZero53 K) _ _ (h.nil' a.1 _)
/-- 用G控制sm113 -/
theorem InrD.comapSmBd7 (h:InrD p F D n) (u:ι → ℕ) :
    sm113 p K (charIsRing p c D n) u ≤ (F.comapSm (shift p D)).G (DepCondL p u) := by
  have hg:(F.comapSm (shift p D)).IsLocalIdeal (fun I => DepCondL p (domDeg p I)) (charIsRing p c D n) :=
    FamA.IsLocalIdeal.inlMemInr (depGt3 depDep) _
      fun a ha => dep45 (valEqZero53 K) depDep (h.addSm2 a.1 (liftIff2.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I
/-- 逐项，将ev展开为二重积 -/
theorem InrD.depEqElimInr (h:InrD p F D n) (hc:WittMod p c) (z:ι → ℤ) :
    ev A dep (wittVec2 p A z) (charIsRing p c D n) =
      ∏ β:inrE dep, ∏ k ∈ Finset.range (β.1.2+1), rangeCoeff3 c (β.1.2+1) (z β.1.1:WittVector p A) (n β (D+k)) := by
  rw [charIsRing, map_prod, mvPLeCard, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e:β.1.2-(β.1.2+1-1-k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [dep16 (valEqZero53 K), outPrEq hc.zero β.2 _ (h.nil β _), e]
/-- 用外延性证差属于G -/
theorem InrD.coeffMemSm (h:InrD p F D n) (hc:WittMod p c) (β:inrE dep) (hl:0 < dep β.1.1) :
    (charIsRing p c D n).coeff (Finsupp.single (inrGt3 β.1.1 0 hl) (p^(dep β.1.1-1-β.1.2)))-n β D ∈
      (F.comapSm (shift p D)).G (DepDeg p (Pi.single β.1.1 (p^(dep β.1.1-1-β.1.2)))) := by
  classical
  have h1 := depMemSingle hc (valEqZero53 K) depDep mapLeAdd (mvPLeCard dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1-1-a.2) (ν := fun a => n a.1 (D+(a.1.1.2-a.2)))
    (fun a ha => h.addSm2 a.1 (liftIff2.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1-1-β.1.2)
  have hm:(⟨β, β.1.2⟩:Σ _:inrE dep, ℕ) ∈ mvPLeCard dep := liftIff2.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨hNeA, ha⟩ := Finset.mem_erase.1 ha
  have hk:k ≤ γ.1.2 := liftIff2.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, heAux⟩:γ.1.1 = β.1.1 ∧ dep γ.1.1-1-k = dep β.1.1-1-β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd:dep γ.1.1 = dep β.1.1 := by rw [he]
  have hSm15:k = β.1.2 := by omega
  have hlt:γ.1.2-k ≠ 0 := fun e0 => hNeA (by
    have:γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, hSm15])
  refine (F.comapSm _).mono ?_ (h.addSm γ _)
  rintro s rfl
  refine ⟨by rw [← heAux, ← he]; exact depSingle γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out:p.Prime).one_lt
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M89247 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {c:ℕ → ℕ}
  {K A:Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F:FamA K A (inrE dep → ℕ)} {D:ℕ} {n:inrE dep → ℕ → A}
variable (p c) in
/-- 要求SACarrier含le及mem -/
structure SACarrier (F:FamA K A (inrE dep → ℕ)) (D:ℕ) (n:inrE dep → ℕ → A) (M:ℕ) (ν:ι → ℕ → A):Prop where
  le: ∀ l, dep l ≤ M
  mem: ∀ l i, ν l i ∈ (F.comapSm (shift p D)).G (DepCondL p (Pi.single l (p^i)))
  nil: ∀ l i, ν l i^p^dep l = 0
  eq:charIsRing p c D n = ∏ l, ∏ i ∈ Finset.range M, cardEqMap p dep c l i (ν l i)
omit [DecidableEq ι] in
/-- 选取M控制dep l -/
theorem ptsLeEval [DecidableEq ι] (T:psIdl A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p^M ≤ domDeg p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q:T.support × ι => domDeg p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4:max M₁ M₂ < p^max M₁ M₂ := Nat.lt_pow_self (Fact.out:p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega
/-- 选取M满足SACarrier -/
theorem InrD.exSubalgCarrier (h:InrD p F D n) (hc:WittMod p c): ∃ M ν, SACarrier p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := ptsLeEval (p := p) (charIsRing p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.nilA hc).appE2 hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.comapSmBd7 _ (h1 l i), h2, h3⟩
variable {M:ℕ} {ν:ι → ℕ → A}
/-- 用外延性证差属于G -/
theorem SACarrier.gen17 (g:SACarrier p c F D n M ν) (h:InrD p F D n) (hc:WittMod p c) (β:inrE dep) :
    ν β.1.1 (dep β.1.1-1-β.1.2)-n β D ∈ (F.comapSm (shift p D)).G (AffHt p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl:0 < dep β.1.1 := by omega
  have h1 := depMemSingle hc (valEqZero53 K) depDep mapLeAdd (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1-1-β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1-1-β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.comapSm _).mono (fun _ => DepDeg.finsuppSingle18) ?_
  simpa using sub_mem (h.coeffMemSm hc β hl) h1
/-- 由单调性证幂乘积属于G -/
theorem SACarrier.lead (g:SACarrier p c F D n M ν) (h:InrD p F D n) (hc:WittMod p c) (a:ProjH dep) :
    ∏ β:inrE dep, ν β.1.1 (dep β.1.1-1-β.1.2)^a β - ∏ β, n β D^a β ∈
      (F.comapSm (shift p D)).G (AffHt p a) := by
  have hle: ∀ a s:ProjH dep, AffHt p a s → subA13 p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn: ∀ β, n β D ∈ (F.comapSm (shift p D)).G (subA13 p (Finsupp.single β 1)) := fun β =>
    (F.comapSm _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.addSm β 0)
  have := (F.comapSm (shift p D)).natEqCoeff dep63 hle addLtLtLe Finset.univ
    (fun β _ => (F.comapSm _).comapLinMap dep63 (hn β) (a β))
    fun β _ => (F.comapSm _).powMem9 dep63 hle addLtLtLe (hn β) (g.gen17 h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this
omit [DecidableEq ι] in
/-- 换指标，把连乘化为二重积 -/
theorem depEqRange {R:Type} [CommMonoid R] (g:ι → ℕ → R) :
    ∏ β:inrE dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨inrGt3 a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))
/-- 由le_add_right推得val4 -/
theorem SACarrier.val4 (g:SACarrier p c F D n M ν) (h:InrD p F D n) (hc:WittMod p c) (z:ι → ℤ) :
    ∏ β:inrE dep, rangeCoeff3 c (dep β.1.1) (z β.1.1:WittVector p A) (ν β.1.1 (dep β.1.1-1-β.1.2)) -
      ∏ β:inrE dep, ∏ k ∈ Finset.range (β.1.2+1), rangeCoeff3 c (β.1.2+1) (z β.1.1:WittVector p A) (n β (D+k)) ∈
      F.G fun w => (p:ℝ) ≤ ∑ β, (w β:ℝ)/(p:ℝ)^(D+β.1.2) := by
  have hp := castPosOutLt (p := p)
  have hupAux: ∀ w w':inrE dep → ℕ, (p:ℝ) ≤ ∑ β, (w β:ℝ)/(p:ℝ)^(D+β.1.2) →
      (p:ℝ) ≤ ∑ β, ((w+w') β:ℝ)/(p:ℝ)^(D+β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop: ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e:ι → ℕ → A := fun l i => rangeCoeff3 c (dep l) (z l:WittVector p A) (ν l i) with he
  have h1: ∏ β:inrE dep, e β.1.1 (dep β.1.1-1-β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [depEqRange fun l k => e l (dep l-1-k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2:ev A dep (wittVec2 p A z) (charIsRing p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => dep16 (valEqZero53 K) z l i _
  have h3: ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prodGtTrue _ fun l _ => F.prodGtTrue _ fun i _ =>
      wittN hc.zero (F.powGtTrue (htop l i)) _ _
  have h4: ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i-1 ∈
      F.G fun w => (p:ℝ) ≤ ∑ β, (w β:ℝ)/(p:ℝ)^(D+β.1.2) := by
    refine F.prodMemSub hupAux _ fun l _ => F.prodMemSub hupAux _ fun i hi => ?_
    refine wittN2 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.powGtTrue (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact hupAux _ _ (hs.logBd12 (Nat.pow_le_pow_right (Fact.out:p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.depEqElimInr hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => hupAux w w' hw) h4 h3
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M61223 -/
section
noncomputable section
namespace APF.PPM.WCP.ProdEqOneDep
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ} {c:ℕ → ℕ}
  {K A E:Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]
/-- 由S和h构造evalEqZero_3 -/
def evalEqZero_3 {t:ProjH dep →₀ E} (ht:SmBd p K t) (f:A →ₐ[K] E):FamA K A (ι → ℕ) where
  G S := (iteratedPreimage p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [depEqZero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mulPreimage h hx hy
omit [Fintype ι] in
/-- 按定义证属于G的判据 -/
theorem iteratedPreimageIff {t:ProjH dep →₀ E} (ht:SmBd p K t) {f:A →ₐ[K] E} {S:(ι → ℕ) → Prop} {x:A} :
    x ∈ (evalEqZero_3 ht f).G S ↔ f x ∈ iteratedPreimage p K t S := Iff.rfl
variable [CharP K p] {D:ℕ} {t:ProjH (elimInrDep dep) →₀ E} {f:A →ₐ[K] E}
/-- 选取n满足InrD -/
theorem rangeE (hc:WittMod p c) (ht:SmBd p K t)
    (hCutEqMin: ∀ I (β:inrE dep), p^(D+β.1.2+1) ≤ domDeg p I β → t I = 0) (hf:Function.Injective f)
    {T:psIdl A (elimInrDep dep)} (hT:DepConstDep p T) (hcoeff: ∀ I, f (T.coeff I) = t I)
    (hvalAux: ∀ y:Pt p (inrE dep) K, f (ev A (elimInrDep dep) (Pt.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, InrD p (evalEqZero_3 ht f) D n ∧ (∀ β:inrE dep, D+β.1.2+1 ≤ M) ∧ ∀ z:inrE dep → ℤ, val t (wittVec2 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2+1) (z β:WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β:inrE dep => D+β.1.2+1
  obtain ⟨n, h1, h2, h3⟩ := hT.appE2 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCutEqMin I β ((Nat.pow_le_pow_right (Fact.out:p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_:sm113 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iteratedPreimageIff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb:iteratedPreimage p K t (fun w => p^(D+β.1.2+1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCutEqMin I β hI
    rw [map_zero]
    exact hb ((iteratedPreimageIff ht).1 hx)
  · rw [← hvalAux, Pt.wittVecE4, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => dep16 (valEqZero53 K) z β i _
omit [CharP K p] in
omit [Fintype ι] in
/-- 按定义证f x属于上确界 -/
theorem smLeMem2 {ht:SmBd p K t} {S:ProjH dep → Prop} {x:A}
    (hx:x ∈ ((evalEqZero_3 ht f).comapSm (shift p D)).G S):f x ∈ ⨆ s ∈ {s | S s}, sm196 p K D t s := by
  refine (Submodule.span_le.2 ?_:iteratedPreimage p K t _ ≤ _) ((iteratedPreimageIff ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_:s ∈ {s | S s}) => sm196 p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)
/-- 用smLeMem2推出Lift -/
theorem liftGt3 (hc:WittMod p c) {ht:SmBd p K t} {n:inrE dep → ℕ → A} (h:InrD p (evalEqZero_3 ht f) D n) {M':ℕ}
    {ν:ι → ℕ → A} (g:SACarrier p c (evalEqZero_3 ht f) D n M' ν) {M:ℕ} (hM: ∀ β:inrE dep, D+β.1.2+1 ≤ M)
    (hvalAux: ∀ z:inrE dep → ℤ, val t (wittVec2 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff3 c (β.1.2+1) (z β:WittVector p A) (n β i))) :
    Lift p K D t (dep23 p dep c K) (f.comp (aeval fun β:inrE dep => ν β.1.1 (dep β.1.1-1-β.1.2)))
      fun β => f (n β D) where
  intMem β := by
    refine (iteratedPreimageIff ht).1 ((evalEqZero_3 ht f).mono ?_ (h.addSm β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e:(L.map fun β => f (n β D)^a β).prod = f (∏ β, n β D^a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact smLeMem2 (g.lead h hc a)
  point z := by
    have hR:AddCommMon fun u w:inrE dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, rangeWittVec p c D n β (z β.1.1)), (iteratedPreimageIff ht).1 ?_, ?_⟩
    · have := (evalEqZero_3 ht f).prodDep2 hR Finset.univ (a := fun β => Pi.single β (2*p^(D+β.1.2)))
        (x := fun β => rangeWittVec p c D n β (z β.1.1)) fun β _ => (evalEqZero_3 ht f).mono (fun w hw γ => by
          by_cases e:γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.powNe3 hc β _)
      rwa [Finset.univ_sum_single fun β:inrE dep => 2*p^(D+β.1.2)] at this
    · have e:aeval (fun β:inrE dep => ν β.1.1 (dep β.1.1-1-β.1.2)) (dep23 p dep c K z) =
          ∏ β:inrE dep, rangeCoeff3 c (dep β.1.1) (z β.1.1:WittVector p A) (ν β.1.1 (dep β.1.1-1-β.1.2)) := by
        rw [dep23, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, rangeCoeff, wittVec2, map_intCast, RingHom.coe_coe, aeval_X]
      rw [hvalAux, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.range47 hc β (z β.1.1) (hM β)]
      exact (iteratedPreimageIff ht).1 (g.val4 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.coeffEqRange5 hc β
    refine ⟨f (rangeWittVec p c D n β ((p:ℤ)^β.1.2)), (iteratedPreimageIff ht).1 (h.powNe3 hc β _), q, hq, ?_⟩
    rw [hvalAux, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.range47 hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => wittEqOne2 hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ
end APF.PPM.WCP.ProdEqOneDep
end
end

/- P.M23357 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] {dep:ι → ℕ}
/-- 选取ϱ满足Lift -/
theorem exliftA {c:ℕ → ℕ} (hc:WittMod p c) {K:Type} [Field K] [CharP K p] [Infinite K] {E:Type} [Ring E]
    [Algebra K E] (D:ℕ) {t:ProjH (elimInrDep dep) →₀ E} (ht:SmBd p K t)
    (hCutEqMin: ∀ I (β:inrE dep), p^(D+β.1.2+1) ≤ domDeg p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (dep23 p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hvalAux⟩ := ht.inj3
  obtain ⟨n, M, h, hM, hval'⟩ := ProdEqOneDep.rangeE hc ht hCutEqMin hf hT hcoeff hvalAux
  obtain ⟨M', ν, g⟩ := h.exSubalgCarrier hc
  exact ⟨_, _, ProdEqOneDep.liftGt3 hc h g hM hval'⟩
end APF.PPM.WCP
end
end

/- P.M91836 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 选取π满足DepSurjDep -/
theorem liftE5 (p:ℕ) [Fact p.Prime] {ι:Type} [Fintype ι] [DecidableEq ι] (dep:ι → ℕ) (K:Type) [Field K]
    [CharP K p] [Infinite K]: ∃ π e, DepSurjDep p dep K π e ∧ ∀ (E:Type) [Ring E] [Algebra K E] (D:ℕ)
      (t:ProjH (elimInrDep dep) →₀ E), SmBd p K t → (∀ I (β:inrE dep), p^(D+β.1.2+1) ≤ domDeg p I β → t I = 0) →
      ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exPowInt (p := p)
  obtain ⟨π, hπ⟩ := exDep (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht hCutEqMin => exliftA hc D ht hCutEqMin⟩
end APF.PPM.WCP
end
end

/- P.M81211 -/
section
noncomputable section
namespace APF.PPM.WCP.SigDep
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι κ:Type} {dep:ι → ℕ} {natural37:κ → ℕ} {K:Type} [CommRing K]
/-- 组合inrE数据得到elimInrDep2 -/
def elimInrDep2 (φ:κ → ι) (h: ∀ k, natural37 k = dep (φ k)) (v:inrE natural37):inrE dep :=
  ⟨(φ v.1.1, v.1.2), h v.1.1 ▸ v.2⟩
variable {φ:κ → ι} (h: ∀ k, natural37 k = dep (φ k))
omit [Fact p.Prime] in
/-- 按定义，把ev化为重标号 -/
theorem evalEqRename:ev K natural37 (fun k => aevalId p dep K (φ k)) = rename (elimInrDep2 φ h) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  have hvAux:v.1.2 < dep (φ v.1.1) := h v.1.1 ▸ v.2
  rw [depEqCoeff, rename_X, aevalId, WittVector.coeff_mk, dite_eq_left hvAux]
  rfl
/-- 分类，把维特映射化为aevalId -/
theorem wittEqEval (k:κ) :
    WittVector.map (rename (elimInrDep2 φ h):psIdl K natural37 →ₐ[K] psIdl K dep).toRingHom (aevalId p natural37 K k) = aevalId p dep K (φ k) := by
  ext1 j
  rw [WittVector.map_coeff, aevalId, aevalId, WittVector.coeff_mk, WittVector.coeff_mk]
  by_cases hj:j < natural37 k
  · rw [dite_eq_left hj, dite_eq_left (h k ▸ hj)]
    exact rename_X _ _
  · rw [dite_eq_right hj, dite_eq_right (h k ▸ hj), map_zero]
omit [Fact p.Prime] in
/-- 对a归纳证映射后idlEqP不变 -/
theorem finsupp5 (ω:ι → ℝ) (a:ProjH natural37) :
    idlEqP p ω (Finsupp.mapDomain (elimInrDep2 φ h) a) = idlEqP p (fun k => ω (φ k)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [Finsupp.mapDomain_add, idlEqP, idlEqP, map_add, map_add]; exact congrArg₂ _ ha hb
  | single v c =>
    rw [Finsupp.mapDomain_single, idlEqP, idlEqP, Finsupp.weight_single, Finsupp.weight_single]
    simp only [elimInrDep2, natBd, h]
omit [Fact p.Prime] in
/-- 改写证重标号属于smDep -/
theorem renameSmDep {ω:ι → ℝ} {γ:ℝ} {Q:psIdl K natural37} (hQ:Q ∈ smDep p natural37 K (fun k => ω (φ k)) γ) :
    rename (elimInrDep2 φ h) Q ∈ smDep p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show idlEqP p ω _ ≤ γ
  rw [finsupp5]
  exact hQ (mem_support_iff.2 hb)
variable {ω:ι → ℝ} {γ γ':ℝ} {Q:psIdl K dep}
omit [Fact p.Prime] in
/-- 将idlEqP化为积 -/
theorem finsuppEqMul (v:inrE dep) (k:ℕ):idlEqP p ω (Finsupp.single v k) = k*(ω v.1.1*natBd p v) := by
  rw [idlEqP, Finsupp.weight_single, nsmul_eq_mul]
omit [Fact (Nat.Prime p)] in
/-- X v^k:psIdl K dep属于smDep2 -/
theorem depDep2 (v:inrE dep) (k:ℕ):(X v^k:psIdl K dep) ∈ smDep2 p dep K ω (k*(ω v.1.1*natBd p v)) := by
  classical
  rw [depIffSupp2, X_pow_eq_monomial]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqMul]
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep p dep K ω γ -/
theorem qDep (hQ:Q ∈ smDep2 p dep K ω γ):Q ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => (depIffSupp2.1 hQ a ha).le
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep3 p dep K ω γ -/
theorem qDep5 (hQ:Q ∈ smDep2 p dep K ω γ):Q ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => (depIffSupp2.1 hQ a ha).ge
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep7 p dep K ω γ' -/
theorem qDep2 (hQ:Q ∈ smDep3 p dep K ω γ) (hγ:γ' < γ):Q ∈ smDep7 p dep K ω γ' :=
  depIffSupp5.2 fun a ha => hγ.trans_le (depIffSupp3.1 hQ a ha)
omit [Fact (Nat.Prime p)] in
/-- 推出Q∈smDep6 p dep K ω γ' -/
theorem qDep3 (hQ:Q ∈ smDep p dep K ω γ) (hγ:γ < γ'):Q ∈ smDep6 p dep K ω γ' :=
  depIffSupp4.2 fun a ha => (depIffSupp.1 hQ a ha).trans_lt hγ
/-- 化简得Q*R∈smDep7 p dep K ω γ -/
theorem mulSmDep (hω: ∀ l, 0 ≤ ω l) (hQ:Q ∈ smDep7 p dep K ω γ) (R:psIdl K dep):Q*R ∈ smDep7 p dep K ω γ := by
  simpa using mulDep6 hQ (depIffSupp3.2 fun a _ => degNonneg hω a:R ∈ smDep3 p dep K ω 0)
/-- 改写得X v^k∣A -/
theorem powDvdA2 {σ:Type} {A:MvPolynomial σ K} {v:σ} {k:ℕ} (hA: ∀ a ∈ A.support, k ≤ a v) :
    X v^k ∣ A := by
  rw [A.as_sum, X_pow_eq_monomial]
  refine Finset.dvd_sum fun a ha => monomial_dvd_monomial.2 ⟨Or.inr ?_, one_dvd _⟩
  exact Finsupp.single_le_iff.2 (hA a ha)
/-- 分类得0≤valLtOne2 T l -/
theorem valNonneg21 [DecidableEq ι] (T:Finset ι) (l:ι):0 ≤ valLtOne2 T l := by
  unfold valLtOne2; split_ifs <;> norm_num
/-- 逐点证valLtOne2为一 -/
theorem univEqOne [Fintype ι] [DecidableEq ι]:valLtOne2 (Finset.univ:Finset ι) = 1 := by
  funext l; simp [valLtOne2]
variable [DecidableEq ι] {n:ℕ} {T:Finset ι}
omit [Fact p.Prime] in
/-- 子空间界中F单调 -/
theorem monotoneDep:Monotone (dep4 p dep K n T).F := WVD.monotoneMvP _
omit [Fact p.Prime] in
/-- 代数映射属于F -/
theorem algDep (c:K):algebraMap K (psIdl K dep) c ∈ (dep4 p dep K n T).F 0 := WVD.mvPMem _ c
/-- 由单调性证Q属于smDep -/
theorem qDep4 (hn: ∀ l, dep l ≤ n) {x:ℤ} (hQ:Q ∈ (dep4 p dep K n T).F x) :
    Q ∈ smDep p dep K (valLtOne2 T) (x*p/(p:ℝ)^n) := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 hQ a ha
  rw [WVD.finsupp2] at h1
  have h2:((Finsupp.weight (dep3 p n T) a:ℕ):ℝ) ≤ x := by exact_mod_cast h1
  rw [le_div_iff₀ (by positivity), ← finsuppEqPow hn]
  gcongr
variable [Fintype ι] [Fintype κ] [DecidableEq κ] {m:ℕ}
omit [Fact (Nat.Prime p)] in
/-- 将idlEqP化为积 -/
theorem sum14 (a:ProjH fun _:κ => m+1) :
    idlEqP p 1 a = (∑ l, domDeg p a l:ℕ)*p/(p:ℝ)^(m+1) := by
  rw [depE, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
  simp
/-- 由单调性证ev属于smDep -/
theorem depMemDep (hn: ∀ l, dep l ≤ m+1) {c:ℕ} {z:Pt p κ (psIdl K dep)}
    (hz: ∀ l, WVD.AnalyticAtH (dep4 p dep K (m+1) Finset.univ) c m (z l)) {A:psIdl K fun _:κ => m+1}
    (hA:A ∈ smDep p _ K 1 γ):ev K _ z A ∈ smDep p dep K 1 (c*γ) := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  have h1 := depMem7 (Q := A) (dep4 p dep K (m+1) Finset.univ) monotoneDep algDep (z := z)
    (g := fun _ => (c:ℤ)) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊c*γ*(p:ℝ)^(m+1)/p⌋) fun a ha => by
      have h2 := depIffSupp.1 hA a ha
      rw [sum14, div_le_iff₀ (by positivity)] at h2
      rw [Int.le_floor, le_div_iff₀ hp, ← Finset.mul_sum]
      push_cast at h2 ⊢
      rw [mul_assoc, mul_assoc]
      gcongr
  have h3 := qDep4 hn h1
  rw [univEqOne] at h3
  refine depIffSupp.2 fun a ha => (depIffSupp.1 h3 a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _
end APF.PPM.WCP.SigDep
end
end

/- P.M93719 -/
section
noncomputable section
namespace ExpBd
open MvPolynomial
section
variable (p:ℕ)
/-- 按条件分段定义ar79 -/
private def ar79 (b:Fin 2):Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p^x.2 else 0
/-- 用幂律证w加权齐次 -/
private theorem isWtRange {σ:Type*} (w:σ → ℕ) (f:ℕ → MvPolynomial σ ℤ)
    (e n:ℕ) (s:Finset ℕ) (hs: ∀ i ∈ s, i ≤ n)
    (hf: ∀ i ∈ s, IsWeightedHomogeneous w (f i) (e*p^i)) :
    IsWeightedHomogeneous w (∑ i ∈ s, C ((p:ℤ)^i)*f i^p^(n-i)) (e*p^n) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  convert (isWeightedHomogeneous_C w ((p:ℤ)^i)).mul ((hf i hi).pow (p^(n-i))) using 1
  rw [smul_eq_mul, zero_add, mul_left_comm, ← pow_add, Nat.sub_add_cancel (hs i hi)]
/-- 分类证ar79加权齐次 -/
private theorem isWtEqPow (b c:Fin 2) (n:ℕ) :
    IsWeightedHomogeneous (ar79 p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0)*p^n) := by
  have h := isWtRange p (ar79 p b) (fun i => X (c, i))
    (if c = b then 1 else 0) n (Finset.range (n+1))
    (fun i hi => Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) fun i _ => by
      convert isWeightedHomogeneous_X ℤ (ar79 p b) (c, i) using 1
      split_ifs <;> simp [ar79, *]
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow]
/-- 对n归纳证ar79加权齐次 -/
private theorem isWtVec3 [Fact p.Prime] (b:Fin 2) (n:ℕ) :
    IsWeightedHomogeneous (ar79 p b) (WittVector.wittMul p n) (p^n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hprop:bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0*X 1:MvPolynomial _ ℤ) :=
    wittStructureInt_prop p _ n
  have hsum:bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n+1), C ((p:ℤ)^i)*WittVector.wittMul p i^p^(n-i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  rw [hsum, map_mul, bind₁_X_right, bind₁_X_right, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    pow_one] at hprop
  have hprodA:IsWeightedHomogeneous (ar79 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n)*rename (Prod.mk 1) (wittPolynomial p ℤ n))
      (p^n) := by
    convert (isWtEqPow p b 0 n).mul
      (isWtEqPow p b 1 n) using 1
    fin_cases b <;> simp
  have hlowAux := isWtRange p (ar79 p b) (WittVector.wittMul p) 1 n
    (Finset.range n) (fun i hi => (Finset.mem_range.mp hi).le)
    fun i hi => by simpa using ih i (Finset.mem_range.mp hi)
  rw [one_mul] at hlowAux
  have htop:IsWeightedHomogeneous (ar79 p b)
      (C ((p:ℤ)^n)*WittVector.wittMul p n) (p^n) := by
    rw [← mem_weightedHomogeneousSubmodule] at hprodA hlowAux ⊢
    rw [eq_sub_of_add_eq' hprop]
    exact Submodule.sub_mem _ hprodA hlowAux
  intro m hm
  apply htop
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)) hm
end
/-- 反证得a (b,i)=0 -/
theorem valEqZero715 (p:ℕ) [Fact p.Prime] (j:ℕ) {a:Fin 2 × ℕ →₀ ℕ}
    (ha:a ∈ (WittVector.wittMul p j).support) (b:Fin 2) :
    (∑ i ∈ Finset.range (j+1), a (b, i)*p^i = p^j) ∧ ∀ i, j < i → a (b, i) = 0 := by
  have hsupp: ∀ x, a x ≠ 0 → x.2 < j+1 := fun x hx => by
    have hvAux:x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars_iff_mem_support x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    exact Finset.mem_range.mp
      (Finset.mem_product.mp (wittStructureInt_vars p (X 0*X 1) j hvAux)).2
  refine ⟨?_, fun i hi => by_contra fun h => by have := hsupp (b, i) h; omega⟩
  have hsub:a.support ⊆ Finset.univ ×ˢ Finset.range (j+1) := fun x hx =>
    Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
  rw [← isWtVec3 p b j (mem_support_iff.mp ha), Finsupp.weight_apply,
    Finsupp.sum_of_support_subset a hsub (fun x c => c • ar79 p b x) fun _ _ => zero_smul _ _,
    Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  fin_cases b <;> simp [ar79]
end ExpBd
end
end

/- P.M72643 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
variable {φ O:Type} [CommRing O]
/-- 用上确界定义smMvP9 -/
def smMvP9 (u:φ → ℕ) (g:ℕ) (Z:Submodule O (MvPolynomial φ (Polynomial O))) (y:ℕ) :
    Submodule O (MvPolynomial φ (Polynomial O)) :=
  ⨆ (β:φ →₀ ℕ) (e:ℕ) (_:weight u β+e*g ≤ y), Submodule.span O {monomial β 1}*Z^e
variable (u:φ → ℕ) (g:ℕ) (Z:Submodule O (MvPolynomial φ (Polynomial O)))
/-- 用smMvP9控制积 -/
private theorem smBd52 {β:φ →₀ ℕ} {e y:ℕ} (h:weight u β+e*g ≤ y) :
    Submodule.span O {monomial β 1}*Z^e ≤ smMvP9 u g Z y :=
  le_iSup₂_of_le (f := fun (β:φ →₀ ℕ) (e:ℕ) =>
    ⨆ (_:weight u β+e*g ≤ y), Submodule.span O {monomial β 1}*Z^e) β e (le_iSup_of_le h le_rfl)
/-- 推出smMvP9 u g Z y≤M -/
private theorem mBd17 {M:Submodule O (MvPolynomial φ (Polynomial O))} {y:ℕ}
    (h: ∀ (β:φ →₀ ℕ) (e:ℕ), weight u β+e*g ≤ y → Submodule.span O {monomial β 1}*Z^e ≤ M) :
    smMvP9 u g Z y ≤ M :=
  iSup₂_le fun β e => iSup_le (h β e)
/-- 化简证单项式属于smMvP9 -/
private theorem monomialMem4 {β:φ →₀ ℕ} {y:ℕ} (h:weight u β ≤ y) :
    (monomial β 1:MvPolynomial φ (Polynomial O)) ∈ smMvP9 u g Z y :=
  smBd52 u g Z (e := 0) (by simpa using h)
    (by rw [pow_zero, mul_one]; exact Submodule.mem_span_singleton_self _)
/-- 化简证明mvPMem27 -/
private theorem mvPMem27:(1:MvPolynomial φ (Polynomial O)) ∈ smMvP9 u g Z 0 :=
  monomialMem4 u g Z (β := 0) (by simp)
/-- 比较smMvP9在y和y'处 -/
theorem mBdLe {y y':ℕ} (h:y ≤ y'):smMvP9 u g Z y ≤ smMvP9 u g Z y' :=
  mBd17 u g Z fun _ _ hβ => smBd52 u g Z (hβ.trans h)
/-- 用smMvP9控制积 -/
theorem mulLeAdd15 (y y':ℕ) :
    smMvP9 u g Z y*smMvP9 u g Z y' ≤ smMvP9 u g Z (y+y') := by
  simp only [smMvP9, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup₂_le fun β' e' => iSup_le fun h' => iSup₂_le fun β e => iSup_le fun h => ?_
  have hm:(monomial (β+β') 1:MvPolynomial φ (Polynomial O)) = monomial β 1*monomial β' 1 := by
    rw [monomial_mul_monomial, one_mul]
  calc Submodule.span O {monomial β 1}*Z^e*(Submodule.span O {monomial β' 1}*Z^e')
      = Submodule.span O {monomial (β+β') 1}*Z^(e+e') := by
        rw [hm, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span, pow_add]; ring
    _ ≤ _ := smBd52 u g Z (by rw [map_add, add_mul]; omega)
/-- 化简得Z≤smMvP9 u g Z g -/
theorem zBd3:Z ≤ smMvP9 u g Z g := by
  have h := smBd52 u g Z (β := 0) (e := 1) (y := g) (by simp)
  rwa [← one_def, ← Submodule.one_eq_span, one_mul, pow_one] at h
/-- 改写证映射属于smMvP9 -/
theorem mvPMem18 {p:MvPolynomial φ O} {y:ℕ} (hp: ∀ β ∈ p.support, weight u β ≤ y) :
    MvPolynomial.map Polynomial.C p ∈ smMvP9 u g Z y := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  rw [map_monomial, show (monomial β (Polynomial.C (p.coeff β)):MvPolynomial φ (Polynomial O)) =
      p.coeff β • monomial β 1 by rw [smul_monomial, Polynomial.smul_eq_C_mul, mul_one]]
  exact Submodule.smul_mem _ _ (monomialMem4 u g Z (hp β hβ))
/-- 用并控制积 -/
private theorem restrictBd2 (I:Ideal (MvPolynomial φ (Polynomial O))) (y y':ℕ) :
    (I.restrictScalars O ⊔ smMvP9 u g Z y)*smMvP9 u g Z y' ≤
      I.restrictScalars O ⊔ smMvP9 u g Z (y+y') := by
  rw [Submodule.sup_mul]
  exact sup_le_sup (Submodule.mul_le.2 fun _ hm _ _ => I.mul_mem_right _ hm) (mulLeAdd15 u g Z y y')
/-- 对k归纳得W^k≤smMvP9 u g Z (k*g) -/
private theorem powLeMul42 {W:Submodule O (MvPolynomial φ (Polynomial O))}
    (hW:W ≤ smMvP9 u g Z g) (k:ℕ):W^k ≤ smMvP9 u g Z (k*g) := by
  induction k with
  | zero => simpa [Submodule.one_le] using mvPMem27 u g Z
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (mul_le_mul' ih hW).trans (mulLeAdd15 u g Z _ _)
/-- 由induction_on推得prodSum10 -/
private theorem prodSum10 {ι A:Type*} [CommSemiring A] [Algebra O A] (M:Submodule O A)
    (t:Finset ι) (x:ι → A) (k:ι → ℕ) (hx: ∀ i ∈ t, x i ∈ M) :
    ∏ i ∈ t, x i^k i ∈ M ^ ∑ i ∈ t, k i := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Submodule.one_le.mp (le_refl (1:Submodule O A))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hx i (Finset.mem_insert_self i t)) _)
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))
/-- 将单项式展开为连乘 -/
private theorem monomialEqProd [Fintype φ] (k:φ →₀ ℕ) :
    (monomial k 1:MvPolynomial φ (Polynomial O)) = ∏ v, X v^k v := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
/-- 化简得weight u β=∑v,β v*u v -/
private theorem finsuppEqInl [Fintype φ] (β:φ →₀ ℕ):weight u β = ∑ v, β v*u v := by
  rw [weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [smul_eq_mul]
/-- 逐项时用并控制积 -/
private theorem smLeScalars4 [Fintype φ] (a:φ → ℕ) (s:ℕ)
    (I:Ideal (MvPolynomial φ (Polynomial O))) (hg:0 < g) (ha: ∀ v, a v*u v = g)
    (hs:(Submodule.span O (Set.range fun v => (X v^a v:MvPolynomial φ (Polynomial O))) ⊔ Z)^(s+1) ≤
      I.restrictScalars O ⊔ smMvP9 u g Z ((s+1)*g-1))
    {β:φ →₀ ℕ} {e:ℕ} (hy:s*g + ∑ v, (a v-1)*u v < weight u β+e*g) :
    Submodule.span O {monomial β 1}*Z^e ≤
      I.restrictScalars O ⊔ smMvP9 u g Z (weight u β+e*g-1) := by
  classical
  set W := Submodule.span O (Set.range fun v => (X v^a v:MvPolynomial φ (Polynomial O))) ⊔ Z with hW
  have hBEqLtLtLe: ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h => by
    have := ha v
    rw [h, zero_mul] at this
    omega
  set q:φ → ℕ := fun v => β v/a v with hq
  set β₀:φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => β v % a v with hβ₀
  have hWeight_4: ∀ v, β₀ v = β v % a v := fun v => rfl
  have hw:weight u β = weight u β₀+(∑ v, q v)*g := by
    rw [finsuppEqInl, finsuppEqInl, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hWeight_4, ← ha v]
    conv_lhs => rw [← Nat.mod_add_div (β v) (a v)]
    ring
  have hw₀:weight u β₀ ≤ ∑ v, (a v-1)*u v := by
    rw [finsuppEqInl]
    refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ ?_
    rw [hWeight_4]
    have := Nat.mod_lt (β v) (hBEqLtLtLe v)
    omega
  have hmono:(monomial β 1:MvPolynomial φ (Polynomial O)) =
      monomial β₀ 1 * ∏ v, (X v^a v)^q v := by
    rw [monomialEqProd, monomialEqProd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, ← pow_add, hWeight_4, Nat.mod_add_div]
  set c := ∑ v, q v+e with hc
  have hcs:s+1 ≤ c := by
    have h1:c*g = (∑ v, q v)*g+e*g := add_mul _ _ _
    have h2:s*g < c*g := by rw [hw] at hy; omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hOverEqAr:W ≤ smMvP9 u g Z g := by
    refine sup_le ((Submodule.span_le).2 ?_) (zBd3 u g Z)
    rintro _ ⟨v, rfl⟩
    show X v^a v ∈ smMvP9 u g Z g
    rw [X_pow_eq_monomial]
    exact monomialMem4 u g Z (β := Finsupp.single v (a v)) (by simp [weight_apply, ha v])
  have hP:(∏ v, (X v^a v)^q v:MvPolynomial φ (Polynomial O)) ∈ W ^ ∑ v, q v :=
    prodSum10 W _ _ _ fun v _ => Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
  have hSmBd5:Submodule.span O {(monomial β₀ 1:MvPolynomial φ (Polynomial O))} ≤
      smMvP9 u g Z (weight u β₀) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (monomialMem4 u g Z le_rfl)
  have harith:weight u β₀+((s+1)*g-1+(c-(s+1))*g) ≤ weight u β+e*g-1 := by
    have h1:(s+1)*g+(c-(s+1))*g = (∑ v, q v)*g+e*g := by
      rw [← add_mul, Nat.add_sub_cancel' hcs, hc, add_mul]
    have h2:g ≤ (s+1)*g := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    rw [hw]
    omega
  calc Submodule.span O {monomial β 1}*Z^e
      ≤ Submodule.span O {monomial β₀ 1}*W^(∑ v, q v)*W^e := by
        rw [hmono, ← Set.singleton_mul_singleton, ← Submodule.span_mul_span]
        exact mul_le_mul' (mul_le_mul' le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 hP))
          (pow_le_pow_left' le_sup_right e)
    _ = Submodule.span O {monomial β₀ 1}*(W^(s+1)*W^(c-(s+1))) := by
        rw [mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' hcs]
    _ ≤ smMvP9 u g Z (weight u β₀)*(I.restrictScalars O ⊔
          smMvP9 u g Z ((s+1)*g-1+(c-(s+1))*g)) :=
        mul_le_mul' hSmBd5 ((mul_le_mul' hs (powLeMul42 u g Z hOverEqAr _)).trans
          (restrictBd2 u g Z I _ _))
    _ ≤ I.restrictScalars O ⊔ smMvP9 u g Z (weight u β+e*g-1) := by
        rw [mul_comm]
        exact (restrictBd2 u g Z I _ _).trans
          (sup_le_sup_left (mBdLe u g Z (by omega)) _)
/-- 用和式控制smMvP9 -/
private theorem restrictBd [Fintype φ] (a:φ → ℕ) (s:ℕ)
    (I:Ideal (MvPolynomial φ (Polynomial O))) (hg:0 < g) (ha: ∀ v, a v*u v = g)
    (hs:(Submodule.span O (Set.range fun v => (X v^a v:MvPolynomial φ (Polynomial O))) ⊔ Z)^(s+1) ≤
      I.restrictScalars O ⊔ smMvP9 u g Z ((s+1)*g-1)) (y:ℕ) :
    smMvP9 u g Z y ≤
      I.restrictScalars O ⊔ smMvP9 u g Z (s*g + ∑ v, (a v-1)*u v) := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hy:y ≤ s*g + ∑ v, (a v-1)*u v
    · exact (mBdLe u g Z hy).trans le_sup_right
    · have hy1:smMvP9 u g Z y ≤ I.restrictScalars O ⊔ smMvP9 u g Z (y-1) := by
        refine mBd17 u g Z fun β e h => ?_
        rcases h.lt_or_eq with h | h
        · exact (smBd52 u g Z (Nat.le_sub_one_of_lt h)).trans le_sup_right
        · have := smLeScalars4 u g Z a s I hg ha hs (β := β) (e := e) (by omega)
          rwa [h] at this
      exact hy1.trans (sup_le le_sup_left (ih (y-1) (by omega)))
/-- 选取y使r∈smMvP9 u g Z y -/
private theorem rMem4
    (hz: ∃ y, (C Polynomial.X:MvPolynomial φ (Polynomial O)) ∈ smMvP9 u g Z y)
    (r:MvPolynomial φ (Polynomial O)): ∃ y, r ∈ smMvP9 u g Z y := by
  have haddAux: ∀ {r r':MvPolynomial φ (Polynomial O)}, (∃ y, r ∈ smMvP9 u g Z y) →
      (∃ y, r' ∈ smMvP9 u g Z y) → ∃ y, r+r' ∈ smMvP9 u g Z y :=
    fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y+y', add_mem (mBdLe u g Z (Nat.le_add_right y y') hy)
      (mBdLe u g Z (Nat.le_add_left y' y) hy')⟩
  have hmul: ∀ {r r':MvPolynomial φ (Polynomial O)}, (∃ y, r ∈ smMvP9 u g Z y) →
      (∃ y, r' ∈ smMvP9 u g Z y) → ∃ y, r*r' ∈ smMvP9 u g Z y :=
    fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y+y', mulLeAdd15 u g Z y y' (Submodule.mul_mem_mul hy hy')⟩
  induction r using MvPolynomial.induction_on with
  | C f =>
    induction f using Polynomial.induction_on with
    | C c =>
      refine ⟨0, ?_⟩
      rw [show (C (Polynomial.C c):MvPolynomial φ (Polynomial O)) = c • 1 by
        rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]]
      exact Submodule.smul_mem _ _ (mvPMem27 u g Z)
    | add f f' hf hf' => rw [C_add]; exact haddAux hf hf'
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, C_mul]
      exact hmul ih hz
  | add r r' hr hr' => exact haddAux hr hr'
  | mul_X r v hr =>
    refine hmul hr ⟨u v, ?_⟩
    exact monomialMem4 u g Z (β := Finsupp.single v 1) (by simp [weight_apply])
/-- 用幂控制smMvP9 -/
private theorem smBd61 [Fintype φ] (hu: ∀ v, 0 < u v) (hg:0 < g) (y:ℕ) :
    smMvP9 u g Z y ≤
      (Submodule.span O (insert 1 (Set.range X)) ⊔ Z:Submodule O (MvPolynomial φ (Polynomial O)))^y := by
  classical
  set V := (Submodule.span O (insert 1 (Set.range X)) ⊔ Z:Submodule O (MvPolynomial φ (Polynomial O)))
  have h1:(1:Submodule O (MvPolynomial φ (Polynomial O))) ≤ V :=
    Submodule.one_le.mpr (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert _ _)))
  refine mBd17 u g Z fun β e h => ?_
  have hX:(monomial β 1:MvPolynomial φ (Polynomial O)) ∈ V ^ ∑ v, β v := by
    rw [monomialEqProd]
    exact prodSum10 V _ _ _ fun v _ =>
      Submodule.mem_sup_left (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨v, rfl⟩))
  have hdegAux: ∑ v, β v+e ≤ y := by
    have h2: ∑ v, β v ≤ weight u β := by
      rw [finsuppEqInl]
      exact Finset.sum_le_sum fun v _ => Nat.le_mul_of_pos_right _ (hu v)
    have h3:e ≤ e*g := Nat.le_mul_of_pos_right _ hg
    omega
  calc Submodule.span O {monomial β 1}*Z^e ≤ V^(∑ v, β v)*V^e :=
        mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 hX) (pow_le_pow_left' le_sup_right e)
    _ = V^(∑ v, β v+e) := (pow_add _ _ _).symm
    _ ≤ V^y := pow_le_pow_right' h1 hdegAux
/-- 选取p满足各项条件 -/
theorem monicI [Fintype φ] (a:φ → ℕ) (s:ℕ)
    (I:Ideal (MvPolynomial φ (Polynomial O))) (hg:0 < g) (ha: ∀ v, a v*u v = g) (hZImpl:Z.FG)
    (hs:(Submodule.span O (Set.range fun v => (X v^a v:MvPolynomial φ (Polynomial O))) ⊔ Z)^(s+1) ≤
      I.restrictScalars O ⊔ smMvP9 u g Z ((s+1)*g-1))
    (hz: ∃ y, (C Polynomial.X:MvPolynomial φ (Polynomial O)) ∈ smMvP9 u g Z y) :
    ∃ p:Polynomial O, p.Monic ∧ (C p:MvPolynomial φ (Polynomial O)) ∈ I := by
  classical
  have hu: ∀ v, 0 < u v := fun v => Nat.pos_of_ne_zero fun h => by
    have := ha v
    rw [h, mul_zero] at this
    omega
  set N := s*g + ∑ v, (a v-1)*u v
  set V := (Submodule.span O (insert 1 (Set.range X)) ⊔ Z:Submodule O (MvPolynomial φ (Polynomial O)))
  have hV:(V^N).FG := ((Submodule.fg_span ((Set.finite_range _).insert 1)).sup hZImpl).pow N
  have htop:(V^N).map (Ideal.Quotient.mkₐ O I).toLinearMap = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective O I x
    obtain ⟨y, hy⟩ := rMem4 u g Z hz r
    obtain ⟨i, hi, f, hf, rfl⟩ := Submodule.mem_sup.1 (restrictBd u g Z a s I hg ha hs y hy)
    refine ⟨f, smBd61 u g Z hu hg N hf, ?_⟩
    have hi':Ideal.Quotient.mk I i = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hi
    simp [Ideal.Quotient.mkₐ_eq_mk, hi']
  have:Module.Finite O (MvPolynomial φ (Polynomial O) ⧸ I) := ⟨htop ▸ hV.map _⟩
  obtain ⟨p, hpmAux, hp⟩ := IsIntegral.of_finite O (Ideal.Quotient.mkₐ O I (C Polynomial.X))
  refine ⟨p, hpmAux, ?_⟩
  have hAdd11:Polynomial.aeval (C Polynomial.X:MvPolynomial φ (Polynomial O)) p = C p := by
    change Polynomial.aeval (algebraMap (Polynomial O) (MvPolynomial φ (Polynomial O)) Polynomial.X) p =
      algebraMap (Polynomial O) (MvPolynomial φ (Polynomial O)) p
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_X_left_apply]
  rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, hAdd11, Ideal.Quotient.mkₐ_eq_mk] at hp
  exact Ideal.Quotient.eq_zero_iff_mem.1 hp
end Arithmetic.WittVan
end
end

/- P.M20280 -/
section
open MvPolynomial Finsupp Submodule Module
noncomputable section
namespace Arithmetic.WittVan
section ContainsSpecialLinearTopCondition
variable {L A:Type*} [Field L] [CommRing A] [Algebra L A]
/-- 归纳时用并控制(X ⊔ Y)的幂 -/
private lemma powBoundInProof_291P74 (X Y:Submodule L A) (n:ℕ) :
    (X ⊔ Y)^(n+1) ≤ X*(X ⊔ Y)^n ⊔ Y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (X ⊔ Y)^(n+1+1) = X*(X ⊔ Y)^(n+1) ⊔ Y*(X ⊔ Y)^(n+1) := by
          rw [pow_succ' _ (n+1), Submodule.sup_mul]
      _ ≤ X*(X ⊔ Y)^(n+1) ⊔ (X*(Y*(X ⊔ Y)^n) ⊔ Y^(n+1+1)) := by
          refine sup_le_sup_left ?_ _
          calc Y*(X ⊔ Y)^(n+1) ≤ Y*(X*(X ⊔ Y)^n ⊔ Y^(n+1)) := mul_le_mul' le_rfl ih
            _ = X*(Y*(X ⊔ Y)^n) ⊔ Y^(n+1+1) := by
              rw [Submodule.mul_sup, pow_succ' Y (n+1), mul_left_comm]
      _ ≤ X*(X ⊔ Y)^(n+1) ⊔ Y^(n+1+1) := by
          refine sup_le le_sup_left (sup_le (le_sup_of_le_left ?_) le_sup_right)
          rw [pow_succ' _ n]
          exact mul_le_mul' le_rfl (mul_le_mul' le_sup_right le_rfl)
/-- 归纳得(1⊔W)^n≤⨆ j≤n,W^j -/
private lemma powBd563 (W:Submodule L A) (n:ℕ):(1 ⊔ W)^n ≤ ⨆ j ≤ n, W^j := by
  induction n with
  | zero => exact le_iSup₂_of_le 0 le_rfl (by rw [pow_zero, pow_zero])
  | succ n ih =>
    rw [pow_succ, Submodule.mul_sup, mul_one]
    refine sup_le (ih.trans (iSup₂_mono' fun j hj => ⟨j, hj.trans n.le_succ, le_rfl⟩)) ?_
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun j => ?_
    rw [Submodule.iSup_mul]
    refine iSup_le fun hj => le_iSup₂_of_le (j+1) (by omega) ?_
    rw [pow_succ]
/-- 分情形时用上确界控制W的幂 -/
private lemma powBd781 {W W':Submodule L A} (h':W' ≤ W) (s:ℕ)
    (h:(1 ⊔ W)^(s+1) ≤ (1 ⊔ W')*(1 ⊔ W)^s) :
    W^(s+1) ≤ W'*W^s ⊔ ⨆ j ≤ s, W^j := by
  refine (pow_le_pow_left' le_sup_right _).trans (h.trans ?_)
  rw [Submodule.sup_mul, one_mul]
  refine sup_le ((powBd563 W s).trans le_sup_right) ((mul_le_mul' le_rfl (powBd563 W s)).trans ?_)
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hj => ?_
  rcases hj.lt_or_eq with hj | rfl
  · refine le_sup_of_le_right (le_iSup₂_of_le (j+1) hj ?_)
    rw [pow_succ']
    exact mul_le_mul' h' le_rfl
  · exact le_sup_left
/-- 对j归纳得E^(a+j)≤E₁^j*E^a -/
private lemma powBd840 {E E₁:Submodule L A} (a:ℕ) (h:E^(a+1) ≤ E₁*E^a) (j:ℕ) :
    E^(a+j) ≤ E₁^j*E^a := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc E^(a+(j+1)) = E^(a+j)*E := by rw [← add_assoc, pow_succ]
      _ ≤ E₁^j*E^a*E := mul_le_mul' ih le_rfl
      _ = E₁^j*E^(a+1) := by rw [mul_assoc, pow_succ]
      _ ≤ E₁^j*(E₁*E^a) := mul_le_mul' le_rfl h
      _ = E₁^(j+1)*E^a := by rw [pow_succ, mul_assoc]
/-- 用幂律得E^(a+b+1)≤E₂*E^(a+b) -/
private lemma powBd544 {E E₁ E₂:Submodule L A} (h₁:E₁ ≤ E) (a b:ℕ)
    (ha:E^(a+1) ≤ E₁*E^a) (hb:E₁^(b+1) ≤ E₂*E₁^b) :
    E^(a+b+1) ≤ E₂*E^(a+b) :=
  calc E^(a+b+1) = E^(a+(b+1)) := by rw [add_assoc]
    _ ≤ E₁^(b+1)*E^a := powBd840           a ha (b+1)
    _ ≤ E₂*E₁^b*E^a := mul_le_mul' hb le_rfl
    _ ≤ E₂*E^b*E^a := mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h₁ b)) le_rfl
    _ = E₂*E^(a+b) := by rw [mul_assoc, ← pow_add, add_comm b]
end ContainsSpecialLinearTopCondition
section MvPolynomialAlgebraicIndependent
variable {σ L A:Type*} [Field L] [CommRing A] [Algebra L A]
/-- 用幂律，把幂化为积 -/
private lemma prodEqToMultiset {M:Type*} [CommMonoid M] (d:σ →₀ ℕ) (f:σ → M) :
    (d.prod fun i k => f i^k) = ((toMultiset d).map f).prod := by
  simp [toMultiset_map, prod_toMultiset, prod_mapDomain_index, pow_add]
/-- 归纳证积属于W^Multiset.card S -/
private lemma prodMultiset2 {W:Submodule L A} {v:σ → A} (hvAux: ∀ i, v i ∈ W) (S:Multiset σ) :
    (S.map v).prod ∈ W^Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    exact one_le.mp le_rfl
  | cons i S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_mem_mul (hvAux i) ih
/-- 对S归纳证差属于积 -/
private lemma prodMultiset {W W₁:Submodule L A} {v:σ → A} {ξ:σ → L} {u:A} (hu:u ∈ W)
    (hvAux: ∀ i, v i ∈ W) (hv₁: ∀ i, v i-ξ i • u ∈ W₁) (S:Multiset σ) :
    (S.map v).prod-(S.map ξ).prod • u^Multiset.card S ∈ W₁*W^(Multiset.card S-1) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons i S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_sub_cancel]
    have key:v i*(S.map v).prod-(ξ i*(S.map ξ).prod) • u^(Multiset.card S+1) =
        v i*((S.map v).prod-(S.map ξ).prod • u^Multiset.card S) +
          (v i-ξ i • u)*((S.map ξ).prod • u^Multiset.card S) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [key]
    refine add_mem ?_ (mul_mem_mul (hv₁ i) (smul_mem _ _ (pow_mem_pow _ hu _)))
    rcases Nat.eq_zero_or_pos (Multiset.card S) with h0 | hpos
    · rw [Multiset.card_eq_zero.mp h0]
      simp
    · have e:W₁*W^Multiset.card S = W*(W₁*W^(Multiset.card S-1)) := by
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpos]
      rw [e]
      exact mul_mem_mul (hvAux i) ih
/-- 整数运算证差属于积 -/
private lemma evalIdeal3 {W W₁:Submodule L A} {v:σ → A} {ξ:σ → L} {u:A} (hu:u ∈ W)
    (hvAux: ∀ i, v i ∈ W) (hv₁: ∀ i, v i-ξ i • u ∈ W₁) (n:ℕ) (Q:MvPolynomial σ L)
    (hQ:Q.totalDegree ≤ n+1) :
    aeval v Q-eval ξ (homogeneousComponent (n+1) Q) • u^(n+1) ∈ (1 ⊔ W₁)*(1 ⊔ W)^n := by
  let Φ:MvPolynomial σ L →ₗ[L] A := (aeval v).toLinearMap -
    LinearMap.smulRight ((aeval ξ).toLinearMap ∘ₗ homogeneousComponent (n+1)) (u^(n+1))
  change Φ Q ∈ _
  rw [Q.as_sum, map_sum]
  refine sum_mem fun d hd => ?_
  have hd':d.degree ≤ n+1 := (le_totalDegree hd).trans hQ
  have hcard:Multiset.card (toMultiset d) = d.degree := by
    rw [card_toMultiset, degree_apply]
    rfl
  have hmonAux:monomial d (Q.coeff d) = Q.coeff d • monomial d 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonAux, map_smul]
  refine smul_mem _ _ ?_
  simp only [Φ, LinearMap.sub_apply, AlgHom.toLinearMap_apply, LinearMap.smulRight_apply,
    LinearMap.coe_comp, Function.comp_apply, aeval_monomial, map_one, one_mul,
    homogeneousComponent_of_mem (isHomogeneous_monomial (1:L) rfl), prodEqToMultiset]
  split_ifs with h
  · rw [aeval_monomial, map_one, one_mul, prodEqToMultiset]
    have hk:Multiset.card (toMultiset d)-1 = n := by omega
    have hmem := prodMultiset hu hvAux hv₁ (toMultiset d)
    rw [hk, hcard, ← h] at hmem
    have hle:W₁*W^n ≤ (1 ⊔ W₁)*(1 ⊔ W)^n := mul_le_mul' le_sup_right (pow_le_pow_left' le_sup_right _)
    exact hle hmem
  · rw [map_zero, zero_smul, sub_zero]
    have hle:(1 ⊔ W)^Multiset.card (toMultiset d) ≤ (1 ⊔ W)^n := pow_le_pow_right₀ le_sup_left (by omega)
    have hmem:((toMultiset d).map v).prod ∈ (1 ⊔ W)^n :=
      hle ((pow_le_pow_left' (le_sup_right:W ≤ 1 ⊔ W) _) (prodMultiset2 hvAux _))
    refine mul_le_mul' (le_sup_left:(1:Submodule L A) ≤ 1 ⊔ W₁) le_rfl ?_
    rwa [one_mul]
end MvPolynomialAlgebraicIndependent
section Step
variable {K L A Y:Type} [Field K] [Infinite K] [Field L] [Algebra K L] [CommRing A] [Nontrivial A]
  [Algebra L A] [Algebra K A] [IsScalarTower K L A] [AddCommGroup Y] [Module K Y]
/-- 选取子模控制V₁ -/
private lemma rkEqSpan (t:ℕ) (V:Submodule K A) (π:A →ₗ[K] Y) (hDepPos_3:InrInlCarrier L A t)
    [FiniteDimensional K V] (hV:t < finrank K V) (hπ:finrank K (V.map π) ≤ t) :
    ∃ V₁:Submodule K A, V₁ ≤ V ∧ finrank K V₁ < finrank K V ∧ V₁.map π = V.map π ∧ ∃ n:ℕ,
      (1 ⊔ span L (V:Set A))^(n+1) ≤ (1 ⊔ span L (V₁:Set A))*(1 ⊔ span L (V:Set A))^n := by
  set N := finrank K V
  let b := finBasis K V
  let v:Fin N → A := fun i => (b i:A)
  obtain ⟨G, hEq36, hG0Aux⟩: ∃ G:MvPolynomial (Fin N) L, aeval v G = 0 ∧ G ≠ 0 := by
    have hnot: ¬ AlgebraicIndependent L v := fun h =>
      hDepPos_3 (v ∘ Fin.castLE hV) (h.comp _ (Fin.castLE_injective hV))
    rw [algebraicIndependent_iff] at hnot
    obtain ⟨G, hG⟩ := not_forall.1 hnot
    exact ⟨G, not_imp.1 hG⟩
  obtain ⟨n, hn⟩: ∃ n, G.totalDegree = n+1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hG0Aux ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, aeval_C] at hEq36
    rw [h0, (algebraMap L A).injective (hEq36.trans (map_zero _).symm), C_0]
  have hF:homogeneousComponent (n+1) G ≠ 0 := by
    obtain ⟨d, hd, hdegAux⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.2 hG0Aux) fun d => d.degree
    intro hF0
    have hc:(homogeneousComponent (n+1) G).coeff d = 0 := by
      rw [hF0]
      simp
    rw [coeff_homogeneousComponent] at hc
    split_ifs at hc with h
    · exact (MvPolynomial.mem_support_iff.1 hd) hc
    · exact h (by rw [← hdegAux, ← hn, totalDegree]; rfl)
  set F := homogeneousComponent (n+1) G
  obtain ⟨u, hVal40, hu0⟩: ∃ u:V, π u = 0 ∧ u ≠ 0 := by
    by_contra! hcon
    have hinj:Function.Injective (π ∘ₗ V.subtype) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      exact fun x hx => hcon x hx
    have := LinearMap.finrank_range_of_inj hinj
    rw [LinearMap.range_comp, range_subtype] at this
    omega
  set c := b.equivFun u
  set lin:MvPolynomial (Fin N) L := ∑ i, C (algebraMap K L (c i))*X i
  have hlinAux:lin ≠ 0 := by
    obtain ⟨i, hi⟩: ∃ i, c i ≠ 0 := by
      by_contra! h0
      exact hu0 (b.equivFun.injective (by rw [map_zero]; exact funext h0))
    intro h0
    have := congrArg (eval (Pi.single i 1)) h0
    simp [lin, Pi.single_apply, hi] at this
  have hRange31: ∀ _:Fin N, (Set.range (algebraMap K L)).Infinite := fun _ =>
    Set.infinite_range_of_injective (algebraMap K L).injective
  obtain ⟨x, hx, hxH⟩: ∃ x ∈ Set.pi Set.univ fun _ => Set.range (algebraMap K L), eval x (F*lin) ≠ 0 := by
    by_contra! hcon
    exact mul_ne_zero hF hlinAux (funext_set _ hRange31 (by simpa using hcon))
  choose ξ hξ using fun i => hx i (Set.mem_univ i)
  have hx':x = fun i => algebraMap K L (ξ i) := funext fun i => (hξ i).symm
  rw [eval_mul] at hxH
  let ℓ:V →ₗ[K] K := b.constr K ξ
  have hLogEqLogLeSubOneOfPos_3:ℓ u ≠ 0 := by
    intro h0
    apply right_ne_zero_of_mul hxH
    have e:eval x lin = algebraMap K L (ℓ u) := by
      rw [hx', Module.Basis.constr_apply_fintype]
      simp [lin, c, map_sum]
    rw [e, h0, map_zero]
  set u₀:V := (ℓ u)⁻¹ • u
  have hToMultiset_2:ℓ u₀ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hLogEqLogLeSubOneOfPos_3]
  have hToMultiset:π u₀ = 0 := by
    simp [u₀, hVal40]
  set V₁ := (LinearMap.ker ℓ).map V.subtype
  have hmem: ∀ y:V, ((y-ℓ y • u₀:V):A) ∈ V₁ := fun y =>
    ⟨y-ℓ y • u₀, by simp [LinearMap.mem_ker, hToMultiset_2], rfl⟩
  have hV₁:V₁ ≤ V := map_subtype_le _ _
  refine ⟨V₁, hV₁, ?_, ?_, ?_⟩
  · rw [finrank_map_subtype_eq]
    refine Submodule.finrank_lt fun htop => ?_
    have:u₀ ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hToMultiset_2] at this
    exact one_ne_zero this
  · refine le_antisymm (map_mono hV₁) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, hmem ⟨y, hy⟩, ?_⟩
    simp [hToMultiset]
  set W := span L (V:Set A)
  set W₁ := span L (V₁:Set A)
  have hSubsetSpan:(u₀:A) ∈ W := subset_span u₀.2
  have hvW: ∀ i, v i ∈ W := fun i => subset_span (b i).2
  have hv₁: ∀ i, v i-(fun i => algebraMap K L (ξ i)) i • (u₀:A) ∈ W₁ := fun i => by
    have := hmem (b i)
    rw [show ℓ (b i) = ξ i from Module.Basis.constr_basis _ _ _ _] at this
    simp only [algebraMap_smul]
    exact subset_span (by simpa using this)
  have hWleAux:W ≤ W₁ ⊔ span L {(u₀:A)} := by
    refine span_le.2 fun y hy => ?_
    have e:y = ((⟨y, hy⟩-ℓ ⟨y, hy⟩ • u₀:V):A)+ℓ ⟨y, hy⟩ • (u₀:A) := by simp
    rw [e]
    exact add_mem_sup (subset_span (hmem _)) (smul_of_tower_mem _ _ (mem_span_singleton_self _))
  have hW₁:1 ⊔ W₁ ≤ 1 ⊔ W := sup_le_sup_left (span_mono hV₁) _
  have hrel := evalIdeal3 hSubsetSpan hvW hv₁ n G hn.le
  rw [hEq36, zero_sub, neg_mem_iff, ← hx', smul_mem_iff _ (left_ne_zero_of_mul hxH)] at hrel
  refine ⟨n, ?_⟩
  calc (1 ⊔ W)^(n+1) ≤ ((1 ⊔ W₁) ⊔ span L {(u₀:A)})^(n+1) := by
        refine pow_le_pow_left' (sup_le (le_sup_of_le_left le_sup_left) (hWleAux.trans ?_)) _
        exact sup_le_sup_right le_sup_right _
    _ ≤ (1 ⊔ W₁)*((1 ⊔ W₁) ⊔ span L {(u₀:A)})^n ⊔ span L {(u₀:A)}^(n+1) :=
        powBoundInProof_291P74 _ _ n
    _ ≤ (1 ⊔ W₁)*(1 ⊔ W)^n := by
        refine sup_le (mul_le_mul' le_rfl (pow_le_pow_left' (sup_le hW₁ ?_) n)) ?_
        · exact (span_le.2 (Set.singleton_subset_iff.2 hSubsetSpan)).trans le_sup_right
        · rw [span_pow, Set.singleton_pow, span_le, Set.singleton_subset_iff]
          exact hrel
/-- 选取V控制V' -/
private lemma rkEqSpan2 (t:ℕ) (π:A →ₗ[K] Y) (hDepPos_3:InrInlCarrier L A t) (m:ℕ) :
    ∀ (V:Submodule K A) [FiniteDimensional K V], finrank K V ≤ m → finrank K (V.map π) ≤ t →
      ∃ V':Submodule K A, V' ≤ V ∧ finrank K V' ≤ t ∧ V'.map π = V.map π ∧ ∃ s:ℕ,
        (1 ⊔ span L (V:Set A))^(s+1) ≤ (1 ⊔ span L (V':Set A))*(1 ⊔ span L (V:Set A))^s := by
  induction m with
  | zero => exact fun V _ hV _ => ⟨V, le_rfl, by omega, rfl, 0, by simp⟩
  | succ m ih =>
    intro V _ hV hπ
    by_cases ht:finrank K V ≤ t
    · exact ⟨V, le_rfl, ht, rfl, 0, by simp⟩
    obtain ⟨V₁, h₁, hlt, hπ₁, a, ha⟩ := rkEqSpan t V π hDepPos_3 (not_le.1 ht) hπ
    have:FiniteDimensional K V₁ := Submodule.finiteDimensional_of_le h₁
    obtain ⟨V', h', ht', hπ', c, hc⟩ := ih V₁ (by omega) (hπ₁ ▸ hπ)
    exact ⟨V', h'.trans h₁, ht', hπ'.trans hπ₁, a+c,
      powBd544 (sup_le_sup_left (span_mono h₁) _) a c ha hc⟩
end Step
/-- 选取V控制V' -/
theorem finIffFg:FamIndep := by
  intro K L A Y _ _ _ _ _ _ _ _ _ _ _ t V π hDepPos_3 hV hπ
  have:FiniteDimensional K V := Module.Finite.iff_fg.2 hV
  obtain ⟨V', h', ht', hπ', s, hs⟩ := rkEqSpan2 t π hDepPos_3 _ V le_rfl hπ
  exact ⟨V', s, h', ht', hπ', powBd781 (span_mono h') s hs⟩
end Arithmetic.WittVan
end
end

/- P.M31342 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section wt7
variable {φ B:Type} [CommRing B] (u:φ → ℕ)
/-- 要求限制支撑项的权重上界 -/
private def MonomialSupp (P:MvPolynomial φ B) (t:φ →₀ ℕ):Prop :=
  ∀ γ ∈ (P-monomial t 1).support, weight u γ < weight u t
/-- 改写得weight u γ<m+n -/
private lemma wtLtAdd {P Q:MvPolynomial φ B} {m n:ℕ}
    (hP: ∀ γ ∈ P.support, weight u γ ≤ m) (hQ: ∀ γ ∈ Q.support, weight u γ < n) :
    ∀ γ ∈ (P*Q).support, weight u γ < m+n := by
  classical
  intro γ hγ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hγ)
  rw [map_add]
  exact Nat.add_lt_add_of_le_of_lt (hP x hx) (hQ y hy)
/-- 化简得weight u γ≤weight u t -/
private lemma wtBd2 {P:MvPolynomial φ B} {t:φ →₀ ℕ} (h:MonomialSupp u P t) :
    ∀ γ ∈ P.support, weight u γ ≤ weight u t := by
  classical
  intro γ hγ
  have hγ':γ ∈ (monomial t (1:B)+(P-monomial t 1)).support := by simpa using hγ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ') with h1 | h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset h1)]
  · exact (h γ h1).le
/-- 化简验证MonomialSupp -/
private lemma monomial5 (t:φ →₀ ℕ):MonomialSupp u (monomial t (1:B)) t := by
  intro γ hγ
  simp at hγ
/-- 改写得MonomialSupp u (P*Q) (t+s) -/
private lemma monomialMonomial {P Q:MvPolynomial φ B} {t s:φ →₀ ℕ} (hP:MonomialSupp u P t) (hQ:MonomialSupp u Q s) :
    MonomialSupp u (P*Q) (t+s) := by
  classical
  have hm:monomial (t+s) (1:B) = monomial t 1*monomial s 1 := by rw [monomial_mul_monomial, one_mul]
  have e:P*Q-monomial (t+s) 1 = monomial t 1*(Q-monomial s 1)+Q*(P-monomial t 1) := by
    rw [hm]; ring
  intro γ hγ
  rw [e] at hγ
  rw [map_add]
  rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
  · exact wtLtAdd u
      (fun δ hδ => by rw [Finset.mem_singleton.mp (support_monomial_subset hδ)]) hQ γ h
  · rw [add_comm]
    exact wtLtAdd u (wtBd2 u hQ) hP γ h
/-- 归纳得MonomialSupp u (P^k) (k•t) -/
private lemma succSucc13 {P:MvPolynomial φ B} {t:φ →₀ ℕ} (h:MonomialSupp u P t) (k:ℕ) :
    MonomialSupp u (P^k) (k • t) := by
  induction k with
  | zero => intro γ hγ; simp at hγ
  | succ k ih => rw [pow_succ, succ_nsmul]; exact monomialMonomial u ih h
/-- 对s归纳证求和保持MonomialSupp -/
private lemma prodSum5 (G:φ → MvPolynomial φ B) (t:φ → φ →₀ ℕ) (e:φ → ℕ) (s:Finset φ)
    (h: ∀ v, MonomialSupp u (G v) (t v)):MonomialSupp u (∏ v ∈ s, G v^e v) (∑ v ∈ s, e v • t v) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro γ hγ; simp at hγ
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact monomialMonomial u (succSucc13 u (h v) (e v)) ih
/-- 改写得F∈S -/
private lemma fMemS2 {S:Submodule B (MvPolynomial φ B)} {F:MvPolynomial φ B}
    (h: ∀ γ ∈ F.support, monomial γ (1:B) ∈ S):F ∈ S := by
  rw [F.as_sum]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  have hγ':monomial γ (F.coeff γ) = F.coeff γ • monomial γ (1:B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hγ']
  exact Submodule.smul_mem _ _ (h γ hγ)
end wt7
section Box
variable {φ B:Type} [Fintype φ] [CommRing B]
/-- 用积定义mvP586 -/
private def mvP586 (G:φ → MvPolynomial φ B) (e β:φ →₀ ℕ):MvPolynomial φ B :=
  (∏ v, G v^e v)*monomial β 1
/-- 取导数理想中的求和 -/
private def finsuppSingle28 (a:φ → ℕ) (e β:φ →₀ ℕ):φ →₀ ℕ :=
  ∑ v, e v • Finsupp.single v (a v)+β
/-- 按条件筛出ar257 -/
private abbrev ar257 (a:φ → ℕ) := {p:(φ →₀ ℕ) × (φ →₀ ℕ) // ∀ v, p.2 v < a v}
/-- 将finsuppSingle28化为和 -/
private lemma finsuppSingleEqAdd (a:φ → ℕ) (e β:φ →₀ ℕ) (w:φ) :
    finsuppSingle28 a e β w = e w*a w+β w := by
  classical
  simp [finsuppSingle28, Finsupp.single_apply]
/-- 逐点得e=e'∧β=β' -/
private lemma eE21 {a:φ → ℕ} {e β e' β':φ →₀ ℕ} (hβ: ∀ v, β v < a v)
    (hβ': ∀ v, β' v < a v) (h:finsuppSingle28 a e β = finsuppSingle28 a e' β'):e = e' ∧ β = β' := by
  have key: ∀ w, e w = e' w ∧ β w = β' w := by
    intro w
    have hw := DFunLike.congr_fun h w
    simp only [finsuppSingleEqAdd] at hw
    have h1 := hβ w
    have h2 := hβ' w
    have hIsInt3:e w = e' w := by
      rcases lt_trichotomy (e w) (e' w) with hl | hl | hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
      · exact hl
      · have := Nat.mul_le_mul_right (a w) (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at this
        omega
    refine ⟨hIsInt3, ?_⟩
    rw [hIsInt3] at hw
    omega
  exact ⟨Finsupp.ext fun w => (key w).1, Finsupp.ext fun w => (key w).2⟩
variable (u:φ → ℕ) {a:φ → ℕ} {g:ℕ} {G:φ → MvPolynomial φ B}
/-- 改写验证MonomialSupp -/
private lemma mvPSingle (hG:SuppWtH u a g G) (e β:φ →₀ ℕ) :
    MonomialSupp u (mvP586 G e β) (finsuppSingle28 a e β) := by
  refine monomialMonomial u (prodSum5 u G (fun v => Finsupp.single v (a v)) e Finset.univ fun v => ?_)
    (monomial5 u β)
  intro γ hγ
  rw [← X_pow_eq_monomial] at hγ
  rw [weight_single, smul_eq_mul, (hG.2 v).1]
  exact (hG.2 v).2 γ hγ
/-- 环化简，将mvP586化为积 -/
private lemma mvP252 (e β:φ →₀ ℕ) (v:φ) :
    mvP586 G (e+Finsupp.single v 1) β = mvP586 G e β*G v := by
  classical
  have hvAux: ∏ w, G w^(Finsupp.single v 1:φ →₀ ℕ) w = G v := by
    rw [Finset.prod_eq_single v (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    simp
  simp only [mvP586, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, hvAux]
  ring
/-- 改写证mvP586属于张成空间 -/
private lemma mvPIdeal4 {e:φ →₀ ℕ} (he:e ≠ 0) (β:φ →₀ ℕ) :
    mvP586 G e β ∈ Ideal.span (Set.range G) := by
  obtain ⟨v, hvAux⟩ := DFunLike.ne_iff.mp he
  obtain ⟨c, hc⟩:G v ∣ ∏ w, G w^e w :=
    (dvd_pow_self (G v) hvAux).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  rw [mvP586, hc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨v, rfl⟩)
/-- 对n归纳证F属于张成空间 -/
private lemma fMemSm8 (hG:SuppWtH u a g G) (F:MvPolynomial φ B) :
    F ∈ Submodule.span B (Set.range fun p:ar257 a => mvP586 G p.1.1 p.1.2) := by
  suffices hm: ∀ n, ∀ γ:φ →₀ ℕ, weight u γ = n →
      monomial γ (1:B) ∈ Submodule.span B (Set.range fun p:ar257 a => mvP586 G p.1.1 p.1.2) from
    fMemS2 fun γ _ => hm _ γ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro γ hSum4
  have ha: ∀ v, 0 < a v := fun v => Nat.pos_of_ne_zero fun h0 => by
    have := (hG.2 v).1
    rw [h0, zero_mul] at this
    exact hG.1.ne this
  let e:φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v/a v
  let β:φ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => γ v % a v
  have hβ: ∀ v, β v < a v := fun v => by simpa [β] using Nat.mod_lt (γ v) (ha v)
  have htop:finsuppSingle28 a e β = γ :=
    Finsupp.ext fun v => by simp [finsuppSingleEqAdd, e, β, Nat.div_add_mod']
  have hmem:mvP586 G e β ∈ Submodule.span B (Set.range fun p:ar257 a => mvP586 G p.1.1 p.1.2) :=
    Submodule.subset_span ⟨⟨(e, β), hβ⟩, rfl⟩
  have hlowAux:mvP586 G e β-monomial γ 1 ∈
      Submodule.span B (Set.range fun p:ar257 a => mvP586 G p.1.1 p.1.2) := by
    refine fMemS2 fun δ hδ => ?_
    have hLe_2 := mvPSingle u hG e β δ (by rwa [htop])
    rw [htop, hSum4] at hLe_2
    exact ih _ hLe_2 δ rfl
  simpa using Submodule.sub_mem _ hmem hlowAux
/-- 反证证B线性无关 -/
private lemma liGtMvP (hG:SuppWtH u a g G) :
    LinearIndependent B fun p:ar257 a => mvP586 G p.1.1 p.1.2 := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  by_contra hNeA
  push Not at hNeA
  obtain ⟨i, his, hci⟩ := hNeA
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => c i ≠ 0).exists_max_image
    (fun i:ar257 a => weight u (finsuppSingle28 a i.1.1 i.1.2)) ⟨i, Finset.mem_filter.mpr ⟨his, hci⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  have hcoeff: ∀ i:ar257 a,
      weight u (finsuppSingle28 a i.1.1 i.1.2) ≤ weight u (finsuppSingle28 a j.1.1 j.1.2) →
      (mvP586 G i.1.1 i.1.2).coeff (finsuppSingle28 a j.1.1 j.1.2) = if i = j then 1 else 0 := by
    intro i hi
    have hlowAux:(mvP586 G i.1.1 i.1.2-monomial (finsuppSingle28 a i.1.1 i.1.2) 1).coeff
        (finsuppSingle28 a j.1.1 j.1.2) = 0 := by
      by_contra h0
      exact absurd hi (not_le.mpr (mvPSingle u hG _ _ _ (MvPolynomial.mem_support_iff.mpr h0)))
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_monomial] at hlowAux
    rw [hlowAux]
    by_cases hij:i = j
    · subst hij
      simp
    · have hNeA:finsuppSingle28 a i.1.1 i.1.2 ≠ finsuppSingle28 a j.1.1 j.1.2 := fun heq => by
        have := eE21 i.2 j.2 heq
        exact hij (Subtype.ext (Prod.ext this.1 this.2))
      simp [hij, hNeA]
  have hc:(∑ i ∈ s, c i • mvP586 G i.1.1 i.1.2).coeff (finsuppSingle28 a j.1.1 j.1.2) =
      (0:MvPolynomial φ B).coeff (finsuppSingle28 a j.1.1 j.1.2) := by rw [hs]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j] at hc
  · rw [MvPolynomial.coeff_smul, hcoeff j le_rfl] at hc
    simp at hc
    exact hcj hc
  · intro i hi hij
    by_cases hci:c i = 0
    · simp [hci]
    · rw [MvPolynomial.coeff_smul, hcoeff i (hmax i (Finset.mem_filter.mpr ⟨hi, hci⟩))]
      simp [hij]
  · intro h
    exact absurd hjs h
end Box
/-- 选取多元式控制β v -/
theorem mvPMvP:MvPSupp := by
  intro φ B _ _ u a g G hG F
  classical
  let b:ar257 a → MvPolynomial φ B := fun p => mvP586 G p.1.1 p.1.2
  let s₀:Set (ar257 a) := {p | p.1.1 ≠ 0}
  let I:Ideal (MvPolynomial φ B) := Ideal.span (Set.range G)
  have hdis:Disjoint (Submodule.span B (b '' s₀)) (Submodule.span B (b '' s₀ᶜ)) :=
    (liGtMvP u hG).disjoint_span_image disjoint_compl_right
  have hsup: ∀ F, F ∈ Submodule.span B (b '' s₀) ⊔ Submodule.span B (b '' s₀ᶜ) := by
    intro F
    have := fMemSm8 u hG F
    rwa [← Set.image_univ, ← Set.union_compl_self s₀, Set.image_union, Submodule.span_union] at this
  have prodMulDistribHprod:Submodule.span B (b '' s₀ᶜ) ≤ restrictSupport B {β | ∀ v, β v < a v} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    have h0:p.1.1 = 0 := not_not.mp hp
    show mvP586 G p.1.1 p.1.2 ∈ _
    rw [h0]
    simp only [mvP586, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
    rw [SetLike.mem_coe, mem_restrictSupport_iff]
    intro x hx
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact p.2
  have hSm51: ∀ R:MvPolynomial φ B, (∀ β ∈ R.support, ∀ v, β v < a v) → R ∈ Submodule.span B (b '' s₀ᶜ) :=
    fun R hR => fMemS2 fun γ hγ =>
      Submodule.subset_span ⟨⟨(0, γ), hR γ hγ⟩, not_not.mpr rfl, by simp [b, mvP586]⟩
  have hle: ∀ x ∈ Submodule.span B (b '' s₀), x ∈ I := by
    intro x hx
    refine (Submodule.span_le (p := I.restrictScalars B)).mpr ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact mvPIdeal4 (G := G) hp p.1.2
  have hgeAux: ∀ x ∈ I, x ∈ Submodule.span B (b '' s₀) := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
    refine Submodule.sum_mem _ fun v _ => ?_
    suffices key: ∀ y ∈ Submodule.span B (Set.range b), y*G v ∈ Submodule.span B (b '' s₀) from
      key _ (fMemSm8 u hG (c v))
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      refine Submodule.subset_span ⟨⟨(p.1.1+Finsupp.single v 1, p.1.2), p.2⟩, ?_, ?_⟩
      · intro h
        have := DFunLike.congr_fun h v
        simp at this
      · exact mvP252 _ _ v
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hsup F)
  refine ⟨z, ⟨fun β hβ => prodMulDistribHprod hz (Finset.mem_coe.mpr hβ), ?_⟩, ?_⟩
  · rw [← hyz, add_sub_cancel_right]
    exact hle y hy
  · rintro R ⟨hR, hSubMemIdeal⟩
    have hFMemDep:F-z ∈ I := by rw [← hyz, add_sub_cancel_right]; exact hle y hy
    have h₀:R-z ∈ Submodule.span B (b '' s₀) := hgeAux _ (by
      have := I.sub_mem hFMemDep hSubMemIdeal
      rwa [sub_sub_sub_cancel_left] at this)
    have h₁:R-z ∈ Submodule.span B (b '' s₀ᶜ) := Submodule.sub_mem _ (hSm51 R hR) hz
    exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdis _ h₀ h₁)
end Arithmetic.WittVan
end
end

/- P.M90908 -/
section
open MvPolynomial
noncomputable section
namespace Arithmetic.WittVan
variable {σ φ K:Type} [Field K] (f:φ ↪ σ)
/-- 给出导数理想条件 -/
abbrev FractionCarrier (f:φ ↪ σ) (K:Type) [Field K]:Type :=
  FractionRing (MvPolynomial {s:σ // s ∉ Set.range f} K)
/-- 由open构造mvP215 -/
def mvP215:MvPolynomial σ K →ₐ[K] MvPolynomial φ (FractionCarrier f K) :=
  open Classical in aeval fun s => if h:s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s:σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))
/-- 将mvP215值化为X v -/
theorem mvP597 (v:φ):mvP215 f (K := K) (X (f v)) = X v := by
  have h:f v ∈ Set.range f := ⟨v, rfl⟩
  rw [mvP215, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))
/-- 把mvP215化为代数映射 -/
private theorem mvP570 {s:σ} (h:s ∉ Set.range f) :
    mvP215 f (K := K) (X s) = C (algebraMap (MvPolynomial {s:σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [mvP215, aeval_X, dite_eq_right h]
/-- 将algebraMap化为代数映射 -/
private theorem algMap196 (r:K) :
    algebraMap (MvPolynomial {s:σ // s ∉ Set.range f} K) (FractionCarrier f K) (C r) =
      algebraMap K (FractionCarrier f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s:σ // s ∉ Set.range f} K) (FractionCarrier f K),
    MvPolynomial.algebraMap_eq]
/-- 由open构造mvPRange -/
private def mvPRange :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s:σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h:s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)
/-- 由eval₂Hom构造mvPRange2 -/
private def mvPRange2 :
    MvPolynomial φ (MvPolynomial {s:σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)
/-- 分类得mvPRange2 f (mvPRange f p)=p -/
private theorem pE43 (p:MvPolynomial σ K):mvPRange2 f (mvPRange f p) = p := by
  have key:(mvPRange2 f).comp (mvPRange f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPRange, mvPRange2, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h:s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          mvPRange, aeval_X, dite_eq_left h, mvPRange2, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [mvPRange, aeval_X, dite_eq_right h, mvPRange2]
  exact DFunLike.congr_fun key p
/-- 把mvP215 f p化为代数映射 -/
private theorem mvP222 (p:MvPolynomial σ K) :
    mvP215 f p = MvPolynomial.map (algebraMap _ (FractionCarrier f K)) (mvPRange f p) := by
  have key:(mvP215 f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (FractionCarrier f K))).comp (mvPRange f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, algMap196]
    · intro s
      by_cases h:s ∈ Set.range f
      · simp [mvP215, mvPRange, aeval_X, dite_eq_left h]
      · simp [mvP215, mvPRange, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p
/-- 改写证mvP215为单射 -/
theorem injMvP4:Function.Injective (mvP215 f (K := K)) := by
  intro p q h
  rw [mvP222, mvP222] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s:σ // s ∉ Set.range f} K) (FractionCarrier f K)) h
  rw [← pE43 f p, ← pE43 f q, h']
/-- 归纳，把mvP215化为代数映射 -/
private theorem mvPEqMap19 (q:MvPolynomial {s:σ // s ∉ Set.range f} K) :
    mvP215 f (rename Subtype.val q) = C (algebraMap _ (FractionCarrier f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [mvP215, MvPolynomial.algebraMap_eq, algMap196]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, mvP570 f s.2]
/-- 改写证mvP215 f R为单位 -/
theorem isUnitMvP {R:MvPolynomial σ K} (hR:R ≠ 0) (hs:R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (mvP215 f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩: ∃ q:MvPolynomial {s:σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq:q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0:algebraMap (MvPolynomial {s:σ // s ∉ Set.range f} K) (FractionCarrier f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s:σ // s ∉ Set.range f} K) (FractionCarrier f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [mvPEqMap19 f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C
/-- 指定变量的代数求值 -/
def mvP316 (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (FractionCarrier f K) →ₐ[FractionCarrier f K] MvPolynomial φ (MvPolynomial φ (FractionCarrier f K)) :=
  aeval fun v => MvPolynomial.map (mvP215 f (K := K)).toRingHom (τ (X (f v)))
/-- 分类，把mvP316化为映射 -/
theorem mvP90 (τ:MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ: ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q:MvPolynomial σ K) :
    mvP316 f τ (mvP215 f Q) = MvPolynomial.map (mvP215 f (K := K)).toRingHom (τ Q) := by
  have key:(mvP316 f τ).toRingHom.comp (mvP215 f (K := K)).toRingHom =
      (MvPolynomial.map (mvP215 f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr:(C r:MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, mvP316, mvP215]
    · intro s
      by_cases h:s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [mvP597, mvP316]
      · simp [mvP570 f h, mvP316, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q
/-- 用映射定义mvPPoly9 -/
def mvPPoly9:MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (FractionCarrier f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (mvP215 f (K := K)).toRingHom)
/-- 选取d实现mapRingHom等式 -/
private theorem poly103 {A B:Type*} [CommRing A] [CommRing B] (g:A →+* B)
    (D:Submonoid A) (h: ∀ b, ∃ d ∈ D, ∃ a, g a = g d*b) (b:Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C:A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d*b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁*d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂*a₁+d₁*a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]
/-- 选取d实现MvPolynomial.map等式 -/
private theorem mvP232 {ι A B:Type*} [CommRing A] [CommRing B] (g:A →+* B)
    (D:Submonoid A) (h: ∀ b, ∃ d ∈ D, ∃ a, g a = g d*b) (b:MvPolynomial ι B) :
    ∃ d ∈ D.map (C:A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d*b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁*d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂*a₁+d₁*a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]
/-- 选取d使g x=g d*y -/
private theorem idealEqMul {A B:Type*} [CommRing A] [CommSemiring B] (g:A →+* B)
    (D:Submonoid A) (h: ∀ b, ∃ d ∈ D, ∃ a, g a = g d*b) (G:Set A) {y:B}
    (hy:y ∈ Ideal.span (g '' G)): ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d*y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁*d₂, D.mul_mem hd₁ hd₂, d₂*x₁+d₁*x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁*d₂, D.mul_mem hd₁ hd₂, x₁*x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring
/-- 用映射定义sMonMvP2 -/
private abbrev sMonMvP2 (f:φ ↪ σ) (K:Type) [Field K]:Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s:σ // s ∉ Set.range f} K)).map (rename Subtype.val)
/-- 选取d实现toRingHom等式 -/
private theorem exMvP15 (y:MvPolynomial φ (FractionCarrier f K)) :
    ∃ d ∈ sMonMvP2 f K, ∃ x, (mvP215 f (K := K)).toRingHom x = (mvP215 f (K := K)).toRingHom d*y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s:σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s:σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d:MvPolynomial {s:σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [mvPEqMap19, mvPEqMap19, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁*d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂*a₁+d₁*a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a*X (f v), by rw [map_mul, ha, mvP597, mul_assoc]⟩
/-- 选取M满足各项条件 -/
private theorem clearLeading {A B:Type} [CommRing A] [CommRing B] [IsDomain B]
    (g:A →+* B) (hg:Function.Injective g)
    (D:Submonoid A) (h: ∀ b, ∃ d ∈ D, ∃ a, g a = g d*b)
    (G:Set (MvPolynomial φ (Polynomial A))) (p:Polynomial B) (hp:p.Monic)
    (hmem:(C p:MvPolynomial φ (Polynomial B)) ∈ Ideal.span (MvPolynomial.map (Polynomial.mapRingHom g) '' G)) :
    ∃ M:Polynomial A, M.leadingCoeff ∈ D ∧ (C M:MvPolynomial φ (Polynomial A)) ∈ Ideal.span G := by
  obtain ⟨d, hd, x, hx, e⟩ := idealEqMul (MvPolynomial.map (Polynomial.mapRingHom g)) _
    (mvP232 (ι := φ) _ _ (poly103 g D h)) G hmem
  obtain ⟨d₁, ⟨d₀, hd₀, rfl⟩, rfl⟩ := hd
  rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, ← map_mul] at e
  let M := x.coeff 0
  have hM:M.map g = Polynomial.C (g d₀)*p := by
    have h0 := congrArg (fun y => y.coeff 0) e
    simpa [MvPolynomial.coeff_map,M] using h0
  have hxM:x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom g) (Polynomial.map_injective _ hg)
    rw [MvPolynomial.map_C, Polynomial.coe_mapRingHom, hM, e]
  have hlc:M.leadingCoeff = d₀ := by
    apply hg
    have h1 := Polynomial.leadingCoeff_map_of_injective hg M
    rw [hM, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  exact ⟨M, hlc.symm ▸ hd₀, hxM ▸ hx⟩
set_option maxHeartbeats 800000 in
/-- 选取多项式满足M.leadingCoeff -/
theorem leadingCoeffNe (G:Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p:Polynomial (MvPolynomial φ (FractionCarrier f K))) (hp:p.Monic)
    (hmem:(C p:MvPolynomial φ (Polynomial (MvPolynomial φ (FractionCarrier f K)))) ∈ Ideal.span (mvPPoly9 f '' G)) :
    ∃ M:Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M:MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  obtain ⟨M, ⟨q, hq, hqm⟩, hMG⟩ := clearLeading (mvP215 f (K := K)).toRingHom (injMvP4 f)
    (sMonMvP2 f K) (exMvP15 f) G p hp hmem
  have hlc := hqm.symm
  refine ⟨M, ?_, ?_, hMG⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩
end Arithmetic.WittVan
end
end

/- P.M90617 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section Slice
variable {σ K:Type} [Field K]
/-- 用外延性证函数为单射 -/
private lemma injGtAdd3 {q:ℕ} (hq:0 < q) (β:σ →₀ ℕ) :
    Function.Injective fun a:σ →₀ ℕ => β+q • a := by
  intro a b h
  ext v
  have := congrArg (fun m:σ →₀ ℕ => m v) h
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)
/-- 用系数和定义slice -/
private def slice (q:ℕ) (hq:0 < q) (β:σ →₀ ℕ) (F:MvPolynomial σ K):MvPolynomial σ K :=
  ∑ a ∈ F.support.preimage (fun a => β+q • a) (injGtAdd3 hq β).injOn,
    monomial a (F.coeff (β+q • a))
/-- 分类，将系数写作F.coeff值 -/
private lemma mvPSId6 (q:ℕ) (hq:0 < q) (β:σ →₀ ℕ) (F:MvPolynomial σ K) (a:σ →₀ ℕ) :
    (slice q hq β F).coeff a = F.coeff (β+q • a) := by
  classical
  rw [slice, MvPolynomial.coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_preimage, MvPolynomial.mem_support_iff, not_not] at h
    exact h.symm
/-- 逐点证slice保持加法 -/
private lemma slice4 (q:ℕ) (hq:0 < q) (β:σ →₀ ℕ) (F G:MvPolynomial σ K) :
    slice q hq β (F+G) = slice q hq β F+slice q hq β G := by
  ext; simp [mvPSId6]
/-- 由toFun构造mvP580 -/
private def mvP580 (q:ℕ) (hq:0 < q) (β:σ →₀ ℕ):MvPolynomial σ K →+ MvPolynomial σ K where
  toFun := slice q hq β
  map_zero' := by ext; simp [mvPSId6]
  map_add' := slice4 q hq β
/-- 用和刻画c+q•b=β+q•a -/
private lemma addIff28 {q:ℕ} {β:σ →₀ ℕ} (hβ: ∀ v, β v < q) (a b c:σ →₀ ℕ) :
    c+q • b = β+q • a ↔ b ≤ a ∧ c = β+q • (a-b) := by
  constructor
  · intro h
    have hvAux: ∀ v, c v+q*b v = β v+q*a v := fun v => by
      simpa using congrArg (fun m:σ →₀ ℕ => m v) h
    have hle:b ≤ a := by
      rw [Finsupp.le_def]
      intro v
      by_contra hlt
      push Not at hlt
      have h1 := hvAux v
      have h2 := hβ v
      have h3:q*(a v+1) ≤ q*b v := Nat.mul_le_mul_left q hlt
      rw [Nat.mul_add] at h3
      omega
    refine ⟨hle, ?_⟩
    ext v
    have h1 := hvAux v
    have h2:q*b v ≤ q*a v := Nat.mul_le_mul_left q (Finsupp.le_def.1 hle v)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
    omega
  · rintro ⟨hle, rfl⟩
    ext v
    have h2:q*b v ≤ q*a v := Nat.mul_le_mul_left q (Finsupp.le_def.1 hle v)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
    omega
/-- 对A归纳，将slice化为积 -/
private lemma slice5 {q:ℕ} (hq:0 < q) {β:σ →₀ ℕ} (hβ: ∀ v, β v < q)
    (A h:MvPolynomial σ K):slice q hq β (A*expand q h) = slice q hq β A*h := by
  classical
  induction A using MvPolynomial.induction_on' with
  | monomial c r =>
    induction h using MvPolynomial.induction_on' with
    | monomial b s =>
      ext a
      rw [expand_monomial, monomial_mul_monomial, mvPSId6, coeff_mul_monomial', coeff_monomial]
      by_cases hba:b ≤ a
      · rw [ite_eq_left hba, mvPSId6, coeff_monomial]
        by_cases hc:c = β+q • (a-b)
        · rw [ite_eq_left ((addIff28 hβ a b c).2 ⟨hba, hc⟩), ite_eq_left hc]
        · rw [ite_eq_right (fun h => hc ((addIff28 hβ a b c).1 h).2), ite_eq_right hc, zero_mul]
      · rw [ite_eq_right hba, ite_eq_right (fun h => hba ((addIff28 hβ a b c).1 h).1)]
    | add h₁ h₂ ih₁ ih₂ =>
      rw [map_add, mul_add, slice4, ih₁, ih₂, mul_add]
  | add A₁ A₂ ih₁ ih₂ =>
    rw [add_mul, slice4, ih₁, ih₂, slice4, add_mul]
end Slice
/-- 改写得ExpCard w (A*B) (x+y) -/
private lemma memAddMvPolynomialP91 {σ K:Type} [Field K] {w:σ → ℕ} {A B:MvPolynomial σ K} {x y:ℕ}
    (hA:ExpCard w A x) (hB:ExpCard w B y):ExpCard w (A*B) (x+y) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hm)
  rw [map_add]
  exact Nat.add_le_add (hA a ha) (hB b hb)
/-- 对n归纳得ExpCard w (A^n) (n*x) -/
private lemma mvPolynomialSuccP91 {σ K:Type} [Field K] {w:σ → ℕ} {A:MvPolynomial σ K} {x:ℕ}
    (hA:ExpCard w A x) (n:ℕ):ExpCard w (A^n) (n*x) := by
  induction n with
  | zero =>
    intro m hm
    classical
    rw [pow_zero, ← C_1, support_C] at hm
    simp only [one_ne_zero, ite_false, Finset.mem_singleton] at hm
    simp [hm]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact memAddMvPolynomialP91 ih hA
/-- 反证时用张成空间控制基数 -/
private lemma idealBd26 {A ι:Type} [CommRing A] [Fintype ι] [Nonempty ι] (g:ι → A) (q:ℕ) :
    Ideal.span (Set.range g)^(Fintype.card ι*q) ≤ Ideal.span (Set.range fun j => g j^q) := by
  classical
  have hle:Ideal.span (Set.range g) ≤ ∑ j, Ideal.span {g j} := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Finset.single_le_sum (f := fun j => Ideal.span {g j}) (fun _ _ => bot_le) (Finset.mem_univ j)
      (Ideal.subset_span rfl)
  refine (Ideal.pow_right_mono hle _).trans ?_
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_induction _ (· ≤ Ideal.span (Set.range fun j => g j^q))
    (fun a b ha hb => by rw [Submodule.add_eq_sup]; exact sup_le ha hb) bot_le ?_
  intro k hk
  rw [Finset.mem_piAntidiag] at hk
  obtain ⟨j, hj⟩: ∃ j, q ≤ k j := by
    by_contra h
    push Not at h
    have hlt: ∑ j, k j < ∑ _j:ι, q := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
    rw [hk.1, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    exact lt_irrefl _ hlt
  refine Ideal.mul_le_right.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  refine Ideal.mul_le_left.trans ?_
  refine (Ideal.pow_le_pow_right hj).trans ?_
  rw [Ideal.span_singleton_pow]
  exact Ideal.span_mono (Set.singleton_subset_iff.2 ⟨j, rfl⟩)
/-- 用pow_mem_pow推出PrIsCl6 -/
theorem prOut:Ar63 := by
  intro hred p _ σ K _ _ _ _ w S J R ρ c hρ hR hRS hIdealEqSMon hIsGtOne
  classical
  obtain ⟨g, s, hgJ, hpowA⟩ := hred σ K J
  have hp:p.Prime := Fact.out
  set e := s+ρ
  set q := p^e
  have hsq:s+ρ < q := Nat.lt_pow_self hp.one_lt
  have hq:0 < q := by omega
  set i := (Fintype.card σ+2)*q/ρ
  have hi1:i*ρ ≤ (Fintype.card σ+2)*q := Nat.div_mul_le_self _ _
  have hi2Aux:(Fintype.card σ+2)*q < i*ρ+ρ := Nat.lt_div_mul_add hρ
  have hDivXE:s+(Fintype.card σ+1)*q ≤ ρ*i := by
    have:(Fintype.card σ+2)*q = (Fintype.card σ+1)*q+q := by ring
    rw [mul_comm ρ]
    omega
  have hmem:R^i ∈ Ideal.span (Set.range fun j => g j^q) := by
    have h1:R^i ∈ J^(s+(Fintype.card σ+1)*q) :=
      Ideal.pow_le_pow_right hDivXE (by rw [pow_mul]; exact Ideal.pow_mem_pow hIdealEqSMon i)
    have h2 := idealBd26 g q
    rw [Fintype.card_fin] at h2
    exact h2 (hpowA ((Fintype.card σ+1)*q) h1)
  obtain ⟨A, hA⟩ := Ideal.mem_span_range_iff_exists_fun.1 hmem
  set r:K →+* K := ((iterateFrobeniusEquiv K p e).symm:K →+* K)
  have oneLeExpExp: ∀ h:MvPolynomial σ K, map r h^q = expand q h := by
    intro h
    rw [← map_iterateFrobenius_expand p (map r h) e, ← map_expand, map_map]
    have:(iterateFrobenius K p e).comp r = RingHom.id K := by
      ext x
      exact (iterateFrobeniusEquiv K p e).apply_symm_apply x
    rw [this, map_id]
  set F := map r (R^i) with hF
  have hLogBd57:F = ∑ j, map r (A j)*expand q (g j) := by
    rw [hF, ← hA, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, oneLeExpExp]
  have hF0:F ≠ 0 := fun h =>
    pow_ne_zero i hR (map_injective r r.injective (h.trans (map_zero (map r)).symm))
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hF0
  set β:σ →₀ ℕ := m.mapRange (· % q) (Nat.zero_mod q)
  set a₀:σ →₀ ℕ := m.mapRange (· / q) (Nat.zero_div q)
  have hβ: ∀ v, β v < q := fun v => Nat.mod_lt _ hq
  have hm':m = β+q • a₀ := by
    ext v
    simp [β, a₀, Nat.mod_add_div]
  refine ⟨slice q hq β F, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun P:MvPolynomial σ K => P.coeff a₀) h
    simp only [mvPSId6, ← hm', AddMonoidAlgebra.coeff_zero] at this
    exact hm this
  · rw [MvPolynomial.mem_supported] at hRS ⊢
    intro v hvAux
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hvAux
    obtain ⟨a, ha, hva⟩ := hvAux
    rw [MvPolynomial.mem_support_iff, mvPSId6] at ha
    apply hRS
    apply vars_pow R i
    apply vars_map (f := r)
    rw [mem_vars_iff_mem_support]
    refine ⟨β+q • a, MvPolynomial.mem_support_iff.2 ha, ?_⟩
    rw [Finsupp.mem_support_iff] at hva ⊢
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have:0 < q*a v := Nat.mul_pos hq (Nat.pos_of_ne_zero hva)
    omega
  · have key:slice q hq β F = ∑ j, slice q hq β (map r (A j))*g j := by
      rw [hLogBd57]
      have := map_sum (mvP580 (K := K) q hq β) (fun j => map r (A j)*expand q (g j)) Finset.univ
      simp only [mvP580, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
      rw [this]
      exact Finset.sum_congr rfl fun j _ => slice5 hq hβ _ _
    rw [key]
    exact J.sum_mem fun j _ => J.mul_mem_left _ (hgJ j)
  · intro a ha
    rw [MvPolynomial.mem_support_iff, mvPSId6] at ha
    have h1:β+q • a ∈ (R^i).support := support_map_subset r _ (MvPolynomial.mem_support_iff.2 ha)
    have h2 := mvPolynomialSuccP91 hIsGtOne i _ h1
    rw [map_add, map_nsmul, smul_eq_mul] at h2
    have h3:q*weight w a ≤ q*((Fintype.card σ+2)*c) := by
      calc q*weight w a ≤ i*(c*ρ) := by omega
        _ = c*(i*ρ) := by ring
        _ ≤ c*((Fintype.card σ+2)*q) := Nat.mul_le_mul_left c hi1
        _ = q*((Fintype.card σ+2)*c) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hq
end Arithmetic.WittVan
end
end

/- P.M85644 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
/-- 整数运算得F∈supported K S -/
theorem leftNeZeroRightNeZeroMul2:MvPSupported := by
  intro σ K _ S F R hR hRS hSubMemIdeal
  obtain ⟨G, rfl⟩ := hSubMemIdeal
  have hF:F ≠ 0 := left_ne_zero_of_mul hR
  have hG:G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega
end Arithmetic.WittVan
end
end

/- P.M09622 -/
section
open MeasureTheory
open scoped NNReal BigOperators
namespace APF.ResGeo.ExpectConst
open RMA
variable {L:Type*} [CRL L] {x z:L2F L} {R ϑ:ℝ} {r:ℕ}
/-- 改写得radius (L2F.ofLatEl S)≤1 -/
theorem oneBd3 (hL:totalRank L = 1) (S:L):radius (L2F.ofLatEl S) ≤ 1 := by
  have := L2F.leTopNonnegLe S
  rw [hL, ← L2F.pow5, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2
end APF.ResGeo.ExpectConst
end
