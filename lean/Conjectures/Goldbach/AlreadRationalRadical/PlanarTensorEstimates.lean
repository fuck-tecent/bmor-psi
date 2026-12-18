import Conjectures.Goldbach.AlreadRationalRadical.WittSaturation
import Conjectures.Goldbach.AlreadRationalRadical.TaggedSubmoduleRecovery

/-! 对平面向量组成的带标记张量建立逼近估计，并以有限集基数控制误差。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M87224 -/
section
open Finset Filter Topology
namespace APF
namespace SubNonnegConvex
variable {P:Type} (G:IccMaxD P) (z:P)
/-- 按条件筛出Germ -/
abbrev Germ:Type := {p:ℕ → P // ∃ b, ∀ n:ℕ, n*G.d z (p n) ≤ b}
/-- 由Set.projIcc构造projZeroLeOne -/
noncomputable def projZeroLeOne (r:ℝ):ℝ := Set.projIcc (0:ℝ) 1 zero_le_one r
/-- projZeroLeOne属于Set.Icc -/
theorem mulGt22 (r:ℝ):projZeroLeOne r ∈ Set.Icc (0:ℝ) 1 := (Set.projIcc (0:ℝ) 1 zero_le_one r).2
/-- 改写得projZeroLeOne r=r -/
theorem rE13 {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1):projZeroLeOne r = r := by
  rw [projZeroLeOne, Set.projIcc_of_mem _ hr]
/-- 改写得projZeroLeOne r≤|r| -/
theorem coeMaxLeLe (r:ℝ):projZeroLeOne r ≤ |r| := by
  rw [projZeroLeOne, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))
/-- 选取b控制乘n的积 -/
theorem mulLeB2 (p q:Germ G z) (r:ℝ) :
    ∃ b, ∀ n:ℕ, n*G.d z (G.midMem (p.1 n) (q.1 n) (projZeroLeOne r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := mulGt22 r
  refine ⟨(1-projZeroLeOne r)*b+projZeroLeOne r*b', fun n => ?_⟩
  have h := addBd157 _ hr (mul108 G (p.1 n) (q.1 n) hr) (mul118 G _ _ hr) z
  rw [G.orCommEq _ z, G.orCommEq _ z, G.orCommEq _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith
/-- 组合Germ数据得到germ5 -/
noncomputable def germ5 (p q:Germ G z) (r:ℝ):Germ G z :=
  ⟨fun n => G.midMem (p.1 n) (q.1 n) (projZeroLeOne r), mulLeB2 G z p q r⟩
/-- 选取b控制乘n的积 -/
theorem mulLeB (p:P) (t:ℝ): ∃ b, ∀ n:ℕ, n*G.d z (G.midMem z p (projZeroLeOne (t/n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [mul108 G z p (mulGt22 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.valNonneg14 ..)
  refine (mul_le_mul_of_nonneg_left (coeMaxLeLe _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]
/-- 组合Germ数据得到mvPEqLam -/
noncomputable def mvPEqLam (p:P) (t:ℝ):Germ G z := ⟨fun n => G.midMem z p (projZeroLeOne (t/n)), mulLeB G z p t⟩
/-- 用evalIff定义dAt -/
def dAt (n:ℕ):TensVal (Germ G z) := (G.comapSm fun p:Germ G z => p.1 n).evalIff n (Nat.cast_nonneg n)
/-- 把d化为积 -/
theorem dAtEqMul (n:ℕ) (p q:Germ G z):(dAt G z n).d p q = n*G.d (p.1 n) (q.1 n) := by
  rw [dAt, TensVal.evalIffEqMul, TensVal.comapSm4]
/-- 最终满足商条件 -/
theorem iccNe {t:ℝ} (ht:0 ≤ t) :
    ∀ᶠ n:ℕ in hyperfilter ℕ, (n:ℝ) ≠ 0 ∧ t/n ∈ Set.Icc (0:ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0:(0:ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩
/-- 定义BoxSum -/
def BoxSum {Q:Type} (G₁:TensVal Q) (mvPEqLam:P → ℝ → Q):Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n:ℕ => n*G.d (G.midMem z p (s/n)) (G.midMem z p' (t/n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (mvPEqLam p s) (mvPEqLam p' t)))
/-- 选取Q满足G₁.distLeAdd -/
theorem blowupA: ∃ (Q:Type) (G₁:IccMaxD Q) (mvPEqLam:P → ℝ → Q), (∀ O, G.distLeAdd O → G₁.distLeAdd O) ∧
    (∀ x:LabTens P, G₁.val { x with y := fun v => mvPEqLam (x.y v) 1 } ≤ G.val x) ∧ BoxSum G z G₁.toTensVal mvPEqLam := by
  obtain ⟨F, hF, hmodAux⟩ := TensVal.exTendstoFilter (hyperfilter ℕ) (dAt G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b+b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.addBd12 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.orCommEq (p.1 n) z] at t
    rw [dAtEqMul]
    linarith [hb n, hb' n]
  have hd := TensVal.tendstoGt3 hF
  have hExp4: ∀ p q, ∀ r ∈ Set.Icc (0:ℝ) 1, F.d p (germ5 G z p q r) = r*F.d p q ∧
      F.d (germ5 G z p q r) q = (1-r)*F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1-r)).congr fun n => ?_)⟩
    · simp only [dAtEqMul, germ5, rE13 hr, mul108 G _ _ hr]; ring
    · simp only [dAtEqMul, germ5, rE13 hr, mul118 G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, germ5 G z, hExp4⟩, mvPEqLam G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact hmodAux O (Eventually.of_forall fun n => TensVal.distLeAdd.evalIff (TensVal.distLeAdd.comapSm hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [iccNe zero_le_one] with n ⟨hn, hr⟩
    have h := G.evalLePow x.T (fun _ => z) x.y (fun v => G.midMem z (x.y v) (1/n)) hr fun v => G.hIccEqMul _ _ _ hr
    rw [G.const x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n*G.val (labT x.T fun v => G.midMem z (x.y v) (projZeroLeOne (1/n))) = _
    rw [rE13 hr]
  · refine (hd (mvPEqLam G z p s) (mvPEqLam G z p' t)).congr' ?_
    filter_upwards [iccNe hs, iccNe ht] with n hs' ht'
    simp only [dAtEqMul, mvPEqLam, rE13 hs'.2, rE13 ht'.2]
namespace BoxSum
variable {G z} {Q:Type} {G₁:TensVal Q} {mvPEqLam:P → ℝ → Q} (h:BoxSum G z G₁ mvPEqLam)
include h
/-- 由同余性求G₁.d的值 -/
theorem mul261 (p:P) {s t:ℝ} (hs:0 ≤ s) (ht:0 ≤ t):G₁.d (mvPEqLam p s) (mvPEqLam p t) = |s-t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [iccNe hs, iccNe ht] with n hs' ht'
  rw [mul52 G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]
/-- 清分母，将d值化为t*G.d z p' -/
theorem mul276 (p p':P) {t:ℝ} (ht:0 ≤ t):G₁.d (mvPEqLam p 0) (mvPEqLam p' t) = t*G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [iccNe ht] with n ht'
  rw [zero_div, addBdEq _ (leftZeroLeOneEq G z p), mul108 G z p' ht'.2]
  field_simp [ht'.1]
/-- 清分母时用G.d p p'控制G₁.d -/
theorem leZeroLeOneLe (p p':P):G₁.d (mvPEqLam p 1) (mvPEqLam p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [iccNe zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (mulBd82 G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp
/-- 清分母，将G₁.d化为和 -/
theorem add203 {a b:P} (hab:G.d a b = G.d z a+G.d z b) {s t:ℝ} (hs:0 ≤ s) (ht:0 ≤ t) :
    G₁.d (mvPEqLam a s) (mvPEqLam b t) = s*G.d z a+t*G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [iccNe hs, iccNe ht] with n hs' ht'
  have t1 := G.addBd12 (G.midMem z a (s/n)) z (G.midMem z b (t/n))
  have t2 := G.addBd12 a (G.midMem z a (s/n)) b
  have t3A := G.addBd12 (G.midMem z a (s/n)) (G.midMem z b (t/n)) b
  rw [G.orCommEq _ z, mul108 G z a hs'.2, mul108 G z b ht'.2] at t1
  rw [G.orCommEq a (G.midMem ..), mul118 G z a hs'.2] at t2
  rw [mul118 G z b ht'.2] at t3A
  have he:G.d (G.midMem z a (s/n)) (G.midMem z b (t/n)) = s/n*G.d z a+t/n*G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]
/-- 清分母时用和控制幂 -/
theorem powBd286 (p q:P) {s t e:ℝ} (hs:0 ≤ s) (ht:0 ≤ t)
    (he:Tendsto (fun n:ℕ => n*(G.d q (G.midMem z p (t/n))-G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (mvPEqLam q s) (mvPEqLam p t)^2 ≤ (t*G.d z p)^2+2*(s*G.d z q)*e+(s*G.d z q)^2 := by
  have hinv:Tendsto (fun n:ℕ => (n:ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t*G.d z p)^2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2*G.d z q))).const_mul s)).add_const ((s*G.d z q)^2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [iccNe hs, iccNe ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have hcnAux := mul_le_mul_of_nonneg_left (powBd171 G z q hs' (G.midMem z p (t/n))) (sq_nonneg (n:ℝ))
  rw [mul108 G z p ht'] at hcnAux
  rw [mul_pow]
  refine hcnAux.trans_eq ?_
  field_simp
  ring
end BoxSum
end SubNonnegConvex
end APF
end

/- P.M18208 -/
section
open Finset Filter Topology
namespace APF
namespace SubNonnegConvex
variable {P:Type} {G:IccMaxD P}
/-- 化简核对Tendsto条件 -/
theorem tendstoGtHyperfilter3 {ψ:ℝ → ℝ} {ψ' r:ℝ} (h:HasDerivAt ψ ψ' r) (k:ℝ) :
    Tendsto (fun n:ℕ => n*(ψ (r+k/n)-ψ r)) (hyperfilter ℕ) (𝓝 (k*ψ')) := by
  have hc:Tendsto (fun n:ℕ => ‖(n:ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this
/-- 核对midMem对d的影响 -/
theorem add573 (a b q:P) {r τ:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (hτ:τ ∈ Set.Icc (0:ℝ) 1) :
    G.d q (G.midMem (G.midMem a b r) b τ) = G.d q (G.midMem a b (r+τ*(1-r))) := by
  have h0:0 ≤ τ*(1-r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm:r+τ*(1-r) ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (convexIccEq _ (valEqZero238 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [mul52 G a b hr hm, mul118 G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [mul118 G a b hm, mul118 G a b hr]; ring
/-- 核对midMem对d的影响 -/
theorem mul761 (a b q:P) {r τ:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (hτ:τ ∈ Set.Icc (0:ℝ) 1) :
    G.d q (G.midMem (G.midMem a b r) a τ) = G.d q (G.midMem a b (r-τ*r)) := by
  have h0:0 ≤ τ*r := mul_nonneg hτ.1 hr.1
  have hm:r-τ*r ∈ Set.Icc (0:ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (convexIccEq _ (valEqZero238 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [mul52 G a b hr hm, G.orCommEq _ a, mul108 G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.orCommEq _ a, G.orCommEq _ a, mul108 G a b hm, mul108 G a b hr]; ring
/-- 按条件分段定义evNIdl -/
noncomputable def evNIdl {Q:Type} (mvPEqLam:P → ℝ → Q) (a b:P) (α β t:ℝ):Q :=
  if 0 ≤ t then mvPEqLam b (t/β) else mvPEqLam a (-t/α)
namespace BoxSum
variable {Q:Type} {G₁:TensVal Q} {mvPEqLam:P → ℝ → Q}
/-- 分类，把G₁.d化为两项之差 -/
theorem srcEqConst {z a b:P} (h:BoxSum G z G₁ mvPEqLam) (hab:G.d a b = G.d z a+G.d z b) (ha:0 < G.d z a)
    (hb:0 < G.d z b) (s t:ℝ) :
    G₁.d (evNIdl mvPEqLam a b (G.d z a) (G.d z b) s) (evNIdl mvPEqLam a b (G.d z a) (G.d z b) t) = |s-t| := by
  have topA: ∀ s t:ℝ, 0 ≤ s → t < 0 → G₁.d (mvPEqLam a (-t/G.d z a)) (mvPEqLam b (s/G.d z b)) = s-t := fun s t hs ht => by
    rw [h.add203 hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold evNIdl
  split_ifs with hs ht ht
  · rw [h.mul261 b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.orCommEq, topA s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [topA t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.mul261 a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]
/-- 清分母时用和控制幂 -/
theorem powBd831 {a b q:P} {r κ:ℝ} (h:BoxSum G (G.midMem a b r) G₁ mvPEqLam) (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hab:0 < G.d a b) (hd:HasDerivAt (fun s => G.d q (G.midMem a b s)) (-κ*G.d a b) r) {s:ℝ} (hs:0 ≤ s)
    (t:ℝ):G₁.d (mvPEqLam q s) (evNIdl mvPEqLam a b (r*G.d a b) ((1-r)*G.d a b) t)^2 ≤
      t^2-2*(s*G.d q (G.midMem a b r))*κ*t+(s*G.d q (G.midMem a b r))^2 := by
  have hr':r ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold evNIdl
  split_ifs with ht
  · have hτ:0 ≤ t/((1-r)*G.d a b) := by positivity
    refine (h.powBd286 b q hs hτ ((tendstoGtHyperfilter3        hd (t/G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [iccNe hτ] with n         ⟨hn, hn'⟩
      rw [add573 a b q hr' hn', G.orCommEq       _ q]
      congr 4
      field_simp
    · rw [mul118 G a b hr', G.orCommEq _ q]
      field_simp
      ring
  · have hτ:0 ≤ -t/(r*G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.powBd286 a q hs hτ ((tendstoGtHyperfilter3 hd (t/G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [iccNe hτ] with n ⟨hn, hn'⟩
      rw [mul761 a b q hr' hn', G.orCommEq _ q]
      congr 4
      field_simp
      ring
    · rw [G.orCommEq _ a, mul108 G a b hr', G.orCommEq _ q]
      field_simp
      ring
/-- 环化简证线性组合验证Dist5 -/
theorem cosSin_2 {a b q:P} {r θ:ℝ} (h:BoxSum G (G.midMem a b r) G₁ mvPEqLam) (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hd:HasDerivAt (fun s => G.d q (G.midMem a b s)) (-Real.cos θ*G.d a b) r) (hab:0 < G.d a b)
    (hγ: ∀ s t, G₁.d (evNIdl mvPEqLam a b (r*G.d a b) ((1-r)*G.d a b) s)
      (evNIdl mvPEqLam a b (r*G.d a b) ((1-r)*G.d a b) t) = |s-t|) {s:ℝ} (hs:0 ≤ s) :
    Dist5 G₁ (evNIdl mvPEqLam a b (r*G.d a b) ((1-r)*G.d a b)) (mvPEqLam q s)
      (s • G.d q (G.midMem a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist: ∀ t:ℝ, dist (s • G.d q (G.midMem a b r) • !₂[Real.cos θ, Real.sin θ]:EuPl) !₂[t, 0] ^2 =
      t^2-2*(s*G.d q (G.midMem a b r))*Real.cos θ*t+(s*G.d q (G.midMem a b r))^2 := fun t => by
    simp only [distEqPow7, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s*G.d q (G.midMem a b r))^2*Real.sin_sq_add_cos_sq θ
  refine distH G₁ hγ (fun t => (h.powBd831 hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.valNonneg14 ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, evNIdl, ite_eq_left le_rfl, zero_div, G₁.orCommEq, h.mul276 b q hs, G.orCommEq _ q]
  ring
end BoxSum
/-- 分类证使G₁.d与dist p p'相等 -/
theorem distEqZero2 {Q₁:Type} {G₁:IccMaxD Q₁} {mvPEqLam:P → ℝ → Q₁} {a b q:P} {r θ:ℝ}
    (h:BoxSum G (G.midMem a b r) G₁.toTensVal mvPEqLam) (hr:r ∈ Set.Ioo (0:ℝ) 1) (hab:0 < G.d a b)
    (hd:HasDerivAt (fun s => G.d q (G.midMem a b s)) (-Real.cos θ*G.d a b) r) {A B Q:EuPl}
    (hA:A = !₂[-(r*G.d a b), 0]) (hB:B = !₂[(1-r)*G.d a b, 0])
    (hQ:Q = G.d q (G.midMem a b r) • !₂[Real.cos θ, Real.sin θ]) (hQ1Aux:0 < Q 1) {T:ℝ} (hT:1 < T) :
    ∃ f:EuPl → Q₁, (∀ p ∈ {w:EuPl | 0 ≤ w 1 ∧ w 1 < T*Q 1}, ∀ p' ∈ {w:EuPl | 0 ≤ w 1 ∧ w 1 < T*Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (mvPEqLam (![a, b, q] i) 1) = 0 := by
  have hr':r ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have hT0Aux:0 < T := one_pos.trans hT
  have hα:0 < r*G.d a b := mul_pos hr.1 hab
  have hβ:0 < (1-r)*G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha:G.d (G.midMem a b r) a = r*G.d a b := by rw [G.orCommEq, mul108 G a b hr']
  have hb := mul118 G a b hr'
  have hγ := h.srcEqConst (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have hCosSin := h.cosSin_2 hr hd hab hγ hT0Aux.le
  rw [← hQ] at hCosSin
  obtain ⟨f, hf, hExp4⟩ := exDifferentiableOnExp G₁ hγ (Q := T • Q) (mul_pos hT0Aux hQ1Aux) hCosSin
  have hFilter7: ∀ s, G₁.d (f !₂[s, 0]) (evNIdl mvPEqLam a b (r*G.d a b) ((1-r)*G.d a b) s) = 0 := fun s => by
    have := hExp4 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, leftZeroLeOneEq]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := hFilter7 (-(r*G.d a b))
    rwa [evNIdl, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := hFilter7 ((1-r)*G.d a b)
    rwa [evNIdl, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl:T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := hExp4 0 T⁻¹ hl
    have hptAux:((1-T⁻¹) • !₂[0, 0]+T⁻¹ • T • Q:EuPl) = Q := by
      ext i; fin_cases i <;> simp [hT0Aux.ne']
    rw [hptAux, evNIdl, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (mvPEqLam q 1) = 0
    rw [hf, G₁.orCommEq]
    refine valEqZero238 G₁ ⟨inv_nonneg.2 hT0Aux.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.mul276 b q zero_le_one, h.mul276 b q hT0Aux.le]
      field_simp
    · rw [h.mul261 q zero_le_one hT0Aux.le, h.mul276 b q hT0Aux.le, abs_of_nonpos (by linarith)]
      field_simp
      ring
/-- 构造Convex所需见证 -/
theorem convexBd (h:ℝ):Convex ℝ {w:EuPl | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0:ℝ) h).is_linear_preimage (f := fun w:EuPl => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
/-- 条件集属于𝓝 c -/
theorem funContMem {h:ℝ} {c:EuPl} (h0:0 < c 1) (h1:c 1 < h):{w:EuPl | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop:Continuous fun w:EuPl => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)
/-- 选取F控制和式 -/
theorem distNonneg (G:IccMaxD P) (a b q:P) (r θ:ℝ) (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hθ:θ ∈ Set.Ioo 0 Real.pi) (hab:0 < G.d a b) (hq:0 < G.d q (G.midMem a b r))
    (hd:HasDerivAt (fun s => G.d q (G.midMem a b s)) (-Real.cos θ*G.d a b) r)
    (A B Q c:EuPl) (hA:A = !₂[-(r*G.d a b), 0]) (hB:B = !₂[(1-r)*G.d a b, 0])
    (hQ:Q = G.d q (G.midMem a b r) • !₂[Real.cos θ, Real.sin θ]) (hc:0 < c 1) :
    ∃ F':Flat, F'.IsPoslyHomog ∧ (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧
      ∀ (x:LabTens P) (N ε:ℝ) (l:x.V → Fin 3 → ℝ), x.SuppLE N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i*(G.d (x.y v) (![a, b, q] i)^2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i)^2) ≤ ε^2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j-c } ≤ G.val x+ε*N := by
  obtain ⟨Q₁, G₁, mvPEqLam, hmodAux, hvalAux, hcone⟩ := blowupA G (G.midMem a b r)
  have hQ1Aux:0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT:1 < 1+c 1/Q 1 := lt_add_of_pos_right _ (div_pos hc hQ1Aux)
  have carrier15:(1+c 1/Q 1)*Q 1 = Q 1+c 1 := by field_simp
  obtain ⟨f, hf, hEvalLeSingle⟩ := distEqZero2 hcone hr hab hd hA hB hQ hQ1Aux hT
  rw [carrier15] at hf
  have hH := convexBd (Q 1+c 1)
  have hmem: ∀ i, ![A, B, Q] i ∈ {w:EuPl | 0 ≤ w 1 ∧ w 1 < Q 1+c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos hQ1Aux hc
    · simpa [hB] using add_pos hQ1Aux hc
    · simpa [hQ1Aux.le] using hc
  obtain ⟨F', hhom, discriminant6, hle⟩ := G₁.exFlat2 f _ hH c (funContMem hc (lt_add_of_pos_left _ hQ1Aux)) hf
  refine ⟨F', hhom, fun O hO => discriminant6 O (hmodAux O hO), fun x N ε l hN hε hl hvar => ?_⟩
  have homMove: ∀ v, G₁.d (mvPEqLam (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine bBd3 _ hε ((sumLeDist2 _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (hvar v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [convexIccEq _ (hEvalLeSingle i)]
    exact pow_le_pow_left₀ (G₁.valNonneg14 ..) (hcone.leZeroLeOneLe _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j-c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.logBdLeAdd (x := { x with y := fun v => mvPEqLam (x.y v) 1 }) hN _ hε homMove
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (hvalAux x) _))
end SubNonnegConvex
end APF
end

/- P.M03577 -/
section
open Finset Filter Topology
namespace APF
namespace Flat
variable (F:Flat) {V V':Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
/-- 化简验证ConvexOn -/
private theorem convexUniv3:ConvexOn ℝ Set.univ fun y:V → EuPl => F.g y := by
  have h := (F.polyGt (eqTens (A := Bool) (univ:Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [TensVal.g, div_eq_inv_mul, smul_eq_mul] using h
/-- 将g值化为F.g y -/
private theorem add408 (y:V → EuPl) (c:EuPl):F.g (fun v => y v+c) = F.g y :=
  congrArg (· / Real.log 2) (F.evalE10 (labT (eqTens (A := Bool) (univ:Finset V)) y) c)
/-- 推出F.g w+F.g z≤F.g y+F.g y' -/
private theorem addBd276 {W Z:Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y:V → EuPl} {y':V' → EuPl} {w:W → EuPl} {z:Z → EuPl} (hw:Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz:Set.range z ⊆ Set.range y ∩ Set.range y'):F.g w+F.g z ≤ F.g y+F.g y' := by
  classical
  let u:V ⊕ V' → EuPl := Sum.elim y y'
  let S:Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T:Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS: ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT: ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have hinterA: ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, hvAux⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (hvAux ▸ h' :)⟩, hvAux⟩
  have hNeA:(S ∩ T).Nonempty := (hinterA (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1:F.g w ≤ F.g fun a:(S ∪ T:Finset _) => u a := F.isEmptyZeroDivLe fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2:F.g z ≤ F.g fun a:(S ∩ T:Finset _) => u a := F.isEmptyZeroDivLe <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := hinterA c
    exact ⟨⟨a, ha⟩, h⟩
  have h3:(F.g fun a:S => u a) ≤ F.g y := F.isEmptyZeroDivLe <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4:(F.g fun a:T => u a) ≤ F.g y' := F.isEmptyZeroDivLe <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.addBd141 u S T hNeA]
/-- 比较g在y和y'处 -/
theorem hconvConvexLe {y:V → EuPl} {y':V' → EuPl} (h:Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv:Convex ℝ {z ∈ (Set.univ:Set (V → EuPl)) | F.g z ≤ F.g y'} := F.convexUniv3.convex_le _
  have hsub:(Set.univ.pi fun _:V => Set.range y') ⊆ {z ∈ (Set.univ:Set (V → EuPl)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.isEmptyZeroDivLe (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
/-- 归纳时用和式控制乘2的积 -/
theorem addLeRange3 (n:ℕ) (v:ℕ → EuPl) :
    2*F.g (fun i:Fin (n+1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i+1))+dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h:F.g (fun i:Fin (0+1) => v i) ≤ F.d (v 0) (v 0) :=
      F.isEmptyZeroDivLe (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.valEqZero35] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have hglue:F.g (fun i:Fin (n+1+1) => v i)+F.d (v 0) (v n) ≤
        F.g (fun i:Fin (n+1) => v i)+F.g ![v 0, v n, v (n+1)] := by
      refine F.addBd276 (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have htriAux := F.mulLeAdd17 (v 0) (v n) (v (n+1))
    simp only [F.d_eq_dist] at hglue htriAux
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]
/-- 用和定义univA -/
private noncomputable def univA (y:V → EuPl) (s:EuPl) (n:ℕ):ℝ :=
  F.g fun p:V × Fin (n+1) => y p.1+(p.2:ℝ) • s
/-- 以乘2的积约束和 -/
private theorem univBd6 [Nonempty V] (y:V → EuPl) (s:EuPl) (n:ℕ) :
    F.univA y s (n+2)+F.univA y s n ≤ 2*F.univA y s (n+1) := by
  have hstepA: ∀ (v:V) (j:ℕ), y v+(j:ℝ) • s+s = y v+((j+1:ℕ):ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.addBd276 (y := fun p:V × Fin (n+2) => y p.1+(p.2:ℝ) • s)
    (y' := fun p:V × Fin (n+2) => y p.1+(p.2:ℝ) • s+s)
    (w := fun p:V × Fin (n+3) => y p.1+(p.2:ℝ) • s)
    (z := fun p:V × Fin (n+1) => y p.1+(p.2:ℝ) • s+s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), hstepA v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (hstepA v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.add408, F.add408] at h
  rw [two_mul]
  exact h
/-- 归纳时用和控制F.univA -/
private theorem univBd3 [Nonempty V] (y:V → EuPl) (s:EuPl) (n:ℕ) :
    F.univA y s n ≤ F.univA y s 0+n*(F.univA y s 1-F.univA y s 0) := by
  have hMvPEqK: ∀ k, F.univA y s (k+1)-F.univA y s k ≤ F.univA y s 1-F.univA y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.univBd6 y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [hMvPEqK n]
/-- 化简得n*‖s‖≤F.univA y s n -/
private theorem normLeUniv [Nonempty V] (y:V → EuPl) (s:EuPl) (n:ℕ):n * ‖s‖ ≤ F.univA y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.insertIffLe (fun p:V × Fin (n+1) => y p.1+(p.2:ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.d_eq_dist] at h
  simpa [norm_smul, univA] using h
/-- 反证时用和控制F.g y+‖s‖ -/
theorem normLeAdd8 [Nonempty V] (y:V → EuPl) (s:EuPl) :
    F.g y + ‖s‖ ≤ F.g fun p:V × Bool => y p.1+if p.2 then s else 0 := by
  have h0:F.g y ≤ F.univA y s 0 := F.isEmptyZeroDivLe (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1:F.univA y s 1 ≤ F.g fun p:V × Bool => y p.1+if p.2 then s else 0 :=
    F.isEmptyZeroDivLe <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have equationA: ‖s‖ ≤ F.univA y s 1-F.univA y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.univA y s 0/(‖s‖ - (F.univA y s 1-F.univA y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.normLeUniv y s n, F.univBd3 y s n]
  linarith
/-- 由sum_univ_succ推得sumGt27 -/
theorem sumGt27 {n:ℕ} (c:EuPl) (s:Fin n → EuPl) :
    ∑ i, ‖s i‖ ≤ F.g fun b:Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.valNonneg17 _
  | succ n ih =>
    have haddAux := F.normLeAdd8 (fun b:Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (haddAux.trans (F.isEmptyZeroDivLe ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel
/-- 用商控制F.g -/
theorem midptLeAdd [Nonempty V] [Nonempty V'] (y:V → EuPl) (y':V' → EuPl) :
    F.g (fun p:V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y+F.g y')/2 := by
  have h := F.convexUniv3.2 (Set.mem_univ fun p:V × V' => y p.1) (Set.mem_univ fun p:V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e:(fun p:V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1/2:ℝ) • (fun p:V × V' => y p.1)+(1/2:ℝ) • fun p:V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1:(F.g fun p:V × V' => y p.1) ≤ F.g y := F.isEmptyZeroDivLe (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2:(F.g fun p:V × V' => y' p.2) ≤ F.g y' := F.isEmptyZeroDivLe (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith
/-- 用外延性得F.g y≤Vleft y -/
theorem vleftBd3 [Nonempty V] (y:V → EuPl):F.g y ≤ Vleft y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := rangeLeVleft y hε
  have e:v '' Set.Iic n = Set.range fun i:Fin (n+1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.hconvConvexLe (e ▸ h1), F.addLeRange3 n v]
/-- 双向比较得F.g y=Vleft y -/
theorem vleftE [Nonempty V] (y:V → EuPl):F.g y = Vleft y := by
  refine le_antisymm (F.vleftBd3 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := convexLeSum y (half_pos hε)
  have h3 := F.hconvConvexLe (y := fun b:Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.sumGt27 c s, F.midptLeAdd y fun v => -y v, F.vleftBd3 fun v => -y v, vleft6 y]
end Flat
end APF
end

/- P.M63361 -/
section
open Finset Filter Topology
namespace APF
namespace IccMaxD
variable {P:Type} (G:IccMaxD P)
/-- 核验张量赋值中的midMem -/
theorem mul52 (p q:P) {r s:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) (hs:s ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem p q r) (G.midMem p q s) = |r-s| * G.d p q :=
  SubNonnegConvex.mul52 G p q hr hs
/-- 用和控制G.d -/
theorem addBd94 (p q p' q':P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) :
    G.d (G.midMem p q r) (G.midMem p' q' r) ≤ (1-r)*G.d p p'+r*G.d q q' :=
  SubNonnegConvex.addBd94 G p q p' q' hr
/-- 验证张量赋值的ConvexOn -/
theorem convexGt2 (a b q:P):ConvexOn ℝ (Set.Icc (0:ℝ) 1) fun s => G.d q (G.midMem a b s) :=
  SubNonnegConvex.convexGt2 G a b q
/-- 选取r满足DifferentiableAt -/
theorem differentiableAtGt (a b q:P) {r₀ r₁:ℝ} (h0:0 ≤ r₀) (h:r₀ < r₁) (h1:r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.midMem a b s)) r :=
  SubNonnegConvex.differentiableAtGt G a b q h0 h h1
/-- 选取F控制和式 -/
theorem distNonneg (a b q:P) (r θ:ℝ) (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hθ:θ ∈ Set.Ioo 0 Real.pi) (hab:0 < G.d a b) (hq:0 < G.d q (G.midMem a b r))
    (hd:HasDerivAt (fun s => G.d q (G.midMem a b s)) (-Real.cos θ*G.d a b) r)
    (A B Q c:EuPl) (hA:A = !₂[-(r*G.d a b), 0]) (hB:B = !₂[(1-r)*G.d a b, 0])
    (hQ:Q = G.d q (G.midMem a b r) • !₂[Real.cos θ, Real.sin θ]) (hc:0 < c 1) :
    ∃ F':Flat, F'.IsPoslyHomog ∧ (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧
      ∀ (x:LabTens P) (N ε:ℝ) (l:x.V → Fin 3 → ℝ), x.SuppLE N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i*(G.d (x.y v) (![a, b, q] i)^2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i)^2) ≤ ε^2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j-c } ≤ G.val x+ε*N :=
  SubNonnegConvex.distNonneg G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc
end IccMaxD
end APF
end

/- P.M94712 -/
section
open Set
namespace APF
namespace AbsNonposIcc
variable {P:Type}
/-- 用和控制乘(p+q)的积 -/
theorem powBd296 (F:TensVal P) {x c v:P} {p q:ℝ} (h₁:F.d x c = p) (h₂:F.d c v = q) (h:F.d x v = p+q)
    (z:P):(p+q)*F.d c z^2 ≤ q*F.d x z^2+p*F.d v z^2-p*q*(p+q) := by
  have hp:0 ≤ p := h₁ ▸ F.valNonneg14 _ _
  have hq:0 ≤ q := h₂ ▸ F.valNonneg14 _ _
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · obtain rfl:p = 0 := by linarith
    obtain rfl:q = 0 := by linarith
    simp
  have hr:p/(p+q) ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one h0).2 (by linarith)⟩
  have key := F.distBd5 (x := x) (v := v) (c := c) hr (by rw [h₁, h]; field_simp)
    (by rw [h₂, h]; field_simp; ring) z
  have := mul_le_mul_of_nonneg_left key h0.le
  refine this.trans_eq ?_
  rw [h]
  field_simp
  ring
/-- 要求SideD含toAffPt及cd -/
structure SideD (F:TensVal P) (L:ℝ) (A B C D:P):Prop where
  differentiableOnE:F.d A B = L
  toAffPt:F.d B C = L
  cd:F.d C D = L
  uniformPointsSucc:F.d D A = L
  ac:F.d A C^2 = 2*L^2
  valLePow:F.d B D^2 = 2*L^2
/-- 双向比较得SideD F L A B C D -/
theorem valNonnegBd (F:TensVal P) {L:ℝ} {A B C D:P} (differentiableOnE:F.d A B ≤ L) (toAffPt:F.d B C ≤ L)
    (cd:F.d C D ≤ L) (uniformPointsSucc:F.d D A ≤ L) (h:2 * √2*L ≤ F.d A C+F.d B D):SideD F L A B C D := by
  have hL:0 ≤ L := (F.valNonneg14 _ _).trans differentiableOnE
  have hq := F.distBd4 A B C D
  have hs:8*L^2 ≤ (F.d A C+F.d B D)^2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, show (2:ℝ)^2*2 = 8 by norm_num] at this
  have h1 := pow_le_pow_left₀ (F.valNonneg14 _ _) differentiableOnE 2
  have h2 := pow_le_pow_left₀ (F.valNonneg14 _ _) toAffPt 2
  have h3 := pow_le_pow_left₀ (F.valNonneg14 _ _) cd 2
  have h4 := pow_le_pow_left₀ (F.valNonneg14 _ _) uniformPointsSucc 2
  have hd:(F.d A C-F.d B D)^2 ≤ 0 := by nlinarith
  have he:F.d A C = F.d B D := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hd (sq_nonneg _)))
  rw [he] at hq hs
  have side: ∀ {s:ℝ}, 0 ≤ s → s ≤ L → L^2 ≤ s^2 → s = L := fun h0 h1 h2 =>
    le_antisymm h1 (le_of_sq_le_sq h2 h0)
  refine ⟨side (F.valNonneg14 _ _) differentiableOnE ?_, side (F.valNonneg14 _ _) toAffPt ?_, side (F.valNonneg14 _ _) cd ?_,
    side (F.valNonneg14 _ _) uniformPointsSucc ?_, ?_, ?_⟩
  all_goals try rw [he]
  all_goals nlinarith
namespace SideD
variable {F:TensVal P} {G:IccMaxD P} {L:ℝ} {A B C D:P}
/-- 张量赋值中有0≤L -/
theorem valNonneg3 (h:SideD F L A B C D):0 ≤ L := h.differentiableOnE ▸ F.valNonneg14 _ _
/-- 推出SideD F L B C D A -/
theorem toAffPt22 (h:SideD F L A B C D):SideD F L B C D A :=
  ⟨h.toAffPt, h.cd, h.uniformPointsSucc, h.differentiableOnE, h.valLePow, F.orCommEq A C ▸ h.ac⟩
/-- 推出SideD F L B A D C -/
theorem eval74 (h:SideD F L A B C D):SideD F L B A D C :=
  ⟨F.orCommEq A B ▸ h.differentiableOnE, F.orCommEq D A ▸ h.uniformPointsSucc, F.orCommEq C D ▸ h.cd, F.orCommEq B C ▸ h.toAffPt, h.valLePow, h.ac⟩
/-- 用幂控制L^2/2 -/
theorem powBd744 (h:SideD G.toTensVal L A B C D):L^2/2 ≤ G.d (G.midMem A C (1/2)) B^2 := by
  have hr:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₁, h₂⟩ := G.hIccEqMul A C _ hr
  have hD := G.distBd5 hr h₁ h₂ D
  have ht := G.addBd12 B (G.midMem A C (1/2)) D
  rw [G.orCommEq A D, h.uniformPointsSucc, h.cd, h.ac] at hD
  rw [G.orCommEq B (G.midMem A C (1/2))] at ht
  have := pow_le_pow_left₀ (G.valNonneg14 _ _) ht 2
  rw [h.valLePow] at this
  nlinarith [sq_nonneg (G.d (G.midMem A C (1/2)) B-G.d (G.midMem A C (1/2)) D)]
/-- 用G.d控制乘(1-t)的积 -/
theorem mulBd157 (h:SideD G.toTensVal L A B C D) {t:ℝ} (h0:0 ≤ t) (h1:t ≤ 1/2) :
    (1-t)*L ≤ G.d (G.midMem A C t) B := by
  have hr:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ht:t ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
  have hL := h.valNonneg3
  rcases hL.eq_or_lt with rfl | hL'
  · simpa using G.valNonneg14 _ _
  have he:0 < G.d A C := by
    refine (G.valNonneg14 _ _).lt_of_ne' fun h0 => ?_
    have := h.ac
    rw [h0] at this
    nlinarith
  have e₁:G.d (G.midMem A C t) (G.midMem A C (1/2)) = (1/2-t)*G.d A C := by
    rw [G.mul52 A C ht hr, abs_of_nonpos (by linarith), neg_sub]
  have key := powBd296 G.toTensVal e₁ (G.hIccEqMul A C _ hr).2 (by rw [(G.hIccEqMul A C t ht).2]; ring) B
  rw [G.orCommEq C B, h.toAffPt] at key
  have hm := mul_le_mul_of_nonneg_left h.powBd744 (show 0 ≤ 1-t by linarith)
  have keyA:(1-t)*G.d (G.midMem A C (1/2)) B^2 ≤ G.d (G.midMem A C t) B^2/2+(1/2-t)*L^2 -
      (1/2-t)*(1-t)*G.d A C^2/2 := le_of_mul_le_mul_left (by linarith) he
  rw [h.ac] at keyA
  refine le_of_sq_le_sq ?_ (G.valNonneg14 _ _)
  nlinarith [sq_nonneg (t*L)]
/-- 改写得L^2*((1-r)^2+1)≤G.d u C^2 -/
theorem powBd569 (h:SideD G.toTensVal L A B C D) {u:P} {r:ℝ} (hr:0 ≤ r) (h₁:G.d A u = r*L)
    (h₂:G.d u B = (1-r)*L):L^2*((1-r)^2+1) ≤ G.d u C^2 := by
  have hL := h.valNonneg3
  have key: ∀ t, 0 < t → t ≤ 1/2 → L^2*((1-r)^2+1) ≤ G.d u C^2+t*(2*L^2) := fun t h0 h1 => by
    have ht:t ∈ Icc (0:ℝ) 1 := ⟨h0.le, by linarith⟩
    have hcnAux := G.distBd5 ht (G.hIccEqMul A C t ht).1 (G.hIccEqMul A C t ht).2 u
    have htrAux := G.addBd12 (G.midMem A C t) u B
    have hB := h.mulBd157 h0.le h1
    rw [h₁, h.ac, G.orCommEq C u] at hcnAux
    have hu:(r-t)*L ≤ G.d (G.midMem A C t) u := by linarith
    have := mul_le_mul_of_nonneg_left hu (mul_nonneg hr hL)
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [sq_nonneg (G.d (G.midMem A C t) u-r*L)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp:0 < 2*L^2+1 := by positivity
  refine (key (min (1/2) (ε/(2*L^2+1))) (by positivity) (min_le_left ..)).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith
/-- 线性组合得L≤G.d z u -/
theorem lBd6 (h:SideD G.toTensVal L A B C D) {z u:P} {r:ℝ} (hr:r ≤ 1) (z₁:G.d A z = r*L)
    (z₂:G.d z B = (1-r)*L) (u₁:G.d D u = r*L) (lamSm:G.d u C = (1-r)*L):L ≤ G.d z u := by
  have hz := h.eval74.powBd569 (u := z) (r := 1-r) (by linarith) (G.orCommEq z B ▸ z₂)
    (by rw [G.orCommEq, z₁]; ring)
  have hu := h.toAffPt22.toAffPt22.powBd569 (u := u) (r := 1-r) (by linarith) (G.orCommEq u C ▸ lamSm)
    (by rw [G.orCommEq, u₁]; ring)
  have hq := G.distBd4 A z u D
  rw [z₁, G.orCommEq u D, u₁, h.uniformPointsSucc, G.orCommEq A u] at hq
  refine le_of_sq_le_sq ?_ (G.valNonneg14 _ _)
  nlinarith
end SideD
end AbsNonposIcc
end APF
end

/- P.M95223 -/
section
open Set
namespace APF
namespace AbsNonposIcc
variable {P:Type} {F:TensVal P} {G:IccMaxD P} {L:ℝ} {A B C D:P}
/-- 由G.midMem构造sideD -/
def sideD (G:IccMaxD P) (A B C D:P) (x y:ℝ):P := G.midMem (G.midMem A B x) (G.midMem D C x) y
/-- 用L控制G.d -/
theorem lBd12 (toAffPt:G.d B C ≤ L) (uniformPointsSucc:G.d D A ≤ L) {x:ℝ} (hx:x ∈ Icc (0:ℝ) 1) :
    G.d (G.midMem A B x) (G.midMem D C x) ≤ L := by
  have h := G.addBd94 A B D C hx
  rw [G.orCommEq A D] at h
  nlinarith [hx.1, hx.2]
/-- 用x'控制G.d -/
theorem addBd194 (differentiableOnE:G.d A B ≤ L) (toAffPt:G.d B C ≤ L) (cd:G.d C D ≤ L) (uniformPointsSucc:G.d D A ≤ L)
    {x y x' y':ℝ} (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1) (hx':x' ∈ Icc (0:ℝ) 1)
    (hy':y' ∈ Icc (0:ℝ) 1) :
    G.d (sideD G A B C D x y) (sideD G A B C D x' y') ≤ |x-x'| * L + |y-y'| * L := by
  refine (G.addBd12 _ (sideD G A B C D x' y) _).trans (add_le_add ?_ ?_)
  · have h := G.addBd94 (G.midMem A B x) (G.midMem D C x) (G.midMem A B x') (G.midMem D C x') hy
    rw [G.mul52 A B hx hx', G.mul52 D C hx hx', G.orCommEq D C] at h
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differentiableOnE (abs_nonneg (x-x'))) (sub_nonneg.2 hy.2)
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cd (abs_nonneg (x-x'))) hy.1
    unfold sideD
    linarith
  · rw [sideD, sideD, G.mul52 _ _ hy hy']
    exact mul_le_mul_of_nonneg_left (lBd12 toAffPt uniformPointsSucc hx') (abs_nonneg _)
/-- 以乘L^2的积约束幂 -/
theorem powBd768 {u v p:P} {r s h:ℝ} (hL:0 ≤ L) (huv:L ≤ G.d u v) (hr:r ∈ Icc (0:ℝ) 1)
    (hu:G.d u p^2 ≤ L^2*(s^2+h)) (hvAux:G.d v p^2 ≤ L^2*((1-s)^2+h)) :
    G.d (G.midMem u v r) p^2 ≤ L^2*((r-s)^2+h) := by
  have hcnAux := G.distBd5 hr (G.hIccEqMul u v r hr).1 (G.hIccEqMul u v r hr).2 p
  have h₁ := mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hr.2)
  have h₂ := mul_le_mul_of_nonneg_left hvAux hr.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL huv 2) (mul_nonneg hr.1 (sub_nonneg.2 hr.2))
  linarith
/-- 要求SuccH含a及b -/
structure SuccH (F:TensVal P) (L:ℝ) (A B C D p:P) (ξ η:ℝ):Prop where
  a:F.d A p^2 ≤ L^2*(ξ^2+η^2)
  b:F.d B p^2 ≤ L^2*((1-ξ)^2+η^2)
  c:F.d C p^2 ≤ L^2*((1-ξ)^2+(1-η)^2)
  d:F.d D p^2 ≤ L^2*(ξ^2+(1-η)^2)
namespace SideD
/-- 双向比较，将d值化为L -/
theorem lE16 (h:SideD G.toTensVal L A B C D) {x:ℝ} (hx:x ∈ Icc (0:ℝ) 1) :
    G.d (G.midMem A B x) (G.midMem D C x) = L := by
  have suppEqUpdate:G.d D C = L := G.orCommEq C D ▸ h.cd
  refine le_antisymm (lBd12 h.toAffPt.le h.uniformPointsSucc.le hx) (h.lBd6 hx.2 ?_ ?_ ?_ ?_)
  exacts [h.differentiableOnE ▸ (G.hIccEqMul A B x hx).1, h.differentiableOnE ▸ (G.hIccEqMul A B x hx).2, suppEqUpdate ▸ (G.hIccEqMul D C x hx).1,
    suppEqUpdate ▸ (G.hIccEqMul D C x hx).2]
/-- 以乘L^2的积约束幂 -/
theorem powBd913 (h:SideD G.toTensVal L A B C D) {p:P} {ξ η x y:ℝ} (hp:SuccH G.toTensVal L A B C D p ξ η)
    (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1) :
    G.d (sideD G A B C D x y) p^2 ≤ L^2*((x-ξ)^2+(y-η)^2) := by
  have h₁ := powBd768 h.valNonneg3 h.differentiableOnE.ge hx hp.a hp.b
  have h₂ := powBd768 h.valNonneg3 (G.orCommEq C D ▸ h.cd.ge) hx hp.d hp.c
  rw [add_comm] at h₁ h₂ ⊢
  exact powBd768 h.valNonneg3 (h.lE16 hx).ge hy h₁ h₂
/-- 化简得SuccH F L A B C D A 0 0 -/
theorem side5 (h:SideD F L A B C D):SuccH F L A B C D A 0 0 :=
  ⟨by simp [F.valEqZero35], by simp [F.orCommEq B A, h.differentiableOnE], by rw [F.orCommEq, h.ac]; linarith, by simp [h.uniformPointsSucc]⟩
/-- 化简得SuccH F L A B C D B 1 0 -/
theorem side3 (h:SideD F L A B C D):SuccH F L A B C D B 1 0 :=
  ⟨by simp [h.differentiableOnE], by simp [F.valEqZero35], by simp [F.orCommEq C B, h.toAffPt], by rw [F.orCommEq, h.valLePow]; linarith⟩
/-- 化简得SuccH F L A B C D C 1 1 -/
theorem side2 (h:SideD F L A B C D):SuccH F L A B C D C 1 1 :=
  ⟨by rw [h.ac]; linarith, by simp [h.toAffPt], by simp [F.valEqZero35], by simp [F.orCommEq D C, h.cd]⟩
/-- 化简得SuccH F L A B C D D 0 1 -/
theorem side4 (h:SideD F L A B C D):SuccH F L A B C D D 0 1 :=
  ⟨by simp [F.orCommEq A D, h.uniformPointsSucc], by rw [h.valLePow]; linarith, by simp [h.cd], by simp [F.valEqZero35]⟩
/-- 构造SuccH所需见证 -/
theorem powTransEq (h:SideD G.toTensVal L A B C D) {x y:ℝ} (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1) :
    SuccH G.toTensVal L A B C D (sideD G A B C D x y) x y := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [G.orCommEq]
  · exact (h.powBd913 h.side5 hx hy).trans_eq (by ring)
  · exact (h.powBd913 h.side3 hx hy).trans_eq (by ring)
  · exact (h.powBd913 h.side2 hx hy).trans_eq (by ring)
  · exact (h.powBd913 h.side4 hx hy).trans_eq (by ring)
/-- 用G.d控制L -/
theorem lBd11 (h:SideD G.toTensVal L A B C D) :
    L ≤ G.d (sideD G A B C D 0 (1/2)) (sideD G A B C D 1 (1/2)) := by
  have hL := h.valNonneg3
  have hm:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hl := h.powTransEq (left_mem_Icc.2 zero_le_one) hm
  have hr := h.powTransEq (right_mem_Icc.2 zero_le_one) hm
  have mulReal: ∀ {u v m:P}, G.d u v = L → G.d u m^2 ≤ (L/2)^2 → G.d v m^2 ≤ (L/2)^2 →
      G.d u m = 1/2*L ∧ G.d m v = (1-1/2)*L := fun {u v m} huv hu hvAux => by
    have h₁ := le_of_sq_le_sq hu (by positivity)
    have h₂ := le_of_sq_le_sq hvAux (by positivity)
    have h₃ := G.addBd12 u m v
    rw [G.orCommEq v m] at h₂
    constructor <;> linarith
  obtain ⟨l₁, l₂⟩ := mulReal h.uniformPointsSucc (hl.d.trans_eq (by ring)) (hl.a.trans_eq (by ring))
  obtain ⟨r₁, r₂⟩ := mulReal (G.orCommEq B C ▸ h.toAffPt) (hr.c.trans_eq (by ring)) (hr.b.trans_eq (by ring))
  exact h.toAffPt22.toAffPt22.toAffPt22.lBd6 (by norm_num) l₁ l₂ r₁ r₂
/-- 用幂控制乘L^2的积 -/
theorem powBd537 (h:SideD G.toTensVal L A B C D) {x x':ℝ} (hx:x ∈ Icc (0:ℝ) 1)
    (hx':x' ∈ Icc (0:ℝ) 1) :
    L^2*(x-x')^2 ≤ G.d (sideD G A B C D x (1/2)) (sideD G A B C D x' (1/2))^2 := by
  wlog hle:x ≤ x' generalizing x x'
  · rw [G.orCommEq, ← neg_sub, neg_sq]
    exact this hx' hx (not_le.1 hle).le
  have hm:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h₀ := addBd194 h.differentiableOnE.le h.toAffPt.le h.cd.le h.uniformPointsSucc.le (left_mem_Icc.2 zero_le_one) hm hx hm
  have h₁ := addBd194 h.differentiableOnE.le h.toAffPt.le h.cd.le h.uniformPointsSucc.le hx' hm (right_mem_Icc.2 zero_le_one) hm
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx.1])] at h₀
  rw [sub_self, abs_zero, abs_of_nonpos (by linarith [hx'.2])] at h₁
  have t₁ := G.addBd12 (sideD G A B C D 0 (1/2)) (sideD G A B C D x (1/2)) (sideD G A B C D 1 (1/2))
  have t₂ := G.addBd12 (sideD G A B C D x (1/2)) (sideD G A B C D x' (1/2)) (sideD G A B C D 1 (1/2))
  have := pow_le_pow_left₀ (mul_nonneg h.valNonneg3 (sub_nonneg.2 hle))
    (show L*(x'-x) ≤ G.d (sideD G A B C D x (1/2)) (sideD G A B C D x' (1/2)) by linarith [h.lBd11]) 2
  linarith
/-- 用幂控制乘L^2的积 -/
theorem powBd683 (h:SideD G.toTensVal L A B C D) {p:P} {ξ η x y:ℝ} (hp:SuccH G.toTensVal L A B C D p ξ η)
    (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1)
    (hmid:L^2*((x-ξ)^2+(1/2-η)^2) ≤ G.d (sideD G A B C D x (1/2)) p^2) :
    L^2*((x-ξ)^2+(y-η)^2) ≤ G.d (sideD G A B C D x y) p^2 := by
  have hm:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have col: ∀ {s t:ℝ}, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
      G.d (sideD G A B C D x s) (sideD G A B C D x t) = |s-t| * L := fun hs ht => by
    rw [sideD, sideD, G.mul52 _ _ hs ht, h.lE16 hx]
  rcases h.valNonneg3.eq_or_lt with rfl | hL
  · simpa using sq_nonneg _
  obtain ⟨e, he, s, hs, h₁, h₂, h₃, hidAux⟩: ∃ e ∈ Icc (0:ℝ) 1, ∃ s ≥ 0, |y-1/2| = s ∧ |1/2-e| = 1/2 ∧
      |y-e| = s+1/2 ∧
      (s+1/2)*(1/2-η)^2 = (y-η)^2/2+s*(e-η)^2-s*(s+1/2)/2 := by
    rcases le_total y (1/2) with hle | hle
    · refine ⟨1, right_mem_Icc.2 zero_le_one, 1/2-y, by linarith, ?_, by norm_num, ?_, by ring⟩
      · rw [abs_of_nonpos (by linarith), neg_sub]
      · rw [abs_of_nonpos (by linarith [hy.2])]; ring
    · refine ⟨0, left_mem_Icc.2 zero_le_one, y-1/2, by linarith, abs_of_nonneg (by linarith), by norm_num, ?_,
        by ring⟩
      rw [abs_of_nonneg (by linarith [hy.1])]; ring
  have key := powBd296 G.toTensVal (col hy hm) (col hm he) (by rw [col hy he, h₁, h₂, h₃]; ring) p
  rw [h₁, h₂] at key
  have keyA:(s+1/2)*G.d (sideD G A B C D x (1/2)) p^2 ≤ G.d (sideD G A B C D x y) p^2/2 +
      s*G.d (sideD G A B C D x e) p^2-s*(s+1/2)*L^2/2 := le_of_mul_le_mul_left (by linarith) hL
  have h₄ := mul_le_mul_of_nonneg_left (h.powBd913 hp hx he) hs
  have h₅ := mul_le_mul_of_nonneg_left hmid (show 0 ≤ s+1/2 by linarith)
  have h₆ := congrArg (L^2 * ·) hidAux
  beta_reduce at h₆
  linarith
/-- 用幂控制乘L^2的积 -/
theorem powBd899 (h:SideD G.toTensVal L A B C D) {x y x' y':ℝ} (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1)
    (hx':x' ∈ Icc (0:ℝ) 1) (hy':y' ∈ Icc (0:ℝ) 1) :
    L^2*((x-x')^2+(y-y')^2) ≤ G.d (sideD G A B C D x y) (sideD G A B C D x' y')^2 := by
  have hm:(1/2:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine h.powBd683 (h.powTransEq hx' hy') hx hy ?_
  have := h.powBd683 (h.powTransEq hx hm) hx' hy' (by simpa using h.powBd537 hx' hx)
  rw [G.orCommEq]
  linarith
/-- 双向比较，把幂化为积 -/
theorem pow135 (h:SideD G.toTensVal L A B C D) {p:P} {ξ η x y:ℝ} (hp:SuccH G.toTensVal L A B C D p ξ η)
    (hξ:ξ ∈ Icc (0:ℝ) 1) (hη:η ∈ Icc (0:ℝ) 1) (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1) :
    G.d (sideD G A B C D x y) p^2 = L^2*((x-ξ)^2+(y-η)^2) := by
  refine le_antisymm (h.powBd913 hp hx hy) ((h.powBd899 hx hy hξ hη).trans (pow_le_pow_left₀ (G.valNonneg14 _ _) ?_ 2))
  have h0:G.d (sideD G A B C D ξ η) p = 0 :=
    pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using h.powBd913 hp hξ hη) (sq_nonneg _))
  have := G.addBd12 (sideD G A B C D x y) p (sideD G A B C D ξ η)
  rwa [G.orCommEq p, h0, add_zero] at this
end SideD
end AbsNonposIcc
end APF
end

/- P.M80901 -/
section
open Set Filter Topology
namespace APF
namespace AbsNonposIcc
/-- 化简证使π n q与x n相等 -/
theorem icc11 {P:ℕ → Type} (G: ∀ n, IccMaxD (P n)) (o: ∀ n, P n) (𝒰:Ultrafilter ℕ) :
    ∃ (Q:Type) (H:IccMaxD Q) (π: ∀ n, Q → P n),
      (∀ x: ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0:ℝ) 1, π n (H.midMem p q r) = (G n).midMem (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x: ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd: ∀ p q:Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b+b', fun n => ((G n).addBd12 _ (o n) _).trans (add_le_add ((G n).orCommEq _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := TensVal.exTendstoFilter 𝒰 (fun n => (G n).comapSm fun q:Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [TensVal.comapSm4]; exact hb n
  have lim: ∀ p q:Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [TensVal.comapSm4] using TensVal.tendstoGt3 hF p q
  have hIcc6: ∀ p q:Q, ∀ r ∈ Icc (0:ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).midMem (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b+b', fun n => ((G n).addBd12 _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).hIccEqMul _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).valNonneg14 _ _) hr.2).trans (hb' n)
  let midMem:Q → Q → ℝ → Q := fun p q r =>
    if hr:r ∈ Icc (0:ℝ) 1 then ⟨fun n => (G n).midMem (p.1 n) (q.1 n) r, hIcc6 p q r hr⟩ else p
  have hExp4: ∀ n p q, ∀ r ∈ Icc (0:ℝ) 1, (midMem p q r).1 n = (G n).midMem (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [midMem, dite_eq_left hr]
  refine ⟨Q, ⟨F, midMem, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, hExp4, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [hExp4 n p q r hr, ((G n).hIccEqMul _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1-r)).congr fun n => ?_)
    rw [hExp4 n p q r hr, ((G n).hIccEqMul _ _ r hr).2]
variable {Λ P:Type} {pos:Λ → EuPl} {R:ℝ} {c:Bool → Bool → Λ}
/-- 取mvPolyEqEval为(t+R)/(2*R) -/
noncomputable def mvPolyEqEval (R t:ℝ):ℝ := (t+R)/(2*R)
/-- 线性组合证mvPolyEqEval属于Icc -/
theorem iccMem8 (hR:0 < R) {t:ℝ} (ht: |t| ≤ R):mvPolyEqEval R t ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩
/-- 清分母，把积化为差 -/
theorem mulEqSub4 (hR:0 < R) (s t:ℝ):(mvPolyEqEval R s-mvPolyEqEval R t)*(2*R) = s-t := by
  unfold mvPolyEqEval; field_simp; ring
/-- 清分母得mvPolyEqEval R R=1 -/
theorem one170 (hR:0 < R):mvPolyEqEval R R = 1 := by
  unfold mvPolyEqEval; field_simp; ring
/-- 化简得mvPolyEqEval R (-R)=0 -/
theorem valEqZero262:mvPolyEqEval R (-R) = 0 := by simp [mvPolyEqEval]
/-- 环化简，把幂化为积 -/
theorem intIoi (hR:0 < R) (a b:EuPl) :
    dist a b^2 = (2*R)^2*((mvPolyEqEval R (a 0)-mvPolyEqEval R (b 0))^2+(mvPolyEqEval R (a 1)-mvPolyEqEval R (b 1))^2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← mulEqSub4 hR (a 0),
    ← mulEqSub4 hR (a 1)]
  ring
/-- 由sideD构造exMatTr -/
noncomputable def exMatTr (G:IccMaxD P) (k:Bool → Bool → P) (R:ℝ) (a:EuPl):P :=
  sideD G (k false false) (k true false) (k true true) (k false true) (mvPolyEqEval R (a 0)) (mvPolyEqEval R (a 1))
/-- 用距离控制G.d -/
def ElimExp (pos:Λ → EuPl) (c:Bool → Bool → Λ) (G:IccMaxD P) (ι:Λ → P):Prop :=
  ∀ p q:Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)
section
variable (hR:0 < R) (hc: ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc
/-- 线性组合得i=i'∧j=j' -/
theorem aE23 {i j i' j':Bool} (h:c i j = c i' j'):i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0:(if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1:(if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith
/-- 用距离控制G.d -/
theorem ElimExp.distBd6 {G:IccMaxD P} {ι:Λ → P} (h:ElimExp pos c G ι) (i j:Bool) {p:Λ} (hp:p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := aE23 hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he
/-- 分情形，把幂化为积 -/
theorem distEqPow8 (i j:Bool) (a:EuPl):dist (pos (c i j)) a^2 =
    (2*R)^2*(((if i then 1 else 0)-mvPolyEqEval R (a 0))^2+((if j then 1 else 0)-mvPolyEqEval R (a 1))^2) := by
  rw [intIoi hR, hc]
  cases i <;> cases j <;> simp [one170 hR, valEqZero262]
/-- 分情形时用2*R控制G.d -/
theorem ElimExp.resultantIffRoots {G:IccMaxD P} {ι:Λ → P} (h:ElimExp pos c G ι) {i j i' j':Bool} (hij:(i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2*R := by
  refine (h.distBd6 hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := aE23 hR hc he
    cases i <;> cases j <;> rfl
  · rw [distEqPow8 hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [one170 hR, valEqZero262] at hij ⊢
/-- 用两项之差控制G.d -/
theorem ElimExp.addBd143 {G:IccMaxD P} {ι:Λ → P} (h:ElimExp pos c G ι) {a a':EuPl} (ha: ∀ i, |a i| ≤ R)
    (ha': ∀ i, |a' i| ≤ R) :
    G.d (exMatTr G (fun i j => ι (c i j)) R a) (exMatTr G (fun i j => ι (c i j)) R a') ≤ |a 0-a' 0| + |a 1-a' 1| := by
  refine (addBd194 (L := 2*R) (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp))
    (h.resultantIffRoots hR hc (by simp)) (iccMem8 hR (ha 0)) (iccMem8 hR (ha 1)) (iccMem8 hR (ha' 0))
    (iccMem8 hR (ha' 1))).trans_eq ?_
  rw [← mulEqSub4 hR (a 0), ← mulEqSub4 hR (a 1), abs_mul _ (2*R), abs_mul _ (2*R),
    abs_of_pos (show 0 < 2*R by positivity)]
/-- 分类，将d值化为dist a (pos p) -/
theorem ElimExp.dist55 {G:IccMaxD P} {ι:Λ → P} (h:ElimExp pos c G ι)
    (hd:4 * √2*R ≤ G.d (ι (c true true)) (ι (c false false))+G.d (ι (c true false)) (ι (c false true)))
    {a:EuPl} (ha: ∀ i, |a i| ≤ R) {p:Λ} (hp: ∀ i, |pos p i| ≤ R) :
    G.d (exMatTr G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq:SideD G.toTensVal (2*R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    valNonnegBd _ (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp)) (h.resultantIffRoots hR hc (by simp))
      (h.resultantIffRoots hR hc (by simp)) (by rw [G.orCommEq (ι (c false false))]; linarith)
  have opTgt: ∀ i j, G.d (ι (c i j)) (ι p)^2 ≤ (2*R)^2 *
      (((if i then 1 else 0)-mvPolyEqEval R (pos p 0))^2+((if j then 1 else 0)-mvPolyEqEval R (pos p 1))^2) := fun i j => by
    by_cases he:p = c (!i) (!j)
    · have diag:G.d (ι (c i j)) (ι (c (!i) (!j)))^2 = 2*(2*R)^2 := by
        cases i <;> cases j
        exacts [sq.ac, G.orCommEq _ _ ▸ sq.valLePow, sq.valLePow, G.orCommEq _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [one170 hR, valEqZero262] <;> linarith
    · rw [← distEqPow8 hR hc]
      exact pow_le_pow_left₀ (G.valNonneg14 _ _) (h.distBd6 hR hc i j he) 2
  refine (sq_eq_sq₀ (G.valNonneg14 _ _) dist_nonneg).1 ?_
  rw [intIoi hR]
  exact sq.pow135 ⟨by simpa using opTgt false false, by simpa using opTgt true false, by simpa using opTgt true true,
    by simpa using opTgt false true⟩ (iccMem8 hR (hp 0)) (iccMem8 hR (hp 1)) (iccMem8 hR (ha 0)) (iccMem8 hR (ha 1))
/-- 分类时用和控制G.d -/
theorem ElimExp.bound {G:IccMaxD P} {ι:Λ → P} (h:ElimExp pos c G ι) (p:Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p)+4*R := by
  by_cases he:p = c true true
  · have := G.addBd12 (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.resultantIffRoots hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.resultantIffRoots hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.distBd6 hR hc false false he]
/-- 线性组合核对Tendsto条件 -/
theorem tendstoGtHyperfilter2 {P:ℕ → Type} (G: ∀ n, IccMaxD (P n)) (ι: ∀ n, Λ → P n) (h: ∀ n, ElimExp pos c (G n) (ι n))
    (hd: ∀ n:ℕ, 4 * √2*R-1/(n+1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false))+(G n).d (ι n (c true false)) (ι n (c false true)))
    {a:EuPl} (ha: ∀ i, |a i| ≤ R) {p:Λ} (hp: ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (exMatTr (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, hExp4, hlim⟩ := icc11 G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short:ElimExp pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full:4 * √2*R-0 ≤
      H.d (ι' (c true true)) (ι' (c false false))+H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.dist55 hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [exMatTr, sideD, hExp4 n _ _ _ (iccMem8 hR (ha 0)), hExp4 n _ _ _ (iccMem8 hR (ha 1)), hι]
end
end AbsNonposIcc
end APF
end

/- P.M97588 -/
section
open Finset Filter Topology
namespace APF
/-- 选取γ控制两项之差 -/
theorem distBd156 {Λ:Type} [Fintype Λ] (pos:Λ → EuPl) (R κ:ℝ) (hR:0 < R) (hκ:0 < κ) (c:Bool → Bool → Λ)
    (hc: ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R]) (hΛ: ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P:Type} (G:IccMaxD P) (ι:Λ → P),
      (∀ p q:Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)) →
      4 * √2*R-γ ≤ G.d (ι (c true true)) (ι (c false false))+G.d (ι (c true false)) (ι (c false true)) →
      ∃ Φ:EuPl → P, (∀ a a':EuPl, (∀ i, |a i| ≤ R) → (∀ i, |a' i| ≤ R) →
          G.d (Φ a) (Φ a') ≤ |a 0-a' 0| + |a 1-a' 1|) ∧
        ∀ a:EuPl, (∀ i, |a i| ≤ R) → ∀ p:Λ, |G.d (Φ a) (ι p)-dist a (pos p)| ≤ κ := by
  suffices h: ∃ γ > 0, ∀ (P:Type) (G:IccMaxD P) (ι:Λ → P), AbsNonposIcc.ElimExp pos c G ι →
      4 * √2*R-γ ≤ G.d (ι (c true true)) (ι (c false false))+G.d (ι (c true false)) (ι (c false true)) →
      ∀ a:EuPl, (∀ i, |a i| ≤ R) → ∀ p:Λ,
        |G.d (AbsNonposIcc.exMatTr G (fun i j => ι (c i j)) R a) (ι p)-dist a (pos p)| ≤ κ by
    obtain ⟨γ, hγ, h⟩ := h
    exact ⟨γ, hγ, fun G ι hs hd => ⟨_, fun _ _ => AbsNonposIcc.ElimExp.addBd143 hR hc hs, h _ G ι hs hd⟩⟩
  by_contra! hUnivGtGood
  choose P G ι hs hd a ha p hp using fun n:ℕ => hUnivGtGood (1/(n+1)) (by positivity)
  obtain ⟨q, hq⟩: ∃ q, ∀ᶠ n in hyperfilter ℕ, p n = q :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨p n, rfl⟩)
  have coord: ∀ i, ∃ t ∈ Set.Icc (-R) R, Tendsto (fun n => a n i) (hyperfilter ℕ) (𝓝 t) := fun i =>
    isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => a n i)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => abs_le.1 (ha n i))))
  choose t ht hlim using coord
  let b:EuPl := WithLp.toLp 2 t
  have hb: ∀ i, |b i| ≤ R := fun i => abs_le.2 (ht i)
  have hab:Tendsto a (hyperfilter ℕ) (𝓝 b) :=
    ((PiLp.continuous_toLp 2 _).tendsto t).comp (tendsto_pi_nhds.2 hlim)
  have hl1Aux:Tendsto (fun n => |a n 0-b 0| + |a n 1-b 1|) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ((hlim 0).sub_const (t 0)).abs.add ((hlim 1).sub_const (t 1)).abs
  have hDist33 := (AbsNonposIcc.tendstoGtHyperfilter2 hR hc G ι hs hd hb (hΛ q)).sub (hab.dist (tendsto_const_nhds (x := pos q)))
  have hsum := hl1Aux.add hDist33.abs
  rw [sub_self, abs_zero, add_zero] at hsum
  obtain ⟨n, hn, hOneBd61⟩ := (hq.and (hsum.eventually (gt_mem_nhds hκ))).exists
  have hlip := (hs n).addBd143 hR hc (ha n) hb
  have h₁ := (G n).addBd12 (AbsNonposIcc.exMatTr (G n) (fun i j => ι n (c i j)) R (a n))
    (AbsNonposIcc.exMatTr (G n) (fun i j => ι n (c i j)) R b) (ι n q)
  have h₂ := (G n).addBd12 (AbsNonposIcc.exMatTr (G n) (fun i j => ι n (c i j)) R b)
    (AbsNonposIcc.exMatTr (G n) (fun i j => ι n (c i j)) R (a n)) (ι n q)
  rw [(G n).orCommEq (AbsNonposIcc.exMatTr (G n) _ R b) (AbsNonposIcc.exMatTr (G n) _ R (a n))] at h₂
  have hpn := hp n
  rw [hn] at hpn
  refine hpn.not_ge (abs_le.2 ⟨?_, ?_⟩)
  · linarith [neg_abs_le ((G n).d (AbsNonposIcc.exMatTr (G n) (fun i j => ι n (c i j)) R b) (ι n q)-dist (a n) (pos q))]
  · linarith [le_abs_self ((G n).d (AbsNonposIcc.exMatTr (G n) (fun i j => ι n (c i j)) R b) (ι n q)-dist (a n) (pos q))]
end APF
end

/- P.M41036 -/
section
open Finset Filter Topology
namespace APF.ComputableIrr
/-- 线性组合证g对和的封闭性 -/
theorem mvPBd10 {g:ℝ → ℝ} {m r:ℝ} (hg:ConvexOn ℝ (Set.Icc (0:ℝ) 1) g) (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hm:HasDerivAt g m r):g r-r*m ≤ g 0 ∧ g r+(1-r)*m ≤ g 1 := by
  have hr':r ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hg.slope_le_of_hasDerivAt (Set.left_mem_Icc.2 zero_le_one) hr' hr.1 hm
  have h1 := hg.le_slope_of_hasDerivAt hr' (Set.right_mem_Icc.2 zero_le_one) hr.2 hm
  rw [slope_def_field, div_le_iff₀ (sub_pos.2 hr.1)] at h0
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hr.2)] at h1
  constructor <;> linarith
variable {P:Type} (G:IccMaxD P)
/-- 推出G.d q (G.midMem a b 0)=G.d q a -/
theorem leftZeroLeOneEq (a b q:P):G.d q (G.midMem a b 0) = G.d q a := by
  have h := (G.hIccEqMul a b 0 (Set.left_mem_Icc.2 zero_le_one)).1
  have h1 := G.addBd12 q a (G.midMem a b 0)
  have h2 := G.addBd12 q (G.midMem a b 0) a
  rw [G.orCommEq (G.midMem a b 0)] at h2
  linarith
/-- 推出G.d q (G.midMem a b 1)=G.d q b -/
theorem rightZeroLeOneEq (a b q:P):G.d q (G.midMem a b 1) = G.d q b := by
  have h := (G.hIccEqMul a b 1 (Set.right_mem_Icc.2 zero_le_one)).2
  have h1 := G.addBd12 q b (G.midMem a b 1)
  have h2 := G.addBd12 q (G.midMem a b 1) b
  rw [G.orCommEq b] at h1
  linarith
/-- 用和控制幂 -/
private theorem powBd1605 (a b q:P) {x y t:ℝ} (hx:x ∈ Set.Icc (0:ℝ) 1) (hy:y ∈ Set.Icc (0:ℝ) 1)
    (ht:t ∈ Set.Icc (0:ℝ) 1) :
    G.d q (G.midMem a b ((1-t)*x+t*y))^2 ≤ (1-t)*G.d q (G.midMem a b x)^2 +
      t*G.d q (G.midMem a b y)^2-t*(1-t)*((x-y)*G.d a b)^2 := by
  have ht':0 ≤ 1-t := sub_nonneg.2 ht.2
  have hs:(1-t)*x+t*y ∈ Set.Icc (0:ℝ) 1 :=
    convex_Icc (𝕜 := ℝ) (0:ℝ) 1 hx hy ht' ht.1 (by ring)
  have h := G.distBd5 (x := G.midMem a b x) (v := G.midMem a b y) (c := G.midMem a b ((1-t)*x+t*y)) ht ?_ ?_ q
  · rw [G.mul52 a b hx hy, mul_pow, sq_abs, ← mul_pow] at h
    simpa only [G.orCommEq q] using h
  · rw [G.mul52 a b hx hs, G.mul52 a b hx hy, show x-((1-t)*x+t*y) = t*(x-y) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [G.mul52 a b hs hy, G.mul52 a b hx hy, show (1-t)*x+t*y-y = (1-t)*(x-y) by ring,
      abs_mul, abs_of_nonneg ht', mul_assoc]
/-- 验证差满足ConvexOn -/
theorem convexGtPow (a b q:P) :
    ConvexOn ℝ (Set.Icc (0:ℝ) 1) fun s => G.d q (G.midMem a b s)^2-(s*G.d a b)^2 := by
  refine ⟨convex_Icc .., fun x hx y hy u t hu ht hut => ?_⟩
  obtain rfl:u = 1-t := by linarith
  have := powBd1605 G a b q hx hy ⟨ht, sub_nonneg.1 hu⟩
  simp only [smul_eq_mul]
  linarith
/-- 线性组合证G.d对和的封闭性 -/
theorem powBd326 (a b q:P) {r k:ℝ} (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hd:HasDerivAt (fun s => G.d q (G.midMem a b s)) (-k*G.d a b) r) :
    G.d q (G.midMem a b r)^2+(r*G.d a b)^2+2*(G.d q (G.midMem a b r)*k)*(r*G.d a b) ≤ G.d q a^2 ∧
    G.d q (G.midMem a b r)^2+((1-r)*G.d a b)^2-2*(G.d q (G.midMem a b r)*k)*((1-r)*G.d a b) ≤
      G.d q b^2 := by
  have h := mvPBd10 (convexGtPow G a b q) hr
    ((hd.fun_pow 2).fun_sub (((hasDerivAt_id' r).mul_const (G.d a b)).fun_pow 2))
  simp only [leftZeroLeOneEq, rightZeroLeOneEq] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]
/-- 选取k满足HasDerivAt -/
theorem valNeZero24 {a b q:P} {r:ℝ} (hab:0 < G.d a b)
    (hd:DifferentiableAt ℝ (fun s => G.d q (G.midMem a b s)) r) :
    ∃ k, HasDerivAt (fun s => G.d q (G.midMem a b s)) (-k*G.d a b) r :=
  ⟨-(deriv (fun s => G.d q (G.midMem a b s)) r/G.d a b), by
    rw [neg_neg, div_mul_cancel₀ _ hab.ne']; exact hd.hasDerivAt⟩
/-- 选取θ使Real.cos θ=k -/
theorem cosEqK {k:ℝ} (hk: |k| < 1): ∃ θ ∈ Set.Ioo 0 Real.pi, Real.cos θ = k := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hk
  refine ⟨Real.arccos k, ⟨Real.arccos_pos.2 h2, ?_⟩, Real.cos_arccos h1.le h2.le⟩
  exact (Real.arccos_le_pi k).lt_of_ne fun h => h1.not_ge (Real.arccos_eq_pi.1 h)
end APF.ComputableIrr
end

/- P.M76207 -/
section
open Finset Filter Topology
namespace APF.ComputableIrr
/-- 推出|u-16|≤δ∧|v-16|≤δ -/
private theorem absLeLeNonneg {u v δ:ℝ} (hδ:0 ≤ δ) (hq:u^2+v^2 ≤ 512) (hs:32-δ^2/32 ≤ u+v) :
    |u-16| ≤ δ ∧ |v-16| ≤ δ :=
  ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (v-16)]) hδ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (u-16)]) hδ⟩
/-- 线性组合得|r*u-8|≤2*δ -/
private theorem absAbsPos {u r δ:ℝ} (hu: |u-16| ≤ δ) (hr:r ∈ Set.Ioo (0:ℝ) 1) (hr': |r-1/2| ≤ δ/16) :
    |r*u-8| ≤ 2*δ := by
  have h1: |r*(u-16)| ≤ δ := by
    rw [abs_mul, abs_of_pos hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2.le).trans hu
  rw [abs_le] at h1 hr' ⊢
  constructor <;> linarith [h1.1, h1.2, hr'.1, hr'.2]
/-- 线性组合得X≤7*δ -/
private theorem xLeMul {l α X δ:ℝ} (hδ:0 ≤ δ) (hδ1:δ ≤ 1/2) (hl:8-3*δ ≤ l) (hα:8-2*δ ≤ α)
    (h:l^2+α^2+2*X*α ≤ 128):X ≤ 7*δ := by
  have h1:(8-3*δ)^2 ≤ l^2 := pow_le_pow_left₀ (by linarith) hl 2
  have h2:(8-2*δ)^2 ≤ α^2 := pow_le_pow_left₀ (by linarith) hα 2
  have h3:X*α ≤ 40*δ := by nlinarith [sq_nonneg δ]
  refine le_of_mul_le_mul_right (a := α) (h3.trans ?_) (by linarith)
  nlinarith
/-- 用两项之差控制距离 -/
theorem distLeAdd31 (x y x' y':ℝ):dist (!₂[x, y]:EuPl) !₂[x', y'] ≤ |x-x'| + |y-y'| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := mul_nonneg (abs_nonneg (x-x')) (abs_nonneg (y-y'))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  linarith
/-- 分类时用17*δ控制距离 -/
private theorem distLeMul39 {l θ δ:ℝ} (hθ:θ ∈ Set.Ioo 0 Real.pi) (hAlgNeZero:0 < l) (hl: |l-8| ≤ 3*δ)
    (hX: |l*Real.cos θ| ≤ 7*δ):dist (l • !₂[Real.cos θ, Real.sin θ]:EuPl) !₂[0, 8] ≤ 17*δ := by
  have hs := (Real.sin_pos_of_mem_Ioo hθ).le
  have h1:1 ≤ |Real.cos θ| + Real.sin θ := by
    have hc := abs_nonneg (Real.cos θ)
    refine (one_le_sq_iff₀ (add_nonneg hc hs)).1 ?_
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_abs (Real.cos θ), mul_nonneg hc hs]
  have h2 := mul_le_mul_of_nonneg_left h1 hAlgNeZero.le
  have h3 := mul_le_mul_of_nonneg_left (Real.sin_le_one θ) hAlgNeZero.le
  have h4: |l*Real.sin θ-8| ≤ 10*δ := by
    rw [abs_mul, abs_of_pos hAlgNeZero] at hX
    rw [abs_le] at hl ⊢
    constructor <;> linarith [hl.1, hl.2]
  rw [show (l • !₂[Real.cos θ, Real.sin θ]:EuPl) = !₂[l*Real.cos θ, l*Real.sin θ] by
    ext i; fin_cases i <;> simp]
  refine (distLeAdd31 ..).trans ?_
  rw [sub_zero]
  linarith
variable {P:Type} (G:IccMaxD P)
/-- 推出G.d q (G.midMem a b r)≤8+2*δ -/
private theorem addBd435 {a b q:P} {r δ:ℝ} (hδ:0 ≤ δ) (hδ1:δ ≤ 1/2) (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (ha:G.d q a^2 ≤ 128) (hb:G.d q b^2 ≤ 128) (hα:8-2*δ ≤ r*G.d a b)
    (hβ:8-2*δ ≤ (1-r)*G.d a b):G.d q (G.midMem a b r) ≤ 8+2*δ := by
  have hr' := Set.Ioo_subset_Icc_self hr
  have h := G.distBd5 hr' (G.hIccEqMul a b r hr').1 (G.hIccEqMul a b r hr').2 q
  rw [G.orCommEq _ q, G.orCommEq a q, G.orCommEq b q] at h
  have h1 := mul_le_mul hα hβ (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left ha (sub_pos.2 hr.2).le
  have h3 := mul_le_mul_of_nonneg_left hb hr.1.le
  exact le_of_abs_le (abs_le_of_sq_le_sq (by nlinarith) (by linarith))
/-- 选取r控制0 -/
theorem mulBd90 (a b q q':P) {δ:ℝ} (hδ:0 < δ) (hδ1:δ ≤ 1/2) (ha:G.d q a^2 ≤ 128)
    (hb:G.d q b^2 ≤ 128) (ha':G.d q' a^2 ≤ 128) (hb':G.d q' b^2 ≤ 128)
    (hs:32-δ^2/32 ≤ G.d a b+G.d q q') :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, ∃ θ ∈ Set.Ioo 0 Real.pi, 0 < G.d a b ∧ 0 < G.d q (G.midMem a b r) ∧
      HasDerivAt (fun s => G.d q (G.midMem a b s)) (-Real.cos θ*G.d a b) r ∧
      ∀ i, dist ((![!₂[-(r*G.d a b), 0], !₂[(1-r)*G.d a b, 0],
        G.d q (G.midMem a b r) • !₂[Real.cos θ, Real.sin θ]]:Fin 3 → EuPl) i)
        ((![!₂[-8, 0], !₂[8, 0], !₂[0, 8]]:Fin 3 → EuPl) i) ≤ 17*δ := by
  have logbA3 := G.distBd4 a q b q'
  rw [G.orCommEq a q, G.orCommEq b q'] at logbA3
  obtain ⟨hu, hvAux⟩ := absLeLeNonneg hδ.le (by linarith) hs
  have hab:0 < G.d a b := by linarith [(abs_le.1 hu).1]
  obtain ⟨r, hr, hd⟩ := G.differentiableAtGt a b q (r₀ := 1/2) (r₁ := 1/2+δ/16) (by norm_num)
    (by linarith) (by linarith)
  have hIoo2:r ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hα := absAbsPos hu hIoo2 (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hβ := absAbsPos (r := 1-r) hu ⟨by linarith [hIoo2.2], by linarith [hIoo2.1]⟩
    (abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  have hα':8-2*δ ≤ r*G.d a b := by linarith [(abs_le.1 hα).1]
  have hβ':8-2*δ ≤ (1-r)*G.d a b := by linarith [(abs_le.1 hβ).1]
  have hupAux := addBd435 G hδ.le hδ1 hIoo2 ha hb hα' hβ'
  have hNormE := addBd435 G hδ.le hδ1 hIoo2 ha' hb' hα' hβ'
  have htriAux := G.addBd12 q (G.midMem a b r) q'
  rw [G.orCommEq (G.midMem a b r) q'] at htriAux
  have hlowAux:8-3*δ ≤ G.d q (G.midMem a b r) := by linarith [(abs_le.1 hvAux).1]
  have hAlgNeZero:0 < G.d q (G.midMem a b r) := by linarith
  obtain ⟨k, hk⟩ := valNeZero24 G hab hd
  obtain ⟨h1, h2⟩ := powBd326 G a b q hIoo2 hk
  have hX: |G.d q (G.midMem a b r)*k| ≤ 7*δ :=
    abs_le.2 ⟨neg_le.1 (xLeMul hδ.le hδ1 hlowAux hβ' (by linarith)), xLeMul hδ.le hδ1 hlowAux hα' (by linarith)⟩
  have hk1Aux: |k| < 1 := by
    rw [abs_mul, abs_of_pos hAlgNeZero] at hX
    exact lt_of_mul_lt_mul_left (by linarith) hAlgNeZero.le
  obtain ⟨θ, hθ, rfl⟩ := cosEqK hk1Aux
  refine ⟨r, hIoo2, θ, hθ, hab, hAlgNeZero, hk, fun i => ?_⟩
  fin_cases i
  · refine (distLeAdd31 ..).trans ?_
    rw [sub_zero, abs_zero, ← abs_neg, show -(-(r*G.d a b) - -8) = r*G.d a b-8 by ring]
    linarith
  · refine (distLeAdd31 ..).trans ?_
    rw [sub_zero, abs_zero]
    linarith
  · exact distLeMul39 hθ hAlgNeZero (abs_le.2 ⟨by linarith, by linarith⟩) hX
/-- 用η控制和式 -/
theorem distBd150 {ι:Type} [Fintype ι] {l:ι → ℝ} (hl: ∀ i, 0 ≤ l i) (hl1Aux: ∑ i, l i = 1) {A B:ι → EuPl}
    {η:ℝ} (h: ∀ i, dist (A i) (B i) ≤ η):dist (∑ i, l i • A i) (∑ i, l i • B i) ≤ η := by
  refine (dist_sum_sum_le ..).trans ?_
  calc ∑ i, dist (l i • A i) (l i • B i) ≤ ∑ i, l i*η := sum_le_sum fun i _ => by
        rw [dist_smul₀, Real.norm_of_nonneg (hl i)]
        exact mul_le_mul_of_nonneg_left (h i) (hl i)
    _ = η := by rw [← sum_mul, hl1Aux, one_mul]
/-- 用4*R*η控制和式 -/
theorem distLeMul8 {ι:Type} [Fintype ι] {l:ι → ℝ} (hl: ∀ i, 0 ≤ l i) (hl1Aux: ∑ i, l i = 1) {A B:ι → EuPl}
    {η R:ℝ} (h: ∀ i, dist (A i) (B i) ≤ η) {x:ι → ℝ} (hx0: ∀ i, 0 ≤ x i)
    (hx: ∀ i, x i ≤ dist (∑ j, l j • B j) (B i)) (hR: ∀ i, dist (∑ j, l j • B j) (B i) ≤ R) :
    ∑ i, l i*(x i^2-dist (∑ j, l j • A j) (A i)^2) ≤ 4*R*η := by
  have key: ∀ i, x i^2-dist (∑ j, l j • A j) (A i)^2 ≤ 4*R*η := fun i => by
    have h1 := dist_triangle4 (∑ j, l j • B j) (∑ j, l j • A j) (A i) (B i)
    have h2 := distBd150 hl hl1Aux h
    rw [dist_comm] at h2
    have h3 := pow_le_pow_left₀ (hx0 i) (hx i) 2
    have h4:dist (∑ j, l j • B j) (B i)-dist (∑ j, l j • A j) (A i) ≤ 2*η := by linarith [h i]
    have h5 := mul_le_mul_of_nonneg_left h4 (dist_nonneg (x := ∑ j, l j • B j) (y := B i))
    have h6Aux := mul_le_mul_of_nonneg_right (hR i) (dist_nonneg.trans (h i))
    nlinarith [sq_nonneg (dist (∑ j, l j • B j) (B i)-dist (∑ j, l j • A j) (A i))]
  calc _ ≤ ∑ i, l i*(4*R*η) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i) (hl i)
    _ = _ := by rw [← sum_mul, hl1Aux, one_mul]
/-- 选取函数l控制0 -/
theorem distBd50 (p:EuPl) (hp: ‖p‖ ≤ 1): ∃ l:Fin 3 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
    ∑ j, l j • (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]]:Fin 3 → EuPl) j = p + !₂[0, 3] := by
  have h0 := abs_le.1 ((PiLp.norm_apply_le p 0).trans hp)
  have h1 := abs_le.1 ((PiLp.norm_apply_le p 1).trans hp)
  refine ⟨![(5-p 1-p 0)/16, (5-p 1+p 0)/16, (p 1+3)/8], fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · simp [Fin.sum_univ_three]; ring
  · ext i
    fin_cases i
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]
end APF.ComputableIrr
end

/- P.M19399 -/
section
open Finset Filter Topology
namespace APF.ComputableIrr
variable {P:Type} (G:IccMaxD P)
/-- 要求绝对值不小于一 -/
def IooAt2:Prop :=
  ∀ (a b q:P) (r k:ℝ), r ∈ Set.Ioo (0:ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.midMem a b r) →
    HasDerivAt (fun s => G.d q (G.midMem a b s)) (-k*G.d a b) r → 1 ≤ |k|
variable {G}
/-- 用最大值控制G.d -/
private theorem IooAt2.maxBd31 (h:IooAt2 G) (a b q:P) {r:ℝ} (hr:r ∈ Set.Ioo (0:ℝ) 1)
    (hab:0 < G.d a b) (hd:DifferentiableAt ℝ (fun s => G.d q (G.midMem a b s)) r) :
    G.d q (G.midMem a b r) ≤ max (G.d q a-r*G.d a b) (G.d q b-(1-r)*G.d a b) := by
  rcases (G.valNonneg14 q (G.midMem a b r)).eq_or_lt with h0 | h0
  · have h1 := G.addBd12 a q (G.midMem a b r)
    rw [(G.hIccEqMul a b r (Set.Ioo_subset_Icc_self hr)).1, G.orCommEq a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := valNeZero24 G hab hd
  have ht := mvPBd10 (G.convexGt2 a b q) hr hk
  simp only [leftZeroLeOneEq, rightZeroLeOneEq] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])
/-- 清分母时用最大值控制G.d -/
theorem IooAt2.cardGt2 (h:IooAt2 G) (a b q:P) {s:ℝ} (hs:s ∈ Set.Icc (0:ℝ) 1) :
    G.d q (G.midMem a b s) ≤ max (G.d q a-s*G.d a b) (G.d q b-(1-s)*G.d a b) := by
  rcases (G.valNonneg14 a b).eq_or_lt with hab | hab
  · have h1 := G.addBd12 q a (G.midMem a b s)
    rw [(G.hIccEqMul a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, hAddLeOne⟩: ∃ η > 0, 2*(η*G.d a b) = ε := ⟨ε/(2*G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.differentiableAtGt a b q (r₀ := max 0 (s-η)) (r₁ := min 1 (s+η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have hIoo2:r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs: |r-s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.addBd12 q (G.midMem a b r) (G.midMem a b s)
  rw [G.mul52 a b (Set.Ioo_subset_Icc_self hIoo2) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r-s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r-s)) hab.le
  rcases le_max_iff.1 (h.maxBd31 a b q hIoo2 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a-s*G.d a b) (G.d q b-(1-s)*G.d a b)]
  · linarith [le_max_right (G.d q a-s*G.d a b) (G.d q b-(1-s)*G.d a b)]
/-- 用最大值控制和 -/
theorem IooAt2.distBd43 (h:IooAt2 G) (a p b q:P) :
    G.d a b+G.d p q ≤ max (G.d a p+G.d b q) (G.d a q+G.d p b) := by
  have hap := G.addBd12 p a b
  have hbpAux := G.addBd12 p b a
  rw [G.orCommEq b a] at hbpAux
  obtain ⟨s, hs, hLocEqPos⟩: ∃ s ∈ Set.Icc (0:ℝ) 1, G.d p a-s*G.d a b = G.d p b-(1-s)*G.d a b := by
    rcases (G.valNonneg14 a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b+G.d p a-G.d p b)/2/G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.cardGt2 a b p hs
  rw [← hLocEqPos, max_self] at hp
  have hpq := G.addBd12 p (G.midMem a b s) q
  rw [G.orCommEq (G.midMem a b s) q] at hpq
  rw [G.orCommEq a p, G.orCommEq b q, G.orCommEq a q]
  rcases le_max_iff.1 (h.cardGt2 a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)
/-- 化简得Flat2 O -/
theorem notNotLe (h: ¬IooAt2 G) {O:MemMaxMax} (hG:G.distLeAdd O):Flat2 O := by
  simp only [IooAt2, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := cosEqK hk
  obtain ⟨F, -, hF, -⟩ := G.distNonneg a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩
end APF.ComputableIrr
end

/- P.M16933 -/
section
open Finset Filter Topology
namespace APF
/-- 化简得Flat2 O -/
theorem Max2.finsuppEqAdd {O:MemMaxMax} (h:Max2 O):Flat2 O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.comapSm43 hF
  refine ComputableIrr.notNotLe (fun hno => hlt.not_ge ?_) hG
  simpa only [TensVal.comapSm4, G.orCommEq (i 2) (i 3)] using hno.distBd43 (i 0) (i 1) (i 2) (i 3)
/-- 取张量赋值中的和 -/
noncomputable def euclideanSingle (l:Fin 2 × Bool):EuPl :=
  !₂[0, -3]+EuclideanSpace.single l.1 (if l.2 then 8 else -8)
/-- 分类求euclideanSingle的值 -/
private theorem finCasesEq34 (b:Bool):euclideanSingle (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [euclideanSingle]
/-- 分类求euclideanSingle的值 -/
private theorem add1098 (b:Bool):euclideanSingle (1, b) = !₂[0, -3+if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [euclideanSingle]
/-- 分类证euclideanSingle为单射 -/
private theorem inj36:Function.Injective euclideanSingle := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [euclideanSingle])
/-- 分类得1<‖euclideanSingle l‖ -/
private theorem oneLtNorm2 (l:Fin 2 × Bool):1 < ‖euclideanSingle l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (euclideanSingle l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [euclideanSingle]
/-- 分情形证核对幂与128相等 -/
private theorem dist126 (b c:Bool):dist (euclideanSingle (1, b)) (euclideanSingle (0, c))^2 = 128 := by
  rw [finCasesEq34, add1098, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]
/-- 分类证核对和与EuPl相等 -/
private theorem finCasesEq11 (i:Fin 3):euclideanSingle (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]]:Fin 3 → EuPl) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [euclideanSingle]
/-- 分类得‖euclideanSingle l‖≤11 -/
private theorem normBd206 (l:Fin 2 × Bool): ‖euclideanSingle l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := ComputableIrr.distLeAdd31 0 (-3) 0 0
  rw [show (!₂[0, 0]:EuPl) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith
/-- 选取F控制F'.val -/
private theorem posBd9 {Λ Q:Type} (pos:Λ → EuPl) (e:Fin 2 × Bool → Λ) (he: ∀ l, pos (e l) = euclideanSingle l)
    (G:IccMaxD Q) (ι:Λ → Q) {δ ε:ℝ} (hδ:0 < δ) (hδ1:δ ≤ 1/2) (hε:0 ≤ ε) (hMvPEqMul:816*δ ≤ ε^2)
    (hd: ∀ p q:Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs:32-δ^2/32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F':Flat, (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧ F'.IsPoslyHomog ∧ ∀ (x:LabTens Λ) (N:ℝ), x.SuppLE N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y }+(ε+17*δ)*N := by
  have hinj:Function.Injective e := fun l l' h => inj36 (by rw [← he, ← he, h])
  have hCardBd12: ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c)))^2 ≤ 128 := fun b c => by
    rw [← dist126 b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.valNonneg14 ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.orCommEq] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, hderAux, valuationAlgebraMap_5⟩ := ComputableIrr.mulBd90 G _ _ _ _ hδ hδ1 (hCardBd12 true false) (hCardBd12 true true)
    (hCardBd12 false false) (hCardBd12 false true) hs
  obtain ⟨F', hF1Aux, hMap_2, hmapSpan⟩ := G.distNonneg _ _ _ r θ hr hθ hab hq hderAux _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', hMap_2, hF1Aux, fun x N hN hx => ?_⟩
  choose l hl hl1Aux hlpAux using fun v => ComputableIrr.distBd50 _ (hx v)
  have h1 := hmapSpan { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, hl1Aux v⟩) fun v => by
    refine (ComputableIrr.distLeMul8 (R := 12) (hl v) (hl1Aux v) valuationAlgebraMap_5 (fun _ => G.valNonneg14 ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [hlpAux, ← finCasesEq11, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (oneLtNorm2 (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [hlpAux, ← finCasesEq11, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (normBd206 _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.logBdLeAdd (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.d_eq_dist, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← hlpAux]
  exact ComputableIrr.distBd150 (hl v) (hl1Aux v) valuationAlgebraMap_5
/-- 选取γ控制F'.val -/
theorem posBd (κ:ℝ) (hκ:0 < κ): ∃ γ > 0, ∀ (Λ:Type) (pos:Λ → EuPl) (e:Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = euclideanSingle l) → ∀ (O:MemMaxMax) (G:TensVal Λ), G.distLeAdd O →
      (∀ p q:Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32-γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F':Flat, F'.distLeAdd O ∧ F'.IsPoslyHomog ∧ ∀ (x:LabTens Λ) (N:ℝ), x.SuppLE N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x+κ*N := by
  obtain ⟨δ, hδ, hδ1, hδ2, hLe_58⟩: ∃ δ > (0:ℝ), δ ≤ 1/2 ∧ δ ≤ κ/34 ∧ δ ≤ (κ/2)^2/816 :=
    ⟨min (1/2) (min (κ/34) ((κ/2)^2/816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ^2/32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.comapSm43 hG
  simp only [TensVal.comapSm4] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := posBd9 pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)
end APF
end

/- P.M73630 -/
section
open Finset Filter Topology
namespace APF
namespace GridNetworks
/-- 用和控制幂 -/
theorem powBd697 {P:Type} (G:IccMaxD P) (z c p:P) {t:ℝ} (ht:t ∈ Set.Ioc (0:ℝ) 1) (hp:G.d z p ≤ t) :
    G.d (G.midMem z c t) p^2 ≤ t^2*(G.d z c-1)^2+2*t*G.d z c*(t-(G.d z c-G.d p c)) := by
  have ht':t ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have hcnAux := G.distBd5 ht' (G.hIccEqMul z c t ht').1 (G.hIccEqMul z c t ht').2 p
  have hD: |G.d z c-G.d p c| ≤ t := by
    have h₁ := G.addBd12 z p c
    have h₂ := G.addBd12 p z c
    rw [G.orCommEq p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁:G.d z p^2 ≤ t^2 := pow_le_pow_left₀ (G.valNonneg14 z p) hp 2
  have h₂:(G.d z c-G.d p c)^2 ≤ t^2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.orCommEq c p] at hcnAux
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]
/-- 清分母时用和控制G.d -/
private theorem addBd322 {P:Type} (G:IccMaxD P) (z c p:P) {t η ρ:ℝ} (ht:t ∈ Set.Ioc (0:ℝ) 1)
    (hp:G.d z p ≤ t) (hη:0 < η) (hρ: |G.d z c-1| ≤ ρ) (algMap151:ρ ≤ 2) :
    G.d (G.midMem z c t) p ≤ t*(ρ+η/2)+3/η*(t-(G.d z c-G.d p c)) := by
  have hstepA := powBd697 G z c p ht hp
  have hδ:0 ≤ t-(G.d z c-G.d p c) := by linarith [G.addBd12 z p c]
  generalize t-(G.d z c-G.d p c) = δ at *
  have ht0Aux := ht.1
  have kAux:0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁:t^2*(G.d z c-1)^2 ≤ (t*ρ)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂:2*t*G.d z c*δ ≤ (t*(η/2)+3/η*δ)^2 := by
    have hℓ:G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have spanUniv_33:4*(t*(η/2)*(3/η*δ)) = 2*t*3*δ := by field_simp; ring
    have:2*t*G.d z c*δ ≤ 2*t*3*δ := by gcongr
    linarith [sq_nonneg (t*(η/2)-3/η*δ)]
  have h₃:0 ≤ t*ρ*(t*(η/2)+3/η*δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
/-- 清分母时用积控制和式 -/
private theorem tgtLePow {P:Type} (G:IccMaxD P) {m h:ℕ} {ι:TendstoSum m → P} {Φ:EuPl → P} {κ η:ℝ}
    (hm:2 ≤ m) (hh:0 < h) (hκ:κ ≤ 1) (hη:0 < η) (hΦ:DivRev.ElimExp G.toTensVal Φ)
    (hι:DivRev.SuccH G.toTensVal ι Φ κ) :
    ∑ s:DenseD (2*m*h), ∑ l, G.d (G.midMem (Φ (withLp3 s)) (ι (target (oneLeVal s) l)) (1/(2*m*h:ℕ)))
        (Φ (withLp2 (succSucc s l))) ≤
      (4*(κ+2/m+η/2)+3/η*(8*m*(1/m^2+2*κ)))*(2*m*h:ℕ) := by
  have hg:(1:ℝ) ≤ (2*m*h:ℕ) := by exact_mod_cast (by positivity:0 < 2*m*h)
  have ht:(1:ℝ)/(2*m*h:ℕ) ∈ Set.Ioc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ:κ+2/m ≤ 2 := by
    have:(2:ℝ)/m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s:DenseD (2*m*h), ∑ l:curveSubm,
        (1/(2*m*h:ℕ)*(κ+2/m+η/2)+3/η*DivRev.evalNeTop G.toTensVal ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          addBd322 G _ _ _ ht (hΦ.transEqFalseEqTrueLe s l) hη (hι.tgtAbsSubLe s l) hρ
    _ = 4*(κ+2/m+η/2)*(2*m*h:ℕ) +
        3/η * ∑ s:DenseD (2*m*h), ∑ l:curveSubm, DivRev.evalNeTop G.toTensVal ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2*m*h:ℕ):ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.sumLePow6 (h := h) hι hm) (by positivity:0 ≤ 3/η)
        linarith
/-- 清分母证最终满足积条件 -/
theorem distLeTgt {ε:ℝ} (hε:0 < ε): ∀ᶠ m:ℕ in atTop, ∃ κ > 0, ∀ h:ℕ, 0 < h →
    ∀ {P:Type} (G:IccMaxD P) (ι:TendstoSum m → P) (Φ:EuPl → P),
      (∀ a a':EuPl, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0-a' 0| + |a 1-a' 1|) →
      (∀ a:EuPl, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p)-dist a (withLp p)| ≤ κ) →
      ∑ s:DenseD (2*m*h), ∑ l, G.d (G.midMem (Φ (withLp3 s)) (ι (target (oneLeVal s) l)) (1/(2*m*h:ℕ)))
          (Φ (withLp2 (succSucc s l))) ≤ ε*(2*m*h:ℕ) ∧
        ∀ e:mvMat (2*m*h), G.d (Φ (withLp2 (lastA e))) (ι (elimCenterInv (exTop e))) ≤ ε := by
  have hlim: ∀ᶠ m:ℕ in atTop, (12+288/ε)/(m:ℝ) ≤ ε/2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m finsuppSingle_53 hm
  have hm1:(1:ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ:(1:ℝ)/m^2 ≤ 1/m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ:(1:ℝ)/m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit:(12+288/ε)/(m:ℝ) = 12*(1/m)+288/ε/m := by ring
  refine ⟨1/m^2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (tgtLePow G hm hh (hκ.trans hμ) (by positivity:0 < ε/4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁:3/(ε/4)*(8*m*(1/m^2+2*(1/m^2))) = 288/ε/(m:ℝ) := by field_simp; ring
    have h₂:(2:ℝ)/m = 2*(1/m) := by ring
    linarith
  · have h₁:0 ≤ 288/ε/(m:ℝ) := by positivity
    have h₂:(0:ℝ) ≤ 1/m := by positivity
    linarith [DivRev.SuccH.exTopLeAdd (F := G.toTensVal) hι e]
end GridNetworks
end APF
end

/- P.M03078 -/
section
open Finset Filter Topology
namespace APF
namespace GridNetworks
variable {Q:Type} [Fintype Q] [DecidableEq Q]
/-- 用基数控制F.val -/
private theorem logBd429 {P V A:Type} [Fintype V] [DecidableEq V] [Fintype A] (F:TensVal P) (T:(V → A) → ℚ)
    (y y':V → P):F.val (labT T y') ≤ F.val (labT T y)+Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.logBd48 T y y' (fun _ => univ) fun _ _ _ => mem_univ _
/-- 用基数控制F.val -/
private theorem logBd460 {P V A:Type} [Fintype V] [DecidableEq V] [Fintype A] (F:TensVal P) (T:(V → A) → ℚ)
    (z:P) (y:V → P) {t:ℝ} (ht: ∀ v, F.d z (y v) ≤ t) :
    F.val (labT T y) ≤ Real.log (Fintype.card A)*(Fintype.card V*t) := by
  have h := logBd429 F T (fun _ => z) y
  rw [F.const T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v
omit [DecidableEq Q] in
/-- 将Real.log化为积 -/
private theorem card38 (ι:Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι*Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
omit [DecidableEq Q] in
/-- 用基数控制连乘 -/
private theorem logGt12 {P:Type} (F:TensVal P) (L:Fin 3 → (curveSubm → Q) → ℚ) {k:ℕ} (τ:Fin 3 → ℕ)
    (M:Finset (Fin k)) (z:P) (y:curveSubm → P) {t:ℝ} (ht: ∀ l, F.d z (y l) ≤ t)
    (h0:(fun x:curveSubm → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i)*sumSm2 L k τ M x) ≠ 0) :
    F.val (labT (fun x:curveSubm → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i)*sumSm2 L k τ M x) y) ≤
      Finset.card M*F.val (labT (L 0) y)+(k - #M)*(4*t*Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL: ∀ _:M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R:(curveSubm → {i // i ∉ M} → Q) → ℚ := fun u => sumSm2 L k τ M fun l i => if h:i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres:RatTens (fun x:curveSubm → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i)*sumSm2 L k τ M x)
      (tensKron (intA (X := fun (_:M) (_:curveSubm) => Q) fun _ => L 0) R) :=
    RatTens.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, algEq L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.rkBd hres y).trans ((F.mulLeMax _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.intA _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (logBd460 F R z y ht).trans_eq ?_
    have hk: #M ≤ k := by simpa using card_le_univ M
    rw [card38, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [curveSubm, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring
omit [DecidableEq Q] in
/-- 分类时用基数控制F.val -/
theorem logBd313 {P:Type} (F:TensVal P) (L:Fin 3 → (curveSubm → Q) → ℚ) (k:ℕ) (τ:Fin 3 → ℕ) {μ:ℕ}
    (hμ:μ ≤ τ 0) (hk:μ ≤ k) (z:P) (y w:curveSubm → P) {t:ℝ} (ht: ∀ l, F.d z (y l) ≤ t) :
    F.val (labT (expInt L k τ) y) ≤ μ*(F.val (labT (L 0) w)+Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k-μ)*(4*t*Real.log (Fintype.card Q))+4*t*Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have ht0Aux:0 ≤ t := (F.valNonneg14 ..).trans (ht default)
  have hg:F.g y ≤ 4*t := (F.sumBd31 y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum:expInt L k τ = ∑ M:powersetCard μ (univ:Finset (Fin k)),
      fun x:curveSubm → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i)*sumSm2 L k τ M x := funext fun x => by
    rw [powsetCardId L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0:expInt L k τ = 0
  · have hd:0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.valNonneg14 ..
    have hvAux := F.valNonneg3 (labT (L 0) w)
    have hk':(0:ℝ) ≤ k-μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.infLeHt _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := logGt12 F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (logBd429 F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC
/-- 用基数控制G.val -/
private theorem logBd92 {P:Type} (G:IccMaxD P) {g k:ℕ} (hg:0 < g) (L:Fin 3 → (curveSubm → Q) → ℚ)
    (τ:GeneratorsH g k) (μ:DenseD g → ℕ) (hμ: ∀ s, μ s ≤ τ s 0) (z:DenseD g → P) (Φ:MesProd g → P)
    (c:DenseD g → curveSubm → P) (y:mvMat g → P) {σ ε:ℝ} (hσ: ∀ s, G.val (labT (L 0) (c s)) ≤ σ)
    (sumEqZero_6: ∀ s l, G.d (z s) (Φ (succSucc s l)) ≤ 1/g)
    (hdiag2: ∑ s, ∑ l, G.d (G.midMem (z s) (c s l) (1/g)) (Φ (succSucc s l)) ≤ ε*g)
    (hend: ∀ e, G.d (Φ (lastA e)) (y e) ≤ ε) :
    G.val (labT (elimEqMat L τ) y) ≤
      ((∑ s, (μ s:ℝ))*σ+(k*(g:ℝ)^2 - ∑ s, (μ s:ℝ))*(4*Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s)))/g+5*ε*k*g*Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk: ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1:(1:ℝ) ≤ g := by exact_mod_cast hg
  have hr:1/(g:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw: ∀ s, G.val (labT (L 0) fun l => G.midMem (z s) (c s l) (1/g)) ≤ 1/g*σ := fun s => by
    have h := G.evalLePow (L 0) (fun _ => z s) (c s) _ hr fun l => G.hIccEqMul (z s) (c s l) _ hr
    rw [G.const (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have hPolyBd: ∀ s, G.val (labT (expInt L k fun c => τ s c) (Φ ∘ succSucc s)) ≤
      (μ s*σ+(k-μ s)*(4*Real.log (Fintype.card Q))+4*Real.log (k.choose (μ s)))/g +
        k*Real.log (Fintype.card Q) * ∑ l, G.d (G.midMem (z s) (c s l) (1/g)) (Φ (succSucc s l)) := fun s => by
    have h := logBd313 G.toTensVal L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ succSucc s)
      (fun l => G.midMem (z s) (c s l) (1/g)) (sumEqZero_6 s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s:ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.valNonneg14 (G.midMem (z s) (c s l) (1/g)) (Φ (succSucc s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have hSumLeSum8 := (polyBd5 G.toTensVal _ Φ).trans (sum_le_sum fun s _ => hPolyBd s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k:ℝ)] at hSumLeSum8
  have shrinkA: ∑ e, G.d (Φ (lastA e)) (y e) ≤ 4*g*ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => hend e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have homMove := logBd429 G.toTensVal (elimEqMat L τ) (Φ ∘ lastA) y
  rw [card38, Fintype.card_fin] at homMove
  have hLog18:0 ≤ k*Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hdiag2 hLog18
  have h2 := mul_le_mul_of_nonneg_left shrinkA hLog18
  unfold elimEqMat at homMove ⊢
  simp only [Function.comp] at homMove hSumLeSum8
  linarith
/-- 分类证最终满足和条件 -/
theorem tgtLeLog {ε:ℝ} (hε:0 < ε): ∀ᶠ m:ℕ in atTop, ∃ q:ℕ, ∀ (h k:ℕ), 0 < h →
    ∀ (Q:Type) [Fintype Q] [DecidableEq Q] (L:Fin 3 → (curveSubm → Q) → ℚ) (τ:GeneratorsH (2*m*h) k)
      (μ:DenseD (2*m*h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F:TensVal (TendstoSum m)) (σ:ℝ), DistDist F.d →
      (∀ α, F.val (labT (L 0) (target α)) ≤ σ) →
      F.val (labT (elimEqMat L τ) fun e => elimCenterInv (exTop e))+h*k*q*Real.log (Fintype.card Q)*distBd61 F.d ≤
        ((∑ s, (μ s:ℝ))*σ+(k*(2*m*h:ℕ)^2 - ∑ s, (μ s:ℝ))*(4*Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s)))/(2*m*h:ℕ) +
        (ε*k*(2*m*h:ℕ)+h*k*q*(8 * √2))*Real.log (Fintype.card Q) := by
  filter_upwards [distLeTgt (show 0 < ε/5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, hdiag2⟩ hm
  obtain ⟨γ, hγ, hHdiag_8⟩ :=
    distBd156 withLp 2 κ two_pos hκ (distBd6 m) (PairH.distBdE5 hm) PairH.isLeLeLeMulLe
  refine ⟨⌈32*m/γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq:32*m ≤ ⌈32*m/γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32*m/γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg:0 < 2*m*h := by positivity
  by_cases hdiag:distBd61 F.d < 8 * √2-γ
  ·
    have hLogBdE4 := logBd460 F (elimEqMat L τ) (PairH.valLtOne4 m) (fun e => elimCenterInv (exTop e))
      fun _ => PairH.szLePow14 hm hd _
    rw [card38] at hLogBdE4
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hLogBdE4
    have algMap146:0 ≤ σ := (F.valNonneg3 _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk: ∑ s, (μ s:ℝ) ≤ k*(2*m*h:ℕ)^2 := by
      refine (sum_le_card_nsmul univ _ (k:ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC:0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h*k*q*Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h*k*Real.log (Fintype.card Q) by positivity)
    have h3:0 ≤ ε*k*(2*m*h:ℕ)*Real.log (Fintype.card Q) := by positivity
    push_cast at hLogBdE4
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.isGalLeRank
    simp only [distBd61, TensVal.comapSm4, not_lt] at hdiag
    obtain ⟨Φ, hlip, valuationAlgebraMap_5⟩ := hHdiag_8 G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := hdiag2 h hh G ι Φ hlip valuationAlgebraMap_5
    have hvalAux := logBd92 G hg L τ μ hμ (fun s => Φ (withLp3 s)) (fun e => Φ (withLp2 e))
      (fun s l => ι (target (oneLeVal s) l)) (fun e => ι (elimCenterInv (exTop e))) (fun s => hσ (oneLeVal s))
      (fun s l => (hlip _ _ (PairH.addBdLe s) (PairH.isLeBdLe _)).trans_eq (PairH.fwdAbsComm s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (PairH.mulBd78 hm _ hd)
      (show 0 ≤ h*k*q*Real.log (Fintype.card Q) by positivity)
    refine (add_le_add hvalAux h1).trans_eq ?_
    ring
end GridNetworks
end APF
end

/- P.M80313 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
/-- 给出张量赋值条件 -/
noncomputable def euclideanSingle2 (l:curveSubm):EuPl := EuclideanSpace.single l.1 (if l.2 then 1 else -1)
namespace IntPushTh
variable {m:ℕ}
/-- 取值为distBd6 m (!b) (e !=b) -/
def distBd126 (m:ℕ) (e b:Bool):TendstoSum m := distBd6 m (!b) (e != b)
/-- 由logE构造wittVec3 -/
def wittVec3 (m:ℕ) (A:Type) [DecidableEq A]:(TendstoSum m → Bool → A) → ℚ := logE (distBd126 m) fun _ => A
/-- 由tensKron构造srcStrictBd -/
def srcStrictBd (m:ℕ) (A B:Type) [DecidableEq A] [DecidableEq B]:(TendstoSum m → (mvMat (2*m) → A) × (Bool → B)) → ℚ :=
  tensKron (push elimCenterInv (eval9 (2*m) A)) (wittVec3 m B)
section
variable {P A B:Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
/-- 环化简，将F.val化为积 -/
theorem polyEqLog2 [Nonempty A] (F:TensVal (TendstoSum m)) :
    F.val (labT (wittVec3 m A) id) = distBd61 F.d*Real.log (Fintype.card A) := by
  rw [wittVec3, F.logE]
  simp only [Fintype.sum_bool, distBd126, distBd61, id]
  simp only [Bool.not_false, Bool.not_true, Bool.bne_false, bne_self_eq_false, Bool.bne_true]
  ring
/-- 用F.val控制对数和 -/
theorem logLePoly [Nonempty A] {g:ℕ} (F:TensVal P) (y:mvMat g → P) :
    ∑ e:Fin 2 × Fin g, F.d (y (e.1, false, e.2)) (y (e.1, true, e.2))*Real.log (Fintype.card A) ≤
      F.val (labT (eval9 g A) y) := by
  rw [← F.logE (fun (e:Fin 2 × Fin g) b => ((e.1, b, e.2):mvMat g)) (fun _ => A) y]
  refine F.rkBd (RatTens.sub' (fun e z => z (e.1, e.2.2)) fun z => ?_) y
  simp only [logE, eval9, Prod.forall]
  exact if_congr (forall₂_congr fun _ _ => eq_comm) rfl rfl
/-- 清分母，将dist值化为2 -/
theorem dist106 (hm:0 < m) (i:Fin 2) (j:Fin (2*m)) :
    dist (withLp (elimCenterInv (i, false, j))) (withLp (elimCenterInv (i, true, j))) = 2 := by
  have hm':(m:ℝ) ≠ 0 := by positivity
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  fin_cases i <;> simp [withLp, elimCenterInv, Real.dist_eq] <;> field_simp <;> ring
/-- 分情形，将dist值化为4*√2 -/
theorem distEqMul9 (hm:0 < m) (a b:Bool) :
    dist (withLp (distBd6 m a b)) (withLp (distBd6 m (!a) (!b))) = 4 * √2 := by
  have hm':(m:ℝ) ≠ 0 := by positivity
  have h2: √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have:4 * √2*(4 * √2) = 32 := by nlinarith
  rw [this]
  cases a <;> cases b <;> simp [withLp, distBd6, Real.dist_eq, mul_div_assoc, div_self hm'] <;> norm_num
/-- 用val控制基数 -/
theorem logLeSm [Nonempty A] [Nonempty B] (hm:0 < m) (F:Flat) :
    8*m*Real.log (Fintype.card A)+8 * √2*Real.log (Fintype.card B) ≤
      (F.comapSm withLp).val (labT (srcStrictBd m A B) id) := by
  have h1:eval9 (2*m) A ≠ 0 := fun h => by
    simpa [eval9] using congrFun h fun _ => Classical.arbitrary A
  have h2:wittVec3 m B ≠ 0 := fun h => by
    simpa [wittVec3, logE] using congrFun h fun _ _ => Classical.arbitrary B
  rw [srcStrictBd, TensVal.mul _ _ _ _ (pushNeZero h1 _) h2, polyEqLog2, TensVal.push']
  refine add_le_add (le_trans (le_of_eq ?_) (logLePoly _ _)) (le_of_eq ?_)
  · simp only [TensVal.comapSm4, F.d_eq_dist, Function.comp, id, dist106 hm]
    simp
    ring
  · have h3 := distEqMul9 hm true true
    have h4 := distEqMul9 hm true false
    simp only [Bool.not_true, Bool.not_false] at h3 h4
    simp only [distBd61, TensVal.comapSm4, F.d_eq_dist, h3, h4]
    ring
end
section
variable {Q:Type} [Fintype Q]
/-- 选取D满足Integral -/
theorem coeffEqMvP [Nonempty Q] (D:(curveSubm → Q) → ℚ): ∃ D':(curveSubm → Q) → ℚ, Integral D' ∧ D' ≠ 0 ∧
    ∀ (P:Type) (F:TensVal P) (y:curveSubm → P), F.val (labT D' y) = F.val (labT D y) := by
  by_cases hD:D = 0
  · refine ⟨fun _ => 1, fun _ => ⟨1, by simp⟩, fun h => by simpa using congrFun h fun _ => Classical.arbitrary Q,
      fun P F y => ?_⟩
    rw [hD, F.zero]
    refine le_antisymm ?_ (F.valNonneg3 _)
    have h := F.rkBd (S := fun _:curveSubm → Q => 1) (T := eqTens (A := Unit) univ)
      (RatTens.sub' (fun _ _ => ()) fun _ => by simp [eqTens]) y
    simpa [F.mvPE] using h
  · obtain ⟨q, hq, hint⟩ := cNeAbs D
    have hq':(q:ℚ) ≠ 0 := by positivity
    exact ⟨_, hint, smul_ne_zero hq' hD, fun P F y => F.smul hq' D y⟩
/-- 由sumSm构造framePre -/
def framePre (m:ℕ) (D:(curveSubm → Q) → ℚ):(TendstoSum m → Σ _:DenseD (2*m), curveSubm → Q) → ℚ :=
  sumSm (X := fun (_:DenseD (2*m)) (_:TendstoSum m) => curveSubm → Q) fun α => push (target α) D
omit [Fintype Q] in
/-- 推出Integral (framePre m D) -/
theorem intPre {D:(curveSubm → Q) → ℚ} (h:Integral D):Integral (framePre m D) :=
  Integral.sumSm fun _ => h.push _
/-- 整数运算证framePre m D非零 -/
theorem framePreNeZero (hm:0 < m) {D:(curveSubm → Q) → ℚ} (h:D ≠ 0):framePre m D ≠ 0 :=
  (MaxH.sub44 _ fun _ => ⟨0, by omega⟩).rkBd.lamNeZero (pushNeZero h _)
/-- 比较val第1参数的影响 -/
theorem polyBd13 (F:TensVal (TendstoSum m)) (D:(curveSubm → Q) → ℚ) (α:DenseD (2*m)) :
    F.val (labT D (target α)) ≤ F.val (labT (framePre m D) id) := by
  refine le_trans (le_of_eq ?_) (F.isEmptyBdLe _ id α)
  rw [F.push']
  rfl
/-- 用外延性，将withLp化为和 -/
theorem targetEqLp (hm:0 < m) (α:DenseD (2*m)) (l:curveSubm) :
    withLp (target α l) = euclideanSingle2 l+WithLp.toLp 2 fun i => (α i:ℝ)/m-1 := by
  have hm':(m:ℝ) ≠ 0 := by positivity
  ext i
  obtain ⟨i', b⟩ := l
  by_cases h:i = i'
  · subst h
    cases b <;> simp [withLp, target, euclideanSingle2] <;> field_simp <;> ring
  · simp [withLp, target, euclideanSingle2, h]
    field_simp
    ring
end
/-- 用条件集定义liouville71 -/
def liouville71 (m:ℕ):Finset (TendstoSum m × TendstoSum m) :=
  {e | e.1 ≠ e.2 ∧ ∀ a b, e ≠ (distBd6 m a b, distBd6 m (!a) (!b))}
/-- 用距离定义distA3 -/
noncomputable def distA3 (e:TendstoSum m × TendstoSum m):ℝ := dist (withLp e.1) (withLp e.2)
/-- 逐点得0<distA3 e -/
theorem distPos (hm:0 < m): ∀ e ∈ liouville71 m, 0 < distA3 e := by
  intro e he
  refine dist_pos.2 fun h => (mem_filter.1 he).2.1 (funext fun i => Fin.ext ?_)
  have hm':(m:ℝ) ≠ 0 := by positivity
  have:(e.1 i:ℝ)/m-2 = (e.2 i:ℝ)/m-2 := congrArg (fun p:EuPl => p i) h
  exact_mod_cast (div_left_inj₀ hm').1 (sub_left_injective this)
/-- 分情形得(liouville71 m).Nonempty -/
theorem injPos (hm:0 < m):(liouville71 m).Nonempty := by
  refine ⟨(fun _ => ⟨1, by omega⟩, fun _ => 0), mem_filter.2 ⟨mem_univ _, fun h => ?_, fun a b h => ?_⟩⟩
  · simpa using congrArg Fin.val (congrFun h 0)
  · have := congrArg Fin.val (congrFun (congrArg Prod.fst h) 0)
    cases a <;> simp [distBd6] at this
    omega
/-- 验证d满足DistDist -/
theorem evalIffInvNonneg (F:TensVal (TendstoSum m)) {s:ℝ} (hs:0 < s) (h: ∀ e ∈ liouville71 m, F.d e.1 e.2 ≤ s*distA3 e) :
    DistDist (F.evalIff s⁻¹ (inv_nonneg.2 hs.le)).d := by
  intro p q hpq
  rw [TensVal.evalIffEqMul, inv_mul_le_iff₀ hs]
  by_cases hp:p = q
  · rw [hp, F.valEqZero35, dist_self, mul_zero]
  · exact h (p, q) (mem_filter.2 ⟨mem_univ _, hp, hpq⟩)
/-- 选取c控制val -/
theorem val23 (hm:0 < m): ∃ c:ℝ, ∀ F:Flat,
    (∀ (Q:Type) [Fintype Q] (D:(curveSubm → Q) → ℚ),
      (F.comapSm withLp).val (labT (framePre m D) id) ≤ F.val (labT D euclideanSingle2)+c) ∧
    ∀ u:ℝ, 0 ≤ u → (F.comapSm withLp).val (labT (expLen (liouville71 m) distA3 u) id) ≤ u+c := by
  set G:ℝ := ∑ v:TendstoSum m, dist (withLp (0:TendstoSum m)) (withLp v)
  set L:ℝ := ∑ e:TendstoSum m × TendstoSum m, distA3 e
  have hG:0 ≤ G := sum_nonneg fun _ _ => dist_nonneg
  have hL:0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have h1:0 ≤ Real.log (Fintype.card (DenseD (2*m))) := Real.log_natCast_nonneg _
  have h2:0 ≤ Real.log #(liouville71 m) := Real.log_natCast_nonneg _
  refine ⟨G*Real.log (Fintype.card (DenseD (2*m)))+(L+G*Real.log #(liouville71 m)), fun F => ?_⟩
  have hg:(F.comapSm withLp).g (id:TendstoSum m → TendstoSum m) ≤ G := by
    simpa [F.d_eq_dist] using (F.comapSm withLp).sumBd31 (id:TendstoSum m → TendstoSum m) 0
  refine ⟨fun Q _ D => ?_, fun u hu => ?_⟩
  · refine ((F.comapSm withLp).logBd24 _ id (F.valNonneg3 (labT D euclideanSingle2)) fun α => le_of_eq ?_).trans ?_
    · rw [TensVal.push', TensVal.comapSm14,
        ← F.evalE10 (labT D euclideanSingle2) (WithLp.toLp 2 fun i => (α i:ℝ)/m-1)]
      congr 2
      exact funext fun l => targetEqLp hm α l
    · have := mul_le_mul_of_nonneg_right hg h1
      have := mul_nonneg hG h2
      linarith
  · refine ((F.comapSm withLp).polyExpLen hu hL fun e he => ⟨distPos hm e he, ?_, ?_⟩).trans ?_
    · exact single_le_sum (f := distA3) (fun _ _ => dist_nonneg) (mem_univ e)
    · rw [TensVal.comapSm4, F.d_eq_dist]
      rfl
    · have := mul_le_mul_of_nonneg_right hg h2
      have := mul_nonneg hG h1
      linarith
end IntPushTh
end APF
end

/- P.M50081 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
namespace IntPushTh
/-- 要求张量赋值中和的上界 -/
def PolyTarget (ε:ℝ) (m q:ℕ):Prop := ∀ (h k:ℕ), 0 < h →
  ∀ (Q:Type) [Fintype Q] [DecidableEq Q] (L:Fin 3 → (curveSubm → Q) → ℚ) (τ:GeneratorsH (2*m*h) k)
    (μ:DenseD (2*m*h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F:TensVal (TendstoSum m)) (σ:ℝ), DistDist F.d →
    (∀ α, F.val (labT (L 0) (target α)) ≤ σ) →
    F.val (labT (elimEqMat L τ) fun e => elimCenterInv (exTop e))+h*k*q*Real.log (Fintype.card Q)*distBd61 F.d ≤
      ((∑ s, (μ s:ℝ))*σ+(k*(2*m*h:ℕ)^2 - ∑ s, (μ s:ℝ))*(4*Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s)))/(2*m*h:ℕ) +
      (ε*k*(2*m*h:ℕ)+h*k*q*(8 * √2))*Real.log (Fintype.card Q)
/-- 按条件筛出generatorsH -/
abbrev generatorsH (g k:ℕ) := {p:GeneratorsH g k × (DenseD g → Fin (k+1)) // ∀ s, (p.2 s:ℕ) ≤ p.1 s 0}
/-- 用求和定义rangeIffComap -/
def rangeIffComap {g k:ℕ} (p:generatorsH g k):ℕ := ∑ s, (p.1.2 s:ℕ)
/-- 化简得Fintype.card (DenseD g)=g^2 -/
theorem cardEqPow8 (g:ℕ):Fintype.card (DenseD g) = g^2 := by simp
/-- 改写得rangeIffComap p≤k*g^2 -/
theorem powBd848 {g k:ℕ} (p:generatorsH g k):rangeIffComap p ≤ k*g^2 := by
  have:rangeIffComap p ≤ ∑ _s:DenseD g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, cardEqPow8, smul_eq_mul, mul_comm] at this
variable {Q:Type} [Fintype Q] [DecidableEq Q] {m h k q:ℕ} {ε:ℝ}
/-- 由tensKron构造pushTop -/
def pushTop (q:ℕ) (B:(mvMat (2*m*h) → Fin k → Q) → ℚ) :
    (TendstoSum m → (mvMat (2*m*h) → Fin k → Q) × (Bool → Fin (h*k*q) → Q)) → ℚ :=
  tensKron (push (fun e => elimCenterInv (exTop e)) B) (wittVec3 m (Fin (h*k*q) → Q))
/-- 用和定义hgaugeA -/
noncomputable def hgaugeA (ε:ℝ) (q:ℕ) (p:generatorsH (2*m*h) k):ℝ :=
  (k*(2*m*h:ℕ)^2-rangeIffComap p)*4/(2*m*h:ℕ)+(5*ε*k*(2*m*h:ℕ)+h*k*q*(8 * √2))
/-- 转换数域得0≤hgaugeA ε q p -/
theorem valNonneg125 (hε:0 ≤ ε) (p:generatorsH (2*m*h) k):0 ≤ hgaugeA ε q p := by
  have:(0:ℝ) ≤ k*(2*m*h:ℕ)^2-rangeIffComap p := sub_nonneg.2 (by exact_mod_cast powBd848 p)
  unfold hgaugeA
  positivity
/-- 用基数控制F.val -/
theorem polyBd26 [Nonempty Q] (F:TensVal (TendstoSum m)) (B:(mvMat (2*m*h) → Fin k → Q) → ℚ) :
    F.val (labT (pushTop q B) id) ≤
      F.val (labT B fun e => elimCenterInv (exTop e))+h*k*q*Real.log (Fintype.card Q)*distBd61 F.d := by
  refine (F.mulLeMax _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [polyEqLog2]
  simp [mul_comm]
/-- 用对数控制对数和 -/
theorem logBd461 {g:ℕ} (μ:DenseD g → ℕ) (hμ: ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g^2*(k*Real.log 2) := by
  have: ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s:DenseD g, k*Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, cardEqPow8, nsmul_eq_mul, Nat.cast_pow] at this
/-- 用基数控制F.val -/
theorem polyLeLog7 [Nonempty Q] (hb:PolyTarget ε m q) (hm:0 < m) (hh:0 < h)
    (hu:Real.log 2 ≤ ε*Real.log (Fintype.card Q)) (L:Fin 3 → (curveSubm → Q) → ℚ) (p:generatorsH (2*m*h) k)
    (F:TensVal (TendstoSum m)) (σ:ℝ) (hF:DistDist F.d) (hσ: ∀ α, F.val (labT (L 0) (target α)) ≤ σ) :
    F.val (labT (pushTop q (elimEqMat L p.1.1)) id) ≤
      rangeIffComap p/(2*m*h:ℕ)*σ+hgaugeA ε q p*Real.log (Fintype.card Q) := by
  refine (polyBd26 F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have submoduleZMod_127 := logBd461 (fun s => (p.1.2 s:ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← rangeIffComap, hgaugeA]
  have hg:(0:ℝ) < (2*m*h:ℕ) := by positivity
  generalize ((2*m*h:ℕ):ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1:names/g ≤ ε*k*g*u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity:(0:ℝ) ≤ g^2*k)
    nlinarith
  have h2:(rangeIffComap p*σ+(k*g^2-rangeIffComap p)*(4*u)+4*names)/g =
      rangeIffComap p/g*σ+(k*g^2-rangeIffComap p)*4/g*u+4*(names/g) := by ring
  rw [h2]
  nlinarith
/-- 清分母时用基数控制F.val -/
theorem logBd92 [Nonempty Q] (hb:PolyTarget ε m q) (hm:0 < m) (hh:0 < h) (hε:0 ≤ ε)
    (hu:Real.log 2 ≤ ε*Real.log (Fintype.card Q)) (L:Fin 3 → (curveSubm → Q) → ℚ) {D:(curveSubm → Q) → ℚ}
    (hD: ∀ (F:TensVal (TendstoSum m)) y, F.val (labT (L 0) y) ≤ F.val (labT D y)) (p:generatorsH (2*m*h) k)
    (F:TensVal (TendstoSum m)) :
    F.val (labT (pushTop q (elimEqMat L p.1.1)) id) ≤ rangeIffComap p/(2*m*h:ℕ)*F.val (labT (framePre m D) id) +
      hgaugeA ε q p*F.val (labT (expLen (liouville71 m) distA3 (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.genEqMap (distPos hm)
  have hu0:0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := valNonneg125 (q := q) hε p
  have hMulLeNonnegLeft2 := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key: ∀ s', s < s' → F.val (labT (pushTop q (elimEqMat L p.1.1)) id) ≤
      rangeIffComap p/(2*m*h:ℕ)*F.val (labT (framePre m D) id)+hgaugeA ε q p*Real.log (Fintype.card Q)*s' := by
    intro s' hs'
    have h0:0 < s' := hs.trans_lt hs'
    have hF := evalIffInvNonneg F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (distPos hm e he).le)
    have := polyLeLog7 hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (polyBd13 _ D α)
    rw [TensVal.evalIffEqMul2, TensVal.evalIffEqMul2, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim:Tendsto (fun s' => rangeIffComap p/(2*m*h:ℕ)*F.val (labT (framePre m D) id) +
      hgaugeA ε q p*Real.log (Fintype.card Q)*s') (𝓝[>] s) (𝓝 (rangeIffComap p/(2*m*h:ℕ) *
        F.val (labT (framePre m D) id)+hgaugeA ε q p*Real.log (Fintype.card Q)*s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith
end IntPushTh
end APF
end

/- P.M21364 -/
section
open Finset Filter Topology
namespace APF
open GridNetworks
namespace IntPushTh
variable {Q:Type} [Fintype Q] [DecidableEq Q] {m h k q j:ℕ}
omit [Fintype Q] in
/-- 将intA化为积 -/
theorem intAux27 (B:Fin j → (mvMat (2*m*h) → Fin k → Q) → ℚ)
    (z:TendstoSum m → Fin j → (mvMat (2*m*h) → Fin k → Q) × (Bool → Fin (h*k*q) → Q)) :
    intA (X := fun _ _ => _) (fun i => pushTop q (B i)) z =
      intA (X := fun _ _ => Fin k → Q) B (fun e i => (z (elimCenterInv (exTop e)) i).1 e) *
        tensPow j (wittVec3 m (Fin (h*k*q) → Q)) fun v i => (z v i).2 :=
  prod_mul_distrib
/-- 分类求tensPow的值 -/
theorem wittVec101 {A:Type} [DecidableEq A] (z:TendstoSum m → Fin j → Bool → A) :
    tensPow j (wittVec3 m A) z = if ∀ e, (fun i => z (distBd126 m e false) i e) = fun i => z (distBd126 m e true) i e then 1
      else 0 := by
  simp only [tensPow, wittVec3, logE, funext_iff]
  split_ifs with h
  · exact prod_eq_one fun i _ => ite_eq_left fun e => h e i
  · obtain ⟨i, hi⟩ := not_forall.1 (mt forall_comm.1 h)
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
/-- 选取θ₁控制和式之差 -/
theorem exEvalInt {L:Fin 3 → (curveSubm → Q) → ℚ} {e b:ℝ} (hL:ArH L e b) (A A':ℕ) (θ:ℝ) :
    ∃ (θ₁:ℝ) (Z:(TendstoSum m → Fin j → (mvMat (2*m*h) → Fin k → Q) × (Bool → Fin (h*k*q) → Q)) → ℤ), ∀ z,
      |θ*tensPow j (pushTop q (eval9 (2*m*h) (Fin k → Q))) z-θ₁ * ∑ τ ∈ comapBd (2*m*h) k j A A',
        (intA (X := fun _ _ => _) (fun i => pushTop q (elimEqMat L (τ i))) z:ℝ)-Z z| ≤
      1/2^A+3^(j*k*(2*m*h)^2)*e^A'*b^(j*k*(2*m*h)^2-A') := by
  obtain ⟨θ₁, Z, hZImpl⟩ := pSExpand L hL (2*m*h) k j A A' θ
  refine ⟨θ₁, fun z => if tensPow j (wittVec3 m (Fin (h*k*q) → Q)) (fun v i => (z v i).2) = 1 then
    Z fun e i => (z (elimCenterInv (exTop e)) i).1 e else 0, fun z => ?_⟩
  have hz := hZImpl fun e i => (z (elimCenterInv (exTop e)) i).1 e
  simp only [intId4 j (pushTop q _), intAux27, ← intId4]
  by_cases h1:tensPow j (wittVec3 m (Fin (h*k*q) → Q)) (fun v i => (z v i).2) = 1
  · simpa only [h1, mul_one, ite_true] using hz
  · have h0:tensPow j (wittVec3 m (Fin (h*k*q) → Q)) (fun v i => (z v i).2) = 0 := by
      rw [wittVec101] at h1 ⊢
      exact ite_eq_right fun h => h1 (ite_eq_left h)
    refine le_trans ?_ ((abs_nonneg _).trans hz)
    simp [h0]
/-- 使(ω i).1.1与τ i相等 -/
theorem sumEqM {g A A' M:ℕ} {τ:Fin j → GeneratorsH g k} (hτ:τ ∈ comapBd g k j A A')
    (hM:M+A+A' ≤ j*k*g^2) :
    ∃ ω:Fin j → generatorsH g k, (∀ i, (ω i).1.1 = τ i) ∧ ∑ i, rangeIffComap (ω i) = M := by
  obtain ⟨-, hsum, h2, h1⟩ := mem_filter.1 hτ
  have coeff52: ∑ i, ∑ s, (τ i s 0:ℕ) + ∑ i, ∑ s, (τ i s 1:ℕ) + ∑ i, ∑ s, (τ i s 2:ℕ) = j*k*g^2 := by
    simp only [Fin.sum_univ_three] at hsum
    simp only [← sum_add_distrib, hsum, sum_const, card_univ, cardEqPow8, smul_eq_mul, Fintype.card_fin]
    ring
  obtain ⟨μ, hμ, hM'⟩ := sumEqM2 (M := M) (fun p:Fin j × DenseD g => (τ p.1 p.2 0:ℕ))
    (by rw [Fintype.sum_prod_type]; dsimp only; omega)
  refine ⟨fun i => ⟨(τ i, fun s => ⟨μ (i, s), (hμ (i, s)).trans_lt (τ i s 0).2⟩), fun s => hμ (i, s)⟩,
    fun _ => rfl, ?_⟩
  rw [← hM', Fintype.sum_prod_type]
  rfl
/-- 用指数控制基数 -/
theorem expBd56 (g k j A A':ℕ):(#(comapBd g k j A A'):ℝ) ≤ Real.exp (3*g^2*Real.log (k+1)*j) := by
  have: #(comapBd g k j A A') ≤ (k+1)^(3*g^2*j) := (card_le_univ _).trans_eq (by simp [← pow_mul])
  refine le_trans (by exact_mod_cast this:_ ≤ ((k:ℝ)+1)^(3*g^2*j)) (le_of_eq ?_)
  rw [← Real.exp_log (by positivity:(0:ℝ) < (k+1)^(3*g^2*j)), Real.log_pow]
  congr 1
  push_cast
  ring
/-- 将eval9值化为eval9 g A x -/
theorem evalE31 {g:ℕ} {A B:Type} [DecidableEq A] [DecidableEq B] {f:A → B} (hf:Function.Injective f)
    (x:mvMat g → A):eval9 g B (fun e => f (x e)) = eval9 g A x := by
  simp only [eval9, hf.eq_iff]
/-- 选取r实现tensPow等式 -/
theorem exEval2 [Nonempty Q] {ϱ n:ℕ} (hn:n ≤ h*k*j) :
    ∃ r:(Fin n → (mvMat (2*m) → Fin ϱ → Q) × (Bool → Fin (ϱ*q) → Q)) →
        Fin j → (mvMat (2*m*h) → Fin (k*ϱ) → Q) × (Bool → Fin (h*(k*ϱ)*q) → Q),
      ∀ x, tensPow n (srcStrictBd m (Fin ϱ → Q) (Fin (ϱ*q) → Q)) x =
        tensPow j (pushTop q (eval9 (2*m*h) (Fin (k*ϱ) → Q))) fun v => r (x v) := by
  obtain ⟨r, hr⟩ := exTopGt (Q := Fin ϱ → Q) (a := 2*m) hn
  obtain ⟨f⟩:Nonempty ((Fin k → Fin ϱ → Q) ↪ (Fin (k*ϱ) → Q)) :=
    Function.Embedding.nonempty_of_card_le (by simp [← pow_mul, mul_comm])
  obtain ⟨φ⟩:Nonempty ((Fin n → Fin (ϱ*q) → Q) ↪ (Fin j → Fin (h*(k*ϱ)*q) → Q)) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    refine Nat.pow_le_pow_right Fintype.card_pos ((Nat.mul_le_mul_left _ hn).trans_eq ?_)
    ring
  refine ⟨fun w i => (fun e => f (r e (fun t => (w t).1 (exTop e)) i), fun b => φ (fun t => (w t).2 b) i),
    fun x => ?_⟩
  have hsrc:tensPow n (srcStrictBd m (Fin ϱ → Q) (Fin (ϱ*q) → Q)) x =
      tensPow n (eval9 (2*m) (Fin ϱ → Q)) (fun e t => (x (elimCenterInv e) t).1 e) *
        tensPow n (wittVec3 m (Fin (ϱ*q) → Q)) fun v t => (x v t).2 := prod_mul_distrib
  rw [hsrc, intId4 j, intAux27, hr, wittVec101, wittVec101]
  congr 1
  · exact prod_congr rfl fun i _ => (evalE31 f.injective _).symm
  · exact if_congr (forall_congr' fun e => φ.injective.eq_iff.symm) rfl rfl
end IntPushTh
end APF
end

/- P.M40626 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open Finset ExpectConst
variable {ι K:Type} [Fintype ι] {ν:ι → K} {π:ℝ}
/-- 用外延性验证UnivFilterH -/
theorem addGt22 [Field K] (p:ℕ) [CharP K p] (hp:0 < p) {N:ℕ} (hN:p ≤ N) :
    UnivFilterH (fun i:Fin N => (((i:ℕ)+1:ℕ):K)) (2/p) := fun c => by
  classical
  have quot:(univ.filter fun i:Fin N => (((i:ℕ)+1:ℕ):K) = c).card ≤ (range (N/p+1)).card := by
    refine card_le_card_of_injOn (fun i => (i:ℕ)/p) (fun i _ => ?_) fun i hi j hj e => ?_
    · exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)))
    · have hc := (mem_filter.1 (mem_coe.1 hi)).2.trans (mem_filter.1 (mem_coe.1 hj)).2.symm
      have hm:(i:ℕ) % p = j % p := Nat.ModEq.add_right_cancel' 1 ((CharP.natCast_eq_natCast K p).1 hc)
      exact Fin.ext (Nat.ext_div_mod e hm)
  have pos:(0:ℝ) < p := Nat.cast_pos.2 hp
  have one:(1:ℝ) ≤ N/p := (one_le_div pos).2 (Nat.cast_le.2 hN)
  have div:((N/p:ℕ):ℝ) ≤ N/p := Nat.cast_div_le
  rw [card_range] at quot
  have hCastLe8:(_:ℝ) ≤ _ := Nat.cast_le.2 quot
  rw [Fintype.card_fin, div_mul_eq_mul_div, mul_div_assoc]
  push_cast at hCastLe8 ⊢
  linarith
open Classical in
/-- 用积控制基数 -/
theorem univLeCard25 (hν:UnivFilterH ν π) {k:ℕ} (c:Fin k → K) :
    ((univ.filter fun i => ∃ v, ν i = c v).card:ℝ) ≤ k*π*Fintype.card ι := by
  have sub:(univ.filter fun i => ∃ v, ν i = c v) = univ.biUnion fun v => univ.filter fun i => ν i = c v := by
    ext i
    simp
  have:(_:ℝ) ≤ _ := Nat.cast_le.2 (card_biUnion_le (s := univ) (t := fun v => univ.filter fun i => ν i = c v))
  rw [sub]
  refine this.trans ?_
  rw [Nat.cast_sum, mul_assoc]
  simpa only [card_fin, nsmul_eq_mul] using sum_le_card_nsmul univ _ _ fun (v:Fin k) _ => hν (c v)
/-- 选取i满足有界条件 -/
theorem algEqDep {N p:ℕ} (hN:0 < N) (f:Fin N → ℝ) (hf: ∀ i, 0 ≤ f i) (suppLeLog:Finset (Fin N))
    (h:2*(suppLeLog.card+p) ≤ N): ∃ i i':Fin N, i ∉ suppLeLog ∧ (i':ℕ) = i+p ∧ f i+f i' ≤ 4*𝔼 i, f i := by
  classical
  let low:Fin (N-p) → Fin N := fun i => ⟨i, by omega⟩
  let high:Fin (N-p) → Fin N := fun i => ⟨i+p, by omega⟩
  have hlowAux:Function.Injective low := fun i j e => Fin.ext (by simpa [low] using e)
  have hAddBd17:Function.Injective high := fun i j e => Fin.ext (by simpa [high] using e)
  let T:Finset (Fin (N-p)) := univ.filter fun i => low i ∉ suppLeLog
  have part: ∀ e:Fin (N-p) → Fin N, Function.Injective e → ∑ i ∈ T, f (e i) ≤ ∑ i, f i := fun e he => by
    rw [← sum_image he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
  have facBd:N ≤ 2*T.card := by
    have h₁:(univ.filter fun i => low i ∈ suppLeLog).card ≤ suppLeLog.card :=
      card_le_card_of_injOn low (fun i hi => (mem_filter.1 (mem_coe.1 hi)).2) hlowAux.injOn
    have h₂ := card_filter_add_card_filter_not (s := univ) fun i => low i ∈ suppLeLog
    rw [card_fin] at h₂
    simp only [T]
    omega
  have pos:(0:ℝ) < N := Nat.cast_pos.2 hN
  have mean:(𝔼 i, f i)*N = ∑ i, f i := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_mul_cancel₀ _ pos.ne']
  have nonneg:0 ≤ 𝔼 i, f i := expect_nonneg fun i _ => hf i
  have total: ∑ i ∈ T, (f (low i)+f (high i)) ≤ ∑ _i ∈ T, 4*𝔼 i, f i := by
    have isUnitLead:(N:ℝ) ≤ 2*T.card := by exact_mod_cast facBd
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    nlinarith [part low hlowAux, part high hAddBd17, mul_le_mul_of_nonneg_left isUnitLead nonneg]
  obtain ⟨i, hi, le⟩ := exists_le_of_sum_le (card_pos.1 (by omega)) total
  exact ⟨low i, high i, (mem_filter.1 hi).2, rfl, le⟩
/-- 选取i满足有界条件 -/
theorem addEqPow4 [Field K] (p:ℕ) [CharP K p] (hp:0 < p) {N k:ℕ} (hk:8*k ≤ p) (hN:4*p ≤ N)
    (c:Fin k → K) (f:Fin N → ℝ): ∃ i i':Fin N, (∀ v, (((i:ℕ)+1:ℕ):K) ≠ c v) ∧ (i':ℕ) = i+p ∧
      f i+f i' ≤ 3 * √(𝔼 i, f i^2) := by
  classical
  have pos:(0:ℝ) < p := Nat.cast_pos.2 hp
  have share:(k:ℝ)*(2/p) ≤ 1/4 := by
    have:(8*k:ℝ) ≤ p := by exact_mod_cast hk
    rw [← mul_div_assoc, div_le_iff₀ pos]
    linarith
  have mvPLeRk := (univLeCard25 (addGt22 (K := K) p hp (N := N) (by omega)) c).trans
    (mul_le_mul_of_nonneg_right share (Nat.cast_nonneg _))
  rw [Fintype.card_fin, one_div, inv_mul_eq_div, le_div_iff₀ (by norm_num)] at mvPLeRk
  have hUniv35:(univ.filter fun i:Fin N => ∃ v, (((i:ℕ)+1:ℕ):K) = c v).card*4 ≤ N := by exact_mod_cast mvPLeRk
  obtain ⟨i, i', hi, e, le⟩ := algEqDep (by omega) (p := p) (fun i => f i^2) (fun _ => sq_nonneg _)
    (univ.filter fun i:Fin N => ∃ v, (((i:ℕ)+1:ℕ):K) = c v) (by omega)
  have mean:0 ≤ 𝔼 i, f i^2 := expect_nonneg fun _ _ => sq_nonneg _
  refine ⟨i, i', fun v hvAux => hi (mem_filter.2 ⟨mem_univ i, v, hvAux⟩), e, (abs_le_of_sq_le_sq' ?_ (by positivity)).2⟩
  rw [mul_pow, Real.sq_sqrt mean]
  linarith [sq_nonneg (f i-f i')]
end APF.ResGeo.MatIsSymmCases
end
end
