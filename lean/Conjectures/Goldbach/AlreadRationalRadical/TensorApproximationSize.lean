import Conjectures.Goldbach.AlreadRationalRadical.SaturatedFiltrationLimits
import Conjectures.Goldbach.AlreadRationalRadical.ProjectivePointFiltrations
import Conjectures.Goldbach.AlreadRationalRadical.WeightedPolynomialDuality
import Conjectures.Goldbach.AlreadRationalRadical.TensorValueExtensions
import Conjectures.Goldbach.AlreadRationalRadical.CellFiltrationLimits

/-! 以指数函数控制有理张量逼近所需的项数，并研究平面方向上的有限逼近。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M19270 -/
section
open Finset Filter Topology
namespace APF
variable {V V':Type} {X Y Z:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
/-- 核验张量赋值中的exp -/
theorem RatTens.expBd12 [Nonempty V] {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} (h0:T ≠ 0)
    (h: ∀ F:TensVal V, F.val (labT S id) ≤ F.val (labT T id)) {η:ℝ} (hη:0 < η) :
    ∀ᶠ n:ℕ in atTop, ∃ J:ℕ, (J:ℝ) ≤ Real.exp (η*n) ∧
      RatTens (tensPow n S) (tensKron (eqTens (A := Fin J) univ) (tensPow n T)) :=
  SpaceAt.expBd57 h0 h hη
namespace TensVal
variable {P:Type} (F:TensVal P)
/-- 选取G控制G.val x -/
theorem comapSm31 {Z Ω:Type} [Fintype Ω] (w:Ω → ℝ) (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) (σ:Ω → Z → P) :
    ∃ G:TensVal (P ⊕ Z), G.comapSm Sum.inl = F ∧
      ∀ x:LabTens (P ⊕ Z), G.val x ≤ ∑ ω, w ω*(F.comapSm (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [SpaceAt.comapSm32 F σ hw1, SpaceAt.comapSm44 F σ hw hw1]
/-- 用和控制F.val -/
theorem evalLePow (T:(∀ v, X v) → ℚ) (y y' m:V → P) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1)
    (h: ∀ v, F.d (y v) (m v) = r*F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1-r)*F.d (y v) (y' v)) :
    F.val (labT T m) ≤ (1-r)*F.val (labT T y)+r*F.val (labT T y') := by
  obtain ⟨G, hG, hle⟩ := F.comapSm31 (Z := V) (fun b:Bool => cond b r (1-r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have elimPos: ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, comapSm4]
  have hd: ∀ a b, G.d a b ≤ r*F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1-r)*F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (labT (eqTens (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.comapSm4, ← F.comapSm4]
    exact this
  have hz: ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁:G.d (.inl (y v)) (.inr v) ≤ r*F.d (y v) (y' v) := by simpa [F.valEqZero35] using hd (.inl (y v)) (.inr v)
    have h₂:G.d (.inr v) (.inl (y' v)) ≤ (1-r)*F.d (y v) (y' v) := by
      simpa [F.valEqZero35] using hd (.inr v) (.inl (y' v))
    have triA := G.addBd12 (.inl (y v)) (.inr v) (.inl (y' v))
    rw [elimPos] at triA
    have cn := G.distBd5 (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [elimPos]; linarith)
      (by rw [elimPos]; linarith) (.inl (m v))
    rw [elimPos, elimPos, elimPos, (h v).1, F.orCommEq (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have homMove := G.logBd48 T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have hvalAux := hle (labT T Sum.inr)
  rw [Fintype.sum_bool] at hvalAux
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at homMove
  calc F.val (labT T m) = G.val (labT T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (labT T Sum.inr) := homMove
    _ ≤ r*F.val (labT T y')+(1-r)*F.val (labT T y) := hvalAux
    _ = _ := add_comm ..
end TensVal
end APF
end

/- P.M39428 -/
section
open Finset Filter Topology
namespace APF.AddLeft
variable {P:Type} (G:TensVal P) (ι:EuPl → P) (c:EuPl)
/-- 将ι (c+p)代入G.comapSm -/
noncomputable def comapSm5:TensVal EuPl := G.comapSm fun p => ι (c+p)
/-- 用evalIff定义exBetweenPos -/
noncomputable def exBetweenPos (s:ℝ):TensVal EuPl :=
  ((comapSm5 G ι c).comapSm fun p => s • p).evalIff |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))
/-- 按定义，把val化为积 -/
theorem comapSm87 {s:ℝ} (hs:0 < s) (x:LabTens EuPl) :
    (exBetweenPos G ι c s).val x = s⁻¹*(comapSm5 G ι c).val (labT x.T fun v => s • x.y v) := by
  rw [exBetweenPos, TensVal.evalIffEqMul2, abs_of_pos hs]
  rfl
/-- 验证evalIffSm -/
theorem evalIffSm {O:MemMaxMax} (h:G.distLeAdd O) (s:ℝ):(exBetweenPos G ι c s).distLeAdd O :=
  TensVal.distLeAdd.evalIff (TensVal.distLeAdd.comapSm (TensVal.distLeAdd.comapSm h _) _) _ _
/-- 把val化为积 -/
theorem polyEqMul2 {s t:ℝ} (hs:0 < s) (ht:0 < t) (x:LabTens EuPl) :
    (exBetweenPos G ι c s).val (labT x.T fun v => t • x.y v) = t*(exBetweenPos G ι c (s*t)).val x := by
  rw [comapSm87 G ι c hs, comapSm87 G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]
variable {ι c} {H:Set EuPl}
/-- 化简证最终有c+s•p∈H -/
theorem yMem5 (hc:H ∈ 𝓝 c) (p:EuPl): ∀ᶠ s:ℝ in 𝓝[>] 0, c+s • p ∈ H := by
  have h:Continuous fun s:ℝ => c+s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)
/-- 以乘r的积约束val -/
theorem comapBd14 (hH:Convex ℝ H) (hc:c ∈ H) (hι: ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x:LabTens EuPl) (hx: ∀ v, c+x.y v ∈ H) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) :
    (comapSm5 G ι c).val (labT x.T fun v => r • x.y v) ≤ r*(comapSm5 G ι c).val x := by
  have h := G.evalLePow x.T (fun _ => ι c) (fun v => ι (c+x.y v)) (fun v => ι (c+r • x.y v)) hr fun v => by
    have hm:c+r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v-r • x.y v = (1-r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.const x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h
/-- 改写估计val的上界 -/
theorem comapBd10 (hH:Convex ℝ H) (hc:c ∈ H) (hι: ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x:LabTens EuPl) (hx: ∀ v, c+x.y v ∈ H) {r:ℝ} (hr:r ∈ Set.Ioc (0:ℝ) 1) :
    (exBetweenPos G ι c r).val x ≤ (comapSm5 G ι c).val x := by
  rw [comapSm87 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact comapBd14 G hH hc hι x hx ⟨hr.1.le, hr.2⟩
/-- 选取a满足Tendsto -/
theorem tendstoGt33 (hH:Convex ℝ H) (hc:H ∈ 𝓝 c) (hι: ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x:LabTens EuPl): ∃ a, Tendsto (fun s => (exBetweenPos G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => yMem5 hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact TensVal.valNonneg3 ..⟩⟩
  have hr:s/t ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := comapBd10 G hH (mem_of_mem_nhds hc) hι (labT x.T fun v => t • x.y v) (hmem ht) hr
  rw [polyEqMul2 G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (exBetweenPos G ι c s).val x ≤ (exBetweenPos G ι c t).val x
  rwa [comapSm87 G ι c ht.1, le_inv_mul_iff₀ ht.1]
/-- 改写证最终满足d条件 -/
theorem dist142 (hc:H ∈ 𝓝 c) (hι: ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q:EuPl) :
    ∀ᶠ s:ℝ in 𝓝[>] 0, (exBetweenPos G ι c s).d p q = dist p q := by
  filter_upwards [yMem5 hc p, yMem5 hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [exBetweenPos, comapSm5, TensVal.evalIffEqMul, TensVal.comapSm4, TensVal.comapSm4, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']
/-- 用const推出F.IsPoslyHomog -/
theorem eqLtZeroMul (F:Flat) (h: ∀ x, Tendsto (fun s => (exBetweenPos G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.IsPoslyHomog := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.const x.T _ fun u v => by simp
  have hmul:Tendsto (fun s:ℝ => s*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (polyEqMul2 G ι c hs ht x).symm
/-- 选取F控制F.val x -/
theorem comapSmBd5 (hH:Convex ℝ H) (hc:H ∈ 𝓝 c) (hι: ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F:Flat, F.IsPoslyHomog ∧ (∀ O, G.distLeAdd O → F.distLeAdd O) ∧
      ∀ x:LabTens EuPl, (∀ v, c+x.y v ∈ H) → F.val x ≤ (comapSm5 G ι c).val x := by
  choose f hf using tendstoGt33 G hH hc hι
  obtain ⟨F, rfl, hmodAux⟩ := TensVal.exTendstoConst (exBetweenPos G ι c) f hf
  have hDist13: ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (TensVal.tendstoGt3 hf p q)
      (tendsto_const_nhds.congr' ((dist142 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, hDist13⟩, eqLtZeroMul G _ hf, fun O hO => hmodAux O (.of_forall (evalIffSm G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact comapBd10 G hH (mem_of_mem_nhds hc) hι x hx hs
end APF.AddLeft
end

/- P.M30563 -/
section
open Finset
namespace APF
namespace GridNetworks.PairH
variable {g m:ℕ}
/-- 推出dist a b≤|a 0-b 0|+|a 1-b 1| -/
theorem distLeAdd44 (a b:EuPl):dist a b ≤ |a 0-b 0| + |a 1-b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0-b 0)) (abs_nonneg (a 1-b 1))]
/-- 改写证线性组合得|-1+x/g|≤2 -/
private theorem addBd737 {x:ℝ} (h0:0 ≤ x) (h:x ≤ 2*g): |-1+x/g| ≤ 2 := by
  have h1:0 ≤ x/g := by positivity
  have h2:x/g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith
/-- 用2*g控制2*(j:ℝ)+1 -/
private theorem addLeMul51 (j:Fin g):2*(j:ℝ)+1 ≤ 2*g := by
  have:(j:ℝ)+1 ≤ g := by exact_mod_cast j.2
  linarith
/-- 推出|withLp3 s i|≤2 -/
theorem addBdLe (s:DenseD g) (i:Fin 2): |withLp3 s i| ≤ 2 :=
  addBd737 (by positivity) (addLeMul51 (s i))
/-- 分类得|withLp2 e i|≤2 -/
theorem isLeBdLe (e:MesProd g) (i:Fin 2): |withLp2 e i| ≤ 2 := by
  have h:(e.2.1:ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [withLp2]
  split_ifs
  · exact addBd737 (by positivity) (by linarith)
  · exact addBd737 (by positivity) (addLeMul51 e.2.2)
/-- 分类，把绝对值化为商 -/
theorem fwdAbsComm (s:DenseD g) (l:curveSubm) :
    |withLp3 s 0-withLp2 (succSucc s l) 0| + |withLp3 s 1-withLp2 (succSucc s l) 1| = 1/g := by
  have hg:(0:ℝ) ≤ 1/g := by positivity
  have fwd: ∀ x:ℝ, |(2*x+1)/g-2*(x+1)/g| = 1/g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd: ∀ x:ℝ, |(2*x+1)/g-2*x/g| = 1/g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [withLp3, withLp2, succSucc, -one_div, fwd, bwd]
/-- 线性组合得|withLp p i|≤2 -/
theorem isLeLeLeMulLe (p:TendstoSum m) (i:Fin 2): |withLp p i| ≤ 2 := by
  have h:(p i:ℝ) ≤ 4*m := by exact_mod_cast (p i).is_le
  have h1:0 ≤ (p i:ℝ)/m := by positivity
  have h2:(p i:ℝ)/m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [withLp]
  rw [abs_le]
  constructor <;> linarith
/-- 用外延性求withLp的值 -/
theorem distBdE5 (hm:0 < m) (a b:Bool) :
    withLp (distBd6 m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have:(m:ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [withLp, distBd6, this] <;> norm_num
/-- 以2*m为首项构造valLtOne4 -/
def valLtOne4 (m:ℕ):TendstoSum m := fun _ => ⟨2*m, by omega⟩
/-- 线性组合得d (valLtOne4 m) p≤4 -/
theorem szLePow14 (hm:0 < m) {d:TendstoSum m → TendstoSum m → ℝ} (hd:DistDist d) (p:TendstoSum m):d (valLtOne4 m) p ≤ 4 := by
  have h0: ∀ i, withLp (valLtOne4 m) i = 0 := fun i => by
    have:(m:ℝ) ≠ 0 := by positivity
    simp [withLp, valLtOne4, this]
  refine (hd _ _ fun a b h => ?_).trans ((distLeAdd44 _ _).trans ?_)
  · have := congrArg (fun natDegreeEqEval => (natDegreeEqEval.1 0:ℕ)) h
    cases a <;> simp [valLtOne4, distBd6] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [isLeLeLeMulLe p 0, isLeLeLeMulLe p 1]
/-- 整数运算得a=a'∧b=b' -/
private theorem aE23 (hm:0 < m) {a b a' b':Bool} (h:distBd6 m a b = distBd6 m a' b'):a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0:ℕ)) h
  have h1 := congrArg (fun p => (p 1:ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [distBd6] at h0 h1 ⊢ <;> omega
/-- 分情形时用4控制d -/
private theorem distBdBd (hm:0 < m) {d:TendstoSum m → TendstoSum m → ℝ} (hd:DistDist d) {a b a' b':Bool}
    (h:a = a' ∨ b = b'):d (distBd6 m a b) (distBd6 m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((distLeAdd44 _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := aE23 hm h1
    obtain ⟨rfl, rfl⟩ := aE23 hm h2
    simp at h
  · rw [distBdE5 hm, distBdE5 hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num
/-- 展开得distBd61 F.d≤8*√2 -/
theorem mulBd78 (hm:0 < m) (F:TensVal (TendstoSum m)) (hd:DistDist F.d):distBd61 F.d ≤ 8 * √2 := by
  have sq: ∀ {a b a' b':Bool}, a = a' ∨ b = b' → F.d (distBd6 m a b) (distBd6 m a' b')^2 ≤ 4^2 := fun h =>
    pow_le_pow_left₀ (F.valNonneg14 ..) (distBdBd hm hd h) 2
  have hq := F.distBd4 (distBd6 m true true) (distBd6 m true false) (distBd6 m false false) (distBd6 m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold distBd61
  generalize F.d (distBd6 m true true) (distBd6 m false false) = x at hq ⊢
  generalize F.d (distBd6 m true false) (distBd6 m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x-y)]
end GridNetworks.PairH
end APF
end

/- P.M27731 -/
section
open Finset Filter Topology
namespace APF
open ProjVarsCond2 AccPow
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ]
/-- 由sumSm构造expLen -/
noncomputable def expLen (E:Finset (Λ × Λ)) (len:Λ × Λ → ℝ) (ρ:ℝ) :
    (Λ → Σ e:E, Fin ⌈Real.exp (ρ/len e)⌉₊) → ℚ :=
  sumSm (X := fun (e:E) (_:Λ) => Fin ⌈Real.exp (ρ/len e)⌉₊) fun e => eqTens {e.1.1, e.1.2}
variable {E:Finset (Λ × Λ)} {len:Λ × Λ → ℝ} {ρ:ℝ}
/-- 张量赋值中Real.exp非空 -/
private theorem exp144 (x:ℝ):Nonempty (Fin ⌈Real.exp x⌉₊) :=
  ⟨⟨0, Nat.ceil_pos.2 (Real.exp_pos x)⟩⟩
/-- 用指数控制x -/
private theorem xLeLog3 (x:ℝ):x ≤ Real.log ⌈Real.exp x⌉₊ :=
  (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (Nat.le_ceil _)
/-- 用指数控制上取整 -/
private theorem expBd83 {x:ℝ} (hx:0 ≤ x):(⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x+1) := by
  have h1 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have h2 := Real.one_le_exp hx
  have h3 := Real.add_one_le_exp 1
  rw [Real.exp_add]
  nlinarith
/-- 用x+1控制指数 -/
private theorem logBd106 {x:ℝ} (hx:0 ≤ x):Real.log ⌈Real.exp x⌉₊ ≤ x+1 :=
  (Real.log_le_iff_le_exp ((Real.exp_pos x).trans_le (Nat.le_ceil _))).2 (expBd83 hx)
/-- 化简证expLen为一 -/
private theorem expEqOne [Nonempty Λ] (e:E) (t:Fin ⌈Real.exp (ρ/len e)⌉₊) :
    expLen E len ρ (fun _ => ⟨e, t⟩) = 1 :=
  (sumApplyGt (W := fun (e:E) (_:Λ) => Fin ⌈Real.exp (ρ/len e)⌉₊) _ e fun _ => t).trans (by simp [eqTens])
/-- 推出Integral (expLen E len ρ) -/
theorem intLen:Integral (expLen E len ρ) := Integral.sumSm fun _ => intAux2 _
/-- 张量赋值中expLen非零 -/
theorem expNeZero (hE:E.Nonempty):expLen E len ρ ≠ 0 := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := exp144 (ρ/len e)
  have:Nonempty Λ := ⟨e.1⟩
  exact Function.ne_iff.2 ⟨_, (expEqOne ⟨e, he⟩ t).trans_ne one_ne_zero⟩
/-- 分类证绝对值不超过一 -/
theorem expLeOne (z): |(expLen E len ρ z:ℝ)| ≤ 1 := by
  by_cases hz:expLen E len ρ z = 0
  · simp [hz]
  obtain ⟨e, x, rfl⟩ := exSumApply hz
  have:Nonempty Λ := ⟨e.1.1⟩
  rw [expLen, sumApplyGt, eqTens]
  split_ifs <;> simp
omit [Fintype Λ] [DecidableEq Λ] in
/-- 用对数控制基数 -/
theorem logBd165 (hρ:0 ≤ ρ) {l:ℝ} (hl:0 < l) (h: ∀ e ∈ E, l ≤ len e) :
    Real.log (Fintype.card (Σ e:E, Fin ⌈Real.exp (ρ/len e)⌉₊)) ≤ Real.log #E+ρ/l+1 := by
  have hx:0 ≤ ρ/l := div_nonneg hρ hl.le
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp only [Fintype.card_eq_zero, card_empty, Nat.cast_zero, Real.log_zero]
    linarith
  have hEImpl:(0:ℝ) < #E := Nat.cast_pos.2 hE.card_pos
  have hcard:(Fintype.card (Σ e:E, Fin ⌈Real.exp (ρ/len e)⌉₊):ℝ) ≤ #E*Real.exp (ρ/l+1) := by
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (Real.exp (ρ/l+1)) fun e _ => ?_).trans_eq (by simp)
    have hle := h e e.2
    refine (expBd83 (div_nonneg hρ (hl.le.trans hle))).trans ?_
    gcongr
  obtain ⟨e, he⟩ := hE
  obtain ⟨t⟩ := exp144 (ρ/len e)
  have:Nonempty (Σ e:E, Fin ⌈Real.exp (ρ/len e)⌉₊) := ⟨⟨⟨e, he⟩, t⟩⟩
  refine (Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hcard).trans_eq ?_
  rw [Real.log_mul hEImpl.ne' (Real.exp_pos _).ne', Real.log_exp, add_assoc]
/-- 选取s控制乘ρ的积 -/
theorem TensVal.genEqMap (F:TensVal Λ) (hlen: ∀ e ∈ E, 0 < len e): ∃ s:ℝ, 0 ≤ s ∧
    (∀ e ∈ E, F.d e.1 e.2 ≤ s*len e) ∧ ∀ ρ, 0 ≤ ρ → ρ*s ≤ F.val (labT (expLen E len ρ) id) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, le_rfl, by simp, fun ρ _ => by simpa using F.valNonneg3 _⟩
  obtain ⟨e, he, hmax⟩ := E.exists_max_image (fun e => F.d e.1 e.2/len e) hE
  refine ⟨F.d e.1 e.2/len e, div_nonneg (F.valNonneg14 _ _) (hlen e he).le,
    fun e' heAux => (div_le_iff₀ (hlen e' heAux)).1 (hmax e' heAux), fun ρ _ => le_trans ?_ (F.isEmptyBdLe _ id ⟨e, he⟩)⟩
  rw [F.logCard4, Fintype.card_fin, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_left (xLeLog3 _) (F.valNonneg14 _ _)
/-- 清分母时用对数控制F.val -/
theorem TensVal.polyExpLen (F:TensVal Λ) (hρ:0 ≤ ρ) {L:ℝ} (hL:0 ≤ L)
    (h: ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e) :
    F.val (labT (expLen E len ρ) id) ≤ ρ+L+F.g (id:Λ → Λ)*Real.log #E := by
  rw [← Fintype.card_coe E]
  refine F.logBd24 _ id (add_nonneg hρ hL) fun e => ?_
  obtain ⟨h0, hL, hd⟩ := h e e.2
  rw [F.logCard4, Fintype.card_fin]
  calc _ ≤ len e*(ρ/len e+1) :=
        mul_le_mul hd (logBd106 (div_nonneg hρ h0.le)) (Real.log_natCast_nonneg _) h0.le
    _ = ρ+len e := by field_simp
    _ ≤ ρ+L := by linarith
/-- 用h1推出MaxH -/
theorem logLen {W:Type} [Fintype W] [DecidableEq W] (en:W → Bool → Λ) (A:W → Type)
    [∀ w, Fintype (A w)] [∀ w, DecidableEq (A w)] [∀ w, Nonempty (A w)] (l:W → ℝ) (hE:E.Nonempty) (hρ:0 < ρ)
    (hlen: ∀ e ∈ E, 0 < len e) (hl: ∀ w, 0 ≤ l w)
    (h: ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E ∧ len (en w false, en w true) ≤ l w) {m:ℕ}
    (hm: ∑ w, l w*Real.log (Fintype.card (A w))+ρ * #E ≤ ρ*m) :
    MaxH (logE en A) (tensPow m (expLen E len ρ)) := by
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨t₀⟩ := exp144 (ρ/len e₀)
  have:Nonempty Λ := ⟨e₀.1⟩
  let N:E → ℝ := fun e => ∑ w ∈ sub124 en e, Real.log (Fintype.card (A w))
  have hN: ∀ e, 0 ≤ N e := fun e => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  let k:E → ℕ := fun e => ⌈len e*N e/ρ⌉₊
  have hcode := logIdInt A en E k (fun e => ⌈Real.exp (ρ/len e)⌉₊) (fun w => (h w).imp_right And.left)
    fun e => cardLeExp4 A _ (by
      have h1:len e*N e/ρ ≤ k e := Nat.le_ceil _
      rw [div_le_iff₀ hρ] at h1
      rw [← mul_div_assoc, le_div_iff₀' (hlen e e.2)]
      exact h1)
  have hsum: ∑ e:E, len e*N e ≤ ∑ w, l w*Real.log (Fintype.card (A w)) := by
    refine le_trans (sum_le_sum fun e _ => ?_)
      (sumBd59 en E fun w => mul_nonneg (hl w) (Real.log_natCast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    obtain ⟨-, hNeA, hwe⟩ := mem_filter.1 hw
    exact hwe ▸ ((h w).resolve_left hNeA).2
  have hk:(∑ e, k e:ℝ) ≤ m := by
    have h1:(∑ e, k e:ℝ) ≤ ∑ e:E, (len e*N e/ρ+1) := sum_le_sum fun e _ =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (hlen e e.2).le (hN e)) hρ.le)).le
    rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_coe, nsmul_one] at h1
    refine h1.trans (le_of_mul_le_mul_left ?_ hρ)
    rw [mul_add, mul_div_cancel₀ _ hρ.ne']
    linarith
  have htermA: ∀ e:E, MaxH (eqTens {e.1.1, e.1.2}) (expLen E len ρ) :=
    MaxH.sub44 (W := fun (e:E) (_:Λ) => Fin ⌈Real.exp (ρ/len e)⌉₊) fun e => eqTens {e.1.1, e.1.2}
  refine (hcode.trans (MaxH.intA fun i => htermA i.1)).trans (intAux11 _ (expEqOne ⟨e₀, he₀⟩ t₀) ?_)
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact_mod_cast hk
/-- 选取函数r控制J -/
theorem expBd48 [Nonempty Λ] {ι:Type} [Fintype ι] {W Y₁ Y₂:Λ → Type} [∀ v, Fintype (W v)]
    [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] (B:ι → (∀ v, W v) → ℚ) (T₁:(∀ v, Y₁ v) → ℚ)
    (T₂:(∀ v, Y₂ v) → ℚ) (h₁:Integral T₁ ∧ T₁ ≠ 0) (h₂:Integral T₂ ∧ T₂ ≠ 0) (a c:ι → ℕ)
    (h: ∀ i (F:TensVal Λ), F.val (labT (B i) id) ≤ a i*F.val (labT T₁ id)+c i*F.val (labT T₂ id))
    {η:ℝ} (hη:0 < η): ∃ r:ℝ, ∀ᶠ j:ℕ in atTop, ∀ (ω:Fin j → ι) (α β:ℕ), ∑ i, a (ω i) ≤ α →
      ∑ i, c (ω i) ≤ β → ∃ (J:ℕ) (R:Fin J → (∀ v, Fin j → W v) → ℚ), (J:ℝ) ≤ Real.exp (η*j) ∧
        intA (X := fun _ => W) (fun i => B (ω i)) = ∑ t, R t ∧ ∀ t,
          MaxCondL (Real.exp (r*(j+α+β))) (R t) (tensKron (tensPow α T₁) (tensPow β T₂)) ∧
          ∀ x, |(R t x:ℝ)| ≤ Real.exp (r*(j+α+β)) := by
  classical
  have existsCongr:0 < η/2 := half_pos hη
  have h0: ∀ i, tensKron (tensPow (a i) T₁) (tensPow (c i) T₂) ≠ 0 := fun i => valNeZero9 (valNeZero8 h₁.2 _) (valNeZero8 h₂.2 _)
  have hpowA: ∀ i, ∃ K H:ℝ, 0 < K ∧ 1 ≤ H ∧ ∀ n:ℕ, Protected2 (K*Real.exp (η/2*n)) (H^n) (tensPow n (B i))
      (tensPow n (tensKron (tensPow (a i) T₁) (tensPow (c i) T₂))) := fun i => by
    have hSpanGtWithLp := RatTens.expBd12 (S := B i) (h0 i) (fun F => by
      rw [F.mul _ _ _ (valNeZero8 h₁.2 _) (valNeZero8 h₂.2 _), F.pow, F.pow]
      exact h i F) existsCongr
    obtain ⟨m, hm, J, hJA, hres⟩ := ((eventually_gt_atTop 0).and hSpanGtWithLp).exists
    exact Protected2.valEqPow (h0 i) existsCongr.le hm hJA hres
  choose K H hK hH hpowA using hpowA
  have hH0: ∀ i, 0 ≤ H i := fun i => zero_le_one.trans (hH i)
  have hHAux:0 ≤ ∑ i, H i := sum_nonneg fun i _ => hH0 i
  have hl₁ := valNonneg35 T₁
  have hl₂ := valNonneg35 T₂
  refine ⟨∑ i, H i+expLeY T₁+expLeY T₂, ?_⟩
  have exp151:Tendsto (fun j:ℕ => Real.exp (η/2*j)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop existsCongr)
  filter_upwards [exp151.eventually_ge_atTop (∏ i, K i)] with j hj ω α β hα hβ
  refine (Protected2.expInt h₁ h₂ (H := ∑ i, H i) (fun i n => (hpowA i n).mono le_rfl
    (pow_le_pow_left₀ (hH0 i) (single_le_sum (fun i _ => hH0 i) (mem_univ i)) n)) ω hα hβ).mono ?_ ?_
  · refine (mul_le_mul_of_nonneg_right hj (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  · refine (mul_le_mul_of_nonneg_right (powLeExp2 hHAux j) (by positivity)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hj0:(0:ℝ) ≤ j := j.cast_nonneg
    have hα0:(0:ℝ) ≤ α := α.cast_nonneg
    have filter54:(0:ℝ) ≤ β := β.cast_nonneg
    nlinarith [mul_nonneg hHAux hα0, mul_nonneg hHAux filter54, mul_nonneg hl₁ hj0, mul_nonneg hl₁ filter54, mul_nonneg hl₂ hj0,
      mul_nonneg hl₂ hα0]
end APF
end

/- P.M87408 -/
section
open Finset Filter Topology
namespace APF
namespace IntPushTh
section
variable {V:Type} {X X' Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  [∀ v, Fintype (Y v)] {S:(∀ v, X v) → ℚ} {S':(∀ v, X' v) → ℚ} {T:(∀ v, Y v) → ℚ} {θ acc J H:ℝ}
omit [(v : V) → Fintype (X v)] in
/-- 改写得CardAcc θ acc J H S T -/
theorem acc4 (h:CardAcc θ acc J H S' T) (g: ∀ v, X v → X' v) (hg: ∀ x, S x = S' fun v => g v (x v)) :
    CardAcc θ acc J H S T := by
  obtain ⟨ι, _, R, c, Z, hJA, hR, hx⟩ := h
  refine ⟨ι, inferInstance, fun i x => R i fun v => g v (x v), c, fun x => Z fun v => g v (x v), hJA,
    fun i => ⟨(MaxH.sub' g fun _ => rfl).leOneLeRightZeroLeOne (hR i).1, fun x => (hR i).2 _⟩, fun x => ?_⟩
  rw [hg]
  exact hx _
/-- 要求存在n满足有界条件 -/
def AccH (J H:ℝ) (P:(∀ v, X v) → ℚ) (T:(∀ v, Y v) → ℚ):Prop :=
  ∃ (n:ℕ) (R:Fin n → (∀ v, X v) → ℚ), (n:ℝ) ≤ J ∧ P = ∑ t, R t ∧
    ∀ t, MaxCondL H (R t) T ∧ ∀ x, |(R t x:ℝ)| ≤ H
omit [∀ v, Fintype (X v)] in
/-- 用h推出CardAcc -/
theorem acc3 {κ:Type} (s:Finset κ) (P:κ → (∀ v, X v) → ℚ) (hP: ∀ τ ∈ s, AccH J H (P τ) T)
    (θ₁:ℝ) (Z:(∀ v, X v) → ℤ) (h: ∀ x, |θ*S x-θ₁ * ∑ τ ∈ s, (P τ x:ℝ)-Z x| ≤ acc) :
    CardAcc θ acc (#s*J) H S T := by
  choose n R hn hsum hR using fun τ:s => hP τ τ.2
  refine ⟨Σ τ:s, Fin (n τ), inferInstance, fun i => R i.1 i.2, fun _ => θ₁, Z, ?_, fun i => hR i.1 i.2,
    fun x => ?_⟩
  · have: ∑ τ:s, (n τ:ℝ) ≤ ∑ sumLeSum:s, J := sum_le_sum fun τ _ => hn τ
    simpa using this
  · have: ∑ i:Σ τ:s, Fin (n τ), θ₁*(R i.1 i.2 x:ℝ) = θ₁ * ∑ τ ∈ s, (P τ x:ℝ) := by
      rw [← mul_sum, Fintype.sum_sigma, ← sum_coe_sort s]
      congr 1
      refine sum_congr rfl fun τ _ => ?_
      rw [hsum τ, Finset.sum_apply]
      push_cast
      rfl
    rw [this]
    exact h x
omit [(v : V) → Fintype (X v)] in
/-- 化简得MemExp MemMaxMax.memUniv S T -/
theorem memUniv3 [Nonempty V] (hT:Integral T)
    (h: ∀ η:ℝ, 0 < η → ∀ C:ℝ, 1 ≤ C → ∀ᶠ n:ℕ in atTop, ∀ θ:ℝ,
      CardAcc θ (Real.exp (-C*n)) (Real.exp (η*n)) (Real.exp (Real.exp (η*n))) (tensPow n S) (tensPow n T)) :
    MemExp MemMaxMax.memUniv S T := by
  refine MemExp.algMap20 hT fun η hη => ?_
  choose n₀ hn₀ using fun (C:ℝ) (hC:1 ≤ C) => eventually_atTop.1 (h η hη C hC)
  refine ⟨fun C => if hC:1 ≤ C then n₀ C hC else 0, trivial, fun C hC n hn => hn₀ C hC n ?_⟩
  simpa [hC] using hn
end
/-- 选取函数r满足AccH -/
theorem sumLeExp {Λ:Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {ι:Type} [Fintype ι]
    {W Y₁ Y₂:Λ → Type} [∀ v, Fintype (W v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    (B:ι → (∀ v, W v) → ℚ) (T₁:(∀ v, Y₁ v) → ℚ) (T₂:(∀ v, Y₂ v) → ℚ) (h₁:Integral T₁ ∧ T₁ ≠ 0)
    (h₂:Integral T₂ ∧ T₂ ≠ 0) (a c:ι → ℝ) (ha: ∀ i, 0 ≤ a i) (hc: ∀ i, 0 ≤ c i)
    (h: ∀ i (F:TensVal Λ), F.val (labT (B i) id) ≤ a i*F.val (labT T₁ id)+c i*F.val (labT T₂ id)) :
    ∃ r:ℝ, ∀ᶠ j:ℕ in atTop, ∀ (ω:Fin j → ι) (α β:ℕ), ∑ i, a (ω i)+j ≤ α → ∑ i, c (ω i)+j ≤ β →
      AccH (Real.exp j) (Real.exp (r*(j+α+β))) (intA (X := fun _ => W) fun i => B (ω i))
        (tensKron (tensPow α T₁) (tensPow β T₂)) := by
  have round: ∀ (e:ι → ℝ), (∀ i, 0 ≤ e i) → ∀ {j:ℕ} (ω:Fin j → ι) (γ:ℕ), ∑ i, e (ω i)+j ≤ γ →
      ∑ i, ⌈e (ω i)⌉₊ ≤ γ := by
    intro e he j ω γ hγ
    have: ∑ i, (⌈e (ω i)⌉₊ : ℝ) ≤ ∑ i, (e (ω i)+1) :=
      sum_le_sum fun i _ => (Nat.ceil_lt_add_one (he _)).le
    rw [sum_add_distrib] at this
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.trans hγ
  obtain ⟨r, hr⟩ := expBd48 B T₁ T₂ h₁ h₂ (fun i => ⌈a i⌉₊) (fun i => ⌈c i⌉₊)
    (fun i F => (h i F).trans (add_le_add
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (F.valNonneg3 _))
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (F.valNonneg3 _)))) one_pos
  refine ⟨r, hr.mono fun j hj ω α β hα hβ => ?_⟩
  obtain ⟨J, R, hJA, hR⟩ := hj ω α β (round a ha ω α hα) (round c hc ω β hβ)
  exact ⟨J, R, by simpa using hJA, hR⟩
/-- 选取函数μ控制μ i -/
theorem sumEqM2 {ι:Type} [Fintype ι] (τ:ι → ℕ) {M:ℕ} (h:M ≤ ∑ i, τ i) :
    ∃ μ:ι → ℕ, (∀ i, μ i ≤ τ i) ∧ ∑ i, μ i = M := by
  classical
  induction M with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ M ih =>
    obtain ⟨μ, hμ, hM⟩ := ih (by omega)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := univ) (f := μ) (g := τ) (by omega)
    refine ⟨μ+Pi.single i 1, fun i' => ?_, by simp [sum_add_distrib, hM]⟩
    by_cases hi':i' = i
    · subst hi'
      simpa using hi
    · simpa [hi'] using hμ i'
/-- 最终满足积条件 -/
theorem mulLeExp6 (c:ℝ) {η:ℝ} (hη:0 < η): ∀ᶠ n:ℕ in atTop, c*n ≤ Real.exp (η*n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*c/η^2)] with n hn
  have h0:(0:ℝ) ≤ n := n.cast_nonneg
  have h1:2*c ≤ n*η^2 := (div_le_iff₀ (by positivity)).1 hn
  have h2 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le h0)
  nlinarith [mul_le_mul_of_nonneg_right h1 h0, mul_nonneg hη.le h0]
/-- 选取k控制对数 -/
theorem logStrictBd (G:ℝ) (ϱ:ℕ) {η:ℝ} (hη:0 < η) :
    ∃ k:ℕ, 2 ≤ k ∧ G*Real.log (k*ϱ+1)+1 ≤ η*k := by
  have hG:0 < |G| + 1 := by positivity
  have hδ:0 < η/(2*(|G| + 1)) := by positivity
  obtain ⟨k, h2, hexpAux, honeA⟩ := ((eventually_ge_atTop 2).and ((mulLeExp6 (ϱ+1) hδ).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/η)))).exists
  refine ⟨k, h2, ?_⟩
  have hk:(1:ℝ) ≤ k := by exact_mod_cast one_le_two.trans h2
  have hpos:(0:ℝ) ≤ k*ϱ := by positivity
  have diffExp:Real.log (k*ϱ+1) ≤ η/(2*(|G| + 1))*k :=
    (Real.log_le_iff_le_exp (by positivity)).2 (le_trans (by nlinarith) hexpAux)
  have h0:0 ≤ Real.log (k*ϱ+1) := Real.log_nonneg (by linarith)
  have h3:(|G| + 1)*Real.log (k*ϱ+1) ≤ η*k/2 :=
    (mul_le_mul_of_nonneg_left diffExp hG.le).trans_eq (by field_simp)
  have h4:2 ≤ k*η := (div_le_iff₀ hη).1 honeA
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self G) h0]
end IntPushTh
end APF
end

/- P.M19850 -/
section
open Finset Filter Topology
namespace APF
open AccPow
namespace Liouville
variable {Λ:Type} [Fintype Λ] [DecidableEq Λ] {E:Finset (Λ × Λ)} {len:Λ × Λ → ℝ}
  {ι:Type} [Fintype ι] [DecidableEq ι] {A:ι → Λ → Type} [∀ i p, Fintype (A i p)]
/-- 通过Σ构造ExpLenCarrier -/
abbrev ExpLenCarrier (E:Finset (Λ × Λ)) (len:Λ × Λ → ℝ) (ρ:ℝ):Type :=
  Σ e:E, Fin ⌈Real.exp (ρ/len e)⌉₊
/-- 由sumSm构造len10 -/
noncomputable def len10 (E:Finset (Λ × Λ)) (len:Λ × Λ → ℝ) (ℓ: ∀ i, (∀ p, A i p) → ℚ) (a:ℕ) (ρ:ι → ℝ) :
    (∀ p, Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i)) → ℚ :=
  sumSm (X := fun i p => (Fin a → A i p) × ExpLenCarrier E len (ρ i)) fun i => tensKron (tensPow a (ℓ i)) (expLen E len (ρ i))
variable {ℓ: ∀ i, (∀ p, A i p) → ℚ} {a:ℕ} {ρ:ι → ℝ}
omit [(i : ι) → (p : Λ) → Fintype (A i p)] in
/-- 推出Integral (len10 E len ℓ a ρ) -/
theorem intgLen (h: ∀ i, Integral (ℓ i)):Integral (len10 E len ℓ a ρ) :=
  Integral.sumSm fun i => ((h i).rkEqSm a).kronMapEqTr intLen
/-- 张量赋值中len10非零 -/
theorem lenNeZero [Nonempty Λ] (hE:E.Nonempty) {i:ι} (h:ℓ i ≠ 0):len10 E len ℓ a ρ ≠ 0 :=
  (MaxH.sub44 _ i).rkBd.lamNeZero (valNeZero9 (valNeZero8 h a) (expNeZero hE))
/-- 分类时用指数控制绝对值 -/
theorem lenLeExp [Nonempty Λ] (z): |(len10 E len ℓ a ρ z:ℝ)| ≤ Real.exp ((∑ i, expLeY (ℓ i))*a) := by
  by_cases hz:len10 E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]
    exact (Real.exp_pos _).le
  obtain ⟨i, x, rfl⟩ := exSumApply hz
  rw [len10, sumApplyGt, tensKron, Rat.cast_mul, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (expLeOne _)).trans ?_
  refine ((singleLeAbsNonnegLe _ _).trans (expBd37 a (ℓ i))).trans ?_
  gcongr
  exact single_le_sum (f := fun i => expLeY (ℓ i)) (fun i _ => valNonneg35 _) (mem_univ i)
omit [DecidableEq ι] in
omit [Fintype Λ] [DecidableEq Λ] in
/-- 用和控制对数 -/
theorem lenLeCard {l₀ Γ:ℝ} (hl₀:0 < l₀) (hlen: ∀ e ∈ E, l₀ ≤ len e) (hΓ:0 ≤ Γ)
    (hρ: ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p:Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i))) ≤
      Fintype.card ι+((∑ i, (Fintype.card (A i p):ℝ))*a+(Real.log #E+Γ/l₀+1)) := by
  set c:ℝ := ∑ i, (Fintype.card (A i p):ℝ)
  have hc:0 ≤ c := by positivity
  have hE:0 ≤ Real.log #E := Real.log_natCast_nonneg _
  have htermA: ∀ i, (Fintype.card ((Fin a → A i p) × ExpLenCarrier E len (ρ i)):ℝ) ≤
      Real.exp (c*a+(Real.log #E+Γ/l₀+1)) := fun i => by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Real.exp_add]
    refine mul_le_mul ((powLeExp2 (Nat.cast_nonneg _) a).trans ?_) ((Real.le_exp_log _).trans ?_)
      (by positivity) (by positivity)
    · gcongr
      exact single_le_sum (f := fun i => (Fintype.card (A i p):ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_univ i)
    · refine Real.exp_le_exp.2 ((logBd165 (hρ i).1 hl₀ hlen).trans ?_)
      gcongr
      exact (hρ i).2
  have hallAux:(Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i)):ℝ) ≤
      Real.exp (Fintype.card ι+(c*a+(Real.log #E+Γ/l₀+1))) := by
    rw [Fintype.card_sigma, Nat.cast_sum, Real.exp_add]
    refine (sum_le_card_nsmul _ _ _ fun i _ => htermA i).trans ?_
    rw [card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (expBd9 _) (Real.exp_pos _).le
  rcases (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i))).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 h0)).2 hallAux
/-- 用基数控制F.val -/
theorem polyLen (F:TensVal Λ) {L Γ:ℝ} (hL:0 ≤ L) (hΓ:0 ≤ Γ)
    (hE: ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ: ∀ i, 0 ≤ ρ i ∧ a*F.val (labT (ℓ i) id)+ρ i ≤ Γ) :
    F.val (labT (len10 E len ℓ a ρ) id) ≤
      Γ+(L+F.g (id:Λ → Λ)*Real.log #E+F.g (id:Λ → Λ)*Real.log (Fintype.card ι)) := by
  have h0:0 ≤ F.g (id:Λ → Λ)*Real.log #E := mul_nonneg (F.valNonneg17 _) (Real.log_natCast_nonneg _)
  refine (F.logBd24 _ id (s := Γ+L+F.g (id:Λ → Λ)*Real.log #E) (by positivity) fun i => ?_).trans_eq
    (by ring)
  have h1 := F.mulLeMax (tensPow a (ℓ i)) (expLen E len (ρ i)) id
  rw [F.pow] at h1
  linarith [F.polyExpLen (hρ i).1 hL hE, (hρ i).2]
/-- 用f.val控制和 -/
theorem polyBd37 (f:TensVal Λ) (hE:E.Nonempty) {i:ι} (h:ℓ i ≠ 0) :
    a*f.val (labT (ℓ i) id)+f.val (labT (expLen E len (ρ i)) id) ≤ f.val (labT (len10 E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ _ (valNeZero8 h a) (expNeZero hE)]
  exact f.isEmptyBdLe (W := fun i p => (Fin a → A i p) × ExpLenCarrier E len (ρ i))
    (fun i => tensKron (tensPow a (ℓ i)) (expLen E len (ρ i))) id i
/-- 选取c控制0 -/
theorem polyBd16 [Nonempty Λ] (F:TensVal Λ) (hE:E.Nonempty) (hlen: ∀ e ∈ E, 0 < len e)
    (hF: ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ: ∀ i, Integral (ℓ i)) {i₀:ι} (h₀:ℓ i₀ ≠ 0) :
    ∃ c:ℝ, 0 ≤ c ∧ ∀ (a:ℕ) (Γ:ℝ), (∀ i, a*F.val (labT (ℓ i) id) ≤ Γ) →
      ∃ (Y:Λ → Type) (_: ∀ p, Fintype (Y p)) (b:(∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c*(Γ+a+1) ∧ (∀ z, |(b z:ℝ)| ≤ Real.exp (c*(Γ+a+1))) ∧
        F.val (labT b id) ≤ Γ+c ∧ ∀ f:TensVal Λ, ∃ s:ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s*len e) ∧
          ∀ i, ℓ i ≠ 0 → a*f.val (labT (ℓ i) id)+(Γ-a*F.val (labT (ℓ i) id))*s ≤ f.val (labT b id) := by
  obtain ⟨e₀, he₀, hminAux⟩ := exists_min_image E len hE
  have hl₀ := hlen e₀ he₀
  have hL:0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hLog20:0 ≤ Real.log #E := Real.log_natCast_nonneg _
  set c₀ := ∑ e ∈ E, len e+F.g (id:Λ → Λ)*Real.log #E+F.g (id:Λ → Λ)*Real.log (Fintype.card ι)
  set c₁ := ∑ i, expLeY (ℓ i)
  set c₂:ℝ := ∑ p, ∑ i, (Fintype.card (A i p):ℝ)
  set c₃:ℝ := Fintype.card Λ/len e₀
  set c₄:ℝ := Fintype.card Λ*(Fintype.card ι+Real.log #E+1)
  have hc₀:0 ≤ c₀ := by
    have := F.valNonneg17 (id:Λ → Λ)
    have := Real.log_natCast_nonneg (Fintype.card ι)
    positivity
  have hc₁:0 ≤ c₁ := sum_nonneg fun _ _ => valNonneg35 _
  have hc₂:0 ≤ c₂ := by positivity
  have hc₃:0 ≤ c₃ := by positivity
  have hc₄:0 ≤ c₄ := by positivity
  refine ⟨c₀+c₁+c₂+c₃+c₄, by positivity, fun a Γ hΓ => ?_⟩
  have hF0: ∀ i, 0 ≤ a*F.val (labT (ℓ i) id) := fun i => mul_nonneg a.cast_nonneg (F.valNonneg3 _)
  have hValueNonneg_44:0 ≤ Γ := (hF0 i₀).trans (hΓ i₀)
  have ha:(0:ℝ) ≤ a := a.cast_nonneg
  refine ⟨_, inferInstance, len10 E len ℓ a fun i => Γ-a*F.val (labT (ℓ i) id), intgLen hℓ,
    lenNeZero hE h₀, ?_, fun z => (lenLeExp z).trans (Real.exp_le_exp.2 ?_), ?_, fun f => ?_⟩
  · refine (sum_le_sum fun p _ => lenLeCard hl₀ hminAux hValueNonneg_44
      (fun i => ⟨sub_nonneg.2 (hΓ i), sub_le_self _ (hF0 i)⟩) p).trans ?_
    have: ∑ p:Λ, ((Fintype.card ι:ℝ)+((∑ i, (Fintype.card (A i p):ℝ))*a +
        (Real.log #E+Γ/len e₀+1))) = c₂*a+c₃*Γ+c₄ := by
      simp only [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul, c₂, c₃, c₄]
      ring
    rw [this]
    have:0 ≤ (c₀+c₁)*(Γ+a+1)+c₂*(Γ+1)+c₃*(a+1)+c₄*(Γ+a) := by positivity
    linarith
  · have:0 ≤ (c₀+c₂+c₃+c₄)*(Γ+a+1)+c₁*(Γ+1) := by positivity
    linarith
  · refine (polyLen F hL hValueNonneg_44 (fun e he => ⟨hlen e he, ?_, hF e he⟩)
      fun i => ⟨sub_nonneg.2 (hΓ i), by linarith⟩).trans (by linarith)
    exact single_le_sum (fun e he => (hlen e he).le) he
  · obtain ⟨s, hs, hd, hg⟩ := f.genEqMap hlen
    refine ⟨s, hs, hd, fun i hi => (add_le_add le_rfl (hg _ (sub_nonneg.2 (hΓ i)))).trans ?_⟩
    exact polyBd37 (ρ := fun i => Γ-a*F.val (labT (ℓ i) id)) f hE hi
end Liouville
end APF
end

/- P.M22308 -/
section
open Finset
namespace APF.ForTranscendental.ProdType
variable {Q X A B:Type}
/-- 按条件分段定义mvPLeCard -/
def mvPLeCard [DecidableEq Q] (a b c d:Fin 4) (x:Fin 4 → Q):ℚ := if x a = x b ∧ x c = x d then 1 else 0
/-- 逐分支定义topBd3 -/
def topBd3 [DecidableEq Q]:Bool → (Fin 4 → Q) → ℚ
  | true => mvPLeCard 0 1 2 3
  | false => mvPLeCard 0 3 1 2
section
variable [Fintype Q] [DecidableEq Q]
omit [Fintype Q] in
/-- 构造Integral所需见证 -/
theorem intAux25 (a b c d:Fin 4):Integral (mvPLeCard (Q := Q) a b c d) := fun x => by
  unfold mvPLeCard
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
/-- 分类，将F.val化为积 -/
theorem poly67 [Nonempty Q] (F:TensVal (Fin 4)) {a b c d:Fin 4} (r:Fin 4 → Bool)
    (hr:r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (labT (mvPLeCard (Q := Q) a b c d) id) = (F.d a b+F.d c d)*Real.log (Fintype.card Q) := by
  have h:ProtectedH (mvPLeCard (Q := Q) a b c d) (tensKron (eqTens (A := Q) {a, b}) (eqTens (A := Q) {c, d})) := by
    have hu: ∀ (u v:Fin 4) (x:Fin 4 → Q), eqTens {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h:x u = x v <;> simp [eqTens, h]
    refine ⟨MaxH.sub' (fun _ x => (x, x)) fun x => ?_, MaxH.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [mvPLeCard, tensKron, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (neIffArbitrary _) (neIffArbitrary _), F.logCard4, F.logCard4, add_mul]
  rfl
/-- 用intAux25推出MemExp -/
theorem topNeIff [Nonempty Q] {O:MemMaxMax} (h: ¬ Max2 O) :
    MemExp O (mvPLeCard (Q := Q) 0 2 1 3) (sumSm (topBd3 (Q := Q))) := by
  have hNeA:topBd3 (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [topBd3, mvPLeCard]⟩
  refine MemExp.expBd12 (Integral.sumSm fun i => by cases i <;> exact intAux25 _ _ _ _)
    ((MaxH.sub44 _ true).rkBd.lamNeZero hNeA) fun F hF => ?_
  have h4:F.d 0 2+F.d 1 3 ≤ max (F.d 0 1+F.d 2 3) (F.d 0 3+F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have diffExp := Real.log_natCast_nonneg (Fintype.card Q)
  rw [poly67 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.isEmptyBdLe _ id true)
    rw [topBd3, poly67 F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.isEmptyBdLe _ id false)
    rw [topBd3, poly67 F ![true, false, false, true] (by decide)]
    gcongr
end
/-- 逐项传递ι条件 -/
theorem intGt2 {V ι:Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X:V → Type}
    [∀ v, Fintype (X v)] {W:ι → V → Type} [∀ i v, Fintype (W i v)] {l:ℕ}
    (A: ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T: ∀ i, (∀ v, W i v) → ℚ) :
    applyMaps A (tensPow l (sumSm T)) =
      ∑ ω:Fin l → ι, applyMaps (fun v x y => A v x fun k => ⟨ω k, y k⟩) (intA fun k => T (ω k)) := by
  have h:tensPow l (sumSm T) = ∑ ω:Fin l → ι, intA fun k => sigma3 T (ω k) := funext fun z => by
    simp only [tensPow, intA, sum60, Finset.sum_apply, Fintype.prod_sum]
  rw [h, sum29]
  refine sum_congr rfl fun ω _ => ?_
  rw [sumIdGt (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [intA, diteEqLeftGt]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => rangeMem3 (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩
/-- 用积定义ring -/
def ring [DecidableEq A] [DecidableEq B] (z:Fin 4 → A × B):ℚ :=
  mvPLeCard 0 1 2 3 (fun v => (z v).1)*mvPLeCard 0 3 1 2 fun v => (z v).2
/-- 逐点，把card7化为signType2 -/
theorem sumFour [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T:Fin 4 → X → A × B → SignType)
    (x:Fin 4 → X):card7 (X := fun _ => X) T ring x = signType2 (fun v x i k => T v x (i, k)) x := by
  rw [card7, sum57 _ _ x
    (fun w:A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [signType2, Fintype.sum_prod_type, Fin.prod_univ_four, ring, mvPLeCard]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, mvPLeCard, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]
variable [Fintype Q] [DecidableEq Q] {l L:ℕ}
omit [Fintype Q] in
/-- 环化简，把intA化为ring -/
theorem intAux21 (ω:Fin l → Bool) (z:Fin 4 → Fin l → Q) :
    intA (X := fun _ _ => Q) (fun k => topBd3 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h: ∀ {K:Type} [Fintype K] [DecidableEq K] (a b c d:Fin 4) (y:Fin 4 → K → Q),
      mvPLeCard a b c d y = ∏ k, mvPLeCard a b c d fun v => y v k := fun a b c d y => by
    simp only [mvPLeCard, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [intA, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl
/-- 选取f满足SignType2 -/
theorem exIntTopBd (hQ:Fintype.card Q = 2^L) (ω:Fin l → Bool)
    (T:Fin 4 → X → (Fin l → Q) → SignType): ∃ f, SignType2 (L*l) f ∧ ∀ x,
      card7 (X := fun _ => X) T (intA (X := fun _ _ => Q) fun k => topBd3 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨signType2 fun v x i k => T v x (e.symm (i, k)), embCardLe3 _
    (p := L*Fintype.card {k // ω k = true}) (q := L*Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← sumFour fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [intAux21, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl
/-- 用sum_congr推出CardAcc2 -/
theorem topAcc (hQ:Fintype.card Q = 2^L) {θ acc:ℝ} {J:ℕ}
    (h:SignCard θ acc J (tensPow l (mvPLeCard (Q := Q) 0 2 1 3)) (tensPow l (sumSm (topBd3 (Q := Q))))) :
    CardAcc2 (Fin l → Q) (L*l) (J*2^l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf hvalAux using fun (j:Fin J) (ω:Fin l → Bool) =>
    exIntTopBd hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc:tensPow l (mvPLeCard (Q := Q) 0 2 1 3) x = mvPGtBit x := by
    simp only [tensPow, mvPLeCard, mvPGtBit, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs: ∀ j, card7 (T j) (tensPow l (sumSm (topBd3 (Q := Q)))) x = ∑ ω, (f j ω x:ℚ) := fun j => by
    rw [card7, intGt2, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => hvalAux j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x
end APF.ForTranscendental.ProdType
end

/- P.M04763 -/
section
open Finset Filter Topology
namespace APF
namespace GridNetworks
/-- 用向量定义load2 -/
def load2:Fin 4 → curveSubm := ![(0, false), (1, false), (0, true), (1, true)]
/-- 由load2构造loadA -/
def loadA (i:Fin 4) (b:Bool):curveSubm := load2 (DCB.resultantIffRoots i b)
open AddLeMulLe in
/-- 整数运算验证MatIsSymmCases -/
private theorem finCases6 {g:ℕ} (s:DenseD g) (i:Fin 4) :
    MatIsSymmCases (toFunInvFun (succSucc s (loadA i false))) (toFunInvFun (succSucc s (loadA i true))) ∨
      MatIsSymmCases (toFunInvFun (succSucc s (loadA i true))) (toFunInvFun (succSucc s (loadA i false))) := by
  fin_cases i <;> simp [MatIsSymmCases, toFunInvFun, succSucc, loadA, load2, DCB.resultantIffRoots] <;> omega
/-- 选取Λ满足有界条件 -/
theorem loadBd (κ:ℕ): ∃ (Λ:Type) (_:Fintype Λ) (_:DecidableEq Λ) (pos:Λ → EuPl)
    (hm:mvMat κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4*κ+8) ∧
    ∀ h:ℕ, 0 < h → ∀ load:DenseD (κ*h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π:MesProd (κ*h) → Λ,
      ∑ s, ∑ i, load s i*dist (pos (π (succSucc s (loadA i false)))) (pos (π (succSucc s (loadA i true)))) ≤
        √2/(2*h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (lastA e))) (pos (hm (exTop e))) ≤ 3 := by
  refine ⟨AddLeMulLe.framePre κ, inferInstance, inferInstance, fun p => AddLeMulLe.surjIffVal p, fun e => ⟨_, AddLeMulLe.framePreMem e⟩,
    AddLeMulLe.inj44.comp Subtype.val_injective, AddLeMulLe.dist46, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [AddLeMulLe.distLeMul40 p.2 q.2]
  · obtain ⟨t, ht, hbest⟩ := AddLeMulLe.logBd8 hh
      (fun w:DenseD (κ*h) × Fin 4 => AddLeMulLe.toFunInvFun (succSucc w.1 (loadA w.2 false)))
      (fun w => AddLeMulLe.toFunInvFun (succSucc w.1 (loadA w.2 true))) (fun w => finCases6 w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, AddLeMulLe.boxPre ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using hbest
    · linarith [AddLeMulLe.distLeOne2 ht e]
end GridNetworks
end APF
end

/- P.M17755 -/
section
open Finset Filter
namespace APF
namespace GridNetworks
/-- 由sum_equiv推得sum155 -/
theorem sum155 {M:Type} [AddCommMonoid M] {A:Fin 4 → Type} [∀ i, Fintype (A i)]
    (f:A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y: ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e:(∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl
variable {u:ℕ}
/-- 用求和定义table11 -/
def table11 (t:DyadicTable u) (z:curveSubm → Fin (2^u)):ℤ :=
  ∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (t.table 0 (z (load2 0)) hAbel signType_10:ℤ)*(t.table 1 (z (load2 1)) hAbel signType_9:ℤ) *
    (t.table 2 (z (load2 2)) i₂₃ signType_9:ℤ)*(t.table 3 (z (load2 3)) i₂₃ signType_10:ℤ)
/-- 将t.contract化为商 -/
theorem valEqTable (t:DyadicTable u) (z:curveSubm → Fin (2^u)) :
    t.contract (fun v => z (load2 v)) = table11 t z/2^t.h := by
  simp [DyadicTable.contract, table11]
/-- 用2^(2*u)控制绝对值 -/
theorem tableLePow (t:DyadicTable u) (z:curveSubm → Fin (2^u)): |(table11 t z:ℝ)| ≤ 2^(2*u) := by
  have hs: ∀ s:SignType, |(s:ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum: ∀ {n:ℕ} {f:Fin n → ℝ} {b:ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n*b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [table11, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1*1*1*1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have:u-t.p = d := by omega
    rw [this, show 2*u = t.p+t.p+d+d by omega]
    push_cast
    ring
/-- 按定义验证MaxH -/
theorem tableGt (t:DyadicTable u):MaxH (fun z => (table11 t z:ℚ))
    (logE loadA fun i => Fin (2 ^ ![t.p, t.p, u-t.p, u-t.p] i)) := by
  refine MaxH.logE11 load2 (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [table11, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (sum155 (A := fun i => Fin (2 ^ ![t.p, t.p, u-t.p, u-t.p] i)) _).symm
/-- 按定义求cutCoord的值 -/
theorem cutInteriorCoord (z:curveSubm → Fin (2^u)):cutCoord _ z = oppositeIndicator u fun v => z (load2 v) := by
  rw [cutCoord, oppositeIndicator, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [load2, Fin.forall_fin_two, eq_comm]) rfl rfl
/-- 用2^(4*u)*b控制和式 -/
theorem sumLeCard13 {T:(curveSubm → Fin (2^u)) → ℚ} {b:ℝ} (h: ∀ z, |(T z:ℝ)| ≤ b) :
    ∑ z, |(T z:ℝ)| ≤ 2^(4*u)*b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])
/-- 选取函数L满足ArH -/
theorem tableE {J C₀:ℕ} (hu:2 ≤ u) (hJA:(J:ℝ) ≤ 2^u)
    (h:HasDyadCycApprox u J (1/2) (1/2^((C₀+5)*u))) :
    ∃ (L:Fin 3 → (curveSubm → Fin (2^u)) → ℚ) (t:Fin J → DyadicTable u),
      L 0 = ∑ j, (2/2^(t j).h:ℚ) • (fun z => (table11 (t j) z:ℚ)) ∧
        ArH L (1/2^(C₀*u)) (2^(8*u)) := by
  obtain ⟨t, Z, hZImpl⟩ := h
  set D:(curveSubm → Fin (2^u)) → ℚ := ∑ j, (2/2^(t j).h:ℚ) • fun z => (table11 (t j) z:ℚ) with hD
  set Z':(curveSubm → Fin (2^u)) → ℚ := fun z => 2*Z fun v => z (load2 v) with hZ'
  have hDv: ∀ z, (D z:ℝ) = 2 * ∑ j, (t j).contract fun v => z (load2 v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, valEqTable, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4:(4:ℝ) ≤ 2^u := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^u := pow_le_pow_right₀ one_le_two hu
  have honeA: ∀ n:ℕ, (1:ℝ) ≤ 2^n := fun n => one_le_pow₀ one_le_two
  have hE: ∀ z, |((cutCoord (Fin (2^u))-D-Z' :) z:ℝ)| ≤ 2*(1/2^((C₀+5)*u)) := fun z => by
    have := hZImpl fun v => z (load2 v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, hDv, hZ', cutInteriorCoord]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have hDle: ∀ z, |(D z:ℝ)| ≤ 2*2^(3*u) := fun z => by
    have h1: ∀ j, |(t j).contract fun v => z (load2 v)| ≤ 2^(2*u) := fun j => by
      rw [valEqTable, abs_div, abs_of_pos (a := (2:ℝ)^_) (by positivity)]
      exact (div_le_self (abs_nonneg _) (honeA _)).trans (tableLePow _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [hDv, abs_mul, abs_two, show 3*u = u+2*u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have hZLePow: ∀ z, |(Z' z:ℝ)| ≤ 4*2^(3*u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (hDle z)
    have h3: |(cutCoord _ z:ℝ)| ≤ 1 := by
      unfold cutCoord
      split_ifs <;> simp
    have h5:(1:ℝ)/2^((C₀+5)*u) ≤ 1 := div_le_self zero_le_one (honeA _)
    have h6Aux:(4:ℝ) ≤ 2^(3*u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h8Aux:(2:ℝ)^(4*u)*(4*2^(3*u)) ≤ 2^(8*u) := by
    rw [show 8*u = 4*u+(u+3*u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, cutCoord _-D-Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (sumLeCard13 hE).trans ?_,
    div_le_self zero_le_one (honeA _), honeA _, (sumLeCard13 hDle).trans (le_trans (by gcongr; norm_num) h8Aux),
    (sumLeCard13 hZLePow).trans h8Aux⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀+5)*u = C₀*u+4*u+u by ring, pow_add, pow_add]
    field_simp
    linarith
end GridNetworks
end APF
end

/- P.M14297 -/
section
open Finset
namespace APF
namespace GridNetworks
variable {Y:Type} [Fintype Y] [DecidableEq Y]
/-- 用p刻画量化式 -/
theorem iffBool {p:curveSubm → Prop}:(∀ l, p l) ↔ p (load2 0) ∧ p (load2 1) ∧ p (load2 2) ∧ p (load2 3) := by
  simp only [load2, Prod.forall, Fin.forall_fin_two, Bool.forall_bool]
  tauto
/-- 验证幂满足LogH -/
theorem univCard5:LogH loadA (eqTens (A := Y) univ) fun i => Fintype.card Y ^ ![1, 1, 1, 0] i := by
  have h:MaxH (eqTens (A := Y) univ) (logE (fun i:Fin 3 => loadA i.castSucc) fun _ => Y) := by
    refine MaxH.sub' (fun _ a _ => a) fun z => ?_
    suffices h:(∀ l ∈ univ, ∀ l' ∈ univ, z l = z l') ↔
        ∀ i:Fin 3, z (loadA i.castSucc false) = z (loadA i.castSucc true) by
      simp only [eqTens, logE, h]
      congr
    refine ⟨fun h e => h _ (mem_univ _) _ (mem_univ _), fun h => ?_⟩
    have h0:z (load2 0) = z (load2 1) := h 0
    have h1:z (load2 2) = z (load2 3) := h 1
    have h2:z (load2 0) = z (load2 3) := h 2
    have h3: ∀ l, z l = z (load2 0) := iffBool.2 ⟨rfl, h0.symm, h1.trans h2.symm, h2.symm⟩
    exact fun l _ l' _ => (h3 l).trans (h3 l').symm
  refine h.trans (logGt2 Fin.castSucc fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le
/-- 验证幂满足LogH -/
theorem cardGt13 [Nonempty Y] {T:(curveSubm → Y) → ℚ} (hT:Integral T) :
    LogH loadA T fun i => Fintype.card Y ^ ![1, 1, 2, 0] i := by
  choose t ht using hT
  have h:MaxH T (logE (fun i:Fin 4 => loadA (![0, 1, 2, 2] i)) fun _ => Y) := by
    refine MaxH.logE11 load2 (fun v x y =>
      ![t fun l => if l.2 then (if l.1 = 0 then y 2 else y 3) else if l.1 = 0 then x else y 0,
        if y 0 = x then 1 else 0, if y 1 = x then 1 else 0, if y 2 = y 1 ∧ y 3 = x then 1 else 0] v)
      (fun v x y y' hy => ?_) fun z => ?_
    · fin_cases v
      · simp [hy 0 false rfl, hy 2 false rfl, hy 3 false rfl]
      · simp [hy 0 true rfl]
      · simp [hy 1 false rfl]
      · simp [hy 1 true rfl, hy 2 true rfl, hy 3 true rfl]
    · rw [Fintype.sum_eq_single ![z (load2 1), z (load2 2), z (load2 2), z (load2 3)], ht]
      · simp only [Fin.prod_univ_four]
        simp only [Matrix.cons_val, and_self, ite_true, Int.cast_one, mul_one]
        exact congrArg (fun w => (t w:ℚ)) (funext (iffBool.2 ⟨rfl, rfl, rfl, rfl⟩))
      · intro y hy
        by_contra h0
        simp only [Fin.prod_univ_four, Matrix.cons_val, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
          mul_zero, ite_eq_right_iff, Classical.not_imp] at h0
        obtain ⟨⟨h2, h3⟩, h1, h0, -⟩ := h0
        refine hy (funext fun i => ?_)
        fin_cases i
        exacts [h0, h1, h2.trans h1, h3]
  refine h.trans (logGt2 _ fun e => ?_)
  rw [prod_const, Fintype.card_fin]
  exact (congrArg _ (by revert e; decide)).le
end GridNetworks
end APF
end

/- P.M99455 -/
section
open Finset
namespace APF
namespace GridNetworks
variable {Q:Type} [Fintype Q] [DecidableEq Q] {J k:ℕ} (L:Fin 3 → (curveSubm → Q) → ℚ) (R:Fin J → (curveSubm → Q) → ℚ)
/-- 按条件分段定义zRange -/
def zRange (c:Fin 3) (o:Option (Fin J)):(curveSubm → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0
/-- 用绝对值和定义localNeZero -/
def localNeZero (τ:Fin 3 → ℕ) (ν:Fin k → Option (Fin J)) (z:curveSubm → Fin k → Q):ℚ :=
  ∑ ω:Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, zRange L R (ω i) (ν i) fun l => z l i else 0
/-- 用绝对值和定义piUniv3 -/
def piUniv3 (τ:Fin 3 → ℕ) (ν:Fin k → Option (Fin J)) (z:curveSubm → {i // ν i = none} → Q):ℚ :=
  ∑ ω:Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i:{i // ν i = none}, L (ω i) fun l => z l i else 0
variable {L R}
omit [Fintype Q] [DecidableEq Q] in
/-- 将expInt L k τ展开为求和 -/
theorem expEqSum (h:L 0 = ∑ j, R j) (τ:Fin 3 → ℕ):expInt L k τ = ∑ ν, localNeZero L R τ ν := by
  have hp: ∀ c z, L c z = ∑ o, zRange L R c o z := fun c z => by
    by_cases hc:c = 0 <;> simp [zRange, hc, h]
  funext z
  simp only [expInt, localNeZero, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp only [hp, prod_univ_sum, Fintype.piFinset_univ]
  · simp
omit [Fintype Q] [DecidableEq Q] in
/-- 证明localNeZero与数乘相容 -/
theorem pow139 (q:ℚ) (τ:Fin 3 → ℕ) (ν:Fin k → Option (Fin J)) :
    localNeZero (q • L) (q • R) τ ν = q^k • localNeZero L R τ ν := by
  have hp: ∀ c o z, zRange (q • L) (q • R) c o z = q*zRange L R c o z := fun c o z => by
    by_cases hc:c = 0 <;> cases o <;> simp [zRange, hc]
  funext z
  simp [localNeZero, hp, prod_mul_distrib, mul_sum]
omit [DecidableEq Q] in
/-- 逐项比较两侧和式 -/
theorem sumBd50 (τ:Fin 3 → ℕ): ∑ ν:Fin k → Option (Fin J), ∑ z, |(localNeZero L R τ ν z:ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(zRange L R c o z:ℝ)|)^k := by
  rw [Fintype.sum_pow]
  refine sum_le_sum fun ν _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [localNeZero, Rat.cast_sum]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.piComm _).sum_comp]
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · simp [abs_prod, Equiv.piComm, Function.swap]
  · simpa using prod_nonneg fun _ _ => abs_nonneg _
omit [Fintype Q] [DecidableEq Q] in
/-- 逐项，将localNeZero化为积 -/
theorem elim64 (τ:Fin 3 → ℕ) (ν:Fin k → Option (Fin J)) (z:curveSubm → Fin k → Q) :
    localNeZero L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i)*piUniv3 L τ ν fun l i => z l i := by
  rw [localNeZero, piUniv3, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hc: ∀ c, #{i | ω i = c} = τ c
  swap
  · simp [hc]
  rw [ite_eq_left hc, ite_and, ite_eq_left hc]
  split_ifs with hω
  · rw [← prod_subtype (p := fun i => ν i = none) {i | ν i = none} (by simp) fun i => L (ω i) fun l => z l i,
      prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hω i
    cases hi:ν i <;> simp_all [zRange]
  · push Not at hω
    obtain ⟨i, hi⟩ := hω
    rw [mul_zero]
    refine prod_eq_zero (mem_univ i) ?_
    cases hi':ν i <;> simp_all [zRange]
omit [Fintype Q] [DecidableEq Q] in
/-- 化简得Integral (piUniv3 L τ ν) -/
theorem intAux22 (h: ∀ c, Integral (L c)) (τ:Fin 3 → ℕ) (ν:Fin k → Option (Fin J)) :
    Integral (piUniv3 L τ ν) := by
  choose n hn using h
  exact fun z => ⟨∑ ω:Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i:{i // ν i = none}, n (ω i) fun l => z l i else 0, by simp [piUniv3, hn]⟩
omit [Fintype Q] [DecidableEq Q] in
/-- 逐点得localNeZero L R τ ν=0 -/
theorem valEqZero693 {τ:Fin 3 → ℕ} {ν:Fin k → Option (Fin J)} (h: #{i | ν i ≠ none} ≠ τ 0) :
    localNeZero L R τ ν = 0 := by
  funext z
  rw [elim64, piUniv3, sum_eq_zero, mul_zero, Pi.zero_apply]
  refine fun ω _ => ite_eq_right fun hω => h ?_
  simp only [← hω.1 0, hω.2]
variable {u:ℕ} {p:Fin J → ℕ}
/-- 分类证LogH对幂的封闭性 -/
theorem powGt48 (hQ:Fintype.card Q = 2^u) (hL: ∀ c, Integral (L c))
    (hR: ∀ j, LogH loadA (R j) fun e => 2 ^ ![p j, p j, u-p j, u-p j] e) (τ:Fin 3 → ℕ)
    (ν:Fin k → Option (Fin J)) {a b n:ℕ} (ha: ∑ i, (ν i).elim 0 p = a)
    (hb: ∑ i, (ν i).elim 0 (fun j => u-p j) = b) (hn: #{i | ν i = none} = n) :
    LogH loadA (localNeZero L R τ ν) fun e => 2^(![a, a, b, b] e+u*n * ![1, 1, 2, 0] e) := by
  have:Nonempty Q := Fintype.card_pos_iff.1 (hQ ▸ Nat.two_pow_pos u)
  have h1: ∀ o:Option (Fin J), LogH loadA (o.elim 1 R) fun e =>
      2 ^ ![o.elim 0 p, o.elim 0 p, o.elim 0 fun j => u-p j, o.elim 0 fun j => u-p j] e := by
    rintro (_ | j)
    exacts [LogH.ackMem.mono fun _ => Nat.one_le_two_pow, hR j]
  have h2 := (LogH.intA (X := fun _ _ => Q) fun i => h1 (ν i)).kronMapEqTr (cardGt13 (intAux22 hL τ ν))
  refine LogH.mono ((MaxH.sub' (fun _ x => (x, fun i => x i)) (elim64 τ ν)).trans h2) fun e => le_of_eq ?_
  rw [Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul, prod_pow_eq_pow_sum, pow_add, mul_assoc,
    ← ha, ← hb]
  fin_cases e <;> rfl
/-- 逐项证求和保持LogH -/
theorem elimEqMin (hQ:Fintype.card Q = 2^u) (hL: ∀ c, Integral (L c)) (hp: ∀ j, p j ≤ u)
    (hR: ∀ j, LogH loadA (R j) fun e => 2 ^ ![p j, p j, u-p j, u-p j] e) (τ:Fin 3 → ℕ) (P:ℕ) :
    LogH loadA (∑ ν:Fin k → Option (Fin J), if ∑ i, (ν i).elim 0 p = P then localNeZero L R τ ν else 0) fun e =>
      ((J+1)^k) ^ ![1, 1, 1, 0] e*2^(![min P (u*τ 0), min P (u*τ 0), u*τ 0-P, u*τ 0-P] e +
        u*(k-τ 0) * ![1, 1, 2, 0] e) := by
  have h1: ∀ ν:Fin k → Option (Fin J), LogH loadA (if ∑ i, (ν i).elim 0 p = P then localNeZero L R τ ν else 0)
      fun e => 2^(![min P (u*τ 0), min P (u*τ 0), u*τ 0-P, u*τ 0-P] e +
        u*(k-τ 0) * ![1, 1, 2, 0] e) := fun ν => by
    split_ifs with hP
    swap
    · exact LogH.aevalIff
    by_cases hm: #{i | ν i ≠ none} = τ 0
    swap
    · exact valEqZero693 (L := L) (R := R) hm ▸ LogH.aevalIff
    have hsum:P + ∑ i, (ν i).elim 0 (fun j => u-p j) = u*τ 0 := by
      rw [← hP, ← hm, ← sum_add_distrib, card_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases ν i <;> simp [hp]
    have hcard := card_filter_add_card_filter_not (s := univ) fun i => ν i = none
    rw [card_univ, Fintype.card_fin] at hcard
    exact powGt48 hQ hL hR τ ν (by omega) (by omega) (by simp only [ne_eq] at hm; omega)
  have h2 := (MaxH.mprA h1).trans (MaxH.kronMapEqTr univCard5 (MaxH.reflA _))
  exact LogH.mono (h2.trans (LogH.kronMapEqTr (MaxH.reflA _) (MaxH.reflA _))) fun e => by simp
/-- 用对数控制对数和 -/
theorem infLeC {m:ℕ} (hJA:0 < J) (hm:m ≤ k) (P:ℕ) :
    ∑ e:Fin 4, Real.log (((J+1)^k) ^ ![1, 1, 1, 0] e*2^(![min P (u*m), min P (u*m), u*m-P,
      u*m-P] e+u*(k-m) * ![1, 1, 2, 0] e):ℕ) ≤
      (2*u*k+2*u*(k-m)+3*k)*Real.log 2+3*k*Real.log J := by
  have diffExp: ∀ a b:ℕ, Real.log (((J+1)^k)^a*2^b:ℕ) = a*(k*Real.log (J+1))+b*Real.log 2 :=
    fun a b => by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hJ':(1:ℝ) ≤ J := Nat.one_le_cast.2 hJA
  have h1:Real.log (J+1) ≤ Real.log 2+Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2:((min P (u*m):ℕ):ℝ)+(u*m-P:ℕ) = u*m := by
    exact_mod_cast (by omega:min P (u*m)+(u*m-P) = u*m)
  simp only [diffExp]
  simp only [Fin.sum_univ_four, Matrix.cons_val, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm]
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h4 := congrArg (· * Real.log 2) h2
  push_cast at h4 ⊢
  linarith
end GridNetworks
end APF
end

/- P.M64017 -/
section
open Finset
namespace APF.ForTranscendental
open DCB
variable {X:Type} {a:X → ℤ} {ValH zMod_275:(X → ℤ) → Prop} {J J' lo hi acc z b:ℕ}
/-- 推出MvPHouse a ValH J lo hi acc z -/
theorem MvPHouse.imLeTrans {ι:Type} (s:Finset ι) (h0:ValH 0) (hhi:0 < hi) (hJA: #s ≤ J)
    (t:ι → X → ℤ) (h:ι → ℤ) (E Z:X → ℤ) (ht: ∀ j ∈ s, ValH (t j) ∧ -(lo:ℤ) ≤ h j ∧ h j < hi)
    (H: ∀ x, (a x:ℚ) = ∑ j ∈ s, (2:ℚ)^h j*t j x+E x/(2:ℚ)^lo+(2:ℚ)^hi*Z x ∧
      |(E x:ℚ)/(2:ℚ)^lo| ≤ 1/2^acc ∧ |Z x| ≤ 2^z):MvPHouse a ValH J lo hi acc z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := Fin J) (by simpa using hJA)
  have he := e.injective
  refine ⟨Function.extend e (fun j => t j) 0, Function.extend e (fun j => h j) 0, E, Z, fun j => ?_, fun x => ?_⟩
  · by_cases hj: ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa only [he.extend_apply] using ht i i.2
    · simpa [Function.extend_apply' _ _ _ hj, h0] using hhi
  · rw [← Fintype.sum_of_injective e he (fun i:s => (2:ℚ)^h i*t i x) _
      (fun j hj => by simp [Function.extend_apply' _ _ _ hj]) fun i => by simp only [he.extend_apply],
      sum_coe_sort s fun i => (2:ℚ)^h i*t i x]
    exact H x
/-- 改写得|∑j∈s,w j*t j|≤c*B -/
private theorem sumLeCard15 {ι:Type} [Fintype ι] (s:Finset ι) (w:ι → ℝ) (t:ι → ℤ) {c B:ℝ} (hc:0 ≤ c)
    (hw: ∀ j ∈ s, |w j| ≤ c) (hB:((∑ j, |t j| : ℤ):ℝ) ≤ B): |∑ j ∈ s, w j*t j| ≤ c*B := by
  calc _ ≤ ∑ j ∈ s, c * |(t j:ℝ)| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw j hj) (abs_nonneg _))
    _ ≤ ∑ j, c * |(t j:ℝ)| := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity
    _ ≤ c*B := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB) hc
/-- 逐项合并积与和的条件 -/
private theorem mulEqSupp2 (h:Fin J → ℕ) (t:Fin J → ℤ) (lo hi:ℕ) :
    (2:ℝ)^hi * ∑ j, (t j:ℝ)/2^h j =
      ∑ j with 0 < h j ∧ h j ≤ hi+lo, (2:ℝ)^((hi:ℤ)-h j)*t j+2^hi * ∑ j with h j = 0, (t j:ℝ) +
        ∑ j with hi+lo < h j, (2:ℝ)^((hi:ℤ)-h j)*t j := by
  simp only [mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e:(2:ℝ)^hi*(t j/2^h j) = 2^((hi:ℤ)-h j)*t j := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    ring
  rw [e]
  split_ifs <;> first | omega | simp_all
/-- 由abs_of_pos推得mulBd79 -/
private theorem mulBd79 {a Z:ℤ} {t:Fin J → ℤ} {h:Fin J → ℕ} (ha: |a| ≤ 2^b)
    (ht: ∑ j, |t j| ≤ 2^b) (hlo:acc+b+1 ≤ lo) (hz:b+2 ≤ z)
    (H: |(1/2^hi:ℝ)*a - ∑ j, (t j:ℝ)/2^h j-Z| ≤ 1/2^(hi+acc+1)) :
    |(a:ℝ) - ∑ j with 0 < h j ∧ h j ≤ hi+lo, (2:ℝ)^((hi:ℤ)-h j)*t j -
      2^hi*(Z + ∑ j with h j = 0, t j:ℤ)| ≤ 1/2^acc ∧ |Z + ∑ j with h j = 0, t j| ≤ 2^z := by
  have ht':((∑ j, |t j| : ℤ):ℝ) ≤ 2^b := by exact_mod_cast ht
  have ha': |(a:ℝ)| ≤ 2^b := by exact_mod_cast ha
  set M := ∑ j with 0 < h j ∧ h j ≤ hi+lo, (2:ℝ)^((hi:ℤ)-h j)*t j with hM
  set S := ∑ j with hi+lo < h j, (2:ℝ)^((hi:ℤ)-h j)*t j with hS
  set W := Z + ∑ j with h j = 0, t j with hW
  have hMle: |M| ≤ 2^hi*2^b := sumLeCard15 _ _ t (by positivity) (fun j _ => by
    rw [abs_of_pos (by positivity), ← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two (by omega)) ht'
  have hSLeMul: |S| ≤ 1/2^(acc+1+b)*2^b := sumLeCard15 _ _ t (by positivity) (fun j hj => by
    have := (mem_filter.1 hj).2
    rw [abs_of_pos (by positivity), one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ one_le_two (by omega)) ht'
  have e:(a:ℝ)-M-2^hi*W =
      2^hi*((1/2^hi:ℝ)*a - ∑ j, (t j:ℝ)/2^h j-Z)+S := by
    rw [mul_sub, mul_sub, mulEqSupp2 h t lo hi, ← hM, ← hS, hW]
    push_cast
    field_simp
    ring
  have hErrBd: |(a:ℝ)-M-2^hi*W| ≤ 1/2^acc := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity:(0:ℝ) < 2^hi)]
    refine (add_le_add (mul_le_mul_of_nonneg_left H (by positivity)) hSLeMul).trans_eq ?_
    simp only [pow_add]
    field_simp
    norm_num
  refine ⟨hErrBd, ?_⟩
  have h1:(1:ℝ) ≤ 2^hi := one_le_pow₀ one_le_two
  have h2:(1:ℝ) ≤ 2^b := one_le_pow₀ one_le_two
  have h3:(1:ℝ)/2^acc ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have h4:(2:ℝ)^b*2^2 ≤ 2^z := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two hz
  have h5:2^hi * |(W:ℝ)| ≤ 2^hi*(2^b*2^2) := by
    have h6Aux: |(2:ℝ)^hi*W| ≤ |(a:ℝ)| + |M| + |(a:ℝ)-M-2^hi*W| := by
      have:(2:ℝ)^hi*W = (a-M)-(a-M-2^hi*W) := by ring
      exact this.symm ▸ (abs_sub _ _).trans (add_le_add (abs_sub _ _) (this ▸ le_rfl))
    rw [abs_mul, abs_of_pos (by positivity:(0:ℝ) < 2^hi)] at h6Aux
    nlinarith
  exact_mod_cast (le_of_mul_le_mul_left h5 (by positivity)).trans h4
/-- 推出MvPHouse a ValH J' lo hi acc z -/
theorem valAcc {X:Type} {a:X → ℤ} {ValH:(X → ℤ) → Prop} (h0:ValH 0) {J J' lo hi acc z b:ℕ}
    (hhi:0 < hi) (t:Fin J → X → ℤ) (ht: ∀ j, ValH (t j)) (h:Fin J → ℕ) (Z:X → ℤ)
    (hb: ∀ x, |a x| ≤ 2^b ∧ ∑ j, |t j x| ≤ 2^b) (hlo:acc+b+1 ≤ lo) (hz:b+2 ≤ z) (hJA:J ≤ J')
    (H: ∀ x, |(1/2^hi:ℝ)*a x - ∑ j, (t j x:ℝ)/2^h j-Z x| ≤ 1/2^(hi+acc+1)) :
    MvPHouse a ValH J' lo hi acc z := by
  set s:Finset (Fin J) := {j | 0 < h j ∧ h j ≤ hi+lo} with hs
  set W:X → ℤ := fun x => Z x + ∑ j with h j = 0, t j x with hW
  set E:X → ℤ := fun x => 2^lo*(a x-2^hi*W x) - ∑ j ∈ s, 2^(hi+lo-h j)*t j x with hE
  have hEqAux: ∀ x, (E x:ℚ)/2^lo = a x - ∑ j ∈ s, (2:ℚ)^((hi:ℤ)-h j)*t j x-2^hi*W x := fun x => by
    have: ∑ j ∈ s, (2:ℚ)^(hi+lo-h j)*t j x = 2^lo * ∑ j ∈ s, (2:ℚ)^((hi:ℤ)-h j)*t j x := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := (mem_filter.1 hj).2
      rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 2
      omega
    rw [div_eq_iff (by positivity), hE]
    push_cast
    rw [this]
    ring
  refine MvPHouse.imLeTrans s h0 hhi ((card_le_univ s).trans (by simpa using hJA)) t (fun j => hi-h j) E W
    (fun j hj => ?_) fun x => ?_
  · have := (mem_filter.1 hj).2
    exact ⟨ht j, by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := mulBd79 (hb x).1 (hb x).2 hlo hz (H x)
    rw [hEqAux]
    refine ⟨by ring, ?_, h2⟩
    rw [← Rat.cast_le (K := ℝ)]
    push_cast at h1 ⊢
    simpa only [hW, Int.cast_add, Int.cast_sum] using h1
/-- 用H推出MvPHouse -/
theorem MvPHouse.accA {X:Type} {a:X → ℤ} {ValH zMod_275:(X → ℤ) → Prop} {J lo hi acc z:ℕ}
    (hsum: ∀ (t:Fin J → X → ℤ) (s:Finset (Fin J)), (∀ j, ValH (t j)) → zMod_275 (∑ j ∈ s, t j))
    (h:MvPHouse a ValH J lo hi acc z):MvPHouse a zMod_275 (lo+hi) lo hi acc z := by
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  let g:Fin J → Fin (lo+hi) := fun j => ⟨(h j+lo).toNat, by have := (ht j).2; omega⟩
  refine ⟨fun e => ∑ j with g j = e, t j, fun e => (e:ℤ)-lo, E, Z,
    fun e => ⟨hsum t _ fun j => (ht j).1, by simp, by simp only; omega⟩, fun x => ?_⟩
  have: ∑ e:Fin (lo+hi), (2:ℚ)^((e:ℤ)-lo)*(∑ j with g j = e, t j) x = ∑ j, (2:ℚ)^h j*t j x := by
    rw [← sum_fiberwise univ g]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.sum_apply, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain rfl := (mem_filter.1 hj).2
    have := (ht j).2
    congr 2
    simp only [g]
    omega
  rw [this]
  exact H x
end APF.ForTranscendental
end

/- P.M55625 -/
section
open Finset
namespace APF.ForTranscendental.UnusedVars
open DCB
variable {V P Y Y':Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [Fintype Y']
  {curveSubm:V → Type} {en:P → Bool → V}
/-- 要求存在A满足各项条件 -/
def ToAlgebraic (en:P → Bool → V) (Y:Type) [Fintype Y] (t:(∀ v, curveSubm v) → ℤ):Prop :=
  ∃ A: ∀ v, curveSubm v → (P → Y) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y:P → Y, ∏ v, (A v (x v) y:ℤ)
omit [DecidableEq V] in
/-- 由同余性得ToAlgebraic en Y' t -/
theorem ToAlgebraic.equivEqEquiv {t:(∀ v, curveSubm v) → ℤ} (h:ToAlgebraic en Y t) (hY:Fintype.card Y' = Fintype.card Y) :
    ToAlgebraic en Y' t := by
  obtain ⟨A, hA, ht⟩ := h
  let e := Fintype.equivOfCardEq hY
  refine ⟨fun v x y => A v x (e ∘ y), fun v x y y' hy => hA v x _ _ fun p hp => congrArg e (hy p hp), fun x => ?_⟩
  rw [ht]
  exact (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl P) e) _ _ fun y => rfl).symm
/-- 用ToAlgebraic刻画SignTypeH -/
theorem powIff5 {l:ℕ} {t:(∀ v, curveSubm v) → ℤ}:SignTypeH en (fun _ => l) t ↔ ToAlgebraic en (Fin (2^l)) t :=
  Iff.rfl
omit [DecidableEq V] in
/-- 构造ToAlgebraic所需见证 -/
theorem edge2 [Nonempty V]:ToAlgebraic (curveSubm := curveSubm) en Y 0 :=
  ⟨fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩
omit [DecidableEq V] in
/-- 分情形时用基数控制绝对值 -/
theorem ToAlgebraic.eqNeAbsZero {t:(∀ v, curveSubm v) → ℤ} (h:ToAlgebraic en Y t) (x: ∀ v, curveSubm v) :
    |t x| ≤ Fintype.card Y^Fintype.card P := by
  obtain ⟨A, -, ht⟩ := h
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans_eq (by simp))
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by cases A v (x v) y <;> simp
omit [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] in
/-- 按定义得∃p b,en p b=v -/
private theorem vE50 [Nonempty P]
    (hc: ∀ S:V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) (v:V) :
    ∃ p b, en p b = v :=
  hc (fun v => ∃ p b, en p b = v) (fun p => iff_of_true ⟨p, false, rfl⟩ ⟨p, true, rfl⟩)
    (en (Classical.arbitrary P) false) v ⟨_, _, rfl⟩
omit [DecidableEq V] in
/-- 反证证求和保持ToAlgebraic -/
theorem edgeVE {N:Type} [Fintype N] [Nonempty P]
    (hc: ∀ S:V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v)
    {t:N → (∀ v, curveSubm v) → ℤ} (ht: ∀ c, ToAlgebraic en Y (t c)):ToAlgebraic en (Y × N) (∑ c, t c) := by
  classical
  choose A hA ht using ht
  choose edge edge7 using vE50 hc
  let B: ∀ v, curveSubm v → (P → Y × N) → SignType := fun v x y =>
    if ∀ p, (∃ b, en p b = v) → (y p).2 = (y (edge v)).2 then A (y (edge v)).2 v x fun p => (y p).1 else 0
  refine ⟨B, fun v x y y' hy => ?_, fun x => ?_⟩
  · have he := hy _ (edge7 v)
    refine if_congr (forall₂_congr fun p hp => by rw [hy p hp, he]) ?_ rfl
    rw [he]
    exact hA _ v x _ _ fun p hp => by rw [hy p hp]
  simp only [Finset.sum_apply, ht]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_of_injective (fun (q:N × (P → Y)) p => (q.2 p, q.1)) ?_ _ _ (fun y hy => ?_) fun q => ?_
  · rintro ⟨c, y⟩ ⟨c', y'⟩ h
    exact Prod.ext (congrArg (fun z => (z (Classical.arbitrary P)).2) h)
      (funext fun p => congrArg (fun z => (z p).1) h)
  ·
    by_contra h0
    have hloc: ∀ p b, (y p).2 = (y (edge (en p b))).2 := fun p b => by
      by_contra hNeA
      refine h0 (prod_eq_zero (mem_univ (en p b)) ?_)
      simp only [B]
      rw [ite_eq_right fun h => hNeA (h p ⟨b, rfl⟩), SignType.coe_zero]
    let p₀ := Classical.arbitrary P
    have hallAux: ∀ v, (y (edge v)).2 = (y p₀).2 := fun v =>
      hc (fun v => (y (edge v)).2 = (y p₀).2) (fun p => by rw [← hloc, ← hloc]) _ v (hloc p₀ false).symm
    exact hy ⟨((y p₀).2, fun p => (y p).1), funext fun p => Prod.ext rfl ((hloc p false).trans (hallAux _)).symm⟩
  · simp [B]
/-- 分类证求和保持SignTypeH -/
theorem sumGt15 [Nonempty P]
    (hc: ∀ S:V → Prop, (∀ p, S (en p false) ↔ S (en p true)) → ∀ u v, S u → S v) {l w J:ℕ} (hJA:J ≤ 2^w)
    (t:Fin J → (∀ v, curveSubm v) → ℤ) (s:Finset (Fin J)) (ht: ∀ j, SignTypeH en (fun _ => l) (t j)) :
    SignTypeH en (fun _ => l+w) (∑ j ∈ s, t j) := by
  classical
  have:Nonempty V := ⟨en (Classical.arbitrary P) false⟩
  let t':Fin (2^w) → (∀ v, curveSubm v) → ℤ := Function.extend (Fin.castLE hJA) (fun j => if j ∈ s then t j else 0) 0
  have hinj := Fin.castLE_injective hJA
  have hsum: ∑ j ∈ s, t j = ∑ c, t' c := by
    rw [← Fintype.sum_ite_mem]
    exact Fintype.sum_of_injective _ hinj _ _ (fun c hc => Function.extend_apply' _ _ _ hc)
      fun j => by simp only [t', hinj.extend_apply]
  have ht': ∀ c, ToAlgebraic en (Fin (2^l)) (t' c) := fun c => by
    by_cases hc: ∃ j, Fin.castLE hJA j = c
    · obtain ⟨j, rfl⟩ := hc
      simp only [t', hinj.extend_apply]
      split_ifs
      exacts [ht j, edge2]
    · simp only [t', Function.extend_apply' _ _ _ hc]
      exact edge2
  rw [hsum, powIff5]
  exact (edgeVE hc ht').equivEqEquiv (by simp [pow_add])
/-- 取满足en q.1 q.2=v的子型 -/
abbrev ArHyperbolicCarrier (en:P → Bool → V) (v:V):Type := {q:P × Bool // en q.1 q.2 = v}
/-- 按条件分段定义edgeA -/
def edgeA (en:P → Bool → V) (Y:Type) [DecidableEq Y] (z: ∀ v, ArHyperbolicCarrier en v → Y):ℚ :=
  if ∀ p, z (en p false) ⟨(p, false), rfl⟩ = z (en p true) ⟨(p, true), rfl⟩ then 1 else 0
variable [DecidableEq Y]
omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
/-- 分类得Integral (edgeA en Y) -/
theorem intAux13:Integral (edgeA en Y) := fun z => by
  unfold edgeA
  split_ifs
  exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
omit [Fintype V] [DecidableEq V] [DecidableEq P] [Fintype Y] in
/-- 化简证edgeA en Y非零 -/
theorem valNeZero144 [Nonempty Y]:edgeA en Y ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ _ => Classical.arbitrary Y, by simp [edgeA]⟩
/-- 按定义验证MaxH -/
theorem logGt:MaxH (logE en fun _ => Y) (edgeA en Y) :=
  MaxH.sub' (fun _ z q => z q.1.1) fun _ => rfl
/-- 选取t满足ToAlgebraic -/
theorem exSumInj {X:V → Type} {n:ℕ} (A: ∀ v, X v → (Fin n → ArHyperbolicCarrier en v → Y) → SignType)
    (r: ∀ v, curveSubm v → X v): ∃ t:(∀ v, curveSubm v) → ℤ, ToAlgebraic en (Fin n → Y) t ∧
      ∀ x, card7 A (tensPow n (edgeA en Y)) (fun v => r v (x v)) = t x := by
  refine ⟨_, ⟨fun v x y => A v (r v x) fun i (q:ArHyperbolicCarrier en v) => y q.1.1 i, fun v x y y' hy => ?_, fun _ => rfl⟩,
    fun x => ?_⟩
  · exact congrArg (A v (r v x)) (funext₂ fun i q => congrFun (hy q.1.1 ⟨q.1.2, q.2⟩) i)
  push_cast
  refine (Fintype.sum_of_injective (fun (y:P → Fin n → Y) (v:V) (i:Fin n) (q:ArHyperbolicCarrier en v) => y q.1.1 i) ?_ _ _
    (fun z hz => ?_) fun y => ?_).symm
  · exact fun y y' h => funext₂ fun p i => congrArg (fun z => z (en p false) i ⟨(p, false), rfl⟩) h
  · by_contra h0
    have hallAux: ∀ i p, z (en p false) i ⟨(p, false), rfl⟩ = z (en p true) i ⟨(p, true), rfl⟩ := fun i => by
      by_contra hNeA
      exact right_ne_zero_of_mul h0 (prod_eq_zero (mem_univ i) (ite_eq_right hNeA))
    refine hz ⟨fun p i => z (en p false) i ⟨(p, false), rfl⟩, ?_⟩
    funext v i ⟨⟨p, b⟩, hq⟩
    subst hq
    cases b
    exacts [rfl, hallAux i p]
  · simp [tensPow, edgeA]
end APF.ForTranscendental.UnusedVars
end

/- P.M30538 -/
section
open Finset
namespace APF.ForTranscendental.UnusedVars
variable {V P Y:Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]
/-- 按条件分段定义filter3 -/
def filter3 (π:Equiv.Perm V) (Y:Type) [DecidableEq Y] (x:V → Y × Y):ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0
/-- 分类证转换数域验证MaxH -/
theorem filterGt4 (π:Equiv.Perm V) :
    MaxH (filter3 π Y) (logE (fun v b => cond b (π v) v) fun _ => Y) := by
  refine MaxH.midFldGt (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, logE, ite_zero_mul_ite_zero, mul_one, filter3]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases hvAux:π v = v
  · simp [hvAux]
  · simp [hvAux, Ne.symm hvAux]
omit [DecidableEq V] [Fintype Y] in
/-- 将tensPow值化为filter3 π W x -/
theorem filter9 (π:Equiv.Perm V) {W:Type} [DecidableEq W] {n:ℕ} (e:W ≃ (Fin n → Y))
    (x:V → W × W):tensPow n (filter3 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = filter3 π W x := by
  rw [tensPow, filter3]
  simp only [filter3, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩
omit [DecidableEq V] in
/-- 以乘2的积约束基数 -/
theorem minBd4 (π:Equiv.Perm V) (S:V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2*min #{v | S v} #{v | ¬ S v} := by
  have key: ∀ (S:V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h: #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v hvAux => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at hvAux ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega
/-- 多项式估算验证MemExp -/
theorem filter22 {O:MemMaxMax} (h: ¬ Max2 O) [Nonempty V] (en:P → Bool → V) {β:ℕ}
    (hexpAux: ∀ (S:V → Prop) [DecidablePred S],
      β*min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π:Equiv.Perm V) :
    MemExp O (filter3 π (Fin (2^β))) (edgeA en (Fin (2^4))) := by
  refine MemExp.expBd12 intAux13 valNeZero144 fun F hF => ?_
  refine (F.rkBd (filterGt4 π).rkBd id).trans (le_trans ?_ (F.rkBd logGt.rkBd id))
  have key := sumLeEn h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have diffExp: ∀ m:ℕ, Real.log (Fintype.card (Fin (2^m))) = m*Real.log 2 := fun m => by simp
    simp only [F.logE, diffExp, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (minBd4 π S)
    have h2 := hexpAux S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith
end APF.ForTranscendental.UnusedVars
end

/- P.M84849 -/
section
open Finset
namespace APF.ForTranscendental.UnusedVars
open MulSec DCB
variable {k D:ℕ}
/-- 换指标，把求和化为差 -/
private theorem exFilterOneNeZero (S:zMod k → Prop) [DecidablePred S] {c:zMod k → ℝ}
    (hc: ∀ u, (if S u then 1 else 0:ℝ) = ∑ ξ, c ξ*mat191 ℝ k ξ u) (g:zMod k) :
    ∑ u, (if S u ↔ S (u+g) then 0 else 1:ℝ) = 2 * #{u | S u}-2*(2^k * ∑ ξ, c ξ^2*mat191 ℝ k ξ g) := by
  have hshift: ∑ u, (if S (u+g) then 1 else 0:ℝ) = ∑ u, if S u then 1 else 0 :=
    Equiv.sum_comp (Equiv.addRight g) fun u => if S u then 1 else 0
  rw [← conv c g, ← sum_boole, two_mul (∑ u, _), mul_sum]
  nth_rewrite 2 [← hshift]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← hc, ← hc]
  by_cases h:S u <;> by_cases h':S (u+g) <;> simp [h, h']
  norm_num
/-- 用S刻画积 -/
private theorem minpolyNe (g:Fin D → zMod k) (hg: ∀ ξ ≠ 0, 2 * ∑ p, mat191 ℝ k ξ (g p) ≤ D) (S:zMod k → Prop)
    [DecidablePred S]:(D:ℝ)*(#{u | S u}*(2^k - #{u | S u})) ≤
      2^k * ∑ p, ∑ u, if S u ↔ S (u+g p) then (0:ℝ) else 1 := by
  obtain ⟨c, c0, hc⟩ := castEqV fun u => if S u then 1 else 0
  rw [sum_boole] at c0
  have exp6:(#{u | S u}:ℝ) = 2^k * ∑ ξ, c ξ^2 := by
    have := exFilterOneNeZero S hc 0
    simp only [add_zero, ite_true, sum_const_zero, mat158 _ (0:zMod k), matEqOne29, mul_one] at this
    linarith
  have hMatBd: ∑ ξ, c ξ^2*(2 * ∑ p, mat191 ℝ k ξ (g p)) ≤ (∑ ξ, c ξ^2)*D+c 0^2*D := by
    rw [sum_mul, ← sum_ite_eq_of_mem' univ 0 (fun ξ => c ξ^2*D) (mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun ξ _ => ?_
    by_cases q:ξ = 0
    · simp [q, matEqOne29]
      linarith
    · simpa [q] using mul_le_mul_of_nonneg_left (hg ξ q) (sq_nonneg (c ξ))
  simp only [mul_left_comm _ (2:ℝ), ← mul_sum _ _ (2:ℝ)] at hMatBd
  simp only [exFilterOneNeZero S hc, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum]
  have hN:(0:ℝ) < 2^k := by positivity
  have := mul_le_mul_of_nonneg_left hMatBd (mul_pos hN hN).le
  linear_combination this-D*2^k*exp6+D*(c 0*2^k + #{u | S u})*c0
/-- 以乘2的积约束乘D的积 -/
private theorem minLeAdd (g:Fin D → zMod k) (hg: ∀ ξ ≠ 0, 2 * ∑ p, mat191 ℝ k ξ (g p) ≤ D) (S:zMod k → Prop)
    [DecidablePred S] :
    D*min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p:zMod k × Fin D | ¬ (S p.1 ↔ S (p.1+g p.2))} := by
  have h := minpolyNe g hg S
  have hCutEqMin: ∑ p, ∑ u, (if S u ↔ S (u+g p) then (0:ℝ) else 1) =
      #{p:zMod k × Fin D | ¬ (S p.1 ↔ S (p.1+g p.2))} := by
    rw [← sum_boole, Fintype.sum_prod_type_right]
    simp only [ite_not]
  have coeff52: #{u | S u} + #{u | ¬ S u} = 2^k := by
    rw [card_filter_add_card_filter_not]
    simp
  rw [hCutEqMin, show (2:ℝ)^k - #{u | S u} = #{u | ¬ S u} from sub_eq_of_eq_add' (by exact_mod_cast coeff52.symm)] at h
  replace h:D*(#{u | S u} * #{u | ¬ S u}) ≤ 2^k * #{p:zMod k × Fin D | ¬ (S p.1 ↔ S (p.1+g p.2))} := by
    exact_mod_cast h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos k)
  have hminAux:2^k*min #{u | S u} #{u | ¬ S u} ≤ 2*(#{u | S u} * #{u | ¬ S u}) := by
    rw [← coeff52]
    rcases le_total #{u | S u} #{u | ¬ S u} with q | q
    · rw [min_eq_left q]
      nlinarith
    · rw [min_eq_right q]
      nlinarith
  nlinarith [Nat.mul_le_mul_left D hminAux]
/-- 反证得S v -/
theorem notTrueFalse (hD:0 < D) {g:Fin D → Fin k → NumLam}
    (hg: ∀ (S:(Fin k → NumLam) → Prop) [DecidablePred S], D*min #{u | S u} #{u | ¬ S u} ≤
      2 * #{p:(Fin k → NumLam) × Fin D | ¬ (S p.1 ↔ S (p.1+g p.2))})
    (S:(Fin k → NumLam) → Prop) (hS: ∀ u p, S u ↔ S (u+g p)) (u v:Fin k → NumLam) (hu:S u):S v := by
  classical
  by_contra hvAux
  have h := hg S
  simp only [← hS, not_true, filter_false, card_empty] at h
  have h1:0 < #{u | S u} := card_pos.2 ⟨u, by simpa⟩
  have h2:0 < #{u | ¬ S u} := card_pos.2 ⟨v, by simpa⟩
  exact absurd h (not_le.2 (Nat.mul_pos hD (lt_min h1 h2)))
/-- 选取g控制乘4^a的积 -/
theorem powIffAdd (a:ℕ): ∃ g:Fin (4^a) → Fin (a*a) → NumLam, Submodule.span NumLam (Set.range g) = ⊤ ∧
    ∀ (S:(Fin (a*a) → NumLam) → Prop) [DecidablePred S],
      4^a*min #{u | S u} #{u | ¬ S u} ≤
        2 * #{p:(Fin (a*a) → NumLam) × Fin (4^a) | ¬ (S p.1 ↔ S (p.1+g p.2))} := by
  obtain ⟨g, hg⟩ := rangeEqTop (k := a*a) a le_rfl
  have hexpAux := fun S [DecidablePred S] => minLeAdd g (by exact_mod_cast hg) S
  refine ⟨g, eq_top_iff.2 fun v _ => ?_, hexpAux⟩
  refine notTrueFalse (by positivity) hexpAux (· ∈ Submodule.span NumLam (Set.range g)) (fun u p => ?_) 0 v
    (zero_mem _)
  exact (Submodule.add_mem_iff_left _ (Submodule.subset_span (Set.mem_range_self p))).symm
end APF.ForTranscendental.UnusedVars
end

/- P.M28907 -/
section
open Bornology Real
noncomputable section
namespace APF.FlatR.SinCosTh
/-- 证明cosSin保持加法 -/
theorem cosSin3 (θ:ℝ) (p q:EuPl):cosSin θ (p+q) = cosSin θ p+cosSin θ q := by
  simp only [cosSin, PiLp.add_apply]; ring
/-- 证明cosSin保持减法 -/
theorem cosSinE (θ:ℝ) (p q:EuPl):cosSin θ (p-q) = cosSin θ p-cosSin θ q := by
  simp only [cosSin, PiLp.sub_apply]; ring
/-- 推出cosSin θ (t•p)=t*cosSin θ p -/
theorem cosSin4 (θ t:ℝ) (p:EuPl):cosSin θ (t • p) = t*cosSin θ p := by
  simp only [cosSin, PiLp.smul_apply, smul_eq_mul]; ring
/-- 化简得cosSin θ 0=0 -/
theorem cosEqZero (θ:ℝ):cosSin θ 0 = 0 := by simp [cosSin]
/-- 将cosSin化为和 -/
theorem cosEqCos (θ a b:ℝ):cosSin θ !₂[a, b] = a*cos θ+b*sin θ := by simp [cosSin]
/-- 推出cosSin (θ+π) p=-cosSin θ p -/
theorem cosSin2 (θ:ℝ) (p:EuPl):cosSin (θ+π) p = -cosSin θ p := by
  simp only [cosSin, cos_add_pi, sin_add_pi]; ring
/-- 改写得‖p‖^2=p 0^2+p 1^2 -/
theorem normEqPow2 (p:EuPl): ‖p‖ ^ 2 = p 0^2+p 1^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
/-- 改写得‖p‖=√(p 0^2+p 1^2) -/
theorem normEqPow (p:EuPl): ‖p‖ = √(p 0^2+p 1^2) := by
  rw [← normEqPow2, sqrt_sq (norm_nonneg p)]
/-- 改写得|cosSin θ p|≤‖p‖ -/
theorem cosLeNorm (θ:ℝ) (p:EuPl): |cosSin θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [normEqPow2, cosSin]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0*sin θ-p 1*cos θ)]
/-- 用和控制cosSin θ p -/
theorem cosBd3 (θ:ℝ) (p q:EuPl):cosSin θ p ≤ cosSin θ q+dist p q := by
  have h := (le_abs_self _).trans (cosLeNorm θ (p-q))
  rw [cosSinE, ← dist_eq_norm] at h
  linarith
/-- 展开证函数连续 -/
theorem contGtSin (p:EuPl):Continuous fun θ => cosSin θ p := by
  unfold cosSin; fun_prop
/-- 展开证cosSin θ连续 -/
theorem contSin (θ:ℝ):Continuous (cosSin θ) := by
  unfold cosSin; fun_prop
/-- 用和控制cosSin θ p -/
theorem cosBd2 (θ θ':ℝ) (p:EuPl):cosSin θ p ≤ cosSin θ' p+2 * ‖p‖ * dist θ θ' := by
  have key: ∀ (i:Fin 2) (x:ℝ), |x| ≤ |θ-θ'| → p i*x ≤ ‖p‖ * |θ-θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, cosSin, cosSin]
  linarith
section sets
variable {K K':Set EuPl} {θ:ℝ}
/-- 按定义证cosSin上有界 -/
theorem bddSin (hK:IsBounded K) (θ:ℝ):BddAbove (cosSin θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((cosLeNorm θ p).trans (hR p hp))
/-- 推出cosSin θ p≤valEqZero7 K θ -/
theorem cosBd (hK:IsBounded K) {p:EuPl} (hp:p ∈ K) (θ:ℝ):cosSin θ p ≤ valEqZero7 K θ :=
  le_csSup (bddSin hK θ) ⟨p, hp, rfl⟩
/-- 按定义得valEqZero7 K θ≤c -/
theorem cBd4 (hNeA:K.Nonempty) {c:ℝ} (h: ∀ p ∈ K, cosSin θ p ≤ c):valEqZero7 K θ ≤ c :=
  csSup_le (hNeA.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)
/-- 逐点求valEqZero7的值 -/
theorem empty4:valEqZero7 ∅ = fun _ => 0 := by
  funext θ; simp [valEqZero7]
/-- 比较valEqZero7在K和K'处 -/
theorem cBdHKLe (h:K ⊆ K') (hNeA:K.Nonempty) (hK':IsBounded K') (θ:ℝ):valEqZero7 K θ ≤ valEqZero7 K' θ :=
  cBd4 hNeA fun _ hp => cosBd hK' (h hp) θ
/-- 将valEqZero7值化为cosSin θ p -/
theorem cosSin5 (p:EuPl) (θ:ℝ):valEqZero7 {p} θ = cosSin θ p := by simp [valEqZero7]
/-- 逐点验证Function.Periodic -/
theorem periodicA (K:Set EuPl):Function.Periodic (valEqZero7 K) (2*π) := fun θ => by
  have:cosSin (θ+2*π) = cosSin θ := by
    funext p; simp only [cosSin, cos_add_two_pi, sin_add_two_pi]
  rw [valEqZero7, valEqZero7, this]
/-- 线性组合证valEqZero7 K连续 -/
theorem cont3 (hK:IsBounded K):Continuous (valEqZero7 K) := by
  rcases K.eq_empty_or_nonempty with rfl | hNeA
  · rw [empty4]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2*R) fun θ θ' => cBd4 hNeA fun p hp => ?_).continuous
  have h1 := cosBd2 θ θ' p
  have h2 := cosBd hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith
open Pointwise in
/-- 证明valEqZero7保持加法 -/
theorem hasSuppGt (hK:IsBounded K) (hK':IsBounded K') (h:K.Nonempty) (h':K'.Nonempty) (θ:ℝ) :
    valEqZero7 (K+K') θ = valEqZero7 K θ+valEqZero7 K' θ := by
  have himage:cosSin θ '' (K+K') = cosSin θ '' K+cosSin θ '' K' :=
    Set.image_image2_distrib (cosSin3 θ)
  rw [valEqZero7, himage, csSup_add (h.image _) (bddSin hK θ) (h'.image _) (bddSin hK' θ)]
  rfl
open Pointwise in
/-- 按定义，将valEqZero7化为积 -/
theorem mul294 (K:Set EuPl) {t:ℝ} (ht:0 ≤ t) (θ:ℝ):valEqZero7 (t • K) θ = t*valEqZero7 K θ := by
  have himage:cosSin θ '' (t • K) = t • cosSin θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => cosSin4 θ t p
  rw [valEqZero7, himage, Real.sSup_smul_of_nonneg ht]
  rfl
/-- 将valEqZero7值化为valEqZero7 K -/
theorem convexHull2 (hK:IsBounded K):valEqZero7 (convexHull ℝ K) = valEqZero7 K := by
  rcases K.eq_empty_or_nonempty with rfl | hNeA
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (cBd4 hNeA.convexHull fun p hp => ?_)
    (cBdHKLe (subset_convexHull ℝ K) hNeA (isBounded_convexHull.2 hK) θ)
  have hlinAux:IsLinearMap ℝ (cosSin θ) := ⟨cosSin3 θ, cosSin4 θ⟩
  exact convexHull_min (fun q hq => cosBd hK hq θ) (convex_halfSpace_le hlinAux (valEqZero7 K θ)) hp
end sets
section families
variable {V:Type} [Fintype V] {θ:ℝ}
/-- 素数泛函中Set.range y有界 -/
theorem isBddRange (y:V → EuPl):IsBounded (Set.range y) := (Set.finite_range y).isBounded
/-- 用valEqZero7控制cosSin -/
theorem cosLeRange (y:V → EuPl) (v:V) (θ:ℝ):cosSin θ (y v) ≤ valEqZero7 (Set.range y) θ :=
  cosBd (isBddRange y) ⟨v, rfl⟩ θ
omit [Fintype V] in
/-- 推出valEqZero7 (Set.range y) θ≤c -/
theorem rangeLeC [Nonempty V] {y:V → EuPl} {c:ℝ} (h: ∀ v, cosSin θ (y v) ≤ c) :
    valEqZero7 (Set.range y) θ ≤ c :=
  cBd4 (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)
/-- 素数泛函中valEqZero7连续 -/
theorem contRange (y:V → EuPl):Continuous (valEqZero7 (Set.range y)) :=
  cont3 (isBddRange y)
omit [Fintype V] in
/-- 把valEqZero7化为上确界 -/
theorem rangeEqCos (y:V → EuPl) (θ:ℝ) :
    valEqZero7 (Set.range y) θ = ⨆ v, (y v 0*cos θ+y v 1*sin θ) := by
  rw [valEqZero7, ← Set.range_comp]
  rfl
/-- 双向比较，将valEqZero7化为和 -/
theorem range62 [Nonempty V] (y:V → EuPl) (c:EuPl) (θ:ℝ) :
    valEqZero7 (Set.range fun v => y v+c) θ = valEqZero7 (Set.range y) θ+cosSin θ c := by
  refine le_antisymm (rangeLeC fun v => ?_) (le_sub_iff_add_le.1 (rangeLeC fun v => ?_))
  · rw [cosSin3]
    exact add_le_add_left (cosLeRange y v θ) _
  · rw [le_sub_iff_add_le, ← cosSin3]
    exact cosLeRange (fun v => y v+c) v θ
/-- 把valEqZero7化为最大值 -/
theorem rangeEqMax4 [Nonempty V] (y:V → EuPl) (b:EuPl) (θ:ℝ) :
    valEqZero7 (Set.range fun o:Option V => o.elim b y) θ = max (cosSin θ b) (valEqZero7 (Set.range y) θ) := by
  refine le_antisymm (rangeLeC ?_) (max_le ?_ (rangeLeC fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (cosLeRange y v θ).trans (le_max_right _ _)
  · exact cosLeRange (fun o:Option V => o.elim b y) none θ
  · exact cosLeRange (fun o:Option V => o.elim b y) (some v) θ
/-- 分类，把valEqZero7化为最大值 -/
theorem rangeEqMax (p q:EuPl) (θ:ℝ):valEqZero7 (Set.range ![p, q]) θ = max (cosSin θ p) (cosSin θ q) := by
  refine le_antisymm (rangeLeC fun i => ?_)
    (max_le (cosLeRange ![p, q] 0 θ) (cosLeRange ![p, q] 1 θ))
  fin_cases i <;> simp
/-- 分类，把valEqZero7化为最大值 -/
theorem rangeEqMax5 (p q r:EuPl) (θ:ℝ) :
    valEqZero7 (Set.range ![p, q, r]) θ = max (cosSin θ p) (max (cosSin θ q) (cosSin θ r)) := by
  refine le_antisymm (rangeLeC fun i => ?_) (max_le (cosLeRange ![p, q, r] 0 θ)
    (max_le (cosLeRange ![p, q, r] 1 θ) (cosLeRange ![p, q, r] 2 θ)))
  fin_cases i <;> simp
end families
end APF.FlatR.SinCosTh
end
end

/- P.M76324 -/
section
open Bornology Real intervalIntegral
noncomputable section
namespace APF.FlatR.SinCosTh
/-- 把积分化为和 -/
theorem cosEqSin2 (p:EuPl) (a b:ℝ) :
    ∫ θ in a..b, cosSin θ p = p 0*(sin b-sin a)+p 1*(cos a-cos b) := by
  unfold cosSin
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]
/-- 化简证积分为零 -/
theorem cosEqZero2 (p:EuPl): ∫ θ in (0:ℝ)..2*π, cosSin θ p = 0 := by
  simp [cosEqSin2]
/-- 环化简，将积分化为2*p 1 -/
theorem cosEqMul (p:EuPl): ∫ θ in (0:ℝ)..π, cosSin θ p = 2*p 1 := by
  rw [cosEqSin2]; simp; ring
/-- 环化简，将积分化为-(2*p 1) -/
theorem cosEqMul2 (p:EuPl): ∫ θ in π..2*π, cosSin θ p = -(2*p 1) := by
  rw [cosEqSin2]; simp; ring
/-- 选取φ实现cosSin θ d等式 -/
theorem cosEqSin (d:EuPl): ∃ φ:ℝ, ∀ θ, cosSin θ d = ‖d‖ * sin (θ-φ) := by
  let z:ℂ := ⟨d 1, -d 0⟩
  have hz: ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, normEqPow]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1: ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2: ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, cosSin]
  linear_combination -sin θ*h1+cos θ*h2
/-- 环化简，将积分化为2*‖d‖ -/
theorem cosEqNorm (d:EuPl) (a:ℝ): ∫ θ in a..a+π, |cosSin θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := cosEqSin d
  have hper:Function.Periodic (fun θ => |cosSin θ d|) π := fun θ => by
    simp only [cosSin2, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have hcongrA: ∫ θ in φ..φ+π, |cosSin θ d| = ∫ θ in φ..φ+π, ‖d‖ * sin (θ-φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [hcongrA, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring
/-- 环化简，把积分化为和 -/
theorem maxEqSin (p q:EuPl) (a:ℝ) :
    ∫ θ in a..a+π, max (cosSin θ p) (cosSin θ q) =
      -((p 0+q 0)*sin a)+(p 1+q 1)*cos a+dist p q := by
  have hmax: ∀ θ, max (cosSin θ p) (cosSin θ q) = (cosSin θ (p+q) + |cosSin θ (p-q)|)/2 := fun θ => by
    rw [cosSin3, cosSinE]
    rcases le_total (cosSin θ p) (cosSin θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((contGtSin _).intervalIntegrable _ _)
    ((contGtSin _).abs.intervalIntegrable _ _), cosEqNorm, cosEqSin2, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring
/-- 环化简，将积分化为2*dist p q -/
theorem maxEqDist (p q:EuPl) :
    ∫ θ in (0:ℝ)..2*π, max (cosSin θ p) (cosSin θ q) = 2*dist p q := by
  have hc:Continuous fun θ => max (cosSin θ p) (cosSin θ q) :=
    (contGtSin p).max (contGtSin q)
  have h1 := maxEqSin p q 0
  have h2 := maxEqSin p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring
/-- 环化简，把积化为和 -/
theorem mulEqInt2 {K:Set EuPl} (hK:IsBounded K) (a:ℝ) :
    2*sinA K = (∫ θ in a..a+π, valEqZero7 K θ) + ∫ θ in a+π..a+π+π, valEqZero7 K θ := by
  have hc := cont3 hK
  have h := (periodicA K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), sinA, h, add_assoc,
    ← two_mul π]
  ring
/-- 将2*sinA K展开为积分 -/
theorem mulEqInt {K:Set EuPl} (hK:IsBounded K) :
    2*sinA K = ∫ θ in (0:ℝ)..0+π, (valEqZero7 K θ+valEqZero7 K (θ+π)) := by
  have hc := cont3 hK
  rw [mulEqInt2 hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (valEqZero7 K) π]
/-- 核验素数泛函中的θ -/
theorem intgBd4 {f g:ℝ → ℝ} {a b:ℝ} (hab:a ≤ b) (hf:Continuous f) (hg:Continuous g)
    (h: ∀ θ ∈ Set.Icc a b, f θ ≤ g θ): ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h
/-- 核验素数泛函中的θ -/
theorem int10 {f g:ℝ → ℝ} {a b:ℝ} (hab:a ≤ b) (h: ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)
/-- 推出(b-a)*c≤∫ θ in a..b,f θ -/
theorem mulLeInt {f:ℝ → ℝ} {a b c:ℝ} (hab:a ≤ b) (hf:Continuous f)
    (h: ∀ θ ∈ Set.Icc a b, c ≤ f θ):(b-a)*c ≤ ∫ θ in a..b, f θ := by
  simpa using intgBd4 hab continuous_const hf h
/-- 线性组合得sinA K≤sinA K'+π*δ -/
theorem addBd65 {K K':Set EuPl} (hK:IsBounded K) (hK':IsBounded K') (p:EuPl) (δ:ℝ)
    (h: ∀ θ, valEqZero7 K θ ≤ valEqZero7 K' θ+cosSin θ p+δ):sinA K ≤ sinA K'+π*δ := by
  have hc := cont3 hK'
  have hp := contGtSin p
  have hint := intgBd4 two_pi_pos.le (cont3 hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), cosEqZero2,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold sinA
  linarith
/-- 推出sinA A-sinA B≤sinA C-sinA D -/
theorem subBd13 {A B C D:Set EuPl} (hA:IsBounded A) (hB:IsBounded B) (hC:IsBounded C)
    (hD:IsBounded D) (h: ∀ θ, valEqZero7 A θ-valEqZero7 B θ ≤ valEqZero7 C θ-valEqZero7 D θ):sinA A-sinA B ≤ sinA C-sinA D := by
  have hint := intgBd4 two_pi_pos.le ((cont3 hA).fun_sub (cont3 hB))
    ((cont3 hC).fun_sub (cont3 hD)) fun θ _ => h θ
  rw [integral_sub ((cont3 hA).intervalIntegrable _ _) ((cont3 hB).intervalIntegrable _ _),
    integral_sub ((cont3 hC).intervalIntegrable _ _) ((cont3 hD).intervalIntegrable _ _)] at hint
  unfold sinA
  linarith
end APF.FlatR.SinCosTh
end
end

/- P.M41432 -/
section
open Finset Real
noncomputable section
namespace APF.ForTranscendental.StarH
open FlatR FlatR.SinCosTh
variable {V:Type} [Fintype V] [Nonempty V]
/-- 归纳时用和式控制两项之差 -/
private theorem rangeLeInd (g:ℕ → ℝ) {a b:ℕ} (h:a ≤ b) :
    |g b-g a| ≤ ∑ k ∈ range b, |g (k+1)-g k| - ∑ k ∈ range a, |g (k+1)-g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b+1)) (g b) (g a)]
/-- 用和式控制差 -/
theorem mulLeRange (g:ℕ → ℝ) {n i j:ℕ} (hn:g n = g 0) (hi:i ≤ n) (hj:j ≤ n) :
    2 * |g i-g j| ≤ ∑ k ∈ range n, |g (k+1)-g k| := by
  wlog hij:i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := rangeLeInd g (Nat.zero_le i)
  have h2 := rangeLeInd g hij
  have h3 := rangeLeInd g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith
/-- 要求素数泛函中传递p条件 -/
def AtTopHQ (y:V → EuPl) (θ:ℝ) (p:EuPl):Prop := p ∈ Set.range y ∧ ∀ v, cosSin θ (y v) ≤ cosSin θ p
omit [Fintype V] [Nonempty V] in
/-- 按定义得cosSin θ q≤cosSin θ p -/
theorem AtTopHQ.le {y:V → EuPl} {θ θ':ℝ} {p q:EuPl} (hp:AtTopHQ y θ p) (hq:AtTopHQ y θ' q) :
    cosSin θ q ≤ cosSin θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v
/-- 将valEqZero7值化为cosSin θ p -/
theorem AtTopHQ.posEqSin {y:V → EuPl} {θ:ℝ} {p:EuPl} (hp:AtTopHQ y θ p):valEqZero7 (Set.range y) θ = cosSin θ p :=
  le_antisymm (rangeLeC hp.2) (cosBd (isBddRange y) hp.1 θ)
/-- 选取函数P满足AtTopHQ -/
theorem atTopE (y:V → EuPl): ∃ P:ℝ → EuPl, (∀ θ, AtTopHQ y θ (P θ)) ∧ P (2*π) = P 0 := by
  choose pick hMonomialE using fun g:EuPl → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (cosSin θ)), fun θ => ⟨⟨_, rfl⟩, hMonomialE _⟩, ?_⟩
  have:cosSin (2*π) = cosSin 0 := by
    funext p
    simp [cosSin]
  simp only [this]
/-- 环化简，把积化为差 -/
private theorem sin2 (φ a b:ℝ) (e:EuPl) :
    sin (b-a)*cosSin φ e = sin (b-φ)*cosSin a e-sin (a-φ)*cosSin b e := by
  simp only [cosSin, sin_sub]
  ring
omit [Fintype V] [Nonempty V] in
/-- 分情形得cosSin φ q≤cosSin φ p -/
theorem AtTopHQ.normLeSingle {y:V → EuPl} {φ a b:ℝ} {p q:EuPl} (hp:AtTopHQ y a p) (hq:AtTopHQ y b q) (ha:φ ≤ a) (hab:a < b)
    (hb:b ≤ φ+π):cosSin φ q ≤ cosSin φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos:0 < sin (b-a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1:0 ≤ sin (b-φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2:0 ≤ sin (a-φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3:cosSin a (q-p) ≤ 0 := by rw [cosSinE]; linarith [hp.le hq]
  have h4:0 ≤ cosSin b (q-p) := by rw [cosSinE]; linarith [hq.le hp]
  have h5:sin (b-a)*cosSin φ (q-p) ≤ 0 := by
    rw [sin2]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have h6Aux := nonpos_of_mul_nonpos_right h5 hpos
  rw [cosSinE] at h6Aux
  linarith
/-- 按条件分段定义lLeSr -/
private def lLeSr (f:ℝ → ℝ) (φ M m θ:ℝ):ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ+π then 2*M-f θ else 2*M+2*m+f θ
omit [Nonempty V] in
/-- 分类时用差控制两项之差 -/
private theorem cosRange {y:V → EuPl} {P:ℝ → EuPl} (hP: ∀ θ, AtTopHQ y θ (P θ)) {φ a b:ℝ}
    (hφ:φ ∈ Set.Ico 0 π) (ha:0 ≤ a) (hab:a < b) (hb:b ≤ 2*π) :
    |cosSin φ (P b)-cosSin φ (P a)| ≤
      lLeSr (fun θ => cosSin φ (P θ)) φ (valEqZero7 (Set.range y) φ) (valEqZero7 (Set.range y) (φ+π)) b -
      lLeSr (fun θ => cosSin φ (P θ)) φ (valEqZero7 (Set.range y) φ) (valEqZero7 (Set.range y) (φ+π)) a := by
  have hM: ∀ θ, cosSin φ (P θ) ≤ valEqZero7 (Set.range y) φ := fun θ => cosBd (isBddRange y) (hP θ).1 φ
  have hm: ∀ θ, -cosSin φ (P θ) ≤ valEqZero7 (Set.range y) (φ+π) := fun θ =>
    cosSin2 φ (P θ) ▸ cosBd (isBddRange y) (hP θ).1 (φ+π)
  have existsMatrixFinrank:b ≤ φ → cosSin φ (P a) ≤ cosSin φ (P b) := fun h => by
    have := (hP a).normLeSingle (φ := φ-π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => cosSin2 (φ-π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down:φ < a → b ≤ φ+π → cosSin φ (P b) ≤ cosSin φ (P a) := fun h h' => (hP a).normLeSingle (hP b) h.le hab h'
  have valBd25:φ+π < a → cosSin φ (P a) ≤ cosSin φ (P b) := fun h => by
    have := (hP a).normLeSingle (φ := φ+π) (hP b) h.le hab (by linarith [hφ.1])
    rw [cosSin2, cosSin2] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [lLeSr]
  by_cases h1:b ≤ φ
  · have := existsMatrixFinrank h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2:b ≤ φ+π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := valBd25 (not_le.1 h4)
    constructor <;> linarith
omit [Nonempty V] in
/-- 以乘2的积约束和式 -/
theorem rangeBd46 {y:V → EuPl} {P:ℝ → EuPl} (hP: ∀ θ, AtTopHQ y θ (P θ)) (hP0:P (2*π) = P 0) {n:ℕ}
    {t:ℕ → ℝ} (ht:StrictMono t) (h0:t 0 = 0) (hn:t n = 2*π) (φ:ℝ) :
    ∑ i ∈ range n, |cosSin φ (P (t (i+1))-P (t i))| ≤
      2*(valEqZero7 (Set.range y) φ+valEqZero7 (Set.range y) (φ+π)) := by
  have hper:Function.Periodic (fun φ => 2*(valEqZero7 (Set.range y) φ+valEqZero7 (Set.range y) (φ+π)) -
      ∑ i ∈ range n, |cosSin φ (P (t (i+1))-P (t i))|) π := fun φ => by
    simp only [cosSin2, abs_neg]
    rw [add_assoc φ, ← two_mul π, periodicA, add_comm (valEqZero7 _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := lLeSr (fun θ => cosSin ψ (P θ)) ψ (valEqZero7 (Set.range y) ψ) (valEqZero7 (Set.range y) (ψ+π)) with hG
  calc ∑ i ∈ range n, |cosSin ψ (P (t (i+1))-P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i+1))-G (t i)) := sum_le_sum fun i hi => by
        rw [cosSinE]
        exact cosRange hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2*π)-G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, lLeSr]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring
/-- 选取i控制距离 -/
private theorem genEqEval {n:ℕ} (hn:0 < n) {θ:ℝ} (hθ:θ ∈ Set.Ico 0 (2*π)) :
    ∃ i ≤ n, dist θ (i*(2*π/n)) ≤ 2*π/n := by
  have hn':(0:ℝ) < n := Nat.cast_pos.2 hn
  have hα:0 < 2*π/n := div_pos two_pi_pos hn'
  have hq:0 ≤ θ/(2*π/n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ/(2*π/n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ/(2*π/n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
/-- 线性组合证使p n与p 0相等 -/
theorem range55 (y:V → EuPl) {η:ℝ} (hη:0 < η): ∃ (n:ℕ) (p:ℕ → EuPl), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |cosSin φ (p (i+1)-p i)| ≤ 2*(valEqZero7 (Set.range y) φ+valEqZero7 (Set.range y) (φ+π))) ∧
    ∀ θ, ∃ i ≤ n, valEqZero7 (Set.range y) θ ≤ cosSin θ (p i)+η := by
  obtain ⟨P, hP, hP0⟩ := atTopE y
  obtain ⟨R, hR0Aux, hR⟩ := (isBddRange y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4*R*(2*π)/η)
  have hn':(0:ℝ) < n := lt_trans (by positivity) hn
  have hα:0 < 2*π/n := div_pos two_pi_pos hn'
  have hend:(n:ℝ)*(2*π/n) = 2*π := mul_div_cancel₀ _ hn'.ne'
  have finsuppSingle_53:4*R*(2*π/n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i*(2*π/n)), by simp [hend, hP0], ?_, fun θ => ?_⟩
  · exact rangeBd46 hP hP0 (t := fun i => i*(2*π/n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) hend
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have hform: ∀ q, cosSin θ q = cosSin (θ-k • (2*π)) q := fun q => by
    simp only [cosSin, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := genEqEval (Nat.cast_pos.1 hn') hk
  have homMove: ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ-k • (2*π)) (i*(2*π/n)) ≤ 2*R*(2*π/n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, rangeLeC fun v => ?_⟩
  have h1 := cosBd2 (θ-k • (2*π)) (i*(2*π/n)) (y v)
  have h2 := cosBd2 (i*(2*π/n)) (θ-k • (2*π)) (P (i*(2*π/n)))
  rw [dist_comm] at h2
  rw [hform, hform]
  linarith [(hP (i*(2*π/n))).2 v, homMove _ ⟨v, rfl⟩, homMove _ (hP (i*(2*π/n))).1]
end APF.ForTranscendental.StarH
end
end

/- P.M01877 -/
section
open Finset Real
noncomputable section
namespace APF.ForTranscendental.StarH
open FlatR FlatR.SinCosTh
/-- 选取r控制0 -/
private theorem cosEqK (f:EuPl →L[ℝ] ℝ): ∃ r θ:ℝ, 0 ≤ r ∧ ∀ p, f p = r*cosSin θ p := by
  let z:ℂ := ⟨f !₂[1, 0], f !₂[0, 1]⟩
  refine ⟨‖z‖, z.arg, norm_nonneg z, fun p => ?_⟩
  have hp:p = p 0 • !₂[1, 0]+p 1 • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  have h0: ‖z‖ * cos z.arg = f !₂[1, 0] := Complex.norm_mul_cos_arg z
  have h1: ‖z‖ * sin z.arg = f !₂[0, 1] := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, ← h0, ← h1, cosSin, smul_eq_mul, smul_eq_mul]
  ring
/-- 反证得p∈convexHull ℝ K -/
theorem pHull {K:Set EuPl} (hK:K.Finite) {p:EuPl}
    (h: ∀ θ, ∃ q ∈ K, cosSin θ p ≤ cosSin θ q):p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hf, hu⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ K) (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hθ⟩ := cosEqK f
  obtain ⟨q, hq, hpq⟩ := h θ
  have := hf q (subset_convexHull ℝ K hq)
  rw [hθ] at this hu
  linarith [mul_le_mul_of_nonneg_left hpq hr]
/-- 证明e i连续 -/
theorem contGtRange (n:ℕ) (e:ℕ → EuPl):Continuous fun θ => ∑ i ∈ range n, |cosSin θ (e i)| :=
  continuous_finsetSum _ fun i _ => (contGtSin (e i)).abs
/-- 逐项，把积分化为积 -/
theorem range139 (n:ℕ) (e:ℕ → EuPl) :
    ∫ θ in (0:ℝ)..0+π, ∑ i ∈ range n, |cosSin θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ => (contGtSin (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => cosEqNorm (e i) 0
/-- 证明θ+π连续 -/
theorem contGtAdd {K:Set EuPl} (hK:Bornology.IsBounded K) :
    Continuous fun θ => valEqZero7 K θ+valEqZero7 K (θ+π) :=
  (cont3 hK).add ((cont3 hK).comp (continuous_add_const π))
/-- 用2*sinA K控制和式 -/
theorem rangeLeMul4 {K:Set EuPl} (hK:Bornology.IsBounded K) {n:ℕ} {e:ℕ → EuPl}
    (h: ∀ φ, ∑ i ∈ range n, |cosSin φ (e i)| ≤ 2*(valEqZero7 K φ+valEqZero7 K (φ+π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2*sinA K := by
  have hint := intgBd4 (a := 0) (b := 0+π) (by linarith [pi_pos]) (contGtRange n e)
    (continuous_const.fun_mul (contGtAdd hK)) fun θ _ => h θ
  rw [range139, intervalIntegral.integral_const_mul, ← mulEqInt hK] at hint
  linarith
/-- 用和式控制乘2的积 -/
theorem mulLeRange2 {K:Set EuPl} (hK:Bornology.IsBounded K) {n:ℕ} {e:ℕ → EuPl} {δ:ℝ}
    (h: ∀ φ, 2*(valEqZero7 K φ+valEqZero7 K (φ+π)) ≤ ∑ i ∈ range n, |cosSin φ (e i)| + δ) :
    2*sinA K ≤ ∑ i ∈ range n, ‖e i‖ + π*δ/2 := by
  have hint := intgBd4 (a := 0) (b := 0+π) (by linarith [pi_pos])
    (continuous_const.fun_mul (contGtAdd hK)) ((contGtRange n e).fun_add continuous_const)
    fun θ _ => h θ
  rw [intervalIntegral.integral_add ((contGtRange n e).intervalIntegrable _ _) intervalIntegrable_const,
    range139, intervalIntegral.integral_const_mul, ← mulEqInt hK,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith
end APF.ForTranscendental.StarH
end
end

/- P.M01043 -/
section
open Finset Filter Topology
namespace APF
namespace Flat
open FlatR FlatR.SinCosTh ForTranscendental.StarH Real
variable {V:Type} [Fintype V] [Nonempty V]
omit [Nonempty V] in
/-- 化简得Vleft y=sinA (Set.range y) -/
private theorem vleftEqRange4 (y:V → EuPl):Vleft y = sinA (Set.range y) := by
  simp only [Vleft, sinA, rangeEqCos]
/-- 双向比较核对valEqZero7的等式 -/
private theorem range237 (y:V → EuPl) (θ:ℝ) :
    valEqZero7 (Set.range fun v => -y v) θ = valEqZero7 (Set.range y) (θ+π) := by
  have h: ∀ v, cosSin θ (-y v) = cosSin (θ+π) (y v) := fun v => by
    rw [cosSin2, ← zero_sub, cosSinE, cosEqZero, zero_sub]
  exact le_antisymm (rangeLeC fun v => (h v).trans_le (cosLeRange y v (θ+π)))
    (rangeLeC fun v => (h v).symm.trans_le (cosLeRange (fun v => -y v) v θ))
/-- 环化简，将Vleft值化为Vleft y -/
theorem vleft6 (y:V → EuPl):Vleft (fun v => -y v) = Vleft y := by
  have h := mulEqInt2 (isBddRange y) π
  have hc := contRange y
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at h
  rw [vleftEqRange4, vleftEqRange4, sinA]
  simp only [range237]
  rw [intervalIntegral.integral_comp_add_right (valEqZero7 (Set.range y)), zero_add,
    show 2*π+π = π+π+π by ring, ← h]
  ring
/-- 用和定义maxIdealId -/
private noncomputable def maxIdealId (y:V → EuPl) (δ:ℝ) (q:V × Bool × Bool):EuPl :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]
omit [Nonempty V] in
/-- 分类时用valEqZero7控制和 -/
private theorem addLeRange2 (y:V → EuPl) {δ:ℝ} (hδ:0 ≤ δ) (v:V) (θ:ℝ) :
    cosSin θ (y v)+δ ≤ valEqZero7 (Set.range (maxIdealId y δ)) θ := by
  refine le_trans ?_ (cosLeRange (maxIdealId y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ)
  have habs: ∀ x:ℝ, (if decide (0 ≤ x) then δ else -δ)*x = δ * |x| := fun x => by
    by_cases hx:0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  have honeA:1 ≤ |cos θ| + |sin θ| := by
    have h1:cos θ^2 ≤ |cos θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one θ)
    have h2:sin θ^2 ≤ |sin θ| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)
    linarith [cos_sq_add_sin_sq θ]
  rw [maxIdealId, cosSin3, cosEqCos, habs, habs]
  linarith [mul_le_mul_of_nonneg_left honeA hδ]
/-- 分类时用和控制sinA -/
private theorem rangeBd33 (y:V → EuPl) {δ:ℝ} (hδ:0 ≤ δ) :
    sinA (Set.range (maxIdealId y δ)) ≤ sinA (Set.range y)+π*(2*δ) := by
  have hle: ∀ (b:Bool) (x:ℝ), |x| ≤ 1 → (if b then δ else -δ)*x ≤ δ := fun b x hx => by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hδ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hδ
    split_ifs <;> linarith
  refine addBd65 (isBddRange _) (isBddRange y) 0 _ fun θ => rangeLeC fun q => ?_
  rw [maxIdealId, cosSin3, cosEqCos, cosEqZero]
  linarith [cosLeRange y q.1 θ, hle q.2.1 _ (abs_cos_le_one θ), hle q.2.2 _ (abs_sin_le_one θ)]
/-- 选取n控制和式 -/
theorem rangeLeVleft (y:V → EuPl) {ε:ℝ} (hε:0 < ε): ∃ (n:ℕ) (v:ℕ → EuPl),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i+1))+dist (v n) (v 0) ≤ 2*(Vleft y+ε) := by
  have hδ:0 < ε/(2*π) := div_pos hε two_pi_pos
  obtain ⟨n, p, hclosed, hvar, valuationAlgebraMap_5⟩ := range55 (maxIdealId y (ε/(2*π))) hδ
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine pHull ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := valuationAlgebraMap_5 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [addLeRange2 y hδ.le v θ]⟩
  · have h1 := rangeLeMul4 (isBddRange _) hvar
    have h2 := rangeBd33 y hδ.le
    rw [show π*(2*(ε/(2*π))) = ε by field_simp] at h2
    simp only [dist_comm (p _) (p (_+1)), dist_eq_norm (p (_+1))]
    rw [hclosed, dist_self, vleftEqRange4]
    linarith
/-- 选取q实现和等式 -/
private theorem rangeEqMidpt (y:V → EuPl) (θ:ℝ): ∃ q:V × V,
    valEqZero7 (Set.range y) θ+valEqZero7 (Set.range y) (θ+π) = 2*cosSin θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := atTopE y
  obtain ⟨u, hu⟩ := (hP θ).1
  obtain ⟨v, hvAux⟩ := (hP (θ+π)).1
  refine ⟨(u, v), ?_⟩
  rw [(hP θ).posEqSin, (hP (θ+π)).posEqSin, ← hu, ← hvAux, cosSin2, midpoint_eq_smul_add, cosSin4,
    ← sub_eq_add_neg (y u), cosSinE, invOf_eq_inv]
  ring
omit [Fintype V] [Nonempty V] in
/-- 逐项比较两侧和式 -/
private theorem sumBd109 {n:ℕ} (e:Fin n → EuPl) (b:Fin n → Bool) (θ:ℝ) :
    4*cosSin θ (-(∑ i, (1/4:ℝ) • e i) + ∑ i, (if b i then (1/2:ℝ) • e i else 0)) ≤
      ∑ i, |cosSin θ (e i)| := by
  have hsum: ∀ f:Fin n → EuPl, cosSin θ (∑ i, f i) = ∑ i, cosSin θ (f i) := fun f =>
    map_sum (⟨⟨cosSin θ, cosEqZero θ⟩, cosSin3 θ⟩:EuPl →+ ℝ) f univ
  rw [neg_add_eq_sub, cosSinE, hsum, hsum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [cosSin4, cosSin4]
    linarith [le_abs_self (cosSin θ (e i))]
  · rw [cosSin4, cosEqZero]
    linarith [neg_le_abs (cosSin θ (e i))]
/-- 选取n控制Vleft y-ε -/
theorem convexLeSum (y:V → EuPl) {ε:ℝ} (hε:0 < ε): ∃ (n:ℕ) (c:EuPl) (s:Fin n → EuPl),
    (∀ b:Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p:V × V => midpoint ℝ (y p.1) (-y p.2))) ∧ Vleft y-ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hclosed, hvar, valuationAlgebraMap_5⟩ := range55 y (div_pos hε pi_pos)
  let e:ℕ → EuPl := fun i => p (i+1)-p i
  refine ⟨n, -(∑ i:Fin n, (1/4:ℝ) • e i), fun i => (1/2:ℝ) • e i, fun b => ?_, ?_⟩
  · refine pHull (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := rangeEqMidpt y θ
    have h1 := sumBd109 (fun i:Fin n => e i) b θ
    rw [Fin.sum_univ_eq_sum_range (fun i => |cosSin θ (e i)|)] at h1
    exact ⟨_, ⟨q, rfl⟩, by linarith [hvar θ]⟩
  · have hlen := mulLeRange2 (isBddRange y) (n := n) (e := e) (δ := 4*(ε/π)) fun φ => by
      obtain ⟨i, hi, h1⟩ := valuationAlgebraMap_5 φ
      obtain ⟨j, hj, h2⟩ := valuationAlgebraMap_5 (φ+π)
      have h3 := mulLeRange (fun i => cosSin φ (p i)) (congrArg _ hclosed) hi hj
      rw [cosSin2] at h2
      simp only [e, cosSinE]
      linarith [le_abs_self (cosSin φ (p i)-cosSin φ (p j))]
    rw [show π*(4*(ε/π))/2 = 2*ε by field_simp; ring] at hlen
    simp only [norm_smul, Real.norm_eq_abs, abs_one_div, abs_two, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖e i‖), vleftEqRange4]
    linarith
end Flat
end APF
end

/- P.M09981 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.UnusedHull
/-- 清分母时用和控制δ -/
theorem addBd257 {α β L t δ ρ:ℝ} (hL:0 < L) (hs:L ≤ α+β) (ht:t*(α+β) = α) (hρ:0 < ρ)
    (hδ:δ^2 ≤ (1-t)*α^2+t*β^2-t*(1-t)*L^2) :
    δ ≤ ρ+(L/(4*ρ)+1/2)*(α+β-L) := by
  obtain ⟨ξ, hξ⟩: ∃ ξ, α+β = L+ξ := ⟨α+β-L, by ring⟩
  have hValueNeZero_17:0 ≤ ξ := by linarith
  have hα:α = t*(L+ξ) := by rw [← hξ, ht]
  have hβ:β = (1-t)*(L+ξ) := by linarith
  have h1:(1-t)*α^2+t*β^2-t*(1-t)*L^2 = t*(1-t)*(ξ*(2*L+ξ)) := by
    rw [hα, hβ]; ring
  have h2:t*(1-t)*(ξ*(2*L+ξ)) ≤ 1/4*(ξ*(2*L+ξ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (t-1/2)]) (by positivity)
  obtain ⟨k, hk⟩: ∃ k, L/(4*ρ) = k := ⟨_, rfl⟩
  have hk0Aux:0 ≤ k := hk ▸ by positivity
  have sqrt22:L = 4*ρ*k := by rw [← hk]; field_simp
  rw [hk, hξ, add_sub_cancel_left]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3:(ρ+(k+1/2)*ξ)^2 =
      1/4*(ξ*(2*L+ξ))+(ρ^2+ρ*ξ+(k^2+k)*ξ^2) := by rw [sqrt22]; ring
  have h4:0 ≤ ρ^2+ρ*ξ+(k^2+k)*ξ^2 := by positivity
  linarith
/-- 清分母时用α*a+β*M控制和 -/
theorem lamLeAdd {α β L t δ ρ a M c lam η:ℝ} (hα:0 ≤ α) (hβ:0 ≤ β) (hL:0 < L) (hs:L ≤ α+β)
    (ht0Aux:0 ≤ t) (ht:t*(α+β) = α) (hρ:0 < ρ)
    (hδ:δ^2 ≤ (1-t)*α^2+t*β^2-t*(1-t)*L^2) (ha:M+c/L-η ≤ a) (hc:0 ≤ c)
    (hη:0 ≤ η) (hlam:0 ≤ lam) (hM:η+lam*(L/(4*ρ)+1/2) ≤ M) :
    M*L+t*c-(η*L+lam*ρ)+lam*δ ≤ α*a+β*M := by
  have h1 := mul_le_mul_of_nonneg_left (addBd257 hL hs ht hρ hδ) hlam
  have h2 := mul_le_mul_of_nonneg_left ha hα
  have h3:t*c ≤ α*(c/L) := by
    have:t*L ≤ α := (mul_le_mul_of_nonneg_left hs ht0Aux).trans_eq ht
    calc t*c = t*L*(c/L) := by field_simp
      _ ≤ α*(c/L) := mul_le_mul_of_nonneg_right this (by positivity)
  have h4 := mul_le_mul_of_nonneg_right hM (sub_nonneg.2 hs)
  have h5 := mul_nonneg hη hβ
  linarith
/-- 选取t使t*(α+β)=α -/
theorem suppNeAeval {α β L:ℝ} (hα:0 ≤ α) (hβ:0 ≤ β) (hL:0 < L) (hs:L ≤ α+β) :
    ∃ t:Set.Icc (0:ℝ) 1, t*(α+β) = α := by
  have h:0 < α+β := hL.trans_le hs
  exact ⟨⟨α/(α+β), by positivity, (div_le_one h).2 (by linarith)⟩, div_mul_cancel₀ _ h.ne'⟩
/-- 选取t控制和 -/
theorem algEqDep {P:Type} (F:TensVal P) (k w x:P) (pt:Set.Icc (0:ℝ) 1 → P) {L ρ a M c lam η:ℝ}
    (hL:0 < L) (hkx:F.d k x = L) (hptAux: ∀ t, F.d k (pt t) = t*L ∧ F.d (pt t) x = (1-t)*L) (hρ:0 < ρ)
    (ha:M+c/L-η ≤ a) (hc:0 ≤ c) (hη:0 ≤ η) (hlam:0 ≤ lam) (hM:η+lam*(L/(4*ρ)+1/2) ≤ M) :
    ∃ t:Set.Icc (0:ℝ) 1,
      M*L+t*c-(η*L+lam*ρ)+lam*F.d w (pt t) ≤ F.d k w*a+F.d w x*M := by
  have hs:L ≤ F.d k w+F.d w x := hkx ▸ F.addBd12 k w x
  obtain ⟨t, ht⟩ := suppNeAeval (F.valNonneg14 k w) (F.valNonneg14 w x) hL hs
  have hcnAux := F.distBd5 t.2 (hkx ▸ (hptAux t).1) (hkx ▸ (hptAux t).2) w
  rw [hkx, F.orCommEq (pt t), F.orCommEq x] at hcnAux
  exact ⟨t, lamLeAdd (F.valNonneg14 k w) (F.valNonneg14 w x) hL hs t.2.1 ht hρ hcnAux ha hc hη hlam hM⟩
/-- 线性组合证最终满足和条件 -/
theorem logPos13 {η:ℝ} (hη:0 < η): ∀ᶠ m:ℕ in atTop, ∀ s:ℝ, 0 ≤ s → ∃ d:ℕ, 0 < d ∧
    Real.log m+s-η ≤ Real.log d ∧ Real.log d ≤ Real.log m+s := by
  have hlt:Real.exp (-η) < 1 := (Real.exp_lt_exp.2 (neg_lt_zero.2 hη)).trans_eq Real.exp_zero
  have htRank := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/(1-Real.exp (-η)))
  filter_upwards [htRank, eventually_gt_atTop 0] with m hm hm0 s hs
  have hm1:(1:ℝ) ≤ m := by exact_mod_cast hm0
  have hx:(m:ℝ) ≤ m*Real.exp s := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hs)
  have hd:0 < ⌊m*Real.exp s⌋₊ := Nat.floor_pos.2 (hm1.trans hx)
  have diffExp:Real.log (m*Real.exp s) = Real.log m+s := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  refine ⟨_, hd, ?_, diffExp ▸ Real.log_le_log (by exact_mod_cast hd) (Nat.floor_le (by positivity))⟩
  rw [← diffExp, sub_eq_add_neg, ← Real.log_exp (-η), ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have h1 := (div_le_iff₀ (sub_pos.2 hlt)).1 (hm.trans hx)
  linarith [Nat.lt_floor_add_one (m*Real.exp s)]
end APF.FlatR.UnusedHull
end
end
