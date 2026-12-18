import Conjectures.Goldbach.AlreadRationalRadical.RenamingProjections
import Conjectures.Goldbach.AlreadRationalRadical.EquivariantSystems
import Conjectures.Goldbach.AlreadRationalRadical.CellFiltrationLimits

/-! 利用低位数字和模运算编码事件，研究成对变量能否由变换后的坐标恢复。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M07926 -/
section
open Filter
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
section Digits
variable (p:ℕ)
/-- 取lowDigits为x.val:ZMod (p^j) -/
def lowDigits (j:ℕ) {q:ℕ} (x:ZMod q):ZMod (p^j) := (x.val:ZMod (p^j))
/-- 取值为(x.val/p^i:ℕ):ZMod p -/
def digitAt (i:ℕ) {q:ℕ} (x:ZMod q):ZMod p := ((x.val/p^i:ℕ):ZMod p)
/-- 构造剩余类down -/
def down (j:ℕ) (x:ZMod (p^(j+1))):ZMod (p^j) := ((x.val/p:ℕ):ZMod (p^j))
/-- 构造剩余类up -/
def up (j:ℕ) (x:ZMod (p^j)):ZMod (p^(j+1)) := ((p*x.val:ℕ):ZMod (p^(j+1)))
variable {p} [Fact p.Prime]
/-- 把lowDigits化为ZMod.castHom -/
private theorem polyEqMod7 {j n:ℕ} (h:j ≤ n) (x:ZMod (p^n)) :
    lowDigits p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p^j)) x := by
  rw [lowDigits, ZMod.natCast_val, ZMod.castHom_apply]
/-- 素幂滤过中p为正 -/
private theorem aId:0 < p := (Fact.out:p.Prime).pos
/-- 将lowDigits值化为v -/
private theorem polyEqV {j n:ℕ} (h:j ≤ n) (v:ℕ):lowDigits p j (v:ZMod (p^n)) = v := by
  rw [polyEqMod7 h, map_natCast]
omit [Fact (Nat.Prime p)] in
/-- 把val化为幂 -/
private theorem red9 (j:ℕ) {q:ℕ} (x:ZMod q):(lowDigits p j x).val = x.val % p^j := ZMod.val_natCast _ _
omit [Fact (Nat.Prime p)] in
/-- 把val化为商 -/
private theorem zEqPow13 (i:ℕ) {q:ℕ} (x:ZMod q):(digitAt p i x).val = x.val/p^i % p := ZMod.val_natCast _ _
/-- 用幂律得(down p j x).val=x.val/p -/
private theorem zLtEq (j:ℕ) (x:ZMod (p^(j+1))):(down p j x).val = x.val/p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
/-- 将digitAt值化为v/p^i:ℕ -/
private theorem zMod26 {i n:ℕ} (h:i < n) (v:ℕ):digitAt p i (v:ZMod (p^n)) = (v/p^i:ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [digitAt, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
omit [Fact (Nat.Prime p)] in
/-- 用幂律，将down值化为v/p:ℕ -/
private theorem zMod238 (j v:ℕ):down p j (v:ZMod (p^(j+1))) = (v/p:ℕ) := by
  rw [down, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
/-- 由ZMod.castHom构造zMod112 -/
private def zMod112 (p n:ℕ):ZMod (p^(n+1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
/-- 改写得digitAt p 0 x=zMod112 p n x -/
private theorem zModE8 {n:ℕ} (x:ZMod (p^(n+1))):digitAt p 0 x = zMod112 p n x := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.natCast_val, zMod112, ZMod.castHom_apply]
/-- 用congrArg推出Sm3 -/
private theorem cardCongrGt {Γ Δ Θ:Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e:Γ → Δ} {f:Δ → Θ}
    (he:Function.Bijective e) (hf:Sm3 f):Sm3 fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
/-- 由同余性证函数为单射 -/
private theorem injGtMod13 (j:ℕ) :
    Function.Injective fun x:ZMod (p^(j+1)) => (digitAt p 0 x, down p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [zEqPow13, zLtEq, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
/-- 证明lowDigits保持加法 -/
theorem polyId2L {j n:ℕ} (h:j ≤ n) (x y:ZMod (p^n)):lowDigits p j (x+y) = lowDigits p j x+lowDigits p j y := by
  rw [polyEqMod7 h, polyEqMod7 h, polyEqMod7 h, map_add]
/-- 证明lowDigits保持乘法 -/
theorem polyIdL {j n:ℕ} (h:j ≤ n) (x y:ZMod (p^n)):lowDigits p j (x*y) = lowDigits p j x*lowDigits p j y := by
  rw [polyEqMod7 h, polyEqMod7 h, polyEqMod7 h, map_mul]
/-- 把lowDigits化为ZMod.castHom -/
theorem polyEqMod {j n:ℕ} (h:j ≤ n) (x:ZMod (p^n)) :
    lowDigits p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p^j)) x := polyEqMod7 h x
/-- 推出lowDigits p n x=x -/
theorem polyEqX {n:ℕ} (x:ZMod (p^n)):lowDigits p n x = x := ZMod.natCast_zmod_val x
/-- 合并嵌套的lowDigits -/
theorem poly5 {i j n:ℕ} (h:i ≤ j) (_h':j ≤ n) (x:ZMod (p^n)):lowDigits p i (lowDigits p j x) = lowDigits p i x :=
  polyEqV h _
/-- 化简证lowDigits的等价判据 -/
theorem polyIffCoeff {j n:ℕ} (h:j ≤ n) (x y:ZMod (p^n)) :
    lowDigits p j x = lowDigits p j y ↔ (p:ZMod (p^n))^j ∣ x-y := by
  rw [polyEqMod7 h, polyEqMod7 h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← polyEqMod7 h, lowDigits, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p^n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
/-- 改写证lowDigits为单位 -/
theorem isUnitPoly {j n:ℕ} (h:j ≤ n) {x:ZMod (p^n)} (hx:IsUnit x):IsUnit (lowDigits p j x) := by
  rw [polyEqMod7 h]
  exact hx.map _
/-- 改写得IsUnit x↔digitAt p 0 x≠0 -/
theorem isUnitIffMod {n:ℕ} (x:ZMod (p^(n+1))):IsUnit x ↔ digitAt p 0 x ≠ 0 := by
  rw [digitAt, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out:p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
/-- 核对lowDigits对digitAt的影响 -/
theorem zModE7 {i j n:ℕ} (h:i < j) (_h':j ≤ n) (x:ZMod (p^n)):digitAt p i (lowDigits p j x) = digitAt p i x :=
  zMod26 h _
/-- 用幂律核对digitAt的等式 -/
theorem zMod27 (i j:ℕ) (x:ZMod (p^(j+1))):digitAt p i (down p j x) = digitAt p (i+1) x := by
  rw [digitAt, zLtEq, Nat.div_div_eq_div_mul, ← pow_succ', digitAt]
/-- 证明digitAt保持加法 -/
theorem zMod5 {n:ℕ} (x y:ZMod (p^(n+1))):digitAt p 0 (x+y) = digitAt p 0 x+digitAt p 0 y := by
  simp only [zModE8, map_add]
/-- 证明digitAt保持乘法 -/
theorem zMod6 {n:ℕ} (x y:ZMod (p^(n+1))):digitAt p 0 (x*y) = digitAt p 0 x*digitAt p 0 y := by
  simp only [zModE8, map_mul]
/-- 用cardEqSubtype推出Sm3 -/
theorem polyMod {j n:ℕ} (h:j ≤ n):Sm3 (lowDigits p j:ZMod (p^n) → _) := by
  rw [funext (polyEqMod7 h)]
  exact cardEqSubtype (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
/-- 对n归纳证函数为单射 -/
private theorem injGtMod10 (n:ℕ) :
    Function.Injective fun (x:ZMod (p^n)) (i:Fin n) => digitAt p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => injGtMod13 n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [zMod27, Fin.val_succ] using congrFun h i.succ
/-- 化简证函数为双射 -/
private theorem bijGtMod11 (n:ℕ):Function.Bijective fun (x:ZMod (p^n)) (i:Fin n) => digitAt p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injGtMod10 n, by simp⟩
/-- 用幂律证函数为双射 -/
private theorem bijGtMod9 (j:ℕ) :
    Function.Bijective fun x:ZMod (p^(j+1)) => (digitAt p 0 x, down p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injGtMod13 j, by simp [pow_succ']⟩
/-- 构造Sm3所需见证 -/
theorem zZMod {i n:ℕ} (h:i < n):Sm3 (digitAt p i:ZMod (p^n) → _) :=
  (cardCongrGt (bijGtMod11 n)
    (cardEqSubtype (Pi.evalAddMonoidHom (fun _:Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
/-- 素幂滤过中有Sm3 (down p j) -/
theorem amMod (j:ℕ):Sm3 (down p j) :=
  (cardCongrGt (bijGtMod9 j)
    (cardEqSubtype (AddMonoidHom.snd (ZMod p) (ZMod (p^j))) Prod.snd_surjective) :)
/-- 素幂滤过中函数为双射 -/
theorem bijGtMod (n:ℕ):Function.Bijective fun (x:ZMod (p^n)) (i:Fin n) => digitAt p i x :=
  bijGtMod11 n
/-- 素幂滤过中函数为双射 -/
theorem bijGtMod2 (j:ℕ):Function.Bijective fun x:ZMod (p^(j+1)) => (digitAt p 0 x, down p j x) :=
  bijGtMod9 j
/-- 选取κ实现down p j (x+y)等式 -/
theorem zMod20 (j:ℕ): ∃ κ:ZMod p → ZMod p → ZMod (p^j), ∀ x y:ZMod (p^(j+1)),
    down p j (x+y) = down p j x+down p j y+κ (digitAt p 0 x) (digitAt p 0 y) := by
  refine ⟨fun a b => ((a.val+b.val)/p:ℕ), fun x y => ?_⟩
  have split:x.val+y.val = p*(x.val/p+y.val/p)+(x.val % p+y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast:x+y = (x.val+y.val:ℕ) := by simp
  rw [cast, zMod238, split, Nat.mul_add_div aId]
  simp [down, zEqPow13]
/-- 选取κ实现down p j (β*x)等式 -/
theorem zEqPoly (j:ℕ) (β:ZMod (p^(j+1))): ∃ κ:ZMod p → ZMod (p^j), ∀ x,
    down p j (β*x) = lowDigits p j β*down p j x+κ (digitAt p 0 x) := by
  refine ⟨fun a => (β.val*a.val/p:ℕ), fun x => ?_⟩
  have split:β.val*x.val = p*(β.val*(x.val/p))+β.val*(x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast:β*x = (β.val*x.val:ℕ) := by simp
  rw [cast, zMod238, split, Nat.mul_add_div aId, Nat.cast_add, Nat.cast_mul]
  simp only [lowDigits, down, zEqPow13, pow_zero, Nat.div_one]
/-- 验证和满足down -/
theorem addEqZMod (j:ℕ) (x:ZMod (p^(j+1))) (y:ZMod (p^j)) :
    down p j (x+up p j y) = down p j x+y ∧ digitAt p 0 (x+up p j y) = digitAt p 0 x := by
  have cast:x+up p j y = (x.val+p*y.val:ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, zMod238, Nat.add_mul_div_left _ _ aId, Nat.cast_add, ZMod.natCast_zmod_val, down]
  · rw [cast, zMod26 j.succ_pos]
    simp [digitAt]
/-- 改写得up p j (lowDigits p j x)=p*x -/
theorem polyEqMul (j:ℕ) (x:ZMod (p^(j+1))):up p j (lowDigits p j x) = p*x := by
  rw [up, red9, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
/-- 选取κ实现digitAt等式 -/
theorem zMod55 {σ:Type} [Fintype σ] {n i:ℕ} (hi:i < n+1) (a:σ → ZMod (p^(n+1))) :
    ∃ κ:(σ → ZMod (p^i)) → ZMod p, ∀ x:σ → ZMod (p^(n+1)),
      digitAt p i (∑ α, a α*x α) = ∑ α, digitAt p 0 (a α)*digitAt p i (x α)+κ fun α => lowDigits p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val*(r α).val)/p^i:ℕ), fun x => ?_⟩
  have split: ∑ α, (a α).val*(x α).val =
      p^i * ∑ α, (a α).val*((x α).val/p^i) + ∑ α, (a α).val*((x α).val % p^i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast: ∑ α, a α*x α = (∑ α, (a α).val*(x α).val:ℕ) := by simp
  rw [cast, zMod26 hi, split, Nat.mul_add_div (pow_pos aId i), Nat.cast_add, Nat.cast_sum]
  simp only [red9, digitAt, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits
section SubgroupCoreConditionCondition
/-- 由carrier和hh构造stabGL -/
def stabGL (R:Type) [CommRing R]:Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [mul_apply_eq_comp, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
/-- 定义ActsBelow -/
def stabGL.ActsBelow {R:Type} [CommRing R] (g:stabGL R) (n:ℕ):Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
/-- 分情形证明atTopSg -/
theorem stabGL.atTopSg {R:Type} [CommRing R] (g:stabGL R): ∀ᶠ n in atTop, stabGL.ActsBelow g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n signE facBd
  refine ⟨fun l hl => hN l (signE.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with opTgt | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 opTgt, hk⟩)).trans_lt facBd
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q:ℕ) (ι:ℕ ↪ ℕ)
/-- 用积定义linearForm -/
def linearForm (a:ℕ →₀ ZMod q):MSS → ZMod q := fun ω => a.sum fun l c => c*coordVar q (ι l) ω
/-- 用像定义coordIndices -/
def coordIndices (n:ℕ):Finset MAI := (Finset.range n).image fun l => coordIdx q (ι l)
/-- 化简验证Renaming -/
private theorem renamingAct2 (hq:2 ≤ q) {g:stabGL (ZMod q)} {n:ℕ} (h:stabGL.ActsBelow g n) :
    Renaming (SymmSymm.arActA ι hq g.1) (coordIndices q ι n) :=
  SymmSymm.renamingGt2 ι hq (SymmSymm.arAct71 ι hq g.1) (fun ω _ => SymmSymm.arAct67 ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
/-- 选取ρ满足Renaming -/
theorem exSgMod2: ∃ ρ:stabGL (ZMod q) →* MixRen, 2 ≤ q → ∀ g, (∀ a, moveVar (ρ g) (linearForm q ι a) = linearForm q ι (g.1 a)) ∧
    ∀ n, stabGL.ActsBelow g n → Renaming (ρ g).1 (coordIndices q ι n) := by
  by_cases hq:2 ≤ q
  · refine ⟨((SymmSymm.arActA ι hq).comp (stabGL (ZMod q)).subtype).codRestrict (renamingGroup MAI) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => SymmSymm.arAct71 ι hq g.1 ω a, fun n => renamingAct2 q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (stabGL.atTopSg g).exists
    exact ⟨_, renamingAct2 q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
/-- 取值为(exSgMod2 q ι).choose -/
def stabRenaming:stabGL (ZMod q) →* MixRen := (exSgMod2 q ι).choose
variable {q}
/-- 把moveVar化为linearForm -/
theorem matZModE2 (hq:2 ≤ q) (g:stabGL (ZMod q)) (a):moveVar (stabRenaming q ι g) (linearForm q ι a) = linearForm q ι (g.1 a) :=
  ((exSgMod2 q ι).choose_spec hq g).1 a
/-- 验证素幂滤过的Renaming -/
theorem renamingMod (hq:2 ≤ q) {g:stabGL (ZMod q)} {n} (h:stabGL.ActsBelow g n):Renaming (stabRenaming q ι g).1 (coordIndices q ι n) :=
  ((exSgMod2 q ι).choose_spec hq g).2 n h
/-- 逐点，把linearForm化为coordVar -/
theorem finsuppEqCoord (l:ℕ):linearForm q ι (Finsupp.single l 1) = coordVar q (ι l) :=
  funext fun ω => SymmSymm.singleEqCoord ι ω l
/-- 逐点，把linearForm化为和 -/
theorem fmEqSym (a b):linearForm q ι (a+b) = fun ω => linearForm q ι a ω+linearForm q ι b ω :=
  funext fun ω => (SymmSymm.ev q ι ω).map_add a b
/-- 把linearForm化为乘c的积 -/
theorem mulEqMvP (c:ZMod q) (a):linearForm q ι (c • a) = fun ω => c*linearForm q ι a ω :=
  funext fun ω => (SymmSymm.ev q ι ω).map_smul c a
/-- 验证素幂滤过的DependsOn -/
theorem dependsIm {a:ℕ →₀ ZMod q} {n:ℕ} (h:a.support ⊆ Finset.range n) :
    DependsOn (linearForm q ι a) (coordIndices q ι n:Set MAI) :=
  fun _ _ agree => SymmSymm.evalId5L ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
/-- 用外延性证明rangeGtCoord -/
theorem rangeGtCoord (hq:2 ≤ q) (n:ℕ):(InrD.cardLeMul (coordIndices q ι n)).Is fun ω (l:Fin n) => coordVar q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (SymmSymm.coordIff hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (SymmSymm.coordIff hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
/-- 用hm推出Renaming -/
theorem renamingGt (hq:2 ≤ q) {g:stabGL (ZMod q)} {s:Finset ℕ}
    (h: ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (stabRenaming q ι g).1 (s.image (fun l => coordIdx q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => coordIdx q (ι l)) := by
  obtain ⟨n, hn⟩ := (stabGL.atTopSg g).exists
  rw [← Finset.image_union]
  refine SymmSymm.renamingGt2 ι hq (fun ω a => congrFun (matZModE2 ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((renamingMod ι hq hn).fderivE.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs:l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p:ℕ} [Fact p.Prime] {n:ℕ}
/-- 由a.mapRange构造reduceP -/
def reduceP (a:ℕ →₀ ZMod (p^(n+1))):ℕ →₀ ZMod p := a.mapRange (digitAt p 0) (by simp [digitAt])
/-- 用外延性求reduceP的值 -/
private theorem zMod352 (a:ℕ →₀ ZMod (p^(n+1))):reduceP a = SymmSymm.grpOver (zMod112 p n) a :=
  Finsupp.ext fun l => zModE8 (a l)
/-- 化简证p:ZMod (p^(n+1))整除x -/
private theorem zDvdX {x:ZMod (p^(n+1))} (h:digitAt p 0 x = 0):(p:ZMod (p^(n+1))) ∣ x := by
  rw [digitAt, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p^(n+1))) h
/-- 由c和c构造maxIdealId -/
private def maxIdealId (p n:ℕ) [Fact p.Prime]:SymmSymm.SecIsSec (zMod112 p n) where
  sec c := c.val
  hSecEqZero := by simp
  mvPowerSeriesMembership := by rw [ZMod.val_one, Nat.cast_one]
  hSecEqC c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n+1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := zDvdX ((zModE8 x).trans h)
/-- 选取b满足b -/
theorem sgE: ∃ b:stabGL (ZMod (p^(n+1))) →* stabGL (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceP a) = reduceP (g.1 a)) ∧ ∀ h m, stabGL.ActsBelow h m → ∃ g, b g = h ∧ stabGL.ActsBelow g m := by
  let b:stabGL (ZMod (p^(n+1))) →* stabGL (ZMod p) :=
    { toFun g := ⟨SymmSymm.linMap (zMod112 p n) g.1, g.2.mono fun l hl => by
        rw [SymmSymm.toLinMap4, SymmSymm.singleEqOver, LinearEquiv.coe_coe, hl, SymmSymm.grpEqSingle, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (SymmSymm.one99 _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (SymmSymm.mul487 _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift: ∀ h, ∃ g, b g = h ∧ ∀ m, stabGL.ActsBelow h m → stabGL.ActsBelow g m := fun h => by
    obtain ⟨g, hg, col⟩ := (maxIdealId p n).algEqEval h.1 _ fun l => (maxIdealId p n).grpEqA (h.1 (Finsupp.single l 1))
    have fixed: ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, SymmSymm.SecIsSec.liftEqSingle]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((maxIdealId p n).liftSupp _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [zMod352, zMod352]
  exact SymmSymm.grpOver15 _ g.1.toLinearMap a
/-- 选取g实现g.1等式 -/
private theorem finsupp137 {σ:Type} [Finite σ] (a:σ → ℕ →₀ ZMod (p^(n+1)))
    (h:LinearIndependent (ZMod p) fun i => reduceP (a i)) (i:σ ↪ ℕ) :
    ∃ g:stabGL (ZMod (p^(n+1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, signE, opTgt⟩ := SymmSymm.atTop3 _ h i
  let v:ℕ → ℕ →₀ ZMod (p^(n+1)) := Function.extend i a fun l => (maxIdealId p n).lift (g₀ (Finsupp.single l 1))
  have off: ∀ l, (¬∃ k, i k = l) → v l = (maxIdealId p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have hvAux: ∀ l, SymmSymm.grpOver (zMod112 p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl: ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [opTgt, zMod352, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, SymmSymm.SecIsSec.grpEqA]
  obtain ⟨g, -, col⟩ := (maxIdealId p n).algEqEval g₀ v hvAux
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [signE, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, SymmSymm.SecIsSec.liftEqSingle]
/-- 按定义验证LocU -/
private theorem matModGt [NeZero q] (hq:2 ≤ q) {σ:Type} [Fintype σ] [DecidableEq σ] {i:σ ↪ ℕ}
    {g:stabGL (ZMod q)} {a:σ → ℕ →₀ ZMod q} (h: ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    LocU fun ω α => linearForm q ι (a α) ω := by
  convert (coordGt hq (i.trans ι)).locA (stabRenaming q ι g) using 1
  funext ω α
  rw [← h, ← matZModE2 ι hq, finsuppEqCoord]
  rfl
/-- 选取g实现g.1等式 -/
theorem derE {m:ℕ} (a:Fin m → ℕ →₀ ZMod (p^(n+1)))
    (h:LinearIndependent (ZMod p) fun i => reduceP (a i)) (i:Fin m ↪ ℕ) :
    ∃ g:stabGL (ZMod (p^(n+1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  finsupp137 a h i
/-- 用matModGt推出LocU -/
theorem finsuppFinGt {σ:Type} [Fintype σ] [DecidableEq σ] (a:σ → ℕ →₀ ZMod (p^(n+1)))
    (h:LinearIndependent (ZMod p) fun i => reduceP (a i)):LocU fun ω α => linearForm _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := finsupp137 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact matModGt ι ((Fact.out:p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
/-- 用matModGt推出LocU -/
theorem signFinGt {σ:Type} [Fintype σ] [DecidableEq σ] (a:σ → ℕ →₀ ZMod p)
    (h:LinearIndependent (ZMod p) a):LocU fun ω α => linearForm p ι (a α) ω := by
  obtain ⟨g, signE, hg⟩ := SymmSymm.atTop3 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact matModGt ι (Fact.out:p.Prime).two_le (g := ⟨g, signE⟩) hg
/-- 对k归纳传递P条件 -/
private theorem updateRow3 {σ R:Type} [DecidableEq σ] [CommRing R] {P:Matrix σ σ R → Prop} {l l':σ}
    (ne:l ≠ l') {c:R} (step: ∀ g, P g → P (g.updateRow l (g l+c • g l'))) (k:ℕ) (g:Matrix σ σ R)
    (h:P g):P (g.updateRow l (g l+(c*k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
/-- 分类得P g -/
theorem zIsUnit {σ:Type} [Fintype σ] [DecidableEq σ] (s:Finset σ)
    (P:Matrix σ σ (ZMod (p^(n+1))) → Prop) (h1:P 1)
    (hu: ∀ g (l:σ) (β:(ZMod (p^(n+1)))ˣ), P g → P (g.updateRow l ((β:ZMod (p^(n+1))) • g l)))
    (ha: ∀ g (l l':σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l+g l')))
    (hp: ∀ g (l l':σ), l ≠ l' → P g → P (g.updateRow l (g l+(p:ZMod (p^(n+1))) • g l')))
    (g:Matrix σ σ (ZMod (p^(n+1)))) (hg:IsUnit g) (hs: ∀ l ∈ s, ∀ l' ∉ s, digitAt p 0 (g l l') = 0):P g := by
  have hIsUnitIffZMod: ∀ x:ZMod (p^(n+1)), ¬IsUnit x ↔ digitAt p 0 x = 0 := fun x => by rw [isUnitIffMod, not_not]
  have:IsLocalHom (zMod112 p n) := ⟨fun x hx => (isUnitIffMod x).2 ((zModE8 x).trans_ne hx.ne_zero)⟩
  have := (zMod112 p n).domain_isLocalRing
  refine SymmSymm.MatAlg.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (hIsUnitIffZMod _).2 (hs l hl l' hl')
  by_cases block:l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := zDvdX ((hIsUnitIffZMod c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using updateRow3 hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := updateRow3 (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end SubgroupCoreConditionCondition
/-- 逐分支定义oneMod -/
def oneMod {p:ℕ} {R Ω:Type} [CommRing R] (E₁ E₂:Ω → R):OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s:ZMod p) => fun ω => E₁ ω+(s.val:R)*E₂ ω
/-- 逐分支定义oneMod2 -/
def oneMod2 {p:ℕ} {R Ω:Type} (E₁ E₂:Ω → R):OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_:ZMod p) => E₂
/-- 由同余性传递LocU条件 -/
theorem zInfty {p q:ℕ} [NeZero q] {E₁ E₂:MSS → ZMod q} (h:LocU (pairV E₁ E₂)) (s:OnePoint (ZMod p)) :
    LocU (pairV (oneMod E₁ E₂ s) (oneMod2 E₁ E₂ s)) ∧ DetBy (pairV (oneMod E₁ E₂ s) (oneMod2 E₁ E₂ s)) (pairV E₁ E₂) ∧
      DetBy (pairV E₁ E₂) (pairV (oneMod E₁ E₂ s) (oneMod2 E₁ E₂ s)) := by
  obtain ⟨e, he⟩: ∃ e:ZMod q × ZMod q ≃ ZMod q × ZMod q,
      pairV (oneMod E₁ E₂ s) (oneMod2 E₁ E₂ s) = e ∘ pairV E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val*y), rfl⟩
  rw [he]
  exact ⟨h.comp (uniqueSymmApply e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩
end APF.ResGeo
end
end

/- P.M05139 -/
section
open Filter
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.SuppIsDns
open Finsupp Submodule
section Ring
variable {R:Type} [CommRing R] {g g':stabGL R} {d:ℕ}
/-- 由supported构造eval2 -/
abbrev eval2 (R:Type) [CommRing R] (s:Finset ℕ):Submodule R (ℕ →₀ R) := supported R R (s:Set ℕ)
/-- 推出a∈eval2 R s↔a.support⊆s -/
theorem evalIffValBd {s:Finset ℕ} {a:ℕ →₀ R}:a ∈ eval2 R s ↔ a.support ⊆ s := by
  rw [mem_supported, Finset.coe_subset]
/-- single属于eval2 R s -/
theorem singleEval {s:Finset ℕ} {l:ℕ} (h:l ∈ s):single l (1:R) ∈ eval2 R s :=
  single_mem_supported R 1 h
/-- 把eval2 R s化为张成空间 -/
theorem evalEqSpan (s:Finset ℕ):eval2 R s = span R ((fun l => single l (1:R)) '' s) := supported_eq_span_single R _
/-- 化简证g.1 a属于eval2 -/
theorem aevalIdMem (hg:stabGL.ActsBelow g d) {a:ℕ →₀ R} (ha:a ∈ eval2 R (Finset.range d)):g.1 a ∈ eval2 R (Finset.range d) := by
  have:(eval2 R (Finset.range d)).map g.1.toLinearMap ≤ eval2 R (Finset.range d) := by
    conv_lhs => rw [evalEqSpan, map_span]
    rw [span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact evalIffValBd.2 (hg.2 l (by simpa using hl))
  exact this ⟨a, ha, rfl⟩
/-- 改写得g.1 a=a -/
theorem aE76 (hg:stabGL.ActsBelow g d) {a:ℕ →₀ R} (ha:a ∈ supported R R {l | ¬l < d}):g.1 a = a := by
  rw [supported_eq_span_single] at ha
  refine LinearMap.eqOn_span (f := g.1.toLinearMap) (g := LinearMap.id) ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact hg.1 l (not_lt.1 hl)
/-- 选取b使a=b+c -/
theorem fEqCoeff (d:ℕ) (a:ℕ →₀ R): ∃ b ∈ eval2 R (Finset.range d), ∃ c ∈ supported R R {l | ¬l < d},
    a = b+c :=
  ⟨a.filter (· < d), evalIffValBd.2 fun l hl => by simp_all, a.filter (¬ · < d), fun l hl => by simp_all,
    (filter_add_filter_not a _).symm⟩
/-- 化简得c=0 -/
theorem cEqZero14 {c:ℕ →₀ R} (h:c ∈ eval2 R (Finset.range d)) (h':c ∈ supported R R {l | ¬l < d}) :
    c = 0 := support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun l hl => h' hl (by simpa using h hl))
/-- 构造stabGL.ActsBelow所需见证 -/
theorem smEqElim (d:ℕ):stabGL.ActsBelow (1:stabGL R) d :=
  ⟨fun _ _ => rfl, fun _ hl => evalIffValBd.1 (singleEval (Finset.mem_range.2 hl))⟩
/-- 分情形得stabGL.ActsBelow g d' -/
theorem sa33 (hg:stabGL.ActsBelow g d) {d':ℕ} (h:d ≤ d'):stabGL.ActsBelow g d' := by
  refine ⟨fun l hl => hg.1 l (h.trans hl), fun l hl => ?_⟩
  rcases lt_or_ge l d with hd | hd
  · exact (hg.2 l hd).trans (Finset.range_mono h)
  · rw [hg.1 l hd]
    exact evalIffValBd.1 (singleEval (Finset.mem_range.2 hl))
/-- 改写得stabGL.ActsBelow (g*g') d -/
theorem sa30 (hg:stabGL.ActsBelow g d) (hg':stabGL.ActsBelow g' d):stabGL.ActsBelow (g*g') d :=
  ⟨fun l hl => by rw [Subgroup.coe_mul, mul_apply_eq_comp, hg'.1 l hl, hg.1 l hl],
    fun l hl => evalIffValBd.1 (aevalIdMem hg (evalIffValBd.2 (hg'.2 l hl)))⟩
/-- 改写得a∈eval2 R (Finset.range d) -/
theorem aMemEval2 (hg:stabGL.ActsBelow g d) {a:ℕ →₀ R} (ha:g.1 a ∈ eval2 R (Finset.range d)) :
    a ∈ eval2 R (Finset.range d) := by
  obtain ⟨b, hb, c, hc, rfl⟩ := fEqCoeff d a
  rw [map_add, aE76 hg hc, Submodule.add_mem_iff_right _ (aevalIdMem hg hb)] at ha
  exact add_mem hb ha
/-- 改写得stabGL.ActsBelow g⁻¹ d -/
theorem sa39 (hg:stabGL.ActsBelow g d):stabGL.ActsBelow g⁻¹ d := by
  refine ⟨fun l hl => ?_, fun l hl => evalIffValBd.1 (aMemEval2 hg ?_)⟩
  · conv_lhs => rw [← hg.1 l hl]
    exact g.1.symm_apply_apply _
  · exact (g.1.apply_symm_apply _).symm ▸ singleEval (Finset.mem_range.2 hl)
/-- 双向比较，把映射化为eval2 -/
theorem eval31 (hg:stabGL.ActsBelow g d):(eval2 R (Finset.range d)).map g.1.toLinearMap = eval2 R (Finset.range d) :=
  le_antisymm (map_le_iff_le_comap.2 fun _ => aevalIdMem hg) fun a ha =>
    ⟨g⁻¹.1 a, aevalIdMem (sa39 hg) ha, g.1.apply_symm_apply a⟩
/-- 给出素幂滤过条件 -/
def linDilatransvection (ψ:Module.Dual R (ℕ →₀ R)) (w:ℕ →₀ R) (h:IsUnit (1+ψ w))
    (hψ: ∀ᶠ n in atTop, ψ (single n 1) = 0):stabGL R :=
  ⟨LinearEquiv.dilatransvection h, hψ.mono fun n hn => by
    rw [LinearEquiv.dilatransvection.apply, hn, zero_smul, add_zero]⟩
/-- 核验素幂滤过中的ψ -/
theorem add81 {ψ:Module.Dual R (ℕ →₀ R)} {w:ℕ →₀ R} (h hψ) (x:ℕ →₀ R) :
    (linDilatransvection ψ w h hψ).1 x = x+ψ x • w := LinearEquiv.dilatransvection.apply
/-- 构造stabGL.ActsBelow所需见证 -/
theorem sa42 {ψ:Module.Dual R (ℕ →₀ R)} {w:ℕ →₀ R} (h hψ) (h₁: ∀ l, d ≤ l → ψ (single l 1) = 0)
    (h₂:w ∈ eval2 R (Finset.range d)):stabGL.ActsBelow (linDilatransvection ψ w h hψ) d :=
  ⟨fun l hl => by rw [add81, h₁ l hl, zero_smul, add_zero], fun l hl => by
    rw [add81]
    exact evalIffValBd.1 (add_mem (singleEval (Finset.mem_range.2 hl)) (smul_mem _ _ h₂))⟩
/-- 将a展开为有限和 -/
theorem aEqSingle {a:ℕ →₀ R} (ha:a ∈ eval2 R (Finset.range d)):a = ∑ β:Fin d, a β • single (β:ℕ) (1:R) := by
  rw [Fin.sum_univ_eq_sum_range (fun β => a β • single β (1:R)) d]
  conv_lhs => rw [← a.sum_single, a.sum_of_support_subset (evalIffValBd.1 ha) _ fun i _ => single_zero i]
  simp
/-- 用外延性证Matrix.of为单位 -/
theorem isUnitGtSingle (hg:stabGL.ActsBelow g d) (π:Equiv.Perm (Fin d)) :
    IsUnit (Matrix.of fun α β:Fin d => g.1 (single (π α) 1) β) := by
  refine IsUnit.of_mul_eq_one (Matrix.of fun β α:Fin d => g⁻¹.1 (single β 1) (π α)) ?_
  ext α α'
  have e := congrArg (fun x => g⁻¹.1 x (π α')) (aEqSingle (aevalIdMem hg (singleEval (Finset.mem_range.2 (π α).2))))
  simp only [map_sum, map_smul, coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← e, show g⁻¹.1 (g.1 (single (π α:ℕ) 1)) = single (π α:ℕ) 1 from g.1.symm_apply_apply _, single_apply,
    Matrix.one_apply]
  simp [Fin.ext_iff.symm]
end Ring
section Field
variable {F:Type} [Field F] {d:ℕ}
/-- 将finrank值化为s.card -/
theorem rkEqCard (s:Finset ℕ):Module.finrank F (eval2 F s) = s.card := by
  rw [(supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self]
  simp
/-- 选取g满足stabGL.ActsBelow -/
theorem sa18 {b:ℕ → ℕ →₀ F} (hb:LinearIndepOn F b (Finset.range d:Set ℕ))
    (hs:span F (b '' (Finset.range d:Set ℕ)) = eval2 F (Finset.range d)) :
    ∃ g:stabGL F, stabGL.ActsBelow g d ∧ ∀ l < d, g.1 (single l 1) = b l := by
  let φ := linearCombination F fun l => if l < d then b l else single l 1
  have low: ∀ a ∈ eval2 F (Finset.range d), φ a = linearCombination F b a := fun a ha => by
    rw [evalEqSpan] at ha
    refine LinearMap.eqOn_span ?_ ha
    rintro _ ⟨l, hl, rfl⟩
    simp [φ, show l < d by simpa using hl]
  have high: ∀ a ∈ supported F F {l | ¬l < d}, φ a = a := fun a ha => by
    rw [supported_eq_span_single] at ha
    refine LinearMap.eqOn_span (g := LinearMap.id) ?_ ha
    rintro _ ⟨l, hl, rfl⟩
    simp [φ, show ¬l < d from hl]
  rw [span_image_eq_map_linearCombination] at hs
  have inj:Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha => by
    obtain ⟨x, hx, y, hy, rfl⟩ := fEqCoeff d a
    rw [map_add, low x hx, high y hy] at ha
    have hy0:y = 0 := cEqZero14 (d := d) (by
      rw [eq_neg_of_add_eq_zero_right ha]
      exact neg_mem (hs.le ⟨x, hx, rfl⟩)) hy
    rw [hy0, add_zero] at ha ⊢
    exact linearIndepOn_iff.1 hb x hx ha
  have surj:Function.Surjective φ := fun a => by
    obtain ⟨x, hx, y, hy, rfl⟩ := fEqCoeff d a
    obtain ⟨x', hx', rfl⟩ := hs.ge hx
    exact ⟨x'+y, by rw [map_add, low x' hx', high y hy]⟩
  have fix: ∀ l, d ≤ l → φ (single l 1) = single l 1 := fun l hl => high _ (single_mem_supported F 1 hl.not_gt)
  have val: ∀ l < d, φ (single l 1) = b l := fun l hl => by simp [φ, hl]
  refine ⟨⟨LinearEquiv.ofBijective φ ⟨inj, surj⟩, eventually_atTop.2 ⟨d, fix⟩⟩, ⟨fix, fun l hl => ?_⟩, val⟩
  refine evalIffValBd.1 (hs.le ⟨single l 1, singleEval (Finset.mem_range.2 hl), ?_⟩)
  exact (low _ (singleEval (Finset.mem_range.2 hl))).symm
/-- 选取t满足LinearIndepOn -/
private theorem appEqRel {V:Type} [AddCommGroup V] [Module F V] {t:Set V} (ht:LinearIndepOn F id t)
    {S:Submodule F V} (h:t ⊆ S): ∃ t', t ⊆ t' ∧ LinearIndepOn F id t' ∧ span F t' = S :=
  let ⟨t', h₁, h₂, h₃, h₄⟩ := exists_linearIndepOn_id_extension ht h
  ⟨t', h₂, h₄, le_antisymm (span_le.2 h₁) h₃⟩
/-- 选取t满足LinearIndepOn -/
private theorem linEqSpan {V:Type} [AddCommGroup V] [Module F V] (S S':Submodule F V) :
    ∃ t t':Set V, LinearIndepOn F id (t ∪ t') ∧ span F t = S ∧ span F t' = S' := by
  obtain ⟨t₀, -, i₀, h₀⟩ := appEqRel (S := S ⊓ S') (linearIndepOn_empty F id) (Set.empty_subset _)
  obtain ⟨t, ht, i, h⟩ := appEqRel i₀ (S := S) (subset_span.trans (h₀.le.trans inf_le_left))
  obtain ⟨t', ht', i', h'⟩ := appEqRel i₀ (S := S') (subset_span.trans (h₀.le.trans inf_le_right))
  refine ⟨t, t', ?_, h, h'⟩
  have e:t ∪ t' = t ∪ (t' \ t₀) := by grind
  rw [e]
  refine i.id_union (i'.mono Set.sdiff_subset) (disjoint_def.2 fun x hx hx' => ?_)
  have hd := (linearIndepOn_union_iff (v := id) (s := t₀) (t := t' \ t₀) Set.disjoint_sdiff_right).1
    (by rwa [Set.union_sdiff_cancel ht'])
  simp only [Set.image_id] at hd
  exact disjoint_def.1 hd.2.2 x (h₀.ge ⟨h.le hx, h'.le (span_mono Set.sdiff_subset hx')⟩) hx'
/-- 选取g满足stabGL.ActsBelow -/
theorem saEqEval {S S':Submodule F (ℕ →₀ F)} (h:S ≤ eval2 F (Finset.range d))
    (h':S' ≤ eval2 F (Finset.range d)): ∃ (g:stabGL F) (s s':Finset ℕ), stabGL.ActsBelow g d ∧ s ⊆ Finset.range d ∧
      s' ⊆ Finset.range d ∧ S = (eval2 F s).map g.1.toLinearMap ∧ S' = (eval2 F s').map g.1.toLinearMap := by
  classical
  obtain ⟨t, t', ind, rfl, rfl⟩ := linEqSpan S S'
  obtain ⟨u, hu, valuationEqOne_8, injectiveIdentity⟩ := appEqRel ind (S := eval2 F (Finset.range d))
    (Set.union_subset (subset_span.trans h) (subset_span.trans h'))
  have:Finite ((fun l => single l (1:F)) '' (Finset.range d:Set ℕ)) := Set.toFinite _
  have fin:Finite u := LinearIndependent.finite_of_le_span_finite _ valuationEqOne_8 _ (by
    rw [← evalEqSpan, ← injectiveIdentity]
    rintro _ ⟨x, rfl⟩
    exact subset_span x.2)
  have card:(Finset.range d:Set ℕ).encard = u.encard := by
    lift u to Finset (ℕ →₀ F) using Set.toFinite u
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, ← finrank_span_finset_eq_card valuationEqOne_8, injectiveIdentity,
      rkEqCard]
  obtain ⟨b, hb⟩ := (Finset.finite_toSet _).exists_bijOn_of_encard_eq card
  obtain ⟨g, hg, val⟩ := sa18 (b := b)
    (LinearIndepOn.comp_of_image (v := id) (hb.image_eq ▸ valuationEqOne_8) hb.injOn) (hb.image_eq ▸ injectiveIdentity)
  have key: ∀ v ⊆ u, span F v = (eval2 F ((Finset.range d).filter (b · ∈ v))).map g.1.toLinearMap := fun v hvAux => by
    rw [evalEqSpan, map_span, Set.image_image]
    refine congrArg _ (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
    · obtain ⟨l, hl, rfl⟩ := hb.surjOn (hvAux hx)
      exact ⟨l, by simpa using ⟨by simpa using hl, hx⟩, val l (by simpa using hl)⟩
    · rintro ⟨l, hl, rfl⟩
      have hl:l < d ∧ b l ∈ v := by simpa using hl
      exact Set.mem_of_eq_of_mem (val l hl.1) hl.2
  exact ⟨g, _, _, hg, Finset.filter_subset _ _, Finset.filter_subset _ _, key t (Set.subset_union_left.trans hu),
    key t' (Set.subset_union_right.trans hu)⟩
end Field
end APF.ResGeo.SuppIsDns
end
end

/- P.M01722 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.AbsLeEqCard
variable {Γ Δ Θ:Type}
/-- 素幂滤过中有0≤eventProb A -/
theorem valNonneg6 (A:MSS → Prop):0 ≤ eventProb A := measureReal_nonneg
/-- 素幂滤过中有eventProb A≤1 -/
theorem oneBd8 (A:MSS → Prop):eventProb A ≤ 1 := measureReal_le_one
/-- 比较eventProb在A和B处 -/
theorem mesSmLe {A B:MSS → Prop} (h: ∀ ω, A ω → B ω):eventProb A ≤ eventProb B := measureReal_mono h
/-- 逐点得eventProb A=eventProb B -/
theorem propextSmEq {A B:MSS → Prop} (h: ∀ ω, A ω ↔ B ω):eventProb A = eventProb B := congrArg eventProb (funext fun ω => propext (h ω))
/-- 改写得eventProb A=0 -/
theorem valEqZero28 {A:MSS → Prop} (h: ∀ ω, ¬A ω):eventProb A = 0 := by
  rw [eventProb, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
/-- 化简证eventProb为一 -/
theorem one55:eventProb (fun _ => True) = 1 := by simp [eventProb]
/-- 用τ控制eventProb -/
theorem smInlLe {A B:MSS → Prop} {τ:ℝ} (hB:eventProb (fun ω => ¬B ω) ≤ τ) (h: ∀ ω, B ω → A ω) :
    eventProb (fun ω => ¬A ω) ≤ τ := (mesSmLe fun ω => mt (h ω)).trans hB
/-- 反证时用和控制eventProb A -/
theorem addBd5 {A B C:MSS → Prop} (h: ∀ ω, ¬B ω → ¬C ω → ¬A ω):eventProb A ≤ eventProb B+eventProb C :=
  calc eventProb A ≤ eventProb fun ω => B ω ∨ C ω := mesSmLe fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ eventProb B+eventProb C := measureReal_union_le {ω | B ω} {ω | C ω}
/-- 用和控制eventProb -/
theorem addNe2 (Z Z':MSS → Γ) (P:Γ → Prop) :
    eventProb (fun ω => P (Z ω)) ≤ eventProb (fun ω => P (Z' ω))+eventProb fun ω => Z ω ≠ Z' ω :=
  addBd5 fun _ h h' => not_not.1 h' ▸ h
/-- 用eventProb控制两项之差 -/
theorem addNeNeComm (Z Z':MSS → Γ) (P:Γ → Prop) :
    |eventProb (fun ω => P (Z ω))-eventProb fun ω => P (Z' ω)| ≤ eventProb fun ω => Z ω ≠ Z' ω := by
  have h := addNe2 Z' Z P
  rw [propextSmEq (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [addNe2 Z Z' P], by linarith⟩
/-- 素幂滤过中传递Loc条件 -/
theorem locGt {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':Loc Z') (f:Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.evalEqZero h').comp fun c => f c.1 c.2
/-- 构造Loc所需见证 -/
theorem locGtC (c:Γ):Loc fun _:MSS => c := ⟨∅, fun _ _ _ => rfl⟩
/-- 验证条件集满足MeasurableSet -/
theorem msSet2 {A:MSS → Prop} (h:Loc A):MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
/-- 验证和满足eventProb -/
theorem add311 (A:MSS → Prop) {B:MSS → Prop} (hB:Loc B) :
    eventProb A = eventProb (fun ω => A ω ∧ B ω)+eventProb fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (msSet2 hB)).symm
/-- 用外延性验证eventProb -/
theorem sum43 {A:MSS → Prop} {W:MSS → Γ} (hA:Loc A) (hW:Loc W) {s:Finset Γ} (hs: ∀ ω, W ω ∈ s) :
    eventProb A = ∑ w ∈ s, eventProb fun ω => A ω ∧ W ω = w := by
  have e:{ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [eventProb, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ hNeA => Set.disjoint_left.2 fun ω h h' => hNeA (h.2.symm.trans h'.2)
  · exact fun w _ => msSet2 (locGt hA hW fun a b => a ∧ b = w)
/-- 选取有限集满足DependsOn -/
theorem polyNeNum {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':Loc Z') :
    ∃ I:Finset MAI, DependsOn Z (I:Set MAI) ∧ DependsOn Z' (I:Set MAI) :=
  let ⟨I, hI⟩ := h.evalEqZero h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩
/-- 构造Indep所需见证 -/
theorem indepGt {Z:MSS → Γ} (h:Loc Z):Indep Z fun _ => () :=
  ⟨h, locGtC _, fun _ _ => by simp [eventProb]⟩
/-- 由单调性得Indep Y Z' -/
theorem indep3 {Z:MSS → Γ} {Z':MSS → Δ} {Y:MSS → Θ} (h:Indep Z Z') (hY:DetBy Y Z):Indep Y Z' :=
  h.mono hY fun _ _ e => e
/-- 由单调性得Indep Z Y -/
theorem indep2 {Z:MSS → Γ} {Z':MSS → Δ} {Y:MSS → Θ} (h:Indep Z Z') (hY:DetBy Y Z'):Indep Z Y :=
  h.mono (fun _ _ e => e) hY
/-- 将eventProb化为积 -/
theorem mul206 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') (P:Γ → Prop) (z:Δ) :
    eventProb (fun ω => P (Z ω) ∧ Z' ω = z) = eventProb (fun ω => P (Z ω))*eventProb fun ω => Z' ω = z := by
  simpa using (indep3 h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
/-- 按定义求eventProb的值 -/
theorem sumLocGtGt [Fintype Γ] {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z) (P:Δ → Γ → Prop) :
    eventProb (fun ω => P (Z ω) (E ω)) = 𝔼 c, eventProb fun ω => P (Z ω) c := by
  rw [sum43 (locGt h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [propextSmEq (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    mul206 h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
/-- 按定义求eventProb的值 -/
theorem indepGtCongrGt [Fintype Γ] {E:MSS → Γ} (hE:LocU E) (P:Γ → Prop) :
    eventProb (fun ω => P (E ω)) = 𝔼 c, if P c then (1:ℝ) else 0 := by
  rw [sumLocGtGt hE (indepGt hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc:P c <;> simp [eventProb, hc]
open Classical in
/-- 用基数控制eventProb -/
theorem cardBd36 [Fintype Γ] {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z) (P:Δ → Γ → Prop)
    {m:ℝ} (hm: ∀ ω, ((Finset.univ.filter (P (Z ω))).card:ℝ) ≤ m) :
    eventProb (fun ω => P (Z ω) (E ω)) ≤ m/Fintype.card Γ := by
  have hs: ∀ ω, Z ω ∈ h.2.1.finFldRange.toFinset := fun ω => by simp
  have honeA := sum43 (locGtC True) h.2.1 hs
  rw [one55] at honeA
  rw [sum43 (locGt h.2.1 h.1 P) h.2.1 hs, ← mul_one (m/_), honeA, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨dim29, rfl⟩:z ∈ Set.range Z := by simpa using hz
  rw [propextSmEq (B := fun ω => P (Z dim29) (E ω) ∧ Z ω = Z dim29) fun ω => and_congr_left fun e => by rw [e],
    mul206 h, indepGtCongrGt hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact valNonneg6 _
  · exact hm dim29
open Classical in
/-- 选取k控制eventProb -/
theorem exHIHV {Z:MSS → Δ} {V V':MSS → Γ} (hZImpl:Loc Z) (hV:Loc V) (hV':Loc V') {τ:ℝ}
    (h: ∀ A:Set (Δ × Γ), eventProb (fun ω => (Z ω, V ω) ∈ A)-eventProb (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k:MixRen, moveVar k Z = Z ∧ eventProb (fun ω => moveVar k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := polyNeNum (hZImpl.evalEqZero hV) (hZImpl.evalEqZero hV')
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' h
  obtain ⟨good, hgood⟩: ∃ good:MSS → Prop, good = fun ω => moveVar g (pairV Z V) ω = pairV Z V' ω := ⟨_, rfl⟩
  have hLocEqHgood:Loc good := hgood ▸ locGt ((hZImpl.evalEqZero hV).locA g) (hZImpl.evalEqZero hV') Eq
  set submoduleLoc_2:MSS → Prop := moveVar g⁻¹ good
  have hLoc57:Loc submoduleLoc_2 := hLocEqHgood.locA g⁻¹
  have move: ∀ P:Δ × Γ → Prop, eventProb (fun ω => P (Z ω, V' ω) ∧ good ω) = eventProb fun ω => P (Z ω, V ω) ∧ submoduleLoc_2 ω := by
    intro P
    rw [← locE2 g⁻¹ (locGt (hZImpl.evalEqZero hV') hLocEqHgood fun c b => P c ∧ b)]
    refine propextSmEq fun ω => and_congr_left fun e => ?_
    have e':pairV Z V (g.1.symm (g.1 ω)) = pairV Z V' (g.1 ω) := by
      rw [hgood] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law:SameLaw (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if submoduleLoc_2 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := add311 (fun ω => Z ω = z) hLocEqHgood
      have h₂ := add311 (fun ω => Z ω = z) hLoc57
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (locGt (hZImpl.evalEqZero hV') hLocEqHgood fun c b => (c.1, if b then some c.2 else none))
    (locGt (hZImpl.evalEqZero hV) hLoc57 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have hUnivGtGood:eventProb (fun ω => ¬submoduleLoc_2 ω) ≤ τ := (locE2 g⁻¹ (hLocEqHgood.comp Not)).trans_le (hgood ▸ hg)
  refine smInlLe hUnivGtGood fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show submoduleLoc_2 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2
/-- 选取函数E满足Indep -/
theorem disjointE [Fintype Γ] [Nonempty Γ] {Z:MSS → Δ} {V:MSS → Γ} (hZImpl:Loc Z) (hV:Loc V) {τ:ℝ}
    (h: ∀ A:Set (Δ × Γ), eventProb (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c:Γ, eventProb fun ω => (Z ω, c) ∈ A)+τ) :
    ∃ E:MSS → Γ, LocU E ∧ Indep E Z ∧ eventProb (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := isRatLeSqrt Γ hZImpl
  obtain ⟨k, hk, hτ⟩ := exHIHV hZImpl hV hE.1 (τ := τ) fun A => by
    rw [sumLocGtGt hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨moveVar k E, hE.locA k, hk ▸ hi.locA k, hτ⟩
/-- 选取E满足Indep -/
theorem indepNe [Fintype Γ] [Nonempty Γ] {L L':MSS → Δ} {V E:MSS → Γ} (hL:Loc L) (hV:Loc V)
    (hE:LocU E) (hi:Indep E L'): ∃ E':MSS → Γ, LocU E' ∧ Indep E' L ∧
      eventProb (fun ω => E' ω ≠ V ω) ≤ eventProb (fun ω => E ω ≠ V ω)+2*eventProb fun ω => L ω ≠ L' ω := by
  refine disjointE hL hV fun A => ?_
  have h₁:eventProb (fun ω => (L ω, V ω) ∈ A) ≤ eventProb (fun ω => (L' ω, V ω) ∈ A)+eventProb fun ω => L ω ≠ L' ω :=
    addBd5 fun _ h h' => not_not.1 h' ▸ h
  have h₂:eventProb (fun ω => (L' ω, V ω) ∈ A) ≤ eventProb (fun ω => (L' ω, E ω) ∈ A)+eventProb fun ω => E ω ≠ V ω :=
    addBd5 fun _ h h' => not_not.1 h' ▸ h
  have h₃:(𝔼 c:Γ, eventProb fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c:Γ, ((eventProb fun ω => (L ω, c) ∈ A)+eventProb fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => addBd5 fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [sumLocGtGt hE hi fun z c => (z, c) ∈ A] at h₂
  linarith
/-- 选取函数E满足Disjoint -/
theorem disjointBd [Fintype Γ] {Z:MSS → Δ} {V E₀:MSS → Γ} (hV:Loc V) (h₀:LocU E₀) (hi:Indep E₀ Z)
    (I:Finset MAI): ∃ (E:MSS → Γ) (U:Finset MAI), Disjoint I U ∧ LocU E ∧ Indep E Z ∧
      eventProb (fun ω => E ω ≠ V ω) ≤ eventProb (fun ω => E₀ ω ≠ V ω) ∧ DetBy E (pairV (pairV Z V) (smSz U)) := by
  have hW := hi.2.1.evalEqZero hV
  have hc:CondallyIndep (pairV Z V) E₀ (pairV Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | hNeA
    · rw [propextSmEq (B := fun ω => E₀ ω = z ∧ pairV Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [valEqZero28 fun ω h => hNeA (h.1.symm.trans h.2.2),
        valEqZero28 (A := fun ω => pairV Z V ω = c ∧ pairV Z V ω = e) fun ω h => hNeA (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.algNumsEqConj (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have hZImpl:moveVar g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hVg:moveVar g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨moveVar g E₀, U, hU.mono_left Finset.subset_union_left, h₀.locA g, hZImpl ▸ hi.locA g, ?_, hf⟩
  rw [← locE2 g (locGt h₀.1 hV Ne)]
  exact mesSmLe fun ω h e => h (e.trans (congrFun hVg ω))
end APF.ResGeo.AbsLeEqCard
end
end

/- P.M11481 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.AbsLeEqCard
variable {q q':ℕ}
/-- 化简验证DependsOn -/
theorem dependsCoord (q l:ℕ):DependsOn (coordVar q l) (({coordIdx q l}:Finset MAI):Set MAI) :=
  fun ω ω' h => by simp only [coordVar, h (coordIdx q l) (by simp)]
/-- 用trans定义szZMod -/
def szZMod [NeZero q] (h:2 ≤ q) (l:ℕ):Fin (CoordAlph.size (coordIdx q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (zMod_35 q)
/-- 按定义，把coordVar化为szZMod -/
theorem coordEqMap [NeZero q] (h:2 ≤ q) (l:ℕ) (ω:MSS):coordVar q l ω = szZMod h l (ω (coordIdx q l)) := rfl
/-- 按定义得LocU (coordVar q l) -/
theorem coord2 [NeZero q] (h:2 ≤ q) (l:ℕ):LocU (coordVar q l) :=
  (coordGt h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniqueSymmApply (Equiv.funUnique Unit _))
/-- 化简验证Indep -/
theorem indepCoord {l l':ℕ} (ne:coordIdx q l ≠ coordIdx q' l'):Indep (coordVar q l) (coordVar q' l') :=
  indepA (dependsCoord q l) (dependsCoord q' l') (by simpa using ne)
section Shift
variable [NeZero q] (h:2 ≤ q) (natural3:ℕ) (q' natural2:ℕ)
/-- 通过update构造sm228 -/
def sm228 (v:ℤ) (ω:MSS):MSS :=
  Function.update ω (coordIdx q natural3) ((szZMod h natural3).symm (coordVar q natural3 ω-(v*(coordVar q' natural2 ω).val:ℤ)))
/-- 将coordVar化为差 -/
theorem coord20 (v:ℤ) (ω:MSS) :
    coordVar q natural3 (sm228 h natural3 q' natural2 v ω) = coordVar q natural3 ω-(v*(coordVar q' natural2 ω).val:ℤ) := by
  rw [coordEqMap h, sm228, Function.update_self, Equiv.apply_symm_apply]
/-- 将sm228值化为ω n -/
theorem smId165 (v:ℤ) (ω:MSS) {n:MAI} (hn:n ≠ coordIdx q natural3):sm228 h natural3 q' natural2 v ω n = ω n :=
  Function.update_of_ne hn _ _
/-- 将sm228值化为ω -/
theorem smId75 (ω:MSS):sm228 h natural3 q' natural2 0 ω = ω := by
  simp [sm228, coordEqMap h]
variable {natural3 q' natural2} (ne:coordIdx q natural3 ≠ coordIdx q' natural2)
include ne
/-- 核对sm228对coordVar的影响 -/
theorem coord18 (v:ℤ) (ω:MSS):coordVar q' natural2 (sm228 h natural3 q' natural2 v ω) = coordVar q' natural2 ω := by
  rw [coordVar, smId165 _ _ _ _ _ _ ne.symm, coordVar]
/-- 环化简核对sm228的等式 -/
theorem smId69 (v v':ℤ) (ω:MSS) :
    sm228 h natural3 q' natural2 v (sm228 h natural3 q' natural2 v' ω) = sm228 h natural3 q' natural2 (v+v') ω := by
  rw [sm228, coord20, coord18 h ne, sm228, Function.update_idem, sm228]
  congr 2
  push_cast
  ring
/-- 由toFun和invFun构造equivPerm34 -/
def equivPerm34 (v:ℤ):Equiv.Perm MSS where
  toFun := sm228 h natural3 q' natural2 v
  invFun := sm228 h natural3 q' natural2 (-v)
  left_inv ω := by rw [smId69 h ne, neg_add_cancel, smId75]
  right_inv ω := by rw [smId69 h ne, add_neg_cancel, smId75]
/-- 用congrFun推出Renaming -/
theorem renamingPerm2 (v:ℤ):Renaming (equivPerm34 h ne v) {coordIdx q natural3, coordIdx q' natural2} := by
  refine ⟨fun ω => funext fun n => smId165 _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have eXA:ω (coordIdx q natural3) = ω' (coordIdx q natural3) := congrFun e ⟨coordIdx q natural3, by simp⟩
  have mvP12:ω (coordIdx q' natural2) = ω' (coordIdx q' natural2) := congrFun e ⟨coordIdx q' natural2, by simp⟩
  change sm228 h natural3 q' natural2 v ω n = sm228 h natural3 q' natural2 v ω' n
  by_cases hn:n.1 = coordIdx q natural3
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [sm228, Function.update_self, coordVar, eXA, mvP12]
  · rw [smId165 _ _ _ _ _ _ hn, smId165 _ _ _ _ _ _ hn]
    exact congrFun e n
/-- 对两个坐标分别置换 -/
def equivPermSubty (v:ℤ):MixRen := ⟨equivPerm34 h ne v, _, renamingPerm2 h ne v⟩
/-- 将equivPermSubty化为积 -/
theorem addEqMul21 (v v':ℤ):equivPermSubty h ne (v+v') = equivPermSubty h ne v*equivPermSubty h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (smId69 h ne v v' ω).symm)
/-- 逐点，把moveVar化为和 -/
theorem coordE8 (v:ℤ) :
    moveVar (equivPermSubty h ne v) (coordVar q natural3) = fun ω => coordVar q natural3 ω+(v*(coordVar q' natural2 ω).val:ℤ) :=
  funext fun ω => (coord20 h natural3 q' natural2 (-v) ω).trans (by push_cast; ring)
/-- 逐点，把moveVar化为coordVar -/
theorem coord4 (v:ℤ):moveVar (equivPermSubty h ne v) (coordVar q' natural2) = coordVar q' natural2 :=
  funext fun ω => coord18 h ne (-v) ω
end Shift
end APF.ResGeo.AbsLeEqCard
end
end

/- P.M30674 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.AbsLeEqCard
variable {Δ:Type} {q r m k:ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]
/-- 用b/q控制eventProb -/
theorem smLePow {X:MSS → ZMod q} {V:MSS → ℤ} (hX:LocU X) (hi:Indep X V) {b:ℝ} (hb: ∀ ω, |(V ω:ℝ)| ≤ b) :
    eventProb (fun ω => (((X ω+V ω).val:ℕ):ℤ) ≠ (X ω).val+V ω) ≤ b/q := by
  simpa only [ZMod.card] using cardBd36 hX hi (fun v x => (((x+v).val:ℕ):ℤ) ≠ x.val+v) fun ω => by
    convert (univFilter_3 q (V ω)).trans (hb ω)
/-- 核对eventProb与𝔼相等 -/
theorem range24 {X:MSS → ZMod q} {Z:MSS → Δ} (hX:LocU X) (hi:Indep X Z) (c:ℤ) (P:Δ → ℤ → Prop) :
    eventProb (fun ω => P (Z ω) ((X ω).val+c)) = 𝔼 a ∈ Finset.Ico c (c+q), eventProb fun ω => P (Z ω) a :=
  (sumLocGtGt hX hi fun z x => P z (x.val+c)).trans (zEqIco q c fun a => eventProb fun ω => P (Z ω) a)
/-- 核对eventProb与𝔼相等 -/
theorem addEqIco {E:MSS → ZMod m} {K:MSS → ZMod k} {Z:MSS → Δ} (hE:LocU (pairV E K)) (hi:Indep (pairV E K) Z)
    (c:ℤ) (P:Δ → ℤ → Prop):eventProb (fun ω => P (Z ω) ((E ω).val+m*(K ω).val+c)) =
      𝔼 a ∈ Finset.Ico c (c+m*k), eventProb fun ω => P (Z ω) a :=
  (sumLocGtGt hE hi fun z x => P z (x.1.val+m*x.2.val+c)).trans
    (zEqIco2 m k c fun a => eventProb fun ω => P (Z ω) a)
/-- 选取函数E满足Indep -/
theorem expBd5 (hk:q/m = k) {X:MSS → ZMod q} {Z:MSS → Δ} (hX:LocU X) (hi:Indep X Z) :
    ∃ (E:MSS → ZMod m) (K:MSS → ZMod k), LocU (pairV E K) ∧ Indep (pairV E K) Z ∧
      eventProb (fun ω => ((X ω).val:ℤ) ≠ (E ω).val+m*(K ω).val) ≤ m/q := by
  obtain ⟨W, hW, coeffReverse⟩ := isRatLeSqrt (ZMod m × ZMod k) hi.2.1
  have hle:m*k ≤ q := hk ▸ Nat.mul_div_le q m
  have hlt:q < m*k+m := hk ▸ Nat.lt_mul_div_succ q (NeZero.pos m)
  have hpos:0 < m*k := Nat.mul_pos (NeZero.pos m) (NeZero.pos k)
  obtain ⟨g, hg, hτ⟩ := exHIHV (V := fun ω => ((X ω).val:ℤ))
    (V' := fun ω => ((W ω).1.val+m*(W ω).2.val:ℤ)) hi.2.1 (hX.1.comp fun x => (x.val:ℤ))
    (hW.1.comp fun x => (x.1.val+m*x.2.val:ℤ)) (τ := m/q) fun A => by
      have h₁ := range24 hX hi 0 fun z a => (z, a) ∈ A
      have h₂ := addEqIco (E := fun ω => (W ω).1) (K := fun ω => (W ω).2) hW coeffReverse 0 fun z a => (z, a) ∈ A
      simp only [add_zero, zero_add] at h₁ h₂
      rw [h₁, h₂, ← Nat.cast_mul]
      refine (le_abs_self _).trans ((cardCardPos (Finset.Ico_subset_Ico le_rfl (by omega))
        (Finset.nonempty_Ico.2 (by omega)) (fun _ => valNonneg6 _) fun _ => oneBd8 _).trans ?_)
      simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
      gcongr
      rw [sub_le_iff_le_add']
      exact_mod_cast hlt.le
  refine ⟨fun ω => (moveVar g W ω).1, fun ω => (moveVar g W ω).2, hW.locA g, hg ▸ coeffReverse.locA g, ?_⟩
  exact (propextSmEq fun _ => ne_comm).trans_le hτ
/-- 选取函数E满足Indep -/
theorem sgEqApp (hm:m ≤ q) {X:MSS → ZMod q} {Z:MSS → Δ} (hX:LocU X) (hi:Indep X Z) :
    ∃ E:MSS → ZMod m, LocU E ∧ Indep E Z ∧ eventProb (fun ω => E ω ≠ (X ω).val) ≤ m/q := by
  have:NeZero (q/m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := expBd5 (m := m) rfl hX hi
  refine ⟨E, (indepIff.1 hE).1, indep3 hEi fun _ _ e => congrArg Prod.fst e,
    smInlLe hτ fun ω e => ?_⟩
  simpa using (congrArg (Int.cast:ℤ → ZMod m) e).symm
/-- 选取函数E满足LocU -/
theorem zLeAdd4 {Q:ℕ} [NeZero Q] (hk:q/Q = k) {X:MSS → ZMod q} {Y:MSS → ZMod r}
    (h:LocU (pairV X Y)): ∃ (E:MSS → ZMod Q) (Y':MSS → ZMod r) (K:MSS → ZMod k),
      LocU (pairV E Y') ∧ LocU K ∧ Indep K (pairV E Y') ∧
      eventProb (fun ω => ((X ω).val+Q*(Y ω).val:ℤ) ≠ (E ω).val+Q*(Y' ω).val) ≤ Q/q+k/r ∧
      eventProb (fun ω => ((Y' ω).val:ℤ) ≠ (Y ω).val+(K ω).val) ≤ k/r := by
  obtain ⟨hX, hY, hi⟩ := indepIff.1 h
  obtain ⟨E, K, hBddUniv, hExpBd26, hτ⟩ := expBd5 hk hX hi
  obtain ⟨hE, hK, hIndepIff_66⟩ := indepIff.1 hBddUniv
  obtain ⟨hY', hHYEquiv⟩ := hExpBd26.symm.mvPDvdEval hY fun c => Equiv.addRight ((c.2.val:ℤ):ZMod r)
  have hw := smLePow (V := fun ω => ((K ω).val:ℤ)) (b := k) hY
    (indep2 hExpBd26.symm fun _ _ e => congrArg (fun c:ZMod Q × ZMod k => (c.2.val:ℤ)) e) fun ω => by
      rw [Int.cast_natCast, Nat.abs_cast]
      exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, fun ω => Y ω+(((K ω).val:ℤ):ZMod r), K,
    indepIff.2 ⟨hE, hY', (indep2 hHYEquiv fun _ _ e => congrArg Prod.fst e).symm⟩, hK,
    indep2 (hHYEquiv.elimA hIndepIff_66).1.symm fun _ _ e => congrArg Prod.swap e,
    (addBd5 fun ω h₁ h₂ => ?_).trans (add_le_add hτ hw), hw⟩
  rw [not_not] at h₁ h₂ ⊢
  rw [h₁, h₂]
  ring
section EvalPderiv2
variable {A B Q:ℕ} [NeZero Q] {X:MSS → ZMod (2*A+1)} {Y:MSS → ZMod (2*B+1)}
open Classical in
/-- 环化简证eventProb属于和 -/
theorem iccLeAdd (hk:(2*A+1)/Q = k) (h:LocU (pairV X Y)) {M:ℕ} (h₁:Q*B ≤ M) (h₂:M ≤ Q*B+Q)
    (S:Set ℤ): |eventProb (fun ω => ((X ω).val-A+Q*((Y ω).val-B):ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M:ℤ) M, if a ∈ S then (1:ℝ) else 0| ≤
      Q/(2*A+1:ℕ)+k/(2*B+1:ℕ)+(2*A+3*Q+1)/(M+1) := by
  obtain ⟨E, Y', -, hE, -, -, hτ, -⟩ := zLeAdd4 hk h
  have opTgt := (addNeNeComm _ _ fun a:ℤ => a + -(A+Q*B) ∈ S).trans hτ
  have law := addEqIco hE (indepGt hE.1) (-(A+Q*B)) fun _ a => a ∈ S
  have ind: ∀ a:ℤ, eventProb (fun _ => a ∈ S) = if a ∈ S then (1:ℝ) else 0 := fun a => by
    by_cases ha:a ∈ S <;> simp [eventProb, ha]
  simp only [ind] at law
  rw [law, propextSmEq (B := fun ω => ((X ω).val-A+Q*((Y ω).val-B):ℤ) ∈ S) fun ω => by ring_nf] at opTgt
  exact (abs_sub_le _ _ _).trans (add_le_add opTgt (icoIcc (NeZero.pos Q) h₁ h₂
    (fun a => by positivity) fun a => by split_ifs <;> norm_num))
/-- 选取函数E满足Indep -/
theorem zLeAdd (hk:(2*A+1)/Q = k) (hm:m ≤ k) (h:LocU (pairV X Y)) :
    ∃ E:MSS → ZMod m, LocU E ∧ Indep E (fun ω => ((X ω).val-A+Q*((Y ω).val-B):ℤ)) ∧
      eventProb (fun ω => E ω ≠ (((Y ω).val-B:ℤ):ZMod m)) ≤
        m/k+k/(2*B+1:ℕ)+2*(Q/(2*A+1:ℕ)+k/(2*B+1:ℕ)) := by
  obtain ⟨E, Y', K, -, hK, hi, hτ, hw⟩ := zLeAdd4 hk h
  obtain ⟨E₂, monic35, hi₂, hτ₂⟩ := sgEqApp hm hK hi
  obtain ⟨hMonoE, hi₃⟩ := hi₂.mvPDvdEval monic35 fun c => Equiv.subLeft (((c.2.val-B:ℤ):ZMod m))
  obtain ⟨E', hEImpl, hi', hτ'⟩ := indepNe (V := fun ω => (((Y ω).val-B:ℤ):ZMod m))
    (h.1.comp fun c => (c.1.val-A+Q*(c.2.val-B):ℤ)) (h.1.comp fun c => ((c.2.val-B:ℤ):ZMod m)) hMonoE
    (indep2 hi₃ (Y := fun ω => ((E ω).val-A+Q*((Y' ω).val-B):ℤ))
      fun _ _ e => congrArg (fun c:ZMod Q × ZMod (2*B+1) => (c.1.val-A+Q*(c.2.val-B):ℤ)) e)
  refine ⟨E', hEImpl, hi', hτ'.trans (add_le_add ((addBd5 fun ω h₁ h₂ => ?_).trans (add_le_add hτ₂ hw)) ?_)⟩
  · rw [not_not] at h₁ h₂ ⊢
    simp only [Equiv.subLeft_apply, h₁, h₂]
    push_cast
    ring
  · refine mul_le_mul_of_nonneg_left (smInlLe hτ fun ω e => ?_) zero_le_two
    simp only [Function.comp]
    linarith
/-- 选取g控制eventProb -/
theorem locLeAdd (h:LocU (pairV X Y)) (v:ℤ): ∃ g:MixRen,
    eventProb (fun ω => moveVar g (fun ω => (((X ω).val-A:ℤ), ((Y ω).val-B:ℤ))) ω ≠
      (((X ω).val-A+v*((Y ω).val-B):ℤ), ((Y ω).val-B:ℤ))) ≤ |(v:ℝ)| * B/(2*A+1:ℕ) := by
  obtain ⟨hX, hY, hi⟩ := indepIff.1 h
  obtain ⟨g, hSmSF2, hMulMemDep⟩ := locE5 hX hi fun y => Equiv.addRight ((v*(y.val-B):ℤ):ZMod (2*A+1))
  have hw := smLePow (V := fun ω => v*((Y ω).val-B)) (b := |(v:ℝ)| * B) hX
    (indep2 hi fun _ _ e => by simp only [e]) fun ω => by
      have hlt := ZMod.val_lt (Y ω)
      have hb: |((Y ω).val-B:ℤ)| ≤ B := abs_le.2 ⟨by omega, by omega⟩
      rw [Int.cast_mul, abs_mul]
      gcongr
      exact_mod_cast hb
  refine ⟨g, smInlLe hw fun ω e => ?_⟩
  have eXA:X (g.1.symm ω) = X ω+(v*((Y ω).val-B):ℤ) := congrFun hSmSF2 ω
  have mvP12:Y (g.1.symm ω) = Y ω := congrFun hMulMemDep ω
  simp only [Function.comp, eXA, mvP12, e]
  ring_nf
end EvalPderiv2
end APF.ResGeo.AbsLeEqCard
end
end

/- P.M84161 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {Γ Δ:Type}
/-- 取lieLeNorm为(X ω).val:ℤ -/
def lieLeNorm {q:ℕ} (X:MSS → ZMod q):MSS → ℤ := fun ω => ((X ω).val:ℤ)
/-- 取sm2为V ω:ZMod m -/
def sm2 (m:ℕ) (V:MSS → ℤ):MSS → ZMod m := fun ω => (V ω:ZMod m)
/-- 取mvPPoly2为X ω+(V ω:ZMod q) -/
def mvPPoly2 {q:ℕ} (X:MSS → ZMod q) (V:MSS → ℤ):MSS → ZMod q := fun ω => X ω+(V ω:ZMod q)
/-- 验证幂满足LocU -/
def FilterPrimesPrimes (s:Sc) {m:ℕ} [NeZero m] (E:MSS → ZMod m) (V:MSS → ℤ):Prop :=
  LocU E ∧ eventProb (fun ω => E ω ≠ sm2 m V ω) ≤ s.J⁻¹^4
/-- 为(p:ℕ).Prime给出Fact -/
instance (p:Nat.Primes):Fact (p:ℕ).Prime := ⟨p.2⟩
/-- 赋予p:ℕ非零性 -/
instance (p:Nat.Primes):NeZero (p:ℕ) := ⟨p.2.ne_zero⟩
/-- 要求合并剩余类与积的条件 -/
def MatPosBits (s:Sc) (n C₀:ℕ) (V:MSS → ℤ):Prop := Loc V ∧ ∀ p:sm12 C₀ s.J,
  ∃ E:MSS → ZMod ((p.1:ℕ)^n), LocU E ∧ eventProb (fun ω => E ω ≠ sm2 _ V ω) ≤ 2*s.J⁻¹^5
open Classical in
/-- 要求存在I满足有界条件 -/
def MesUnif (J z:ℝ) (L:MSS → ℤ):Prop :=
  ∃ I, SampPart.IsSuppOn (Setoid.ker L) I ∧ ∀ A:Set ℤ, |sz3 I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card:ℝ)/(2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹^5
/-- 用差定义sm60 -/
def sm60 (z:ℝ) (l:ℕ):MSS → ℤ := fun ω => lieLeNorm (coordVar (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
/-- 由coordIdx构造exp36 -/
def exp36 (z:ℝ) (l:ℕ):MAI := coordIdx (2 * ⌊Real.exp z⌋₊ + 1) l
/-- Box含natural3及natural2 -/
structure Box (q q':ℕ) where
  natural3:ℕ
  natural2:ℕ
  ne:coordIdx q natural3 ≠ coordIdx q' natural2
  g:ℕ → MixRen
  g_add: ∀ v v', g (v+v') = g v*g v'
  suppAlg: ∀ v, Renaming (g v).1 {coordIdx q natural3, coordIdx q' natural2}
  mvPolynomialInl: ∀ v:ℕ, moveVar (g v) (coordVar q natural3) = mvPPoly2 (coordVar q natural3) fun ω => v*lieLeNorm (coordVar q' natural2) ω
  mvPolynomialInl_2: ∀ v, moveVar (g v) (coordVar q' natural2) = coordVar q' natural2
namespace Box
variable {q q':ℕ} (B:Box q q')
/-- 取值为coordVar q B.natural3 -/
abbrev X:MSS → ZMod q := coordVar q B.natural3
/-- 取值为coordVar q' B.natural2 -/
abbrev Y:MSS → ZMod q' := coordVar q' B.natural2
/-- 构造有限集I -/
abbrev I:Finset MAI := {coordIdx q B.natural3, coordIdx q' B.natural2}
/-- 推出LocU (pairV B.X B.Y) -/
theorem valE2 [NeZero q] [NeZero q'] (h:2 ≤ q) (h':2 ≤ q'):LocU (pairV B.X B.Y) :=
  indepIff.2 ⟨AbsLeEqCard.coord2 h _, AbsLeEqCard.coord2 h' _, AbsLeEqCard.indepCoord B.ne⟩
/-- 用congrArg推出DetBy -/
theorem smSz2 (h:2 ≤ q) (h':2 ≤ q'):DetBy (pairV B.X B.Y) (smSz B.I) ∧ DetBy (smSz B.I) (pairV B.X B.Y) := by
  have:NeZero q := ⟨by omega⟩
  have:NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (AbsLeEqCard.szZMod h _) (congrFun e ⟨coordIdx q B.natural3, by simp⟩)
  · exact congrArg (AbsLeEqCard.szZMod h' _) (congrFun e ⟨coordIdx q' B.natural2, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (AbsLeEqCard.szZMod h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (AbsLeEqCard.szZMod h' _).injective (congrArg Prod.snd e)
end Box
/-- 使B.natural3与natural3相等 -/
theorem jBd {q q':ℕ} (h:2 ≤ q) (_h':2 ≤ q') {natural3 natural2:ℕ} (ne:coordIdx q natural3 ≠ coordIdx q' natural2) :
    ∃ B:Box q q', B.natural3 = natural3 ∧ B.natural2 = natural2 :=
  have:NeZero q := ⟨by omega⟩
  ⟨⟨natural3, natural2, ne, fun v => AbsLeEqCard.equivPermSubty h ne v, fun v v' => by rw [Nat.cast_add, AbsLeEqCard.addEqMul21],
    fun v => AbsLeEqCard.renamingPerm2 h ne v, fun v => AbsLeEqCard.coordE8 h ne v,
    fun v => AbsLeEqCard.coord4 h ne v⟩, rfl, rfl⟩
/-- 选取l使coordIdx q l∉I -/
theorem iNotMem (q:ℕ) (I:Finset MAI): ∃ l, coordIdx q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
/-- 验证素幂滤过的DependsOn -/
theorem dependsCoord (q l:ℕ):DependsOn (coordVar q l) (({coordIdx q l}:Finset MAI):Set MAI) :=
  AbsLeEqCard.dependsCoord q l
/-- 选取函数E满足Disjoint -/
theorem disjointBd [Fintype Γ] {Z:MSS → Δ} {V E₀:MSS → Γ} (hV:Loc V) (h₀:LocU E₀) (hi:Indep E₀ Z)
    (I:Finset MAI): ∃ (E:MSS → Γ) (U:Finset MAI), Disjoint I U ∧ LocU E ∧ Indep E Z ∧
      eventProb (fun ω => E ω ≠ V ω) ≤ eventProb (fun ω => E₀ ω ≠ V ω) ∧ DetBy E (pairV (pairV Z V) (smSz U)) :=
  AbsLeEqCard.disjointBd hV h₀ hi I
/-- 构造locA的见证 -/
theorem FilterPrimesPrimes.locA {s:Sc} {m:ℕ} [NeZero m] {E:MSS → ZMod m} {V:MSS → ℤ} (h:FilterPrimesPrimes s E V) (hV:Loc V) (g:MixRen) :
    FilterPrimesPrimes s (moveVar g E) (moveVar g V) :=
  ⟨h.1.locA g, (locE2 g (AbsLeEqCard.locGt h.1.1 hV fun e v => e ≠ (v:ZMod m))).trans_le h.2⟩
/-- 用m/q控制eventProb -/
theorem smLePow {q:ℕ} [NeZero q] {X:MSS → ZMod q} {V:MSS → ℤ} (hX:LocU X) (hi:Indep X V) {m:ℝ}
    (hm: ∀ ω, |(V ω:ℝ)| ≤ m):eventProb (fun ω => lieLeNorm (mvPPoly2 X V) ω ≠ lieLeNorm X ω+V ω) ≤ m/q :=
  AbsLeEqCard.smLePow hX hi hm
/-- 素幂滤过中有Loc L -/
theorem MesUnif.detLog {J z:ℝ} {L:MSS → ℤ} (h:MesUnif J z L):Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, dependsIffInr.2 hI⟩
open Classical in
/-- 用差刻画MesUnif J z L -/
private theorem locIff_2P1483 {J z:ℝ} {L:MSS → ℤ}:MesUnif J z L ↔ Loc L ∧ ∀ A:Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1:ℝ) else 0| ≤ J⁻¹^5 := by
  have box: ∀ A:Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1:ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card:ℝ)/(2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c:(Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count: ∀ {I:Finset MAI}, DependsOn L (I:Set MAI) → ∀ A:Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
/-- 化简得2≤2*⌊Real.exp z⌋₊+1 -/
private theorem sizeBound_4P1483 {z:ℝ} (hz:0 ≤ z):2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have:1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
/-- 把eventProb化为指数 -/
private theorem iccIdentityP1483 {z:ℝ} (hz:0 ≤ z) (l:ℕ) (A:Set ℤ):eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1:ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (sizeBound_4P1483 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val:ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1:ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
/-- 素幂滤过中有Loc (sm60 z l) -/
private theorem locInProof_9P1483 (z:ℝ) (l:ℕ):Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x:ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val:ℤ) - ⌊Real.exp z⌋₊
/-- 改写得MesUnif J z (sm60 z l) -/
theorem sm83 {J z:ℝ} (hJA:0 ≤ J) (hz:0 ≤ z) (l:ℕ):MesUnif J z (sm60 z l) :=
  locIff_2P1483.2 ⟨locInProof_9P1483 z l, fun A => by rw [iccIdentityP1483 hz, sub_self, abs_zero]; positivity⟩
/-- 用Real.exp z控制绝对值 -/
theorem smLeExp {z:ℝ} (_hz:0 ≤ z) (l:ℕ) (ω:MSS): |(sm60 z l ω:ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (coordVar (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb: |sm60 z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [sm60, lieLeNorm, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
/-- 化简验证DependsOn -/
theorem dependsSm (z:ℝ) (l:ℕ):DependsOn (sm60 z l) (({exp36 z l}:Finset MAI):Set MAI) :=
  fun _ _ e => by simp only [sm60, lieLeNorm, dependsCoord _ l e]
/-- 选取g控制eventProb -/
theorem MesUnif.conj {J z:ℝ} {L L':MSS → ℤ} (h:MesUnif J z L) (h':MesUnif J z L') :
    ∃ g:MixRen, eventProb (fun ω => moveVar g L ω ≠ L' ω) ≤ 2*J⁻¹^5 := by
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum h.detLog h'.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := 2*J⁻¹^5) fun A => by
    linarith [abs_sub_le_iff.1 ((locIff_2P1483.1 h).2 A), abs_sub_le_iff.1 ((locIff_2P1483.1 h').2 A)]
  exact ⟨g, hg⟩
/-- 用下取整定义expSubIff -/
def expSubIff (z:ℝ):ℕ := ⌊Real.exp (z/2)⌋₊
end APF.ResGeo
end
end

/- P.M72875 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {Γ Δ Θ:Type}
/-- 素幂滤过中有0≤eventProb A -/
theorem valNonneg6 (A:MSS → Prop):0 ≤ eventProb A := measureReal_nonneg
/-- 比较eventProb在A和B处 -/
theorem mesSmLe {A B:MSS → Prop} (h: ∀ ω, A ω → B ω):eventProb A ≤ eventProb B := measureReal_mono h
/-- 逐点得eventProb A=eventProb B -/
theorem propextSmEq {A B:MSS → Prop} (h: ∀ ω, A ω ↔ B ω):eventProb A = eventProb B := congrArg eventProb (funext fun ω => propext (h ω))
/-- 改写得eventProb A=0 -/
theorem valEqZero28 {A:MSS → Prop} (h: ∀ ω, ¬A ω):eventProb A = 0 := by
  rw [eventProb, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
/-- 反证得eventProb A≤b+c -/
theorem addBd5 {A B C:MSS → Prop} {b c:ℝ} (hb:eventProb B ≤ b) (hc:eventProb C ≤ c) (h: ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    eventProb A ≤ b+c :=
  calc eventProb A ≤ eventProb fun ω => B ω ∨ C ω := mesSmLe fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ eventProb B+eventProb C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b+c := add_le_add hb hc
/-- 用b+c控制eventProb -/
theorem addBd10 {B C:MSS → Prop} {b c:ℝ} (hb:eventProb B ≤ b) (hc:eventProb C ≤ c):eventProb (fun ω => B ω ∨ C ω) ≤ b+c :=
  addBd5 hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
/-- 素幂滤过中有DetBy Z Z -/
theorem smInjSm (Z:MSS → Γ):DetBy Z Z := fun _ _ h => h
/-- 由同余性得DetBy Z (pairV Z Z') -/
theorem smInj (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z (pairV Z Z') := fun _ _ h => congrArg Prod.fst h
/-- 由同余性得DetBy Z' (pairV Z Z') -/
theorem smInj2 (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z' (pairV Z Z') := fun _ _ h => congrArg Prod.snd h
/-- 素幂滤过中有DetBy Z Z'' -/
theorem zA2 {Z:MSS → Γ} {Z':MSS → Δ} {Z'':MSS → Θ} (h:DetBy Z Z') (h':DetBy Z' Z''):DetBy Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
/-- 用外延性得DetBy (pairV Z Z') Z'' -/
theorem zAux {Z:MSS → Γ} {Z':MSS → Δ} {Z'':MSS → Θ} (h:DetBy Z Z'') (h':DetBy Z' Z'') :
    DetBy (pairV Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
/-- 选取κ使f ω=κ (Z ω) -/
theorem detLeSr [Nonempty Γ] {f:MSS → Γ} {Z:MSS → Δ} (h:DetBy f Z): ∃ κ:Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
/-- 推出DetBy X (lieLeNorm X) -/
theorem zInj {q:ℕ} [NeZero q] (X:MSS → ZMod q):DetBy X (lieLeNorm X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)
/-- 由单调性得Indep Y Z' -/
theorem indep3 {Z:MSS → Γ} {Z':MSS → Δ} {Y:MSS → Θ} (h:Indep Z Z') (hY:DetBy Y Z):Indep Y Z' :=
  h.mono hY (smInjSm _)
/-- 由单调性得Indep Z Y -/
theorem indep2 {Z:MSS → Γ} {Z':MSS → Δ} {Y:MSS → Θ} (h:Indep Z Z') (hY:DetBy Y Z'):Indep Z Y :=
  h.mono (smInjSm _) hY
/-- 推出Indep Z₃ (pairV Z₁ Z₂) -/
theorem indep12 {Z₁:MSS → Γ} {Z₂:MSS → Δ} {Z₃:MSS → Θ} (h:Indep Z₁ (pairV Z₂ Z₃)) (h':Indep Z₂ Z₃) :
    Indep Z₃ (pairV Z₁ Z₂) := (h.elimA h').1.symm
/-- 推出LocU (pairV E E') -/
theorem finLI [Fintype Γ] [Fintype Δ] {E:MSS → Γ} {E':MSS → Δ} (h:LocU E) (h':LocU E') (hi:Indep E E') :
    LocU (pairV E E') := indepIff.2 ⟨h, h', hi⟩
/-- 化简传递LocU条件 -/
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z)
    (hf:DetBy f Z):LocU (fun ω => E ω+f ω) ∧ Indep (fun ω => E ω+f ω) Z := by
  obtain ⟨κ, hκ⟩ := detLeSr hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.mvPDvdEval hE fun z => Equiv.addRight (κ z)
/-- 由同余性传递LocU条件 -/
theorem indepGt6 [Fintype Γ] [AddCommGroup Γ] {E f:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z)
    (hf:DetBy f Z):LocU (fun ω => E ω-f ω) ∧ Indep (fun ω => E ω-f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
/-- 由同余性传递LocU条件 -/
theorem indep7 {q:ℕ} [NeZero q] {X:MSS → ZMod q} {V:MSS → ℤ} {Z:MSS → Δ} (hX:LocU X) (h:Indep X Z)
    (hV:DetBy V Z):LocU (mvPPoly2 X V) ∧ Indep (mvPPoly2 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
/-- 素幂滤过中有SameLaw E E' -/
theorem bothA [Fintype Γ] {E E':MSS → Γ} (h:LocU E) (h':LocU E'):SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
/-- 推出CondallyIndep A (pairV B E) E -/
theorem eqNeIndep {A:MSS → Γ} {B:MSS → Δ} {E:MSS → Θ} (h:Indep B A) (hE:DetBy E A) :
    CondallyIndep A (pairV B E) E := by
  have lE := h.2.1.rootConjecture hE
  refine ⟨h.2.1, h.1.evalEqZero lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | hNeA
  · have h₁ := (indep2 h (zAux (smInjSm A) hE)).2.2 b (c, e')
    have h₂ := (indep2 h hE).2.2 b e'
    simp only [pairV, Prod.mk.injEq] at h₁ ⊢
    rw [propextSmEq (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      propextSmEq (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [pairV, Prod.mk.injEq]
    rw [valEqZero28 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hNeA (h.2.1.2.symm.trans h.2.2),
      valEqZero28 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hNeA (h.1.2.symm.trans h.2)]
    ring
/-- 选取函数E满足Indep -/
theorem exSmZMod [Fintype Γ] {A:MSS → Δ} {B:MSS → Θ} {V E₀:MSS → Γ} (h:Indep A B) (hV:DetBy V A)
    (h₀:LocU E₀): ∃ E:MSS → Γ, LocU E ∧ Indep (pairV E A) B ∧
      eventProb (fun ω => E ω ≠ V ω) ≤ eventProb fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.evalEqZero h.2.1
  have triv:Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProb]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := disjointBd (h.1.rootConjecture hV) h₀ triv I
  have hT:Indep (smSz U) (pairV A B) :=
    indepA (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indep3 (hT.elimA h).1 (zAux (zA2 hf ?_) (smInj2 _ _)), hpr⟩
  exact zAux (zAux (fun _ _ _ => rfl) (zA2 hV (smInj2 _ _))) (smInj _ _)
/-- 化简证核对lieLeNorm与X ω相等 -/
theorem zMod13 {q:ℕ} [NeZero q] (X:MSS → ZMod q) (ω:MSS):((lieLeNorm X ω:ℤ):ZMod q) = X ω := by simp [lieLeNorm]
/-- 用lieLeNorm控制0:ℝ -/
theorem neZeroSmLe {q:ℕ} (X:MSS → ZMod q) (ω:MSS):(0:ℝ) ≤ (lieLeNorm X ω:ℝ) := by simp [lieLeNorm]
/-- 用q控制lieLeNorm -/
theorem qBd3 {q:ℕ} [NeZero q] (X:MSS → ZMod q) (ω:MSS):(lieLeNorm X ω:ℝ) ≤ q := by
  rw [lieLeNorm, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
/-- 用q控制绝对值 -/
theorem qBd {q:ℕ} [NeZero q] (X:MSS → ZMod q) (ω:MSS): |(lieLeNorm X ω:ℝ)| ≤ q := by
  rw [abs_of_nonneg (neZeroSmLe X ω)]
  exact qBd3 X ω
end APF.ResGeo.ENNIsDns
end
end

/- P.M84917 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo
end APF.ResGeo
open APF
open APF.ResGeo
variable [Arithmetic.Reg.srA]
open RMA
variable {Γ Δ:Type}
section
namespace APF.ResGeo.Box
end APF.ResGeo.Box
open APF.ResGeo.Box
variable {q q':ℕ} (B:Box q q')
end
/-- 由单调性证最终满足积条件 -/
private theorem Arithmetic.Reg.powLeSm2 (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, s.J^20 ≤ s.algMap n C₀ ∧
    ∀ p:sm12 C₀ s.J, (((p.1:ℕ)^n:ℕ):ℝ)*s.J^20 ≤ s.algMap n C₀ := by
  filter_upwards [Arithmetic.Reg.mulLePow2 n h,
    Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hs hJA
  have h1:1 ≤ 2*s.J^C₀ := by linarith [one_le_pow₀ (n := C₀) hJA]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
omit [Arithmetic.Reg.srA] in
/-- 推出a≤q∧64*(a/q)≤J⁻¹^5 -/
private theorem APF.ResGeo.aLePow2 {J a q:ℝ} (hJA:2 ≤ J) (ha:0 ≤ a) (h:a*J^15 ≤ q) (hq:0 < q) :
    a ≤ q ∧ 64*(a/q) ≤ J⁻¹^5 := by
  have h10Aux:(64:ℝ) ≤ J^10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64*a*J^5 ≤ J^10*a*J^5 := by gcongr
    _ = a*J^15 := by ring
    _ ≤ q := h
/-- 由单调性证最终满足幂条件 -/
private theorem Arithmetic.Reg.zLePow5 (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (q:ℕ) [NeZero q] (X:MSS → ZMod q)
    (c:ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p:sm12 C₀ s.J, ∃ E:MSS → ZMod ((p.1:ℕ)^n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω-c) ω) ≤ s.J⁻¹^5 := by
  filter_upwards [Arithmetic.Reg.powLeSm2 n h,
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s hs hJA q _ X c hq hX p
  have hq':(s.algMap n C₀:ℝ) ≤ q := by exact_mod_cast hq
  have dep131:s.J^15 ≤ s.J^20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1:ℕ)^n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω-c, hE.comp (uniqueSymmApply (Equiv.subRight (c:ZMod ((p.1:ℕ)^n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity:0 ≤ (((p.1:ℕ)^n:ℕ):ℝ)/q)]
/-- 化简证明arSubIff -/
theorem Arithmetic.Reg.arSubIff (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (q:ℕ) [NeZero q] (X:MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [Arithmetic.Reg.zLePow5 n h,
    Arithmetic.Reg.cBd 0 (Arithmetic.Reg.xLeSr (by norm_num))] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val:ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
/-- 由单调性证明arSubIff6 -/
theorem Arithmetic.Reg.arSubIff6: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ {n C₀:ℕ} {V:MSS → ℤ}, MatPosBits s n C₀ V → ∀ p:sm12 C₀ s.J,
    ∃ E:MSS → ZMod ((p.1:ℕ)^n), FilterPrimesPrimes s E V := by
  filter_upwards [Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num))] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2*s.J⁻¹^5 ≤ s.J*s.J⁻¹^5 := by gcongr
    _ = s.J⁻¹^4 := by field_simp
/-- 清分母证最终满足积条件 -/
theorem Arithmetic.Reg.nLeLam (c:ℕ)
    (hAddLeAr:4*c+1 ≤ Arithmetic.Reg.srA.be): ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ τ N:ℝ, 0 ≤ τ → τ ≤ s.J⁻¹^3 → N ≤ s.J →
    s.lam^c * √(Real.binEntropy τ+τ*N) ≤ s.tiA c := by
  filter_upwards [Arithmetic.Reg.lamBd 3 (4*c) (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.cLeLam 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hc hJA hl τ N h0 hτ hN
  clear hAddLeAr
  have hJ0Aux:0 < s.J := by linarith
  have hi:s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have h32:s.J⁻¹^3 ≤ s.J⁻¹^2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH:Real.binEntropy τ ≤ 2*s.J⁻¹ :=
    (AbsLeEqCard.binLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgMapMemE:τ*N ≤ s.J⁻¹ :=
    calc τ*N ≤ τ*s.J := by gcongr
      _ ≤ s.J⁻¹^2*s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq: √(Real.binEntropy τ+τ*N) ≤ s.lam⁻¹^(2*c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3*s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Aux (by positivity), one_mul,
      show 2*c*2 = 4*c by ring]
    exact hc
  calc s.lam^c * √(Real.binEntropy τ+τ*N) ≤ s.lam^c*s.lam⁻¹^(2*c) := by gcongr
    _ = s.tiA c := by rw [Sc.tiA, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
omit [Arithmetic.Reg.srA] in
/-- 用差刻画MesUnif J z L -/
private theorem APF.ResGeo.locIff_2P2377 {J z:ℝ} {L:MSS → ℤ}:MesUnif J z L ↔ Loc L ∧ ∀ A:Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1:ℝ) else 0| ≤ J⁻¹^5 := by
  have box: ∀ A:Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1:ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card:ℝ)/(2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c:(Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count: ∀ {I:Finset MAI}, DependsOn L (I:Set MAI) → ∀ A:Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
omit [Arithmetic.Reg.srA] in
/-- 化简得2≤2*⌊Real.exp z⌋₊+1 -/
private theorem APF.ResGeo.sizeBound_4P2377 {z:ℝ} (hz:0 ≤ z):2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have:1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
omit [Arithmetic.Reg.srA] in
/-- 把eventProb化为指数 -/
private theorem APF.ResGeo.iccIdentityP2377 {z:ℝ} (hz:0 ≤ z) (l:ℕ) (A:Set ℤ):eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1:ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (sizeBound_4P2377 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val:ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1:ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
omit [Arithmetic.Reg.srA] in
/-- 推出Loc (sm60 z l) -/
private theorem APF.ResGeo.locInProof_9P2377 (z:ℝ) (l:ℕ):Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x:ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val:ℤ) - ⌊Real.exp z⌋₊
/-- 线性组合证明arSubIff7 -/
theorem Arithmetic.Reg.arSubIff7 (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (z:ℝ) (L:MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [Arithmetic.Reg.zLePow5 n h,
    Arithmetic.Reg.mulLePow2 n h,
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hs hD ht z L hz hL
  have hz0Aux:0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq:s.algMap n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have:s.algMap n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsLeEqCard.coord2 (sizeBound_4P2377 hz0Aux) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum (locInProof_9P2377 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := s.J⁻¹^5) fun A => by
    rw [iccIdentityP2377 hz0Aux]
    exact (abs_sub_le_iff.1 ((locIff_2P2377.1 hL).2 A)).2
  replace hτ := (locE2 g (AbsLeEqCard.locGt hE.1 (locInProof_9P2377 z 0) fun e v => e ≠ (v:ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locA g, le_trans (AbsLeEqCard.addBd5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [sm2, ← not_not.1 h₂]
  exact h₁
/-- 由单调性证最终满足积条件 -/
theorem Arithmetic.Reg.addNeLog (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, ∀ (z:ℝ) (l l':ℕ), 30*s.logSubIff n C₀ ≤ z →
    exp36 (z/2+s.logSubIff n C₀) l ≠ exp36 (z-Real.log (expSubIff z)) l' →
    let X := sm60 (z/2+s.logSubIff n C₀) l
    let Y := sm60 (z-Real.log (expSubIff z)) l'
    let L := fun ω => X ω+expSubIff z*Y ω
    MesUnif s.J z L ∧
    (∀ v:ℤ, |(v:ℝ)| ≤ s.lam → ∃ g:MixRen,
      eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω+v*Y ω, Y ω)) ≤ s.J⁻¹^5) ∧
    ∀ p:sm12 C₀ s.J, ∃ E:MSS → ZMod ((p.1:ℕ)^n), LocU E ∧ Indep E L ∧
      eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹^5 := by
  filter_upwards [Arithmetic.Reg.powLeSm2 n h,
    Arithmetic.Reg.cBd 2 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.lamBd2] with s hs hJA hpos z l l' hz ne X Y L
  set D:ℝ := (s.algMap n C₀:ℝ)
  have dep131: ∀ a:ℝ, a ≤ s.J^5 → a*s.J^15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5+15 from rfl, pow_add]; gcongr) hs.1
  have isCM4:s.J ≤ s.J^5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD:2 ≤ D := (hJA.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0:0 < D := by linarith
  have eD:Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ:0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx:D^2 ≤ Real.exp (z/2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ:0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez:Real.exp z = Real.exp (z/2)^2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsLeEqCard.addBd70 hD hx (A := ⌊Real.exp (z/2+s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z-Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have:NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have:NeZero ((2 * ⌊Real.exp (z/2+s.logSubIff n C₀)⌋₊ + 1)/expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsLeEqCard.coord2 (l := l) (by omega), AbsLeEqCard.coord2 (l := l') (by omega),
    AbsLeEqCard.indepCoord ne⟩
  have small := (aLePow2 hJA zero_le_one (dep131 1 (by linarith)) hD0).2
  have e6:6/D = 6*(1/D) := by ring
  have h0:0 ≤ 1/D := by positivity
  refine ⟨locIff_2P2377.2 ⟨AbsLeEqCard.locGt (locInProof_9P2377 _ l) (locInProof_9P2377 _ l') fun a b => a+expSubIff z*b, fun A =>
    (AbsLeEqCard.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvAux => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsLeEqCard.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow2 hJA (abs_nonneg (v:ℝ)) (dep131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v:ℝ)| * (2/D) := by rw [mul_div_assoc]; gcongr
      _ = 2*(|(v:ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity:0 ≤ |(v:ℝ)| / D)]
  ·
    have hm:(((p.1:ℕ)^n:ℕ):ℝ)*4*s.J^15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5+15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1:ℕ)^n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsLeEqCard.zLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Aux:0 ≤ s.J⁻¹^5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end
end
end
end

/- P.M22128 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
/-- 按定义得LocU (coordVar q l) -/
theorem coord3 {q:ℕ} [NeZero q] (hq:2 ≤ q) (l:ℕ):LocU (coordVar q l) :=
  (coordGt hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (uniqueSymmApply (Equiv.funUnique Unit _))
/-- 推出LocU (mvPPoly2 X V) -/
theorem indepEquiv {q:ℕ} [NeZero q] {X:MSS → ZMod q} {V:MSS → ℤ} (hX:LocU X) (hi:Indep X V):LocU (mvPPoly2 X V) :=
  (Indep.mvPDvdEval hX hi fun v => Equiv.addRight (v:ZMod q)).1
end APF.ResGeo.MvPCases
end
end

/- P.M88537 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
namespace APF.ResGeo.MvPCases
end APF.ResGeo.MvPCases
open APF
open APF.ResGeo
open APF.ResGeo.MvPCases
variable [Arithmetic.Reg.srA]
open RMA
/-- 要求toAffPt2含t及lam -/
structure Arithmetic.Reg.toAffPt2 (s:Sc):Prop where
  t:100 ≤ (Arithmetic.Reg.sumEv s)
  lam:100*(Arithmetic.Reg.sumEv s)^2 ≤ s.lam
  J:s.lam ≤ s.J
/-- 整数运算证明subIff6 -/
theorem Arithmetic.Reg.subIff6: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, Arithmetic.Reg.toAffPt2 s := by
  filter_upwards [Arithmetic.Reg.evalEqDep 100 (Arithmetic.Reg.xLeSr (by norm_num)),
    Arithmetic.Reg.evalE9 100 2 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)),
    Arithmetic.Reg.lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
section
namespace APF.ResGeo.MvPCases.toAffPt2
end APF.ResGeo.MvPCases.toAffPt2
open APF.ResGeo.MvPCases.toAffPt2
variable {s:Sc} (h:Arithmetic.Reg.toAffPt2 s)
include h
/-- 线性组合证sumEv为正 -/
theorem Arithmetic.Reg.toAffPt2.valPos5:0 < (Arithmetic.Reg.sumEv s) := by linarith [h.t]
/-- 用幂控制乘100的积 -/
theorem Arithmetic.Reg.toAffPt2.mulLePow10:100*(Arithmetic.Reg.sumEv s) ≤ (Arithmetic.Reg.sumEv s)^2 := by nlinarith [h.t]
/-- 多项式估算得100≤s.lam -/
theorem Arithmetic.Reg.toAffPt2.facBd:100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow10]
/-- 线性组合得1≤s.lam -/
theorem Arithmetic.Reg.toAffPt2.logBd2:1 ≤ s.lam := by linarith [h.facBd]
/-- 线性组合得0<s.lam -/
theorem Arithmetic.Reg.toAffPt2.lamStrictBd:0 < s.lam := by linarith [h.facBd]
/-- 推出0<(Arithmetic.Reg.erA s) a -/
theorem Arithmetic.Reg.toAffPt2.valPos4 (a:ℕ):0 < (Arithmetic.Reg.erA s) a := pow_pos (inv_pos.2 h.valPos5) a
/-- 尺度中s.tiA c为正 -/
theorem Arithmetic.Reg.toAffPt2.valPos21 (c:ℕ):0 < s.tiA c := pow_pos (inv_pos.2 h.lamStrictBd) c
/-- 线性组合推导尺度界 -/
theorem Arithmetic.Reg.toAffPt2.powLeLeOneInvPosLe {a b:ℕ} (hab:a ≤ b):(Arithmetic.Reg.erA s) b ≤ (Arithmetic.Reg.erA s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valPos5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
/-- 比较tiA在b和a处 -/
theorem Arithmetic.Reg.toAffPt2.powLeLeOneInvPosLe2 {a b:ℕ} (hab:a ≤ b):s.tiA b ≤ s.tiA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBd).le (inv_le_one_of_one_le₀ h.logBd2) hab
/-- 推出s.tiA c≤1 -/
theorem Arithmetic.Reg.toAffPt2.oneBd14 (c:ℕ):s.tiA c ≤ 1 := h.powLeLeOneInvPosLe2 (Nat.zero_le c)
/-- 改写得s.lam*s.tiA 1=1 -/
theorem Arithmetic.Reg.toAffPt2.lamEqOne:s.lam*s.tiA 1 = 1 := by rw [Sc.tiA, pow_one, mul_inv_cancel₀ h.lamStrictBd.ne']
/-- 由erA推得pow20 -/
theorem Arithmetic.Reg.toAffPt2.pow20 (r a:ℕ):(Arithmetic.Reg.sumEv s)^r*(Arithmetic.Reg.erA s) (a+r) = (Arithmetic.Reg.erA s) a := by
  rw [Arithmetic.Reg.erA, Arithmetic.Reg.erA, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valPos5.ne', one_pow, mul_one]
/-- 改写估计积的上界 -/
theorem Arithmetic.Reg.toAffPt2.addBd26 (a:ℕ):100*(Arithmetic.Reg.erA s) (a+1) ≤ (Arithmetic.Reg.erA s) a := by
  rw [← h.pow20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valPos4 _).le
/-- 尺度中积的上界 -/
theorem Arithmetic.Reg.toAffPt2.mulBd8 {a b:ℕ} (hab:a < b):100*(Arithmetic.Reg.erA s) b ≤ (Arithmetic.Reg.erA s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLeLeOneInvPosLe hab) (by norm_num)) (h.addBd26 a)
/-- 尺度中积不超过一 -/
theorem Arithmetic.Reg.toAffPt2.mulLeOne2 {a:ℕ} (ha:0 < a):100*(Arithmetic.Reg.erA s) a ≤ 1 := h.mulBd8 ha
/-- 推出s.lam^a≤s.lam^b -/
theorem Arithmetic.Reg.toAffPt2.derivle {a b:ℕ} (hab:a ≤ b):s.lam^a ≤ s.lam^b := pow_le_pow_right₀ h.logBd2 hab
/-- 推出100*s.lam^a≤s.lam^b -/
theorem Arithmetic.Reg.toAffPt2.lamBd7 {a b:ℕ} (hab:a < b):100*s.lam^a ≤ s.lam^b :=
  calc 100*s.lam^a ≤ s.lam*s.lam^a := mul_le_mul_of_nonneg_right h.facBd (pow_pos h.lamStrictBd a).le
    _ = s.lam^(a+1) := (pow_succ' _ _).symm
    _ ≤ s.lam^b := h.derivle hab
/-- 推出1≤s.lam^a -/
theorem Arithmetic.Reg.toAffPt2.oneLeLam (a:ℕ):1 ≤ s.lam^a := one_le_pow₀ h.logBd2
/-- 推出s.lam^a+s.lam^b≤s.lam^m -/
theorem Arithmetic.Reg.toAffPt2.lamBd8 {a b m:ℕ} (ha:a < m) (hb:b < m):s.lam^a+s.lam^b ≤ s.lam^m := by
  linarith [h.lamBd7 ha, h.lamBd7 hb, h.oneLeLam m]
/-- 用s.lam^2控制乘100的积 -/
theorem Arithmetic.Reg.toAffPt2.lamBd10:100*(s.lam*(Arithmetic.Reg.sumEv s)^2) ≤ s.lam^2 := by nlinarith [h.lam, h.lamStrictBd]
/-- 推出s.J≤s.J^3 -/
theorem Arithmetic.Reg.toAffPt2.powBd52:s.J ≤ s.J^3 := le_self_pow₀ (h.logBd2.trans h.J) three_ne_zero
end
/-- 改写证最终有1≤s.algMap n C₀ -/
theorem Arithmetic.Reg.oneBd31 (n:ℕ) {C₀:ℕ} (h:1 ≤ C₀)
    [Arithmetic.Reg.Bd (n:ℝ)]: ∀ᶠ s:Sc in Arithmetic.Reg.subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [Arithmetic.Reg.mulLePow2 n h,
    Arithmetic.Reg.evalEqDep 1 (Arithmetic.Reg.xLeSr (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end
end
end
end

/- P.M37204 -/
section
noncomputable section
namespace APF.PPM.ExtBaer
open ResGeo
variable {A Γ Δ Θ:Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]
  {T:MSS → A}
/-- 将eventProb值化为1/K.index -/
theorem subEqIdx (hT:LocU T) (K:AddSubgroup A) (x:A):eventProb (fun ω => T ω-x ∈ K) = 1/K.index := by
  classical
  have:Fintype (A ⧸ K) := Fintype.ofFinite _
  have valE2 := hT.comp (cardEqSubtype (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K))
  rw [AddSubgroup.index, Nat.card_eq_fintype_card, ← valE2.2 (QuotientAddGroup.mk' K x)]
  exact ExpDep.propextSmEq fun ω => QuotientAddGroup.eq_iff_sub_mem.symm
omit [Fintype A] in
/-- 核对积与K.index*K'.index相等 -/
theorem idx7 (K K':AddSubgroup A):(K ⊓ K').index*(K ⊔ K').index = K.index*K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_right:K ⊓ K' ≤ K'),
    ← AddSubgroup.relIndex_mul_index (le_sup_left:K ≤ K ⊔ K'), AddSubgroup.inf_relIndex_right,
    AddSubgroup.relIndex_sup_left, mul_right_comm]
/-- 构造CondallyIndep所需见证 -/
theorem subIffSg (hT:LocU T) (f:A →+ Γ) (f':A →+ Δ) (e:A →+ Θ) (hkerAux:e.ker = f.ker ⊔ f'.ker) :
    CondallyIndep (f ∘ T) (f' ∘ T) (e ∘ T) := by
  refine ⟨hT.1.comp f, hT.1.comp f', hT.1.comp e, fun c z t => ?_⟩
  have ringHomEqMatrix: ∀ {x y}, f x = f y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (hkerAux ▸ AddSubgroup.mem_sup_left (f.sub_mem_ker_iff.2 h))
  have hSubMemKerIff: ∀ {x y}, f' x = f' y → e x = e y := fun h =>
    e.sub_mem_ker_iff.1 (hkerAux ▸ AddSubgroup.mem_sup_right (f'.sub_mem_ker_iff.2 h))
  simp only [Function.comp_apply]
  by_cases hx: ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := hx
    have h₁:eventProb (fun ω => f (T ω) = f x ∧ f' (T ω) = f' x ∧ e (T ω) = e x) = 1/(f.ker ⊓ f'.ker).index := by
      rw [← subEqIdx hT _ x]
      refine ExpDep.propextSmEq fun ω => ?_
      rw [AddSubgroup.mem_inf, f.sub_mem_ker_iff, f'.sub_mem_ker_iff]
      exact and_congr_right fun h => and_iff_left (ringHomEqMatrix h)
    have h₂:eventProb (fun ω => e (T ω) = e x) = 1/(f.ker ⊔ f'.ker).index := by
      rw [← subEqIdx hT _ x, ← hkerAux]
      exact ExpDep.propextSmEq fun ω => e.sub_mem_ker_iff.symm
    have h₃:eventProb (fun ω => f (T ω) = f x ∧ e (T ω) = e x) = 1/f.ker.index := by
      rw [← subEqIdx hT _ x]
      exact ExpDep.propextSmEq fun ω => (and_iff_left_of_imp ringHomEqMatrix).trans f.sub_mem_ker_iff.symm
    have h₄:eventProb (fun ω => f' (T ω) = f' x ∧ e (T ω) = e x) = 1/f'.ker.index := by
      rw [← subEqIdx hT _ x]
      exact ExpDep.propextSmEq fun ω => (and_iff_left_of_imp hSubMemKerIff).trans f'.sub_mem_ker_iff.symm
    rw [h₁, h₂, h₃, h₄, one_div_mul_one_div, one_div_mul_one_div, ← Nat.cast_mul, ← Nat.cast_mul,
      idx7]
  ·
    rw [ExpDep.valEqZero26 fun ω h => hx ⟨T ω, h⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! both
    obtain ⟨ω, hc, ht⟩ := not_forall_not.1 fun h => both.1 (ExpDep.valEqZero26 h)
    obtain ⟨ω', hz, ht'⟩ := not_forall_not.1 fun h => both.2 (ExpDep.valEqZero26 h)
    obtain ⟨k, hk, k', hk', sum⟩ := AddSubgroup.mem_sup.1 (hkerAux ▸ e.sub_mem_ker_iff.2 (ht.trans ht'.symm))
    have hf:f (T ω-k) = f (T ω) := by rw [map_sub, hk, sub_zero]
    have hf':f' (T ω-k) = f' (T ω') := by
      rw [sub_eq_iff_eq_add.1 sum.symm, add_assoc, add_sub_cancel_left, map_add, hk', zero_add]
    exact hx ⟨T ω-k, hf.trans hc, hf'.trans hz, (ringHomEqMatrix hf).trans ht⟩
end APF.PPM.ExtBaer
end
end

/- P.M26203 -/
section
open scoped NNReal
noncomputable section
namespace APF.RMA
variable {X:Type} [MetricSpace X] [RMA X] [CAT0 X] {n n' x y z:X} {𝒦:Set X}
/-- 把box嵌套改为左结合 -/
theorem BindD.add462 (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hy:BindD n n' y) (a b:ℝ≥0) :
    (APF.RMA.box (APF.RMA.box x (a • n)) (APF.RMA.box y (b • n))) = (APF.RMA.box (APF.RMA.box x y) ((a+b) • n)) := by
  rw [BindD.elimBoxEq2 (valEqZero12 h a) (valEqZero12 h b) (hx.stepH a) (hy.stepH a) (hx.stepH b)
    (hy.stepH b) (((matSmul h).smul a).stepH b), add5]
/-- 改写证配对将box分解为和 -/
theorem BindD.mat483 (h:(APF.RMA.box n n') = 0) (hx:BindD n n' x) (hz:BindD n n' z) (a:ℝ≥0) :
    cPair z (APF.RMA.box x (a • n)) = cPair z x+a*cPair z n := by
  rw [BindD.matBd (valEqZero12 h a) (hx.stepH a) (hz.stepH a), matE2]
/-- SmulInfixl对条件集的封闭性 -/
theorem SmulInfixl.shift (flat:SmulInfixl 𝒦) (h:(APF.RMA.box n n') = 0) (comapBd: ∀ x ∈ 𝒦, BindD n n' x) :
    SmulInfixl {y | ∃ x ∈ 𝒦, ∃ a:ℝ≥0, y = (APF.RMA.box x (a • n))} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c*a, by rw [boxE, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨(APF.RMA.box x y), flat.box x hx y hy, a+b, BindD.add462 h (comapBd x hx) (comapBd y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have mulLeCast:BindD n n' (APF.RMA.box z (c • n)) := BindD.box h (comapBd z hz) ((matSmul h).smul c)
    have inner: ∀ u ∈ 𝒦, cPair (APF.RMA.box z (c • n)) u = cPair z u+c*cPair n u := fun u hu => by
      rw [matE, BindD.mat483 h (comapBd z hz) (comapBd u hu), matE u, matE u]
    rw [BindD.add462 h (comapBd x hx) (comapBd y hy), BindD.mat483 h (comapBd _ hxy) mulLeCast, BindD.mat483 h (comapBd x hx) mulLeCast,
      BindD.mat483 h (comapBd y hy) mulLeCast, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      BindD.matE15 h (comapBd x hx) (comapBd y hy), NNReal.coe_add]
    ring
end APF.RMA
end
end

/- P.M25422 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- PreShift含o及sh -/
structure PreShift (T:Type) [Preorder T] where
  o:T
  sh:ℝ → T → T
  monotone6: ∀ ϑ, Monotone (sh ϑ)
  addBd27: ∀ ϑ sumSubtypeAddSumSubtype l, sh sumSubtypeAddSumSubtype (sh ϑ l) ≤ sh (ϑ+sumSubtypeAddSumSubtype) l ∧ sh (ϑ+sumSubtypeAddSumSubtype) l ≤ sh sumSubtypeAddSumSubtype (sh ϑ l)
  lBd: ∀ l, sh 0 l ≤ l
  lBd2: ∀ ϑ, 0 ≤ ϑ → ∀ l, l ≤ sh ϑ l
  r:ℝ → ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ], Matrix ρ κ ℤ → (κ → T) → ℝ
  valEqZero86: ∀ φ {ρ κ} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v:Matrix ρ κ ℤ) l, r φ v l = 0
  matEqCard3: ∀ φ φ', φ ≤ φ' → ∀ {ρ κ} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) l,
    r φ' (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) o) = r φ v l+Fintype.card ρ*(φ'-φ)
  subE32: ∀ φ ϑ {ρ κ} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) l,
    r (φ-ϑ) v (fun i => sh ϑ (l i)) = r φ v l
  matEqAdd7: ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v:Matrix ρ κ ℤ) l
    (v':Matrix ρ' κ' ℤ) l', r φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r φ v l+r φ v' l'
  mulBd37: ∀ φ {ρ κ κ'} [Fintype ρ] [Fintype κ] [Fintype κ'] (v:Matrix ρ κ ℤ) l (q:Matrix κ κ' ℤ) l',
    (∀ i i', q i i' ≠ 0 → l' i' ≤ l i) → r φ (v*q) l' ≤ r φ v l
  mulBd36: ∀ φ {ρ ρ' κ} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p:Matrix ρ' ρ ℤ) (v:Matrix ρ κ ℤ) l,
    r φ (p*v) l ≤ r φ v l
  addLeMat3: ∀ φ {ρ κ ρ' κ'} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v:Matrix ρ κ ℤ) l
    (w:Matrix ρ κ' ℤ) (v':Matrix ρ' κ' ℤ) l',
    r φ v l+r φ v' l' ≤ r φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')
  tendstoGtBot: ∀ l, Tendsto (fun φ => r φ (fun _ _:Unit => 1) fun _ => l) atBot (𝓝 0)
/-- 定义sub45 -/
def LatSys.sub45 {R:Type} [CommRing R] (N:LatSys.{u} R) (φ:ℝ) (ι:Type) [Fintype ι]:N.toSMS.Sub ι :=
  (N.shift (-φ) ι ⟨_, N.pow_mem ι⟩).1
/-- 要求lamA含chain及tails -/
structure LatSys.lamA {R:Type} [CommRing R] (N:LatSys.{u} R):Prop where
  chain: ∀ s, 0 ≤ s → ∀ ι [Fintype ι] (A:N.L ι), A ≤ N.shift s ι A
  tails: ∀ {ι} [Fintype ι], ∀ A ∈ N.L ι,
    Tendsto (fun φ:ℝ => N.rel A (N.sub45 (-φ) ι)+N.rel (N.sub45 φ ι) A) atTop (𝓝 0)
/-- depSR含e及rel -/
structure LatSys.depSR {R:Type} [CommRing R] (N N':LatSys.{u} R) where
  e: ∀ (ι:Type) [Fintype ι], N.L ι ≃o N'.L ι
  rel: ∀ ι [Fintype ι] (A B:N.L ι), N'.rel (e ι A).1 (e ι B).1 = N.rel A.1 B.1
  o: ∀ ι [Fintype ι], e ι ⟨_, N.pow_mem ι⟩ = ⟨_, N'.pow_mem ι⟩
  shift: ∀ s ι [Fintype ι] A, e ι (N.shift s ι A) = N'.shift s ι (e ι A)
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:N.L ι) (h:A.1.map t ∈ N.L κ), ValFinty t →
    (e κ ⟨_, h⟩).1 = (e ι A).1.map t
  comapSubm2: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:N.L ι) (B:N.L κ),
    (e ι ⟨_, N.inf_comap_mem t A.1 A.2 B.1 B.2⟩).1 = (e ι A).1 ⊓ (e κ B).1.comap t
  dirSubmodules: ∀ {ι κ} [Fintype ι] [Fintype κ] (A:N.L ι) (B:N.L κ),
    (e (ι ⊕ κ) ⟨_, N.directSum_mem A.1 A.2 B.1 B.2⟩).1 = (e ι A).1.directSum (e κ B).1
namespace PreShift
variable {T:Type} [Preorder T] (τ:PreShift T)
/-- SubShift含N及U -/
structure SubShift where
  N:CMS.{0} ℤ
  U:T → N.toSMS.Sub Unit
  mono:Monotone U
  value: ∀ φ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T),
    N.rel (SMS.Sub.isUnitGtElim v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l)
/-- LamShift含N及U -/
structure LamShift where
  N:LatSys.{0} ℤ
  powDvdIdeal:N.lamA
  U:T → N.toSMS.Sub Unit
  mono:Monotone U
  unitA: ∀ φ, U (τ.sh (-φ) τ.o) = N.sub45 φ Unit
  gen:N.GeneralPositionA fun p:T × ℝ => U p.1 ⊔ N.sub45 p.2 Unit
  shift: ∀ ϑ φ l, (N.shift ϑ Unit ⟨_, gen.1 (l, φ)⟩).1 = U (τ.sh ϑ l) ⊔ N.sub45 (φ-ϑ) Unit
  value: ∀ φ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T),
    N.logIdx (SMS.Sub.isUnitGtElim v (fun i => U (l i)) ⊔ N.sub45 φ ρ) = τ.r φ v l-Fintype.card ρ*φ
/-- 组合C与U等结构 -/
structure Real where
  C:CSys
  U:T → C.Sub Unit
  mem: ∀ l, U l ∈ C.C Unit
  mono:Monotone U
  unitA:U τ.o = C.o
  hEq6: ∀ ϑ l, U (τ.sh ϑ l) = C.scale (-ϑ) (U l)
  gen:C.toLatSys.GeneralPositionA fun p:T × ℝ => C.subA p.2 (U p.1)
  value: ∀ φ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → T),
    C.toLatSys.logIdx (C.subA φ (SMS.Sub.isUnitGtElim v fun i => U (l i))) = τ.r φ v l-Fintype.card ρ*φ
end PreShift
end APF
end
end

/- P.M88228 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.DepCondL
open SMS SMS.Sub
universe u
variable {R:Type} [CommRing R] {ι κ κ':Type} [Fintype ι] [Fintype κ] [Fintype κ']
section PP
variable {M:SMS.{u} R}
/-- 把U.pow ι化为上确界 -/
theorem univ12 (U:M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j:ι => U.map (mat76 R fun _:Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => comapSmIff4.2 (evalSm3.1 hx j))
    (univLeB _ _ (matEqOne16 R ι) fun j =>
      Finset.le_sup (f := fun j:ι => U.map (mat76 R fun _:Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [nId] using arMemLe (mat76 R fun _:Unit => j).transpose U
/-- 将A.directSum化为并 -/
theorem dirEqMat [DecidableEq ι] [DecidableEq κ] (A:M.Sub ι) (B:M.Sub κ) :
    A.directSum B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← directSumSubmsId, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.matEqS]
/-- 化简证isUnitGtElim保持并 -/
theorem unfoldUniv (v:Matrix ι κ R) (U V:κ → M.Sub Unit) :
    (isUnitGtElim v fun i => U i ⊔ V i) = isUnitGtElim v U ⊔ isUnitGtElim v V := by
  simp only [isUnitGtElim, colImage, Sub.subSubmodules]
  exact Finset.sup_sup
/-- 改写得U.colImage v≤U.pow ι -/
theorem scalarBd (v:ι → R) (U:M.Sub Unit):U.colImage v ≤ U.pow ι := by
  have h := arMemLe (Matrix.of fun i (_:Unit) => v i) U
  rwa [nId] at h
omit [Fintype ι] in
/-- 用存在性刻画ValFinty -/
theorem matIff17 [DecidableEq ι] {v:Matrix ι κ R}:ValFinty v ↔ ∃ s:Matrix κ ι R, v*s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!
/-- 构造ValFinty所需见证 -/
theorem matCols [DecidableEq ι] (t:Matrix ι κ R):ValFinty (Matrix.fromCols t (1:Matrix ι ι R)) :=
  matIff17.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP
variable {N:LatSys.{u} R}
/-- 推出N.rel A.1 B.1≠∞ -/
theorem relNe (A B:N.L ι):N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.relBd2 _ _ _)
/-- 把实数值化为RLat.rel -/
theorem rel4 (A B:N.L ι):(N.rel A.1 B.1).toReal = RLat.rel A B := by
  let O:N.L ι := ⟨_, N.pow_mem ι⟩
  let C := A ⊓ B
  have h₁:N.rel A.1 C.1+N.rel C.1 O.1 = N.rel A.1 O.1+N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf C.1, ← N.rel_inf A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂:N.rel O.1 C.1 = N.rel O.1 A.1+N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.rel_inf O.1 C.1, ← N.rel_inf O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (relNe _ _) (relNe _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (relNe _ _) (relNe _ _)] at h₁'
  rw [← N.rel_inf]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal-(N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal-(N.rel O.1 C.1).toReal)
  linarith
/-- 将ENNReal.ofReal化为和 -/
theorem eNNRealEqRel_2 (A B:N.L ι):ENNReal.ofReal (RLat.rkDist A B) = N.rel A.1 B.1+N.rel B.1 A.1 := by
  rw [RLat.rel2, ← rel4, ← rel4, ← ENNReal.toReal_add (relNe _ _) (relNe _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨relNe _ _, relNe _ _⟩)]
/-- 选取b满足Tendsto -/
theorem exLimSig (a:ℕ → N.L ι)
    (h: ∀ ε > (0:ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1+N.rel (a n).1 (a m).1 < ε) :
    ∃ b:N.L ι, Tendsto (fun n => N.rel (a n).1 b.1+N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := RLat.exLimSig a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (eNNRealEqRel_2 (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [eNNRealEqRel_2, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩
/-- 选取b控制b -/
theorem valEqS {a:ℕ → N.toSMS.Sub ι} (ha: ∀ n, a n ∈ N.L ι) (anti:Antitone a) (c:N.L ι)
    (hc: ∀ n, c.1 ≤ a n): ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (relNe ⟨_, ha 0⟩ c) (iSup_le fun n => N.relBd _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩
/-- 推出N.shift 0 ι A=A -/
theorem shiftEqA (A:N.L ι):N.shift 0 ι A = A := ShiftLat.shiftEqA A
/-- 用平移定义shiftA -/
def shiftA (N:LatSys.{u} R) (φ:ℝ) (ι:Type) [Fintype ι]:N.L ι := N.shift (-φ) ι ⟨_, N.pow_mem ι⟩
/-- 按定义证明shift11 -/
@[simp] theorem shift11 (φ:ℝ):(shiftA N φ ι).1 = N.sub45 φ ι := rfl
/-- 推出N.sub45 φ ι∈N.L ι -/
theorem shiftMem (φ:ℝ):N.sub45 φ ι ∈ N.L ι := (shiftA N φ ι).2
/-- 改写得N.sub45 0 ι=N.o.pow ι -/
theorem negZeroEq:N.sub45 0 ι = N.o.pow ι := by rw [LatSys.sub45, neg_zero, shiftEqA]
/-- 把平移化为shiftA -/
theorem shift20 (s φ:ℝ):N.shift s ι (shiftA N φ ι) = shiftA N (φ-s) ι := by
  rw [shiftA, shiftA, ← N.shift_add, neg_sub, sub_eq_add_neg]
/-- 改写证环化简证函数反单调 -/
theorem antitoneGt:Antitone fun φ => N.sub45 φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.pow_mem ι⟩:N.L ι) ≤ N.shift (φ'-φ) ι ⟨_, N.pow_mem ι⟩ from
    (N.pow_le_shift_and_rel_eq (φ'-φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ'+(φ'-φ) = -φ by ring] at this
/-- 用N.sub45 φ κ控制映射 -/
theorem shiftSupEqRightLe (t:Matrix κ ι R) (φ:ℝ):(N.sub45 φ ι).map t ≤ N.sub45 φ κ := by
  have h := N.shift_map_sup (-φ) t ⟨_, N.pow_mem ι⟩ ⟨_, N.pow_mem κ⟩
  simp only [sup_eq_right.2 (arMemLe t N.o)] at h
  exact le_sup_left.trans h.ge
/-- 双向比较，将幂写作N.sub45值 -/
theorem leUnivEq (φ:ℝ):(N.sub45 φ Unit).pow ι = N.sub45 φ ι := by
  refine le_antisymm ?_ fun x hx => evalSm3.2 fun j => ?_
  · rw [univ12]
    exact Finset.sup_le fun j _ => shiftSupEqRightLe _ φ
  · exact comapSmIff4.1 (comapSmIff.1 (shiftSupEqRightLe (mat76 R fun _:Unit => j) φ) hx)
/-- 改写证核对N.shift与并相等 -/
theorem shift10 (s φ:ℝ) (A:N.L ι) :
    (N.shift s ι (A ⊔ shiftA N φ ι)).1 = (N.shift s ι A).1 ⊔ N.sub45 (φ-s) ι := by
  rw [OrderIso.map_sup, shift20]
  rfl
end APF.DepCondL
end
end

/- P.M87908 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PreWithTop
variable {T:Type} [Preorder T] (τ:PreShift T) {ρ κ κ':Type} [Fintype ρ] [Fintype κ] [Fintype κ']
/-- 改写证τ.r非正 -/
theorem matNonpos9 (φ:ℝ) (l:κ → T):τ.r φ (0:Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.mulBd37 φ (0:Matrix ρ Empty ℤ) Empty.elim (0:Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.valEqZero86 (κ := Empty), Matrix.zero_mul] at h
/-- 改写得0≤τ.r φ v l -/
theorem valNonneg86 (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → T):0 ≤ τ.r φ v l := by
  have h := τ.mulBd37 φ v l (0:Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.valEqZero86] at h
/-- 用τ.r φ v l控制τ.r -/
theorem submatBd3 (φ:ℝ) (v:Matrix ρ κ ℤ) {l:κ → T} {l':κ' → T} (f:κ' → κ) (h: ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e:v*(Matrix.of fun i i' => if i = f i' then (1:ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.mulBd37 φ v l _ l' fun i i' hq => ?_
  obtain rfl:i = f i' := by simpa using hq
  exact h i'
/-- 将r值化为τ.r φ v l -/
theorem submatId31 (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → T) {f:κ' → κ} (hf:Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (submatBd3 τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := submatBd3 τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h
/-- 要求存在m控制s -/
def BelowA (𝓛:Finset T) (s:WithTop T):Prop := ∃ m:𝓛, s ≤ (m.1:WithTop T)
open Classical in
/-- 按条件分段定义belowUntop -/
def belowUntop (𝓛:Finset T) (s:WithTop T) (m:𝓛):T := if BelowA 𝓛 s then s.untopD m.1 else m.1
variable {𝓛:Finset T}
/-- 改写得belowUntop 𝓛 l m=l -/
theorem lE13 {l:T} (h:BelowA 𝓛 l) (m:𝓛):belowUntop 𝓛 l m = l := by
  rw [belowUntop, ite_eq_left h, WithTop.untopD_coe]
/-- 推出belowUntop 𝓛 s m=m.1 -/
theorem iteEqRightEq2 {s:WithTop T} (h: ¬ BelowA 𝓛 s) (m:𝓛):belowUntop 𝓛 s m = m.1 := ite_eq_right h
/-- 选取l使s=l -/
theorem BelowA.sEqL {s:WithTop T} (h:BelowA 𝓛 s): ∃ l:T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩
/-- 选取m控制belowUntop -/
theorem exBelowImp {s s':WithTop T} (h:s ≤ s') (m:𝓛): ∃ m', belowUntop 𝓛 s m ≤ belowUntop 𝓛 s' m' := by
  by_cases h':BelowA 𝓛 s'
  · have hs:BelowA 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.sEqL
    obtain ⟨l', rfl⟩ := h'.sEqL
    exact ⟨m, by rw [lE13 hs, lE13 h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs:BelowA 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.sEqL
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [lE13 hs, iteEqRightEq2 h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [iteEqRightEq2 hs, iteEqRightEq2 h']⟩
/-- 由τ.r构造uNeRk -/
def uNeRk (𝓛:Finset T) (φ:ℝ) (a:κ → WithTop T) (t:Matrix ρ κ ℤ):ℝ :=
  τ.r φ (t.submatrix id (Prod.fst:κ × 𝓛 → κ)) fun p => belowUntop 𝓛 (a p.1) p.2
variable (𝓛) (φ:ℝ)
/-- 推出0≤uNeRk τ 𝓛 φ a t -/
theorem rankNonneg (a:κ → WithTop T) (t:Matrix ρ κ ℤ):0 ≤ uNeRk τ 𝓛 φ a t := valNonneg86 τ φ _ _
/-- 双向比较证uNeRk为零 -/
theorem matEqZero70 (a:κ → WithTop T):uNeRk τ 𝓛 φ a (0:Matrix ρ κ ℤ) = 0 :=
  le_antisymm (matNonpos9 τ φ _) (rankNonneg τ 𝓛 φ a 0)
/-- 比较uNeRk在s*t和t处 -/
theorem mulBd136 {μ:Type} [Fintype μ] (a:κ → WithTop T) (s:Matrix μ ρ ℤ) (t:Matrix ρ κ ℤ) :
    uNeRk τ 𝓛 φ a (s*t) ≤ uNeRk τ 𝓛 φ a t :=
  τ.mulBd36 φ s (t.submatrix id (Prod.fst:κ × 𝓛 → κ)) _
/-- 反证比较uNeRk的取值 -/
theorem mulBd135 (b:κ → WithTop T) (a:κ' → WithTop T) (s:Matrix ρ κ ℤ) (t:Matrix κ κ' ℤ)
    (h: ∀ k i, t k i ≠ 0 → a i ≤ b k):uNeRk τ 𝓛 φ a (s*t) ≤ uNeRk τ 𝓛 φ b s := by
  classical
  have dom: ∀ k i (m:𝓛), ∃ m', t k i ≠ 0 → belowUntop 𝓛 (a i) m ≤ belowUntop 𝓛 (b k) m' := fun k i m => by
    by_cases ht:t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (exBelowImp (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q:Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e:s.submatrix id (Prod.fst:κ × 𝓛 → κ)*q = (s*t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [uNeRk, ← e]
  refine τ.mulBd37 φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩:p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂
/-- 用外延性，把uNeRk化为τ.r -/
theorem submatGt2 {ρ':Type} [Fintype ρ'] (a:κ → WithTop T) (a':κ' → WithTop T) (t:Matrix ρ κ ℤ)
    (w:Matrix ρ κ' ℤ) (t':Matrix ρ' κ' ℤ) :
    uNeRk τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst:κ × 𝓛 → κ)) (w.submatrix id (Prod.fst:κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => belowUntop 𝓛 (a p.1) p.2) fun p => belowUntop 𝓛 (a' p.1) p.2) := by
  rw [uNeRk, ← submatId31 τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl
/-- 由t和a构造withTopA -/
def withTopA:PreMatLam ℤ (WithTop T) where
  rk _ a t := ⟨uNeRk τ 𝓛 φ a t, rankNonneg τ 𝓛 φ a t⟩
  eRkIffIsAlgebraic _ a := NNReal.eq (matEqZero70 τ 𝓛 φ a)
  rankBd3L _ b a s t _ h := ⟨mulBd135 τ 𝓛 φ b a s t h, mulBd136 τ 𝓛 φ a s t⟩
  hMap_53 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((submatGt2 τ 𝓛 φ a a' t 0 t').trans (τ.matEqAdd7 φ _ _ _ _)),
      (τ.addLeMat3 φ _ _ _ _ _).trans (submatGt2 τ 𝓛 φ a a' t w t').ge⟩
/-- 逐点，将uNeRk值化为τ.r φ v l -/
theorem coeSubmatrixGt (sumAssocA:𝓛.Nonempty) {l:κ → T} (hl: ∀ i, BelowA 𝓛 (l i)) (v:Matrix ρ κ ℤ) :
    uNeRk τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have:Nonempty 𝓛 := sumAssocA.coe_sort
  rw [uNeRk, ← submatId31 τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => lE13 (hl p.1) p.2)
end APF.PreWithTop
end
end

/- P.M15592 -/
section
open Filter Topology
open scoped ENNReal APF.EEqEqZero
noncomputable section
namespace APF
universe u
open SMS SMS.Sub GenCases
/-- SubIsom含U及o -/
structure SubIsom {R:Type} [CommRing R] (M:CMS.{u} R) (A:Type) where
  U:A → M.toSMS.Sub Unit
  o:A
  σ:ℝ → A → A
  isom: ∀ s, RelEval U (U ∘ σ s)
  hAdd3: ∀ s t a, U (σ (s+t) a) = U (σ s (σ t a))
  hEq4: ∀ a, U (σ 0 a) = U a
  fin: ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain: ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  hRelEqENNReal: ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s
namespace SubIsom
variable {R:Type} [CommRing R] {M:CMS.{u} R} {A:Type} (X:SubIsom M A) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 由carrier构造L -/
def L (ι:Type) [Fintype ι]:Sublattice (M.toSMS.Sub ι) where
  carrier := isAlgIsRing X.U ι
  supClosed' _ h _ h' := subSubMemMem h h'
  infClosed' _ h _ h' := subMem_2 h h'
/-- 取存在见证及其条件 -/
def sm228 (s:ℝ) (S:X.L ι):X.L ι :=
  ⟨((X.isom s).exIsomSMem S.2).choose, evalIdMem ((X.isom s).exIsomSMem S.2).choose_spec⟩
/-- S.1属于evalNeEqSm -/
theorem smMem110 (s:ℝ) (S:X.L ι):(S.1, (X.sm228 s S).1) ∈ evalNeEqSm X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).exIsomSMem S.2).choose_spec
/-- 推出(X.sm228 s S).1=S' -/
theorem sm162 {s:ℝ} {S:X.L ι} {S':M.toSMS.Sub ι} (h:(S.1, S') ∈ evalNeEqSm X.U (X.U ∘ X.σ s) ι) :
    (X.sm228 s S).1 = S' := (X.isom s).isomorphicA (X.smMem110 s S) h
/-- 把sm228的加法改为迭代 -/
theorem smId69 (s t:ℝ) (S:X.L ι):X.sm228 (s+t) S = X.sm228 s (X.sm228 t S) := by
  refine Subtype.ext (X.sm162 ?_)
  rw [show X.U ∘ X.σ (s+t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.hAdd3 s t)]
  exact (X.isom s).sMem6 (X.smMem110 t S) (X.smMem110 s _)
/-- 逐点得X.sm228 0 S=S -/
theorem smId75 (S:X.L ι):X.sm228 0 S = S := by
  refine Subtype.ext (X.sm162 ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.hEq4]
  exact S.2
/-- 由toFun和invFun构造shift -/
def shift (s:ℝ) (ι:Type) [Fintype ι]:X.L ι ≃o X.L ι where
  toFun := X.sm228 s
  invFun := X.sm228 (-s)
  left_inv S := by rw [← smId69, neg_add_cancel, smId75]
  right_inv S := by rw [← smId69, add_neg_cancel, smId75]
  map_rel_iff' := (X.isom s).valIffComap (X.smMem110 s _) (X.smMem110 s _)
/-- 核对X.sm228与幂相等 -/
theorem sm185 (s:ℝ) (a:A) :
    (X.sm228 s ⟨(X.U a).pow ι, evalMemMem a⟩).1 = (X.U (X.σ s a)).pow ι := X.sm162 (evalMemMem a)
/-- 构造M.rel所需见证 -/
theorem relNe16 {S:M.toSMS.Sub ι} (hS:S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := edistBd hS zero_lt_one
  have heAux:edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.eval101]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top heAux (EEqEqZero.relLeEdist _ _),
      e.relNe12 fun a => (X.fin a).1⟩) (M.relBd2 _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.relNe12 fun a => (X.fin a).2,
      ne_top_of_le_ne_top heAux (EEqEqZero.relLeEdist2 _ _)⟩) (M.relBd2 _ _ _)
/-- 把M.rel化为基数 -/
theorem relEqReal49 {s:ℝ} (hs:0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s*Fintype.card ι) := by
  rw [M.relEqCard, X.hRelEqENNReal s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]
/-- 由toCMS和o构造finRelNe -/
def finRelNe:LatSys.{u} R where
  toCMS := M
  o := X.U X.o
  L := X.L
  pow_mem _ _ := evalMemMem X.o
  fin _ h := X.relNe16 h
  inf_comap_mem t _ h _ h' := comapSmMem t h h'
  map_sup_mem t _ h _ h' := subMem t h h'
  map_mem' _ s htsAux :=
    ⟨fun _ h => tendstoGtMem (matIff11.2 ⟨s, htsAux⟩) h, fun _ h => comapSmMem3 htsAux h⟩
  directSum_mem _ h _ h' := dirSubmodulesMem h h'
  closed _ _ h hlim := cl7.mem_of_tendsto (EEqEqZero.filterIff.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.smId69 s t
  rel_shift_shift s _ _ S T := (X.isom s).ideal5 (X.smMem110 s S) (X.smMem110 s T)
  pow_le_shift_and_rel_eq s _ _ hs :=
    ⟨sBd12 (X.chain s hs) (X.smMem110 s ⟨_, evalMemMem X.o⟩),
      (congrArg (M.rel · _) (X.sm185 s X.o)).trans (X.relEqReal49 hs)⟩
  shift_map_sup s _ _ _ _ t S B := X.sm162 (subMem t (X.smMem110 s S) (X.smMem110 s B))
  shift_inf_comap s _ _ _ _ t S B := X.sm162 (comapSmMem t (X.smMem110 s S) (X.smMem110 s B))
  shift_map_and_comap r _ _ _ _ _ _ s htsAux S :=
    ⟨X.sm162 (tendstoGtMem (matIff11.2 ⟨s, htsAux⟩) (X.smMem110 r S)),
      X.sm162 (comapSmMem3 htsAux (X.smMem110 r S))⟩
  shift_directSum r _ _ _ _ S B := X.sm162 (dirSubmodulesMem (X.smMem110 r S) (X.smMem110 r B))
/-- 将X.finRelNe.sub45化为幂 -/
theorem negNegEq (φ:ℝ) (ι:Type) [Fintype ι]:X.finRelNe.sub45 φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.sm185 (-φ) X.o
/-- 推出X.finRelNe.GeneralPositionA X.U -/
theorem gen:X.finRelNe.GeneralPositionA X.U :=
  ⟨fun a => evalMem2 (.gen a), fun _ _ _ hS _ hε => edistBd hS hε⟩
/-- 核验高斯模型中的shift -/
theorem shift12 (s:ℝ) (a:A) (h:X.U a ∈ X.finRelNe.L Unit) :
    (X.finRelNe.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.sm162 (evalMem2 (.gen a))
/-- 由单调性证极限为零 -/
theorem tendstoGtRel10 {α:Type} {l:Filter α} {V V':α → M.toSMS.Sub Unit}
    (h: ∀ a, M.SuccH l (fun _ => X.U a) V) (h': ∀ a, M.SuccH l V' fun _ => X.U a) {S:M.toSMS.Sub ι}
    (hS:S ∈ X.L ι):Tendsto (fun x => M.rel S ((V x).pow ι)+M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := edistBd hS (ENNReal.half_pos hε.ne')
  have hlim:Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι)+M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [eval101, add_zero] using Tendsto.add (e.evalGt12 (V := fun x _ => V x) h)
      (e.evalGt12 (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U)+M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U)+M.rel (e.eval X.U) S) :=
        (add_le_add) (M.relBd2 _ _ _) (M.relBd2 _ _ _)
    _ = edist S (e.eval X.U)+(M.rel (e.eval X.U) ((V x).pow ι)+M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [EEqEqZero.edistEqRel]; ring
    _ ≤ ε/2+ε/2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε
/-- 化简验证X.finRelNe.lamA -/
theorem powDvdIdeal (h: ∀ a, M.SuccH atTop (fun _ => X.U a) fun φ:ℝ => X.U (X.σ φ X.o))
    (h': ∀ a, M.SuccH atTop (fun φ:ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a):X.finRelNe.lamA where
  chain s hs _ _ S := sBd12 (X.chain s hs) (X.smMem110 s S)
  tails S hS := by
    simp only [negNegEq, neg_neg]
    exact X.tendstoGtRel10 h h' hS
end SubIsom
end APF
end
end
