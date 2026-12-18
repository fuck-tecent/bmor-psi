import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.HeightTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.PrimeReduction
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.BinaryForms4

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在维特向量和模素数幂的模上实现剩余几何，核对纤维与作用的相容性。 对各素数处的像的亏量求和，验证可和性并给出整体上界。 选取整数环的基，将有理数上的高斯几何和素数处的作用转移到数域。 -/

/- P.M35071 -/
section
section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamSubmodCond_9
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coeffEqRange_2 {i : ℕ} (hi : i ≠ 0) {x y : WittVectorSubfieldCarrier p} (h : (p : WittVectorSubfieldCarrier p) ^ i ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul,
      sub_eq_zero] at e
  exact e

theorem isUnitZMod_4 {z : ℤ} (hz : ((z : WittVectorSubfieldCarrier p)).coeff 0 ≠ 0) (N : ℕ) :
    IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : PFC p) ≠ 0 := by
    have e : ((z : WittVectorSubfieldCarrier p)).coeff 0 = (z : PFC p) :=
        map_intCast (WittVector.constantCoeff (p := p) (R := PFC p)) z
    rwa [e] at hz
  rw [ResGeo.isUnitIffMod, ResGeo.digitAt, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (PFC p) p z).2 h0)

theorem zModGt6 {A : Type} [Fintype A] [DecidableEq A] {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    LocU fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
        ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact hZImpl.comp (ResGeo.cardEqSubtype f hf)

theorem matrixAux_136 : IsFrame (1 : Matrix Unit Unit (WittVectorSubfieldCarrier p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

/-- 逐点验证 IsFrame (Matrix.of ![r, Pi.single b 1])。 -/
theorem matrixSingle_4 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p)
    (hr : (r a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (WittVectorSubfieldCarrier p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → WittVectorSubfieldCarrier p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab,
        ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : ResGG p} {ζ : BotCases W n} {ξ : SubmodZModCarrier W n} {κ : ℝ}

theorem matrixEqZMod (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n)))
    (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : WittVectorSubfieldCarrier p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZImpl (zModGt6 hZImpl L ha) matrixAux_136
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (zModGt6 hZImpl L ha)] at h
  rw [h]
  rfl

theorem matrixEq_489 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (r s : A → WittVectorSubfieldCarrier p) (hw : IsFrame (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) =
        ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i →
      (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hZImpl hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

/-- 分情况证明维特向量的等式。 -/
theorem matrixEq_657 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → WittVectorSubfieldCarrier p) (hr : (r a).coeff 0 ≠ 0)
    (x : WittVectorSubfieldCarrier p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1)
        (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1 : A → WittVectorSubfieldCarrier p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have hlev : ∀ k, subMemL (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      subMemL (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold subMemL
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.mvPDvdEval Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) hZImpl
      (matrixSingle_4 hab r hr) hlev
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : WittVectorSubfieldCarrier p) ^ i * x) •
          (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : WittVectorSubfieldCarrier p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← matrixEq_489 F hZImpl _ _ (matrixSingle_4 hab r hr), ← sh,
      matrixEq_489 F hZImpl _ _ (matrixSingle_4 hab _ hr')]

/-- 用归纳法证明维特向量的等式。 -/
theorem matrixEq_854 (F : BaseSubmodZModBotData ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) (w : A → WittVectorSubfieldCarrier p) (r : A → ℤ) {k₀ : A}
    (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : WittVectorSubfieldCarrier p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : WittVectorSubfieldCarrier p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 = (w k₀).coeff 0 := (coeffEqRange_2 hi (hwr k₀)).symm
  obtain ⟨v, hvAux⟩ : ∃ v : WittVectorSubfieldCarrier p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, starProjectionAux⟩ : ∃ u : WittVectorSubfieldCarrier p, u = (r k₀ : WittVectorSubfieldCarrier p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [starProjectionAux, mul_assoc, mul_comm v, hvAux, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : IsFrame (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) hZImpl hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : WittVectorSubfieldCarrier p) ^ i ∣ (r k : WittVectorSubfieldCarrier p) - u * w k := by
    intro k
    have e : (r k : WittVectorSubfieldCarrier p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * starProjectionAux + (-(w k)) * hvAux
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → WittVectorSubfieldCarrier p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have hCoeffDistinct_7 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : WittVectorSubfieldCarrier p) ^ i * x b) • Pi.single b 1)
          (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hbT ih =>
      rw [Finset.sum_insert hbT, add_left_comm, add_comm (((p : WittVectorSubfieldCarrier p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : WittVectorSubfieldCarrier p) ^ i * x b') • (Pi.single b' 1 : A → WittVectorSubfieldCarrier p))
            k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [matrixEq_657 F hZImpl (Ne.symm hb) _
            (by rw [Pi.add_apply, zero, add_zero]; exact hCoeffDistinct_7) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- 按条件 hk 是否成立分支。
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem polynomialEqEqZMod_6 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    ResGeo.lowDigits p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β,
        (L β : ZMod (p ^ j)) * ResGeo.lowDigits p j (Z β) := by
  simp only [ResGeo.polyEqMod h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : ResGG p} {D : DigMod W} (S : PrSys D) (U : Set ℝ) [W.IsDense]

theorem gamEq_28 (hγ : WinWt p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : MSS → ZMod (p ^ (m + 1))}
    (hL : LocU fun ω (_ : Unit) => L ω) :
    S.gramEqDet (gam U) (o + 1) (fun _ : Unit => fun ω => ResGeo.lowDigits p (o + 1) (L ω))
        (Pi.single ((), Fin.last o) 1) =
      S.gramEqDet (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : LocU fun ω (_ : Unit) => ResGeo.lowDigits p (o + 1) (L ω) :=
    polyIdGt hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.finsupp3 hγ hL', S.finsupp3 hγ hL, Fin.val_last]
  rw [← S.addFilterEq (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end LamSubmodCond_9

open LamSubmodCond_9 in
/-- 用反证法证明条件 LamSubmodCond_9。 -/
theorem lamCoeff : LamSubmodCond_9 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : WittVectorSubfieldCarrier p)).coeff 0 ≠ 0 := by
    rwa [← coeffEqRange_2 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) :=
    polyIdGt hZImpl (k := fun _ => o + 1) fun _ => by omega
  have low := hAevalIffEval.1.1.congr (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w
      (Matrix.of fun _ β => (r β : WittVectorSubfieldCarrier p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (matrixEqZMod hAevalIffEval.2 hZ' r (isUnitZMod_4 hrk o) _)
  have h2 := (matrixEq_854 hξ.2 hZImpl (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (matrixEqZMod hξ.2 hZImpl r (isUnitZMod_4 hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * ResGeo.lowDigits p (o + 1) (Z β ω)) =
      fun ω => ResGeo.lowDigits p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (polynomialEqEqZMod_6 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((gamEq_28 S U ok.pf ho (zModGt6 hZImpl r (isUnitZMod_4 hrk m))).trans h2.symm)

end Arithmetic.AllDegreesForm.ModuleRealization

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace ArithAllDegreesFormCond_53

variable {p : ℕ}

def toNatSimpAll : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem valueEqZero_630 : toNatSimpAll false = 0 := rfl

@[simp] theorem oneEq_147 : toNatSimpAll true = 1 := rfl

theorem finsupp7 {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • bVec (toNatSimpAll k) : VecPow p m) =
        bVec (toNatSimpAll l) := by
  cases l <;> simp

theorem updateEqSubmodZMod {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => isHomE ι (bVec (toNatSimpAll k) : VecPow p m)) l
      (isHomE ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • bVec (toNatSimpAll k) :
               VecPow p m)) =
      submodZMod_20 (isHomE ι (bVec 0 : VecPow p m)) (isHomE ι (bVec 1 : VecPow p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [submodZMod_20, Function.update]

theorem submodZModGt_6 [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    LocU (fun ω b => submodZMod_20 (isHomE ι (bVec 0 : VecPow p m)) (isHomE ι (bVec 1 : VecPow p m)) 0 b ω) := by
  have h := (matModGt (ι := ι) (1 : stabPow p m) 2).comp
    (ResGeo.uniqueSymmApply (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [submodZMod_20, ResGeo.column, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : ResGG p} [W.IsDense] {D : DigMod W}

theorem lamEqAdd (S : PrSys D) {γ : ℝ → ℝ≥0} (hγ : WinWt p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ)
    {u : VecPow p m}
    (hu : SgRk u) : S.wittLow γ lam ι (eval2 u) = S.G γ (m + 1) (m + 1) (isHomE ι u) := by
  rw [show eval2 u = isHomMap u (m + 1) from (addEqSpan u).symm, S.lamEqVec (smSingleton _ _), S.wittEqAdd hγ hu le_rfl]

end ArithAllDegreesFormCond_53

open ArithAllDegreesFormCond_53 in
/-- 逐点验证条件 ArithAllDegreesFormCond_53。 -/
theorem lamHunif : ArithAllDegreesFormCond_53 := by
  intro lamHunif_4 hz p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx ι Za hξ hAevalIffEval hred hDepPos_3 hunif
  classical
  have hNeA : ∀ a b, elimBind p a ι 1 ≠ elimBind p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := isHomE ι (bVec 1 : VecPow p m)
  have hAlgebraMapEqBy : ResGeo.LocU Za := by
    have := (ResGeo.iffIndep.1 hunif).1 false
    convert this using 1
    funext ω
    simp [submodZMod_20]
  obtain ⟨I, hI1, hFinTwoEquiv⟩ := hDepPos_3
  obtain ⟨h, hEval4, hh⟩ := ResGeo.conj (Z := isHomE ι (bVec 0 : VecPow p m)) (Z' := Za)
      (I := insert (elimBind p m ι 0) I)
    (dependsSF (Finset.mem_insert_self _ _))
        (hFinTwoEquiv.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (ResGeo.ExpDep.bothA (lowDepends smSF7) hAlgebraMapEqBy)
  have hd1Aux : Disjoint ({elimBind p m ι 1} : Finset MAI) (insert (elimBind p m ι 0) I) := by
    simp [hI1, hNeA]
  have hX : ResGeo.moveVar h X = X :=
    ResGeo.Renaming.zId2 hEval4 hd1Aux.symm (dependsSF (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hupAux, hdn⟩ := hξ.1.2 ι toNatSimpAll true (fun k => if k = true then 1 else 0) (by simp)
  rw [updateEqSubmodZMod] at hN
  have hM := lamHunif_4 p W (m + 1) (S.gramEqDet (gam U) (m + 1)) ξ _ true N h (submodZModGt_6 ι)
    (fun a => (S.lam3 ok.pf ok.le).zMod_5 _ a h (submodZModGt_6 ι))
        (fun w a hw => hξ.2.zMod_5 _ w a h (submodZModGt_6 ι) hw) hN
  have heq : (fun α => ResGeo.moveVar h (submodZMod_20 (isHomE ι (bVec 0 : VecPow p m)) X 0 α)) =
      submodZMod_20 Za X 0 := by
    funext b ω
    cases b
    · simpa [submodZMod_20] using congrFun hh ω
    · simpa [submodZMod_20] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨MatMod.map (W.rank_act h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hupAux, finsupp7, oneEq_147, lamEqAdd S ok.pf lam ι smSF7,
      (S.eqvReflMat ok.pf le_rfl).eqv h _ (lowDepends smSF7)]
    exact congrArg _ hX
  · change h • N.degEv = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hEval4 hd1Aux
  have hredX : ResGeo.LocU fun ω => ResGeo.lowDigits p (o + 1) (X ω) := by
    have := (ResGeo.iffIndep.1 (polyIdGt hunif
        (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [submodZMod_20] using this
  obtain ⟨h', hHhConj, hh'⟩ := ResGeo.conj (Z := isHomE ι (bVec 1 : VecPow p o))
      (Z' := fun ω => ResGeo.lowDigits p (o + 1) (X ω))
    (I := {elimBind p o ι 1, elimBind p m ι 1}) (dependsSF (by simp))
    (fun x y hxy => congrArg (ResGeo.lowDigits p (o + 1))
        (dependsSF (I := {elimBind p o ι 1, elimBind p m ι 1}) (by simp) hxy))
    (ResGeo.ExpDep.bothA (lowDepends smSF7) hredX)
  have hd2Impl : Disjoint ({elimBind p o ι 0} : Finset MAI) {elimBind p o ι 1, elimBind p m ι 1} := by
    simp [fun a b => (hNeA a b).symm]
  have hE0 : ResGeo.moveVar h' (isHomE ι (bVec 0 : VecPow p o)) = isHomE ι (bVec 0 : VecPow p o) :=
    ResGeo.Renaming.zId2 hHhConj hd2Impl.symm (dependsSF (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hNormE, hDistEqBy_17⟩ := hAevalIffEval.1.2 ι toNatSimpAll false (fun k => if k = false then 1 else 0)
      (by simp)
  rw [updateEqSubmodZMod] at hN'
  have hM' := lamHunif_4 p W (o + 1) (S.gramEqDet (gam U) (o + 1)) finIdx _ false N' h' (submodZModGt_6 ι)
    (fun a => (S.lam3 ok.pf ok.le).zMod_5 _ a h' (submodZModGt_6 ι))
    (fun w a hw => hAevalIffEval.2.zMod_5 _ w a h' (submodZModGt_6 ι) hw) hN'
  have heq' : (fun α => ResGeo.moveVar h'
      (submodZMod_20 (isHomE ι (bVec 0 : VecPow p o)) (isHomE ι (bVec 1 : VecPow p o)) 0 α)) =
      fun b ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 Za X 0 b ω) := by
    funext b ω
    cases b
    · simpa [submodZMod_20] using (congrFun hE0 ω).trans (congrFun hred ω).symm
    · simpa [submodZMod_20] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨MatMod.map (W.rank_act h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hNormE, finsupp7, valueEqZero_630, lamEqAdd S ok.pf lam ι smSF7,
      (S.eqvReflMat ok.pf le_rfl).eqv h' _ (lowDepends smSF7), hE0]
  · change h' • N'.degEv = _
    rw [hDistEqBy_17]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hHhConj hd2Impl

end Arithmetic.AllDegreesForm.ModuleRealization

end

end
end

/- P.M34899 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.Ultralimits RMA APF.PPM Arithmetic.AllDegreesForm
open APF.ResGeo (PFC VecPow stabPow bVec ResGG DigMod Core)

namespace LamCond_12

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixAux_544 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem matrixEqSubmodZMod {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → MSS → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((matrixAux_544 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        submodZMod_20 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [matrixAux_544, submodZMod_20]

omit [NeZero p] in
theorem wEq_37 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : WittVectorSubfieldCarrier p)
    (w : Matrix Unit A (WittVectorSubfieldCarrier p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    matrixFinrank y * (matrixAux_544 a b).map (Int.cast : ℤ → WittVectorSubfieldCarrier p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hab, ha]
  · by_cases hkbAux : k = b
    · subst hkbAux
      simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hka, hb]
    · simp [Matrix.mul_apply, matrixFinrank, matrixAux_544, hka, hkbAux, h0 k hka hkbAux]

omit [NeZero p] in
theorem matrixFinrank_2 (y : WittVectorSubfieldCarrier p) : IsFrame (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [matrixFinrank] using congrFun h0 false

omit [Fact p.Prime] in
theorem submodZModGt_16 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → MSS → ZMod (p ^ n)}
    (hZImpl : LocU fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : LocU fun ω β =>
             submodZMod_20 (Z a) (Z b) 0 β ω := by
  have h := hZImpl.comp (ResGeo.cardEqSubtype (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [submodZMod_20]

def zMod_45 (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem powStrictBound_33 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have hvAux : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ hvAux
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem zModEqPow_7 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (zMod_45 o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [zMod_45, ZMod.val_natCast, Nat.mod_eq_of_lt (powStrictBound_33 h x v)]

theorem bijectiveGtZMod_6 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun nodeA : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        zMod_45 o m nodeA.1 nodeA.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [zModEqPow_7 h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem polynomialEqEqX_2 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    ResGeo.lowDigits p (o + 1) (zMod_45 o m x v) = x := by
  rw [ResGeo.lowDigits, zModEqPow_7 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      (add_zero),
    ZMod.natCast_zmod_val]

def submodZMod_97 (p o m : ℕ) : MSS → ZMod (p ^ (m + 1)) := fun ω =>
  zMod_45 o m (ResGeo.coordVar (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (ResGeo.coordVar (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem dependsOnSubmodZMod_3 (o m : ℕ) :
    DependsOn (submodZMod_97 p o m) (({ResGeo.coordIdx (p ^ (o + 1)) 0, ResGeo.coordIdx (p ^ (m + 1)) 2} :
        Finset MAI) : Set MAI) :=
  fun x y e => by
    simp only [submodZMod_97, ResGeo.coordVar]
    rw [e _ (by simp), e _ (by simp)]

theorem dependsCoord2 (q l : ℕ) :
    DependsOn (ResGeo.coordVar q l) (({ResGeo.coordIdx q l} : Finset MAI) : Set MAI) :=
  fun x y e => by
    simp only [ResGeo.coordVar]
    rw [e _ (by simp)]

theorem disjoint4 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({ResGeo.coordIdx q l} : Finset MAI) {ResGeo.coordIdx q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

/-- 逐点验证乘方的等式。 -/
theorem submodZModGt_13 {o m : ℕ} (h : o ≤ m) :
    LocU fun ω b => submodZMod_20 (submodZMod_97 p o m) (ResGeo.coordVar (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have submodAux_54 : ∀ k l : ℕ, LocU (ResGeo.coordVar (p ^ (k + 1)) l) := fun k l =>
    (ResGeo.iffIndep.1 (ResGeo.coordGt (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have hAddSubgroupBound : LocU (ResGeo.pairV (ResGeo.coordVar (p ^ (o + 1)) 0)
      (ResGeo.coordVar (p ^ (m + 1)) 2)) :=
    ResGeo.indepIff.2 ⟨submodAux_54 o 0, submodAux_54 m 2,
      ResGeo.indepA (dependsCoord2 _ _) (dependsCoord2 _ _)
          (disjoint4 (by decide))⟩
  have hallAux : LocU (ResGeo.pairV (ResGeo.pairV (ResGeo.coordVar (p ^ (o + 1)) 0)
      (ResGeo.coordVar (p ^ (m + 1)) 2))
      (ResGeo.coordVar (p ^ (m + 1)) 1)) :=
    ResGeo.indepIff.2 ⟨hAddSubgroupBound, submodAux_54 m 1, ResGeo.indepA
      (ResGeo.ExpDep.dependsOnA (dependsCoord2 _ _) (dependsCoord2 _ _))
          (dependsCoord2 _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint4 (by decide), disjoint4 (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (bijectiveGtZMod_6 h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (hallAux.comp (ResGeo.cardEqSubtype φ hφ)).comp (ResGeo.uniqueSymmApply e)
  convert hu using 1
  -- 固定输入 ω，逐点比较两个函数。
  funext ω b
  cases b <;> simp [submodZMod_20, submodZMod_97, φ, e]

end LamCond_12

open LamCond_12 in
/-- 逐点验证条件 LamCond_12。 -/
theorem lamCond_3 : LamCond_12 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ finIdx hξ hAevalIffEval A _ _ Z w hZImpl _ coreAux_95
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := coreAux_95
  set y := (p : WittVectorSubfieldCarrier p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have hInrE := wEq_37 hab y w ha hb h0
  have hV : LocU fun ω β => submodZMod_20 (Z a) (Z b) 0 β ω := submodZModGt_16 hZImpl hab
  have hInrEqElim : LocU fun ω α => ResGeo.lowDigits p (o + 1) (Z α ω) :=
      polyIdGt hZImpl (k := fun _ => o + 1) fun _ => hm
  have hVr : LocU fun ω β => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω) :=
    polyIdGt hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (submodZMod_20 (Z a) (Z b) 0) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (matrixAux_544 a b) (matrixFinrank y) (Pi.single ((), ⟨o, ho⟩) 1) hZImpl
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (matrixEqSubmodZMod Z a b) β) ω)
          (matrixFinrank_2 y)
    rw [matrixEqSubmodZMod, hInrE] at e
    exact e.symm
  have e2 : finIdx (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      finIdx (fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω)) (matrixFinrank y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : submodZMod_20 (fun ω => ResGeo.lowDigits p (o + 1) (Z a ω))
        (fun ω => ResGeo.lowDigits p (o + 1) (Z b ω)) 0 =
        fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [submodZMod_20]
    have e := hAevalIffEval.2.pull (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) (matrixAux_544 a b) (matrixFinrank y)
      (Pi.single ((), Fin.last o) 1) hInrEqElim
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (matrixEqSubmodZMod (fun α ω => ResGeo.lowDigits p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (matrixFinrank_2 y)
    rw [matrixEqSubmodZMod, hInrE, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have pairIdentity : isHomE ι (bVec 0 : VecPow p o) = ResGeo.coordVar (p ^ (o + 1)) 0 := ResGeo.finsuppEqCoord ι 0
  have f1 : isHomE ι (bVec 1 : VecPow p m) = ResGeo.coordVar (p ^ (m + 1)) 1 := ResGeo.finsuppEqCoord ι 1
  have H2 : LocU fun ω β => submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω := by
    rw [f1]
    exact submodZModGt_13 hom
  obtain ⟨g, hg⟩ := ResGeo.conj' H2.1 hV.1 (ResGeo.ExpDep.bothA H2 hV)
  have back : ∀ β ω, submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β (g.1.symm ω) =
      submodZMod_20 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => ResGeo.lowDigits p (o + 1) (submodZMod_97 p o m ω)) = isHomE ι (bVec 0 : VecPow p o) := by
    funext ω
    rw [pairIdentity]
    exact polynomialEqEqX_2 hom _ _
  have hElimBindEq : ∃ I : Finset MAI, elimBind p m ι 1 ∉ I ∧ DependsOn (submodZMod_97 p o m) (I : Set MAI) :=
    by
    refine ⟨_, fun hmem => ?_, dependsOnSubmodZMod_3 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have hPolyEqEq_12 : LocU fun ω β => ResGeo.lowDigits p (o + 1)
      (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω) :=
    polyIdGt H2 (k := fun _ => o + 1) fun _ => hm
  have q1A := hξ.2.zMod_5 (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0) (matrixFinrank y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (matrixFinrank_2 y)
  have q2A := hAevalIffEval.2.zMod_5 (fun β ω => ResGeo.lowDigits p (o + 1)
      (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω))
    (matrixFinrank y) (Pi.single ((), Fin.last o) 1) g hPolyEqEq_12 (matrixFinrank_2 y)
  have v1 : (fun β => moveVar g (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β)) =
      submodZMod_20 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => moveVar g fun ω => ResGeo.lowDigits p (o + 1)
      (submodZMod_20 (submodZMod_97 p o m) (isHomE ι (bVec 1 : VecPow p m)) 0 β ω)) =
      fun β ω => ResGeo.lowDigits p (o + 1) (submodZMod_20 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (ResGeo.lowDigits p (o + 1)) (back β ω)
  rw [v1] at q1A
  rw [v2] at q2A
  refine (q2A.symm.trans ?_).trans q1A
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ finIdx ι
      (submodZMod_97 p o m) c t hξ hAevalIffEval H1 hElimBindEq H2)

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M71241 -/
section
open Filter
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open APF APF.PPM APF.ResGeo Arithmetic.AllDegreesForm

namespace ArithAllDegreesFormCond_9

section Witt
variable {A : Type} [CommRing A]

private def matrixAux_320 (A : Type) [CommRing A] : monCol A →ₐ[ℤ] A :=
  MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem matrixEqT_2 (t : A) : matrixAux_320 A (colId t) = t := by simp [matrixAux_320, colId]

private theorem monoidAlgebraInductionOnEq {B : Type} [AddCommGroup B] (f g : monCol A →+ B)
    (h : ∀ t, f (colId t) = g (colId t))
    (χ : monCol A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def addMonoidHomMk_3 (A : Type) [CommRing A] : A →+ monCol A ⧸ colLeSpan A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (colId t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact matMem8 s t

private theorem keyIdealMem {χ : monCol A} (h : matrixAux_320 A χ = 0) : χ ∈ colLeSpan A := by
  have key : Ideal.Quotient.mk (colLeSpan A) χ = addMonoidHomMk_3 A (matrixAux_320 A χ) :=
    monoidAlgebraInductionOnEq (Ideal.Quotient.mk (colLeSpan A) : monCol A →+ monCol A ⧸ colLeSpan A)
      ((addMonoidHomMk_3 A).comp (matrixAux_320 A : monCol A →+ A)) (fun t => by
        change Ideal.Quotient.mk (colLeSpan A) (colId t) = addMonoidHomMk_3 A (matrixAux_320 A (colId t))
        rw [matrixEqT_2]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem mapPMem : (p : monCol A) ∈ colLeSpan A :=
  keyIdealMem (by rw [map_natCast, CharP.cast_eq_zero])

private theorem idealBd12 : colLeSpan A ≤ colLeSpan A * colLeSpan A ⊔ Ideal.span {(p : monCol A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (colId a) (colId b)
  obtain ⟨v, hvAux⟩ := exists_add_pow_prime_eq hp (mat73 a b) (colId (a + b))
  have hsum : mat73 a b + colId (a + b) = colId a + colId b := by rw [mat73, sub_add_cancel]
  have key : mat73 (frobenius A p a) (frobenius A p b) =
      mat73 a b ^ p + p * (mat73 a b * colId (a + b) * v - colId a * colId b * u) := by
    rw [mat73, ← map_add]
    simp only [frobenius_def, col2]
    rw [hsum] at hvAux
    linear_combination hvAux - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (matMem8 a b) p)

private theorem idealBd11 (n : ℕ) : colLeSpan A ≤ colLeSpan A ^ n ⊔ Ideal.span {(p : monCol A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (idealBd12 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem evalEqMat (χ : monCol A) : (eval4 p A χ).coeff 0 = matrixAux_320 A χ :=
  monoidAlgebraInductionOnEq ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (eval4 p A : monCol A →+ WittVector p A)) (matrixAux_320 A : monCol A →+ A) (fun t => by
      change (eval4 p A (colId t)).coeff 0 = matrixAux_320 A (colId t)
      rw [evalEqVec, matrixEqT_2, WittVector.teichmuller_coeff_zero]) χ

private theorem wittDvdEval {n : ℕ} {χ : monCol A} (h : χ ∈ colLeSpan A ^ n) :
    (p : WittVector p A) ^ n ∣ eval4 p A χ := by
  have h₁ : (colLeSpan A).map (eval4 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        evalEqMat]
    simp [mat73, matrixEqT_2]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

/-- 用归纳法证明 χ ∈ colLeSpan A ^ n。 -/
theorem powMem8 {n : ℕ} {χ : monCol A} (h : (p : WittVector p A) ^ n ∣ eval4 p A χ) :
    χ ∈ colLeSpan A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ colLeSpan A := by
      refine keyIdealMem ?_
      rw [← evalEqMat p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
          Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (idealBd11 p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (wittDvdEval p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : eval4 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (mapPMem p)

end Witt

section Swap
variable {p m : ℕ}

def finsuppDomLCongr_2 (a b : ℕ) : stabPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem equivEq_18 (a b : ℕ) (v : VecPow p m) (l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 v l =
    v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem equivEq_16 (a b l : ℕ) : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec l) = bVec (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem equivIff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem equivEqEquivEq_2 (v : VecPow p m) : (finsuppDomLCongr_2 a b : stabPow p m).1 v 0 = v 0 := by
  rw [equivEq_18, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem equivEqEquivEq : (finsuppDomLCongr_2 a b : stabPow p m).1 (bVec 0) = bVec 0 := by
  rw [equivEq_16, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem submodEq_84 (u : VecPow p m) :
    finsuppDomLCongr_2 a b * sm42 0 u = sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) * finsuppDomLCongr_2 a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1 (u.erase 0) = ((finsuppDomLCongr_2 a b : stabPow p m).1 u).erase 0 := by
    ext l
    rw [equivEq_18, Finsupp.erase_apply, Finsupp.erase_apply, equivEq_18]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((equivIff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (equivIff ha hb l).1 hl)]
  rw [smEqErase, smEqErase, map_add, map_smul, e, equivEqEquivEq_2 ha hb]

/-- 分情况证明关于SrSF的断言。 -/
theorem finsuppSingle_21 : SrSF (finsuppDomLCongr_2 a b : stabPow p m) (Finsupp.single 0 1)
    (Finsupp.single 0 1) := fun c => by
  have e : (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [valStrictBd, sr44, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (equivIff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (equivIff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section PhaseMapZeroEvenPhaseData
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}
  {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

/-- 求出 X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t 的等价表达式。 -/
theorem gamEq_21 (u : VecPow p m) (D : ℕ) (t : PFC p) :
    X.a (finsuppDomLCongr_2 a b) * X.gam 0 u D t =
        X.gam 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u) D t * X.a (finsuppDomLCongr_2 a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [SFModules.gamEqOne, SFModules.gamEqOne, mul_one, one_mul]
  · have c := UnitsIffRight.commuteBd X (finsuppSingle_21 (p := p) (m := m) ha hb) D t
    have hS : X.a (finsuppDomLCongr_2 a b) * X.a (sm42 0 u) =
        X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * X.a (finsuppDomLCongr_2 a b) := by
      rw [← map_mul, ← map_mul, submodEq_84 ha hb]
    rw [SFModules.gam, SFModules.gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
        map_inv]
    set A := X.a (finsuppDomLCongr_2 a b)
    set T := sgSub ((X.nlA 0).tor p D t)
    have gam_2 : A * T = T * A := c.eq
    have hEncardEqTranscendental : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (sm42 0 u) * T) = (A * T⁻¹) * X.a (sm42 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (sm42 0 u)) * T := by rw [hEncardEqTranscendental]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * (A * T) := by
        rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (sm42 0 ((finsuppDomLCongr_2 a b : stabPow p m).1 u)) * T * A := by
        rw [gam_2]; simp only [mul_assoc]

theorem mulEq_488 (D : ℕ) (w : List (VecPow p m × PFC p)) :
    X.a (finsuppDomLCongr_2 a b) * X.subA6 D w =
      X.subA6 D (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) * X.a (finsuppDomLCongr_2 a b) := by
  induction w with
  | nil => simp [SFModules.subA6]
  | cons l w ih =>
    simp only [SFModules.subA6, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, gamEq_21 X ha hb, mul_assoc, ih, mul_assoc]

theorem aevalEqEq_54 : X.a (finsuppDomLCongr_2 a b) • X.ζ (eval2 (bVec 0)) = X.ζ (eval2 (bVec 0)) := by
  rw [X.zModSubfldEq _ (eval59 _), aevalId3L, equivEqEquivEq ha hb]

theorem valuationBoundEq_32 (w : submSubfldSubfld2 p m ι) (D : ℕ) (i : ι) :
    X.a (finsuppDomLCongr_2 a b) • X.valBd13 w D i = X.valBd13
        (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) D i := by
  rw [SFModules.valBd13, SFModules.valBd13, SFModules.rkEqSm, SFModules.rkEqSm, ← mul_smul, mulEq_488 X ha hb, mul_smul,
      aevalEqEq_54 X ha hb]
  simp [submSubfldSubfld2.at, List.map_map, Function.comp_def]

omit ha hb in
theorem finsuppEq_49 (w : submSubfldSubfld2 p m ι) :
    finAdj (w.map fun l => ((finsuppDomLCongr_2 a b : stabPow p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom
          (finAdj w) := by
  induction w with
  | nil => simp [finAdj]
  | cons l w ih =>
    rw [List.map_cons, finsupp17, finsupp17, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem finsuppGt (x : toAffPt9 p m ι) :
    AtTopH p (fun D i => X.a (finsuppDomLCongr_2 a b) • X.pxA x D i)
      (X.pxA (Finsupp.mapRange.addMonoidHom
          (finsuppDomLCongr_2 a b : stabPow p m).1.toLinearMap.toAddMonoidHom x)) :=
  (AtTopH.ofeqA fun D i => by rw [SFModules.pxA, valuationBoundEq_32 X ha hb]).trans
    ((X.valBd35 _).trans (AtTopH.ofeqA fun D i => by rw [finsuppEq_49, xE44]))
end PhaseMapZeroEvenPhaseData

/-- 逐步推得关于AtTopH的断言。 -/
theorem finsuppMapRange {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ)
    {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : monCol (ι → PFC p)} (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) :
    AtTopH p (X.pxA (smA δ (bVec a))) (X.pxA (0 : toAffPt9 p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (finsuppDomLCongr_2 1 a : stabPow p m).1.toLinearMap.toAddMonoidHom
      (smA δ (bVec 1)) =
      smA δ (bVec a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, coeff20, coeff20]
    change (finsuppDomLCongr_2 1 a : stabPow p m).1 (δ.coeff t • bVec 1) = _
    rw [map_zsmul, equivEq_16, Equiv.swap_apply_left]
  have h₁ := (X.smSF15 (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ =>
      X.a (finsuppDomLCongr_2 1 a)
  rw [srMvPS3] at h₁
  have h₂ := finsuppGt X one_ne_zero ha (smA δ (bVec 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (AtTopH.ofeqA fun D i => ?_))
  rw [SFModules.evalE18, aevalEqEq_54 X one_ne_zero ha]

section CMProps
variable {p m : ℕ} [Fact p.Prime]

def subfieldAux_42 (p : ℕ) [Fact p.Prime] : PFC p →+* (ℕ → PFC p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (PFC p) p i).symm : PFC p ≃+* PFC p).toRingHom

def subfieldAux_78 (u : List (VecPow p m × PFC p)) : submSubfldSubfld2 p m ℕ := u.map fun l => (l.1, subfieldAux_42 p l.2)

theorem valuationBoundEq_28 {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) (D : ℕ)
    (u : List (VecPow p m × PFC p)) :
    X.rkEqSm D (submodSubfieldSubfield D u) = X.valBd13 (subfieldAux_78 u) D D := by
  simp only [SFModules.valBd13, submSubfldSubfld2.at, subfieldAux_78, submodSubfieldSubfield, List.map_map, Function.comp_def]
  rfl

def subfieldAux_75 (a : ℕ) (u : List (VecPow p m × PFC p)) : monCol (ℕ → PFC p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • colId (subfieldAux_42 p l.2)).sum

theorem submodSubfieldEqW (S : Finset ℕ) (w : VecPow p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (bVec a : VecPow p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)),
          smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem subfieldEq_10 (S : Finset ℕ) (u : List (VecPow p m × PFC p))
    (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    finAdj (subfieldAux_78 u) = ∑ a ∈ S, smA (subfieldAux_75 a u) (bVec a) := by
  induction u with
  | nil => simp [subfieldAux_78, finAdj, subfieldAux_75, srMvPS3]
  | cons l u ih =>
    have e : subfieldAux_78 (l :: u) = (l.1, subfieldAux_42 p l.2) :: subfieldAux_78 u := rfl
    rw [e, finsupp17, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, add37, Finset.sum_add_distrib, colEqFinsupp]
    rw [← Finsupp.single_finsetSum, submodSubfieldEqW S l.1 (hS l List.mem_cons_self)]

theorem subfieldEqWittVector (a : ℕ) (u : List (VecPow p m × PFC p)) :
    eval4 p (ℕ → PFC p) (subfieldAux_75 a u) = WittVector.map (subfieldAux_42 p) (wittVectorTeichmuller u a) := by
  induction u with
  | nil => simp [subfieldAux_75, wittVectorTeichmuller]
  | cons l u ih =>
    have e : wittVectorTeichmuller (l :: u) = WittVector.teichmuller p l.2 • mvPolyAux_30 l.1 + wittVectorTeichmuller u := by
      simp [wittVectorTeichmuller]
    simp only [subfieldAux_75, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, evalEqVec, Finsupp.smul_apply, mvPolyAux_30,
        Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast,
          mul_comm]
end CMProps

private theorem perfectRingSubfield (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → PFC p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PFC p) (p := p)).comp_left⟩

theorem subfieldAux_80 {p m : ℕ} [Fact p.Prime] {u u' : List (VecPow p m × PFC p)}
    (h : (wittVectorTeichmuller u).RealZMODCond (m + 1) (wittVectorTeichmuller u')) (a : ℕ) :
    subfieldAux_75 a u - subfieldAux_75 a u' ∈ colLeSpan (ℕ → PFC p) ^ (m + 1) := by
  have := perfectRingSubfield p
  refine powMem8 p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (subfieldAux_42 p) c, ?_⟩
  rw [map_sub, subfieldEqWittVector, subfieldEqWittVector, ← map_sub, hc, map_mul, map_pow, map_natCast]

section TopologicalSpaceIccCond
variable {p m : ℕ} [Fact p.Prime] {Ω : FMS.{0} (PFC p)} {κ : ℝ} (X : SFModules m Ω κ) {ι : Type}

theorem smulMvPoly (z : toAffPt9 p m ι) {a : ℕ} (ha : a ≠ 0) {δ : monCol (ι → PFC p)}
    (hδ : δ ∈ colLeSpan (ι → PFC p) ^ (m + 1)) : AtTopH p (X.pxA (z + smA δ (bVec a))) (X.pxA z) :=
  (X.mvPGt5 z _).symm.trans (((finsuppMapRange X ha hδ).smul fun D i => X.mvP10 z D i).trans
    ((X.mvPGt5 z 0).trans (AtTopH.ofeqA fun D i => by rw [add_zero])))

theorem sumMembership_27 (z : toAffPt9 p m ι) (S : Finset ℕ) (δ : ℕ → monCol (ι → PFC p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ colLeSpan (ι → PFC p) ^ (m + 1)) :
    AtTopH p (X.pxA (z + ∑ a ∈ S, smA (δ a) (bVec a))) (X.pxA z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using AtTopH.reflA _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (smA _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (smulMvPoly X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end TopologicalSpaceIccCond

end ArithAllDegreesFormCond_9

open ArithAllDegreesFormCond_9 in
/-- 逐步推得条件 ArithAllDegreesFormCond_9。 -/
theorem huToFinset : ArithAllDegreesFormCond_9 := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (VecPow p m × PFC p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hvAux l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hvAux l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : finAdj (subfieldAux_78 u) = finAdj (subfieldAux_78 u') + ∑ a ∈ S,
      smA (subfieldAux_75 a u - subfieldAux_75 a u') (bVec a) := by
    rw [subfieldEq_10 S u (hS u hu fun l hl => List.mem_append_left _ hl),
      subfieldEq_10 S u' (hS u' hu' fun l hl => List.mem_append_right _ hl),
          ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, add37, submSubfldSubfldEq]
    abel
  have opTgt := sumMembership_27 X (finAdj (subfieldAux_78 u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, subfieldAux_80 hc a⟩
  rw [← e] at opTgt
  obtain ⟨c, hc⟩ := ((X.valBd35 _).trans opTgt).trans (X.valBd35 _).symm
  exact ⟨c, hc.mono fun D hD => by rw [valuationBoundEq_28, valuationBoundEq_28]; exact hD D⟩

end Arithmetic.AllDegreesForm.ModuleRealization
end
end

/- P.M84510 -/
section
section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms

namespace SubSummableCond

theorem matEqRel (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') =
      (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]

theorem primesENNRealDistinct_2 (A : SmMask) {U U' : A.M.Sub Unit} (hU : A.SubBotBotCases U) (hU' : A.SubBotBotCases U') :
    A.B.globalReal (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (U.directSum U') ≠ ∞ :=
  A.dg.summable _ _ (SMS.GeneratedBy.dirSubmodules hU hU')

theorem eNNRealOfRealNe {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞)
    (ℓ : Nat.Primes) :
    f ℓ ≠ ∞ := by
  have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
  intro htop
  exact ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])

theorem summableGtLog_6 {f : Nat.Primes → ℝ≥0∞}
    (h : ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  refine (ENNReal.summable_toReal h).congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]

end SubSummableCond

open SubSummableCond in
theorem finSummable : SubSummableCond := by
  intro A U U' hU hU'
  have h := primesENNRealDistinct_2 A hU hU'
  simp only [NumFieldPrimesPlaceDegData.globalReal, matEqRel] at h
  exact ⟨eNNRealOfRealNe h, summableGtLog_6 h⟩

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms

/-- 用线性估计证明条件 PrimesSubCond_16。 -/
theorem hUInsert (h : SubSummableCond) : PrimesSubCond_16 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold NumFieldPrimesPlaceDegData.boundCondPrimesLog NumFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF

namespace PrimesSubCond_15

theorem relEq_58 {T : CSys} {ι : Type} [Fintype ι] {X Y : T.Sub ι} (le : Y ≤ X)
    (W : T.Sub ι) :
    T.rel X W = T.rel X (Y ⊔ W) + T.rel Y W := by
  rw [← T.relE X W, T.rel_add (le_sup_right : W ≤ Y ⊔ W) (sup_le_sup_right le W),
      T.relE Y W,
    sup_comm X W, T.rel9 (le_sup_right : W ≤ Y ⊔ W) X]

end PrimesSubCond_15

/-- 逐步推得条件 PrimesSubCond_15。 -/
theorem grpOverMono : PrimesSubCond_15 := by
  intro A ℓ a U U' ha
  have hY : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U := (A.B.grpOver ℓ).mono inf_le_left
  have hY' : A.B.grpOver ℓ (U ⊓ U') ≤ A.B.grpOver ℓ U' := (A.B.grpOver ℓ).mono inf_le_right
  have split := PrimesSubCond_15.relEq_58 hY
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o)
  rw [A.B.hADistinct ℓ a U ha, A.B.hADistinct ℓ a _ ha] at split
  have finite : (A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U)
      (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (split ▸ le_self_add)
  have nonneg : 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have real := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg nonneg (FMS.valNonneg5 _)),
    ENNReal.toReal_ofReal (mul_nonneg nonneg (FMS.valNonneg5 _))] at real
  calc A.B.relReal2 ℓ a U U'
      ≤ ((A.natNeEval2 ℓ).T.rel (A.B.grpOver ℓ U)
          (A.B.grpOver ℓ (U ⊓ U') ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.natNeEval2 ℓ).T.o)).toReal :=
        ENNReal.toReal_mono finite ((A.natNeEval2 ℓ).T.relBd _ (sup_le_sup_right hY' _))
    _ = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * RLat.rel U U' := by
        rw [RLat.rel, FMS.subCardEq, FMS.subCardEq, mul_sub]
        linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms

namespace PrimesSubCond_13

theorem toRealBound_2 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem relNeTop {A₀ : AGG} {F : Type} [Field F] [NumberField F] (B : NumFieldPrimesPlaceDegData A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.grpOver ℓ U) (B.grpOver ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
        (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (RelEdist.relBd _ _ le_sup_right)
  rw [B.hADistinct ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end PrimesSubCond_13

open PrimesSubCond_13 in
/-- 在给定条件下推出 PrimesSubCond_13。 -/
theorem hUUnfoldMap : SubSummableCond → PrimesSubCond_13 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold NumFieldPrimesPlaceDegData.relReal2 NumFieldPrimesPlaceDegData.locJoinDefect
  exact toRealBound_2 (AddNeTopLeAdd.relBd23 _ _ _ _)
    (relNeTop A.B ℓ ha U V) (relNeTop A.B ℓ ha U' V)
        ((h A U U' hU hU').1 ℓ)

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSubCond_14
variable {T : CSys}

theorem relBd14 (X Y Y' : T.Sub Unit) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.relBd2 X (X ⊓ Y') _).trans ?_
  rw [T.rel_inf, add_comm]
  exact add_le_add (T.relBd7 X Y Y') le_rfl

theorem relBd35 {S S' B W : T.Sub Unit} (le : S ⊔ S' ≤ B) (hB : T.rel B W ≠ ∞)
    (hinf : T.rel (S ⊓ S') W ≠ ∞) (cNePow : T.rel B W + T.rel (S ⊓ S') W =
        T.rel S W + T.rel S' W) :
    T.rel ((S ⊔ W) ⊓ (S' ⊔ W)) ((S ⊓ S') ⊔ W) ≤ T.rel B (S ⊔ S') := by
  have key := T.rel5 (le_sup_right : W ≤ S ⊔ W) (le_sup_right : W ≤ S' ⊔ W)
  rw [sup_idem, inf_idem, T.relE, T.relE, ← sup_sup_distrib_right, T.relE,
    T.rel_add (le_sup_right : W ≤ (S ⊓ S') ⊔ W)
      (le_inf (sup_le_sup_right inf_le_left W) (sup_le_sup_right inf_le_right W)),
    T.relE, ← cNePow, ← add_assoc, ENNReal.add_left_inj hinf] at key
  have fin : T.rel (S ⊔ S') W ≠ ∞ := ne_top_of_le_ne_top hB (T.relBd3 le W)
  have triA := T.relBd2 B (S ⊔ S') W
  rw [key, add_comm] at triA
  exact (ENNReal.add_le_add_iff_right fin).1 triA

end PrimesSubCond_14

open PrimesSubCond_14 in
/-- 逐步推得条件 PrimesSubCond_14。 -/
theorem hUScalar (hb : PrimesSubCond_11) (h : SubSummableCond) : PrimesSubCond_14 := by
  intro A ℓ a U U' V ha hU hU'
  have scalar := fun S => A.B.hADistinct ℓ a S ha
  have nonneg : ∀ S : A.M.Sub Unit, 0 ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ
      A.F * FMS.rank S :=
    fun S => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (FMS.valNonneg5 S)
  have cNePow : (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (U ⊔ U'))
      (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U ⊓ A.B.grpOver ℓ U')
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) +
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ U') (A.B.op ℓ (Matrix.of fun _ _ : Unit => a)
          (A.B.pl ℓ).T.o) := by
    rw [← hb A ℓ U U', scalar, scalar, scalar, scalar, ← ENNReal.ofReal_add (nonneg _) (nonneg _),
      ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, ← mul_add, FMS.rankinf]
  have hSubRel : ∀ S : A.M.Sub Unit, ∀ Y, (A.B.pl ℓ).T.rel (A.B.grpOver ℓ S)
      (Y ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ≠ ∞ := fun S Y =>
    ne_top_of_le_ne_top (by rw [scalar]; exact ENNReal.ofReal_ne_top)
        ((A.B.pl ℓ).T.relBd _ le_sup_right)
  have bound := (((A.B.pl ℓ).T.relBd2 (A.B.grpOver ℓ V)
      ((A.B.grpOver ℓ U ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o) ⊓
        (A.B.grpOver ℓ U' ⊔ A.B.op ℓ (Matrix.of fun _ _ : Unit => a) (A.B.pl ℓ).T.o)) _).trans
    (add_le_add (relBd14 _ _ _) (relBd35 ((A.B.grpOver ℓ).monotone.le_map_sup U U')
      (by rw [scalar]; exact ENNReal.ofReal_ne_top)
      (by rw [← hb A ℓ U U', scalar]; exact ENNReal.ofReal_ne_top) cNePow)))
  rw [← hb A ℓ U U'] at bound
  unfold NumFieldPrimesPlaceDegData.relReal2 NumFieldPrimesPlaceDegData.locJoinDefect
  rw [← ENNReal.toReal_add (hSubRel _ _) (hSubRel _ _),
      ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩)
    ((h A U U' hU hU').1 ℓ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨hSubRel _ _, hSubRel _ _⟩, (h A U U' hU hU').1 ℓ⟩)
    bound

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF Arithmetic.AllDegreesForm

namespace PrimesSubCond_18

private theorem relEq_58 {T : CSys} {B S' : T.Sub Unit} (le : S' ≤ B) (W : T.Sub Unit) :
    T.rel B W = T.rel B (S' ⊔ W) + T.rel S' W := by
  rw [← T.relE B, T.rel_add (le_sup_right : W ≤ S' ⊔ W) (sup_le_sup_right le _),
      T.relE, sup_comm B,
    T.rel9 le_sup_right]

private theorem eNNRealLeRel_3 {T : CSys} {B S S' W : T.Sub Unit} (le : S' ≤ B) {c x y : ℝ}
    (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hB : T.rel B W = ENNReal.ofReal (c * x)) (hS' : T.rel S' W = ENNReal.ofReal (c * y)) :
    ENNReal.ofReal (c * (x - y)) ≤ T.rel S (S' ⊔ W) + T.rel B (S ⊔ S') := by
  have split := relEq_58 le W
  rw [hB, hS'] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hc hy), split,
      ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (S' ⊔ W) = 0 := T.rel_eq_zero_of_le le_sup_left
  simpa only [zero, add_zero] using AddNeTopLeAdd.relBd23 B S S' (S' ⊔ W)

end PrimesSubCond_18

open PrimesSubCond_18 in
/-- 逐步推得条件 PrimesSubCond_18。 -/
theorem hUMatrix (h : SubSummableCond) : PrimesSubCond_18 := by
  intro A ℓ a U U' ha hU hU'
  set T := (A.B.pl ℓ).T
  set W := A.B.op ℓ (Matrix.of fun _ _ : Unit => a) T.o
  set c : ℝ := (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F
  have hc : 0 ≤ c := by positivity
  have le : A.B.grpOver ℓ U' ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_right
  have hGrpOverEq_13 : A.B.grpOver ℓ U ≤ A.B.grpOver ℓ (U ⊔ U') := (A.B.grpOver ℓ).monotone le_sup_left
  have key := eNNRealLeRel_3 (S := A.B.grpOver ℓ U) le hc (FMS.valNonneg5 U')
      (A.B.hADistinct ℓ a (U ⊔ U') ha)
    (A.B.hADistinct ℓ a U' ha)
  have hRelNeHU : T.rel (A.B.grpOver ℓ (U ⊔ U')) (A.B.grpOver ℓ U ⊔ A.B.grpOver ℓ U') ≠ ∞ := (h A U U' hU hU').1 ℓ
  have hRelDistinct : T.rel (A.B.grpOver ℓ U) (A.B.grpOver ℓ U' ⊔ W) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((T.relBd3 hGrpOverEq_13 _).trans (T.relBd _ le_sup_right))
    exact (A.B.hADistinct ℓ a (U ⊔ U') ha).trans_ne ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨hRelDistinct, hRelNeHU⟩),
    ENNReal.toReal_add hRelDistinct hRelNeHU] at key
  rw [RLat.relEqSub2, FMS.subCardEq, FMS.subCardEq]
  exact key

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm

namespace NumFieldPrimesCond_4

theorem logEqIndepCond (n : ℕ) :
    Real.log n = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 n, Real.log ℓ * (multiplicity (ℓ : ℕ) n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have h := Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p * (multiplicity p n : ℝ))
    fun p (hp : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  rw [Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp), mul_comm]

theorem padicValIntEqPadicValNat (p : ℕ) (z : ℤ) : padicValInt p z = multiplicity p z.natAbs := rfl

theorem logEq_17 {z : ℤ} (hz : z ≠ 0) : intHt z = Real.log z.natAbs := by
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  simp only [intHt, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

end NumFieldPrimesCond_4

open NumFieldPrimesCond_4 in
/-- 分情况证明条件 NumFieldPrimesCond_4。 -/
theorem logIdeal_2 : NumFieldPrimesCond_4 := by
  intro F _ _ q a ha
  have hz : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.mpr ha
  have hn : (Algebra.norm ℤ a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have diffExp : logNorm a = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) := by
    rw [logNorm, logEq_17 hz, logEqIndepCond, Finset.sum_div]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [padicValIntEqPadicValNat, mul_div_assoc]
  refine ⟨diffExp, ?_⟩
  rw [normFinrankPadicValInt, diffExp]
  by_cases hq : q ∈ Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs
  · rw [Finset.sum_erase_eq_sub hq, mul_comm]
  · have hvAux : padicValInt q (Algebra.norm ℤ a) = 0 := by
      rw [padicValIntEqPadicValNat]
      refine multiplicity_eq_zero_of_not_dvd fun hd => hq ?_
      refine Finset.mem_subtype.mpr ?_
      exact Nat.mem_primeFactors.mpr ⟨q.2, hd, hn⟩
    rw [Finset.erase_eq_of_notMem hq, hvAux]
    simp

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Arithmetic.AllDegreesForm.ColumnAxioms

namespace ArithAllDegreesFormCond_54

theorem logNonneg5 {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end ArithAllDegreesFormCond_54

open ArithAllDegreesFormCond_54 in
/-- 逐步推得条件 ArithAllDegreesFormCond_54。 -/
theorem relRelNonneg : ArithAllDegreesFormCond_54 := by
  intro le errCond A q a U U' ha
  have hsum := (errCond A.F q a ha).1
  have hrel : 0 ≤ RLat.rel U U' := RLat.relNonneg U U'
  refine ⟨?_, ?_⟩
  · unfold NumFieldPrimesPlaceDegData.indepCondNorm
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold NumFieldPrimesPlaceDegData.indepCondNorm
    calc _ ≤ ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) *
                RLat.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (logNonneg5 ℓ a) hrel)

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS

end

end
end

/- P.M11948 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.CMS
open Arithmetic.AllDegreesForm.ColumnAxioms

theorem constantFamilyComparisonConstant_4 : PrimesSubCond_4 :=
  assembleAux relRelNonneg grpOverMono logIdeal_2

theorem assembleSupFinSummable : PrimesSubCond_5 :=
  assembleSup supInf matrixMapOne finSummable hUInsert hUUnfoldMap hUScalar hUMatrix
      logIdeal_2

end Arithmetic.AllDegreesForm.ColumnAxioms.CMS
end

/- P.M28942 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem fractionalIdealEqDiscr :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) = |(discr F : ℚ)|⁻¹ := by
  have h := congrArg FractionalIdeal.absNorm (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F), map_inv₀] at h
  rw [← inv_inv (FractionalIdeal.absNorm _), ← h]
  simp [Nat.cast_natAbs]

theorem discrEq_3 :
    6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
        (finrank ℚ F : ℝ)⁻¹ *
      (6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹) = 36 := by
  have hD0 : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
  have hs : √|(discr F : ℝ)| * (√|(discr F : ℝ)| * |(discr F : ℝ)|⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hD0.le, mul_inv_cancel₀ hD0.ne']
  rw [FractionalIdeal.absNorm_one, fractionalIdealEqDiscr]
  push_cast
  rw [mul_one, div_mul_div_comm, ← Real.mul_rpow (Real.sqrt_nonneg _) (by positivity), hs, Real.one_rpow]
  norm_num

/-- 选取 e 使 ReprExpCond e。 -/
theorem existsBasisFinrank (wide : NumFieldFractionalIdealCond_4) (reduced : NormedAddCommGroupInnerProduct_5) (hd : 2 ≤ finrank ℚ F) :
    ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), ReprExpCond e := by
  have hI' : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  obtain ⟨x, ε, hε, h1, h2⟩ := wide F 1 _ one_ne_zero hI'
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  let v : Basis (Fin (finrank ℚ F + finrank ℚ F)) ℤ (𝓞 F × 𝓞 F) := (ω.prod ω).reindex finSumFinEquiv
  let ψ : 𝓞 F × 𝓞 F →+ withLpEuclidean F := (mvPDvdEval F x ε).comp
    ((algebraMap (𝓞 F) F).toAddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom)
  have hψ (p : 𝓞 F × 𝓞 F) : ψ p = mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) := rfl
  let b : Fin (finrank ℚ F + finrank ℚ F) → withLpEuclidean F := fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))
  have hb : LinearIndependent ℝ b := linearIndependentEqBot x hε.ne' v
  have hspanA : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact (submodIff_33 x ε v _).2 ⟨p, rfl⟩
  set ρ := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)) ^
    (finrank ℚ F : ℝ)⁻¹ with hρ
  set ρ' := 6 / (√|(discr F : ℝ)| * ((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ)) ^ (finrank ℚ F : ℝ)⁻¹ with hLamBd4
  have hMinLeLeftEq : ρ * ρ' = 36 := discrEq_3
  have kAux : 0 ≤ ρ := by
    rw [hρ, FractionalIdeal.absNorm_one]
    positivity
  have hValuePos_38 : 0 ≤ ρ' := by
    rw [hLamBd4, fractionalIdealEqDiscr]
    push_cast
    positivity
  have hNeA (p : 𝓞 F × 𝓞 F) (hp : mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) ≠ 0) : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, Prod.mk_zero_zero, map_zero])
  have smSpan52 : ∀ z ∈ Submodule.span ℤ (Set.range b), z ≠ 0 → 1 ≤ ρ * ‖z‖ := by
    intro z hz hz0Aux
    obtain ⟨p, rfl⟩ := (submodIff_33 x ε v z).1 hz
    exact oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) (hNeA p hz0Aux)
  have hSpanGtWithLp : ∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range b)) y →
      1 ≤ ρ' * ‖y‖ := by
    intro y _ hy0 hy
    rw [hspanA] at hy
    obtain ⟨a, ha, c, hc, hac, hle⟩ := fractionalIdealLeNorm x hε y hy0 hy
    exact (oneLeDiscr hε h2 ha hc hac).trans (mul_le_mul_of_nonneg_left hle hValuePos_38)
  obtain ⟨b', hspan', hlen, hcoord⟩ := reduced (withLpEuclidean F) _ b ρ ρ' hb smSpan52 hSpanGtWithLp
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have hp1 : (p.1 : F) ≠ 0 ∨ (p.2 : F) ≠ 0 := by
      by_contra h
      push Not at h
      exact hp0 (Prod.ext (by simpa using h.1) (by simpa using h.2))
    have := oneLeDiscr hε h1 (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.1, rfl⟩)
      (FractionalIdeal.mem_one_iff _ |>.2 ⟨p.2, rfl⟩) hp1
    rw [← hψ, hp, norm_zero, mul_zero] at this
    linarith
  obtain ⟨e', heAux⟩ := existsBasis_2 ψ hinj v hb b' hspan'
  refine ⟨e'.reindex finSumFinEquiv.symm, fun a i j => ?_⟩
  simp only [Basis.reindex_apply, Basis.repr_reindex_apply, Equiv.symm_symm]
  -- 用 i 代表上式，随后只需处理这个新变量。
  generalize finSumFinEquiv i = i'
  generalize finSumFinEquiv j = j'
  set c : Fin (finrank ℚ F + finrank ℚ F) → ℝ := fun k => (e'.repr (a • e' j') k : ℝ) with hc
  have hsum : ∑ k, c k • b' k = ψ (a • e' j') := by
    conv_rhs => rw [← e'.sum_repr (a • e' j')]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, heAux k, hc, Int.cast_smul_eq_zsmul]
  have hmul : ψ (a • e' j') = mvPDvdEval F x ε ((a : F) * (e' j').1, (a : F) * (e' j').2) := by
    rw [hψ]
    simp
  have hj : ‖ψ (a • e' j')‖ ≤ house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
      (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ') := by
    rw [hmul]
    refine (normLeHouse_4 x ε _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (house_nonneg _))
    rw [← hψ, heAux j']
    exact hlen j'
  have hK : 0 ≤ (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
      Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) := by
    positivity
  change |c i'| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)
  calc |c i'| ≤ _ := hcoord c i'
    _ ≤ _ * ρ * (house (a : F) * ((((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^
        (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * ρ')) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hK kAux)
    _ = 36 * (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 1) *
        Real.exp (Real.log (finrank ℚ F + finrank ℚ F : ℕ) * (1 + Real.log (finrank ℚ F + finrank ℚ F : ℕ) / 2)) *
        (((finrank ℚ F + finrank ℚ F : ℕ)) : ℝ) ^ (Nat.clog 2 (finrank ℚ F + finrank ℚ F) + 2) * house (a : F) := by
      rw [← hMinLeLeftEq]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (house_nonneg _)
      have := clogLeExp_2 (finrank ℚ F) hd
      simpa only [mul_assoc] using this

end Arithmetic.AllDegreesForm
end
end

/- P.M26126 -/
section
namespace Arithmetic.AllDegreesForm
open Module

theorem wideReduced : NumFieldBasisCond_6 := by
  intro wide reduced F _ _
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · exact existsBasisFinrank_2 (by have := Module.finrank_pos (R := ℚ) (M := F); omega)
  · exact existsBasisFinrank wide reduced h

end Arithmetic.AllDegreesForm
end

/- P.M15566 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

private theorem mulEq_694 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrixEqOne_73 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem matrixEq_108 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    mvPolyFractionRing (matZ (𝓞 F) t) = matZ F t := by
  ext k i
  simp [mvPolyFractionRing, matZ]

variable {A₀ : AGG} {F : Type} [Field F] [NumberField F]

private theorem valNonneg29 (B : NumFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.rankLeMinpoly t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem grpOverBound_5 (B : NumFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.grpOver ℓ S).map t ≤ B.grpOver ℓ (S.map (matZ F t)) :=
  calc (B.grpOver ℓ S).map t = B.op ℓ (matZ (𝓞 F) t) (B.grpOver ℓ S) := (B.matrixAux_101 ℓ t _).symm
    _ ≤ B.grpOver ℓ (S.map (mvPolyFractionRing (matZ (𝓞 F) t))) := B.matrixSub_2 ℓ _ S
    _ = B.grpOver ℓ (S.map (matZ F t)) := by rw [matrixEq_108]

private theorem grpOverBound_8 (B : NumFieldPrimesPlaceDegData A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.grpOver ℓ (S.map (matZ F u)) ≤ (B.grpOver ℓ S).map u := by
  have h := grpOverBound_5 B ℓ v (S.map (matZ F u))
  rw [SMS.Sub.hIdL, ← mulEq_694, hvu, matrixEqOne_73, SMS.Sub.matEqS] at h
  calc B.grpOver ℓ (S.map (matZ F u)) = ((B.grpOver ℓ (S.map (matZ F u))).map v).map u := by
        rw [SMS.Sub.hIdL, huv, SMS.Sub.matEqS]
    _ ≤ (B.grpOver ℓ S).map u := SMS.Sub.monoE u h

private def mvPDvdEval : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def mvPolyAux_72 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem mvPolyEqOne_9 : mvPolyAux_72 * mvPDvdEval = 1 := by
  simp [mvPDvdEval, mvPolyAux_72, fromBlocks_multiply]

private theorem mvPolyEqOne_16 : mvPDvdEval * mvPolyAux_72 = 1 := by
  simp [mvPDvdEval, mvPolyAux_72, fromBlocks_multiply]

private theorem matrixEqFromCols : projLeftMat Unit Unit * mvPDvdEval = fromCols 1 1 := by
  ext k (i | i) <;> simp [mvPDvdEval, Matrix.mul_apply, projLeftMat]

private theorem fromBlocksEq_20 (R : Type) [CommRing R] : matZ R mvPDvdEval = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [mvPDvdEval, matZ]

private theorem mat150 (R : Type) [CommRing R] :
    matZ R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [matZ]

private theorem arithmeticActionMatrix {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    arAct W (matZ R (inclRightMat Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [arEqSum, inclRightMat, matZ]

private theorem directSumSubmodsEq_22 (B : NumFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (matZ F mvPDvdEval)).map (matZ F (projLeftMat Unit Unit)) = S ⊔ S' := by
  rw [SMS.Sub.hIdL, ← mulEq_694, matrixEqFromCols, mat150, SMS.Sub.directSumSubmsId,
      SMS.Sub.matEqS,
    SMS.Sub.matEqS]

private theorem directSumSubmodsEq_19 (B : NumFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (matZ F mvPDvdEval)).comap (matZ F (inclRightMat Unit Unit)) = S ⊓ S' :=
        SMS.Sub.aEqB fun y => by
  simp only [SMS.Sub.sysActIff, SMS.Sub.specIffTop, SMS.Sub.iffIff, SMS.Sub.dirIffInl, arithmeticActionMatrix,
      fromBlocksEq_20,
    arEqElim2, arEqEval, arEqZero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem matrixBound_146 (B : NumFieldPrimesPlaceDegData A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞) :
    B.locJoinDefect ℓ S S' ≤ (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := by
  have hle : (B.grpOver ℓ ((S.directSum S').map (matZ F mvPDvdEval))).map (projLeftMat Unit Unit) ≤
      B.grpOver ℓ S ⊔ B.grpOver ℓ S' :=
    calc (B.grpOver ℓ ((S.directSum S').map (matZ F mvPDvdEval))).map (projLeftMat Unit Unit)
        ≤ ((B.grpOver ℓ (S.directSum S')).map mvPDvdEval).map (projLeftMat Unit Unit) :=
          SMS.Sub.monoE _ (grpOverBound_8 B ℓ mvPolyEqOne_9 mvPolyEqOne_16 _)
      _ = B.grpOver ℓ S ⊔ B.grpOver ℓ S' := by
          rw [SMS.Sub.hIdL, matrixEqFromCols, B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS,
              SMS.Sub.matEqS]
  unfold NumFieldPrimesPlaceDegData.localReal at h ⊢
  rw [directSumSubmodsEq_22] at h ⊢
  exact ENNReal.toReal_mono h (MSys.relBd _ _ hle)

/-- 给出 B.withZeroMultiplicative S S' 的上界。 -/
private theorem relBound_45 (B : NumFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit)
    (h : B.globalReal (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞) :
    B.withZeroMultiplicative S S' ≤ B.rankLeMinpoly (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval)) := by
  have fin : ∀ ℓ : Nat.Primes, B.localReal ℓ (projLeftMat Unit Unit)
      ((S.directSum S').map (matZ F mvPDvdEval)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.locJoinDefect ℓ S S' ≤
      Real.log ℓ * (B.localReal ℓ (projLeftMat Unit Unit) ((S.directSum S').map (matZ F mvPDvdEval))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (matrixBound_146 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have houseNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.locJoinDefect ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le houseNonneg hle) hsum

private theorem univSupLeOne : maxAbs mvPDvdEval ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [mvPDvdEval]

private theorem logUnivLeLog_2 : logCost mvPDvdEval ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : mvPDvdEval = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := MatCalculus.cardBd11 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := MatCalculus.cardBd11 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, MatCalculus.matEqAdd9]
  exact_mod_cast add_le_add h₁ h₂

/-- 用线性估计证明条件 SubCond_5。 -/
theorem subCond_2 : SubCond_5 := by
  intro A S S' hS hS'
  have hX : A.B.StepGen (S.directSum S') := SMS.GeneratedBy.dirSubmodules hS hS'
  have hSmSF2 : A.B.StepGen ((S.directSum S').map (matZ A.F mvPDvdEval)) := SMS.GeneratedBy.map _ hX
  have inj : Function.Injective mvPDvdEval.mulVec := fun x y e => by
    have := congrArg mvPolyAux_72.mulVec e
    simpa [mulVec_mulVec, mvPolyEqOne_9] using this
  have himgAux := A.dg.evalNe mvPDvdEval _ hX inj
  have hCutEqMin := A.dg.cut _ hSmSF2
  rw [directSumSubmodsEq_22, directSumSubmodsEq_19] at hCutEqMin
  rw [A.dg.dirSubmodules _ _ hS hS'] at himgAux
  have hUnfoldE := valNonneg29 A.B mvPDvdEval (S.directSum S')
  have hRelBoundEq_4 := relBound_45 A.B S S' (A.dg.summable (projLeftMat Unit Unit) _ hSmSF2)
  have hnorm : Real.log (maxAbs mvPDvdEval) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast univSupLeOne)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (FMS.valNonneg5 (S.directSum S')) hnorm
  have hrows := logUnivLeLog_2
  have oneLeLog_6 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have existsAdjoinRange_2 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have hFromCols := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at hCutEqMin
  simp only [SmMask.idlEqP]
  push_cast at hCutEqMin
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

/- P.M41450 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF RMA Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem stepEq_31 {A : SmMask} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

/-- 逐步推得条件 SubStepCond。 -/
theorem supportMonomNatAbs : SubStepCond := by
  intro A y R hy a L χ h₀ h₁
  have toExt19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExt19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i =>
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, ite_eq_left (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [stepEq_31, ite_eq_right (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm

end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SumLeTsumHTheory

theorem valueNonneg_120 (A : SmMask) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.locJoinDefect ℓ S T) : 0 ≤ A.B.boundCondPrimesLog q S T := by
  have h' : Real.log q * A.B.locJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.locJoinDefect ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold NumFieldPrimesPlaceDegData.boundCondPrimesLog NumFieldPrimesPlaceDegData.withZeroMultiplicative
  linarith

end SumLeTsumHTheory

theorem valueNonnegSummable (deg : SummableNeTopOfTsumNeTopTheory.SubCond_5) (summable : SummableNeTopOfTsumNeTopTheory.SubSummableCond)
    (hAux_4 : SummableNeTopOfTsumNeTopTheory.PrimesSubCond_7) : PrimesSubCond_3 := by
  intro A q n S T hS hT
  refine ⟨SumLeTsumHTheory.valueNonneg_120 A q (summable A S T hS hT), ?_⟩
  have hdegAux := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (hAux_4 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold SmMask.poly2 NumFieldPrimesPlaceDegData.boundCondPrimesLog
  linarith [hb, hdegAux]

end Arithmetic.AllDegreesForm.ColumnAxioms

end

end
end

/- P.M14609 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace CardIocSumNonposTheory

theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]

theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).realizeTop, top]
  exact mul_eq_zero_of_right _ hn

theorem stepE5 (A : SmMask) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.natNeEval2 q).intE n = 0) : (A.natNeEval2 q).b y n = ∫ c, A.B.grpPrimes q (y.step c) n := by
  simp only [(A.natNeEval2 q).grpOver2 y hy n hn, NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]

theorem constEq_7 (A : SmMask) (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem subCenterLe (A : SmMask) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    radius (Ultralimits.AMAlg.sumSm2 a k y).negShift ≤ radius y.negShift := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
    have e := L2F.distEqPow3 hm y (L2F.mom1 y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
  calc radius (Ultralimits.AMAlg.sumSm2 a k y).negShift
      ≤ dist (Ultralimits.AMAlg.sumSm2 a k y) (L2F.const
          (max (min (L2F.mom1 y) a) (L2F.mom1 y + -(k : ℝ)))) :=
        L2F.distBd72 hm _ _
    _ = dist (Ultralimits.AMAlg.sumSm2 a k y) (Ultralimits.AMAlg.sumSm2 a k (L2F.const (L2F.mom1 y) : A.M.F)) := by
        rw [constEq_7]
    _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
    _ = radius y.negShift := center

end CardIocSumNonposTheory

open CardIocSumNonposTheory in
/-- 分情况证明条件 PrimesIntegralEqCond_3。 -/
theorem subBound_19 (split : SummableNeTopOfTsumNeTopTheory.SubStepCond) : PrimesIntegralEqCond_3 := by
  intro A q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hStepEqEq := split A y R hlab a L (fun S => A.idlEqP S) A.degEqZero A.degEqZero2
  have fEqSum := split A y R hlab a L (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n) (subEqZero4 A q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), A.idlEqP (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.sMonNonpos (hfin.2 _)
  refine ⟨⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_⟩, subCenterLe A _ _ y, ?_, ?_⟩
  · simp only [SmMask.D]
    linarith
  · intro P
    apply L2F.ext
    funext c
    rw [SmMask.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨l, hl, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.poly2 q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.poly2 q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.poly2 q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.idlEqP (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [SmMask.poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.grpPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.B.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [SmMask.logAux_2, SmMask.D]
    rw [stepE5 A q existsRangeAtTop.1 hn, stepE5 A q hfin.1 hn]
    linarith

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M37887 -/
section
namespace Arithmetic.AllDegreesForm
open InnerProductSpace Module Submodule

/-- 用反证法证明条件 ClosedCondSubCondCond。 -/
theorem upperLower : ClosedCondSubCondCond := by
  intro mulLeCast upper lower _ E _ _ n b ρ ρ' hb hminAux hSpanGtWithLp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨b, rfl, fun j => j.elim0, fun _ i => i.elim0⟩
  obtain ⟨b₁, hb₁, hspanA, hLogLeZ_2⟩ := mulLeCast E n b hb
  have hSpanEq_4 : span ℝ (Set.range b₁) = span ℝ (Set.range b) := by
    rw [← span_span_of_tower ℤ ℝ (Set.range b₁), hspanA, span_span_of_tower]
  have hupAux : ∀ k, ‖gramSchmidt ℝ b₁ k‖ ≤ n * ρ' :=
    upper E n b₁ ρ' hb₁ hLogLeZ_2 fun y hy hy0 hy' => hSpanGtWithLp y (hSpanEq_4 ▸ hy) hy0 (hspanA ▸ hy')
  set Λ := Real.exp (Real.log n * (1 + Real.log n / 2))
  have hLtOfLtOfLeEq_4 : 0 < Λ := Real.exp_pos _
  have h0 := gramSchmidt_def'' ℝ b₁ ⟨0, hn⟩
  rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi))
      (Nat.not_lt_zero _), add_zero] at h0
  have h1 : 1 ≤ ρ * ‖gramSchmidt ℝ b₁ ⟨0, hn⟩‖ := by
    rw [← h0]
    exact hminAux _ (hspanA ▸ subset_span ⟨⟨0, hn⟩, rfl⟩) (hb₁.ne_zero _)
  have hρ : 0 < ρ := by
    by_contra h
    nlinarith [norm_nonneg (gramSchmidt ℝ b₁ ⟨0, hn⟩)]
  have hlowAux : ∀ k, 1 / (ρ * Λ) ≤ ‖gramSchmidt ℝ b₁ k‖ := by
    intro k
    have h2 := lower E n b₁ hb₁ hLogLeZ_2 ⟨0, hn⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hρ.le]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b₁ (by positivity) hupAux hlowAux
  set L := span ℤ (Set.range b₁)
  have hZImpl : LinearIndependent ℤ b₁ := hb₁.restrict_scalars' ℤ
  obtain ⟨ω, hω⟩ := sumEq_54 L.subtype.toAddMonoidHom Subtype.val_injective
    (Basis.span hZImpl) b₁ hb₁ (by congr 2; funext i; exact (Basis.coe_span_apply hZImpl i).symm) U hU
  have hrows : (fun i => ∑ j, (U i j : ℝ) • b₁ j) = L.subtype ∘ ω := funext fun i => (hω i).symm
  refine ⟨fun i => ∑ j, (U i j : ℝ) • b₁ j, ?_, fun j => ?_, fun c i => ?_⟩
  · rw [hrows, Set.range_comp, ← map_span, ω.span_eq, map_subtype_top, hspanA]
  · calc ‖∑ k, (U j k : ℝ) • b₁ k‖ ≤ n * (n : ℝ) ^ Nat.clog 2 n * (n * ρ') := mulLeAdd j
      _ = (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ' := by ring
  · calc |c i| ≤ n * (n : ℝ) ^ Nat.clog 2 n * ‖∑ k, c k • ∑ j,
          (U k j : ℝ) • b₁ j‖ / (1 / (ρ * Λ)) := hcoord c i
      _ = (n : ℝ) ^ (Nat.clog 2 n + 1) * Λ * ρ * ‖∑ k, c k • ∑ j, (U k j : ℝ) • b₁ j‖ := by
        field_simp
        ring

end Arithmetic.AllDegreesForm

section

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

theorem resolveLeftMapZero {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ}
    (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ mixedSpaceAux J ε) :
        InfinitePlaceDiscrCond x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb0Aux : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := fractionalIdealLeFinrank hb hb0Aux
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤
          (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩

/-- 用反证法证明条件 NumFieldFractionalIdealCond_4。 -/
theorem hIDiscr : NumFieldFractionalIdealCond_4 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := volumeBound_3 hI
  obtain ⟨ε₂, hε₂, h₂⟩ := volumeBound_3 hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have h6Aux : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by
            gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) < volume D := by
    have hle : volume ((mixedSpaceAux I ε ∪ mixedSpaceAux I' ε) ∩ D) ≤
        volume (mixedSpaceAux I ε ∩ D) + volume (mixedSpaceAux I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have hDt : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (mixedSpaceAux I ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    have hB' : volume (mixedSpaceAux I' ε ∩ D) ≠ ⊤ :=
        ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) hDt,
        ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) hDt, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ mixedSpaceAux I ε ∪ mixedSpaceAux I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, resolveLeftMapZero hε hD hx.1,
      resolveLeftMapZero hε hD hx.2⟩

end Arithmetic.AllDegreesForm

end

namespace Arithmetic.AllDegreesForm

theorem primesMatrix_5 : NumFieldBasisCond_8 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.primesMatrix ℓ t X Y, fun ℓ _ _ _ t t' S n httAux hn =>
      h.primesMatrix_3 ℓ t t' S n httAux hn,
    fun ℓ y hy => h.primesMatrixCond ℓ y hy⟩

end Arithmetic.AllDegreesForm

noncomputable section
namespace Arithmetic.AllDegreesForm

theorem degFinrank_2 : NumFieldBasisCond_3 := fun _A d _F _ _ _ω e _B he rkEqSm =>
  ⟨BasisENNRealTheory.degFinrank rkEqSm.toNumFieldBasisFinrankActData_2 e d he,
      BasisENNRealTheory.finrankFinrankPos_15 d rkEqSm he⟩

end Arithmetic.AllDegreesForm

end
end

/- P.M34501 -/
section
namespace Arithmetic.AllDegreesForm

theorem wideReducedHIDiscr : NumFieldBasisCond_7 :=
  wideReduced hIDiscr
    (upperLower succNormBound isLtLeDef logGramSchmidt clogLePowClog)

theorem basisFinrankCharPrime : NumFieldCond_23 :=
  frobBasis wideReducedHIDiscr closedClosed cardCardNeZero basisCond basisFinrank_3
      normNormNeZeroIff arithmeticAllDegreesForm_13
    submodSystem_10 charPrime normNatAbs hprimePrime polynomialEqAct primeMatrix powerAct
        primesMatrix_5 degFinrank_2

end Arithmetic.AllDegreesForm
end

/- P.M81962 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem comapMatEq (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.grpOver q (S ⊓ S') = A.B.grpOver q S ⊓ A.B.grpOver q S' := by
  classical
  simpa only [InfRows.matEqOne10, SMS.Sub.comapIffVal4] using A.B.grpOverE q 1 S S'

private theorem matEqRel (A : SmMask) (q : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal q (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S') =
      (A.B.pl q).T.rel (A.B.grpOver q (S ⊔ S')) (A.B.grpOver q S ⊔ A.B.grpOver q S') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp
  simp only [NumFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.matEqS]

private theorem relNe15 (A : SmMask) (q : Nat.Primes) {S S' : A.M.Sub Unit} (hS : A.SubBotBotCases S)
    (hS' : A.SubBotBotCases S') : (A.B.pl q).T.rel (A.B.grpOver q (S ⊔ S')) (A.B.grpOver q S ⊔ A.B.grpOver q S') ≠ ∞ := by
  have h := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (S.directSum S')
      (SMS.GeneratedBy.dirSubmodules hS hS')
  have hq : ENNReal.ofReal (Real.log q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast q.2.one_lt))).ne'
  rw [← matEqRel]
  intro htop
  exact ne_top_of_tsum_ne_top h q (by rw [htop, ENNReal.mul_top hq])

theorem hSClosed : PrimesSubCond_7 := by
  intro A q S S' n hS hS'
  simp only [NumFieldPrimesPlaceDegData.grpPrimes, NumFieldPrimesPlaceDegData.locJoinDefect, comapMatEq]
  exact CSys.relLeS (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 (A.B.isPurerank q _).1
    ((A.B.grpOver q).mono.le_map_sup S S') (relNe15 A q hS hS') n.pt.2

end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

/- P.M59795 -/
section
open scoped ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubSummableCond

theorem matrixEqRel_3 (A : SmMask) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) (S.directSum S') =
      (A.B.pl ℓ).T.rel (A.B.grpOver ℓ (S ⊔ S')) (A.B.grpOver ℓ S ⊔ A.B.grpOver ℓ S') := by
  have cast : matZ A.F (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) =
      Matrix.fromCols (1 : Matrix Unit Unit A.F) (1 : Matrix Unit Unit A.F) := by
    ext k (i | i) <;> simp
  rw [NumFieldPrimesPlaceDegData.localReal, cast, A.B.realize_directSum, SMS.Sub.directSumSubmsId, SMS.Sub.directSumSubmsId,
      SMS.Sub.matEqS,
    SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS]

theorem logEqENNReal (A : SmMask) (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    Real.log ℓ * A.B.locJoinDefect ℓ S S' =
      (ENNReal.ofReal (Real.log ℓ) *
        A.B.localReal ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
            (S.directSum S')).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), matrixEqRel_3]
  rfl

end SubSummableCond

theorem finSummable : SubSummableCond := by
  intro A S S' h h'
  have fin := A.dg.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (S.directSum S')
    (SMS.GeneratedBy.dirSubmodules h h')
  simpa only [SubSummableCond.logEqENNReal] using ENNReal.summable_toReal fin

end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end
end

/- P.M14238 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubBelowCond

private theorem logNonneg_37 (A : SmMask) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem valueNonneg_75 (A : SmMask) (U U' : A.M.Sub Unit) : 0 ≤ A.B.withZeroMultiplicative U U' :=
  tsum_nonneg fun ℓ => logNonneg_37 A ℓ U U'

end SubBelowCond

open SubBelowCond in
theorem partsHU (parts : Box.SubCondCond_3) : SubBelowCond := by
  obtain ⟨hdegAux, hsum, hred⟩ := parts
  intro A U U' hU hU'
  have hsup := hdegAux A U U' hU hU'
  have hs := A.sMonNonpos (A.smsSup hU hU')
  have hi := A.sMonNonpos (A.smsInf hU hU')
  have inl59 := valueNonneg_75 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, hred A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' ≤ A.B.withZeroMultiplicative U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => logNonneg_37 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.locJoinDefect ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.locJoinDefect ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M35938 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesSubCond_6

theorem mulEq_820 (A : SmMask) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • L2F.ofLatEl T) = -(x * A.idlEqP T) := by
  have h := A.natAbsEqMul2 x 0 (L2F.ofLatEl T)
  rw [L2F.natAbsEqX, A.degE] at h
  rw [h, mul_neg]

/-- 求出 (A.natNeEval2 q).b (L2F.ofLatEl T) n 的等价表达式。 -/
theorem rangeStepGrpOverEq (A : SmMask) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.natNeEval2 q).intE n = 0) :
    (A.natNeEval2 q).b (L2F.ofLatEl T) n = A.B.grpPrimes q T n := by
  rw [(A.natNeEval2 q).grpOver2 _ (ValBotLiminfLe.rangeStep_5 T) n h0]
  have htop : (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ⊤) n.pt.1 = 0 := by
    have h := (A.natNeEval2 q).T.card6 (ι := Unit) n.pt.2
    rw [SMS.Sub.nId] at h
    rw [(A.natNeEval2 q).realizeTop, h, show (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ⊥) n.pt.1 = 0 := by
    rw [(A.natNeEval2 q).subEqBot]
    exact (A.natNeEval2 q).T.subEqZero2 n.pt.2
  have e : (fun β => (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize ((L2F.ofLatEl T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.natNeEval2 q).T.limTop2 ((A.natNeEval2 q).realize T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop T h₀, htop, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 T h₁, hbot, Set.indicator_of_notMem fun (h : a ∈ Set.Ioc (0 : ℝ) 1) => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]

end PrimesSubCond_6

theorem logPoly : PrimesSubCond_6 := by
  intro A q n T x h0
  have hb := (A.natNeEval2 q).natAbsEqMul x 0 (L2F.ofLatEl T) n
  rw [L2F.natAbsEqX] at hb
  rw [SmMask.logAux_2, SmMask.poly2, PrimesSubCond_6.mulEq_820, hb, PrimesSubCond_6.rangeStepGrpOverEq A q n T h0]
  ring

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M15042 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF RMA Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralEqCond_5

theorem boundedDegreeMvPoly_7 (A : SmMask) (q : Nat.Primes) (n : A.X q) : (A.natNeEval2 q).b 0 n = 0 := by
  have h := (A.natNeEval2 q).natAbsEqMul 0 0 (0 : A.M.F) n
  rwa [L2F.natAbsEqX, RMA.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem polynomialLog_2 (A : SmMask) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.poly2 q n T - A.poly2 q n' T| ≤ Real.log q * dist n n' := by
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := CSys.ClCmp.distUnit (T := (A.natNeEval2 q).T) (A.B.isPurerank q T).1 n n'
  rw [SmMask.poly2, SmMask.poly2, show A.idlEqP T + Real.log q * A.B.grpPrimes q T
      n - (A.idlEqP T + Real.log q * A.B.grpPrimes q T n') =
      Real.log q * (A.B.grpPrimes q T n - A.B.grpPrimes q T n') by ring, abs_mul, abs_of_nonneg diffExp]
  exact mul_le_mul_of_nonneg_left h diffExp

theorem logDist (A : SmMask) (q : Nat.Primes) (n n' : A.X q) (hn : (A.natNeEval2 q).intE n = 0)
    (hn' : (A.natNeEval2 q).intE n' = 0) (y : A.M.F) :
    |A.logAux_2 q n y - A.logAux_2 q n' y| ≤ Real.log q * (radius y.negShift * dist n n') := by
  have diffExp : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.natNeEval2 q).intgIdL y 0).2.2.2.2 n n' hn hn'
  rw [boundedDegreeMvPoly_7, boundedDegreeMvPoly_7, sub_zero, sub_zero, L2F.valEqZero42] at h
  rw [SmMask.logAux_2, SmMask.logAux_2, show A.D y - Real.log q *
      (A.natNeEval2 q).b y n - (A.D y - Real.log q * (A.natNeEval2 q).b y n') =
      -(Real.log q * ((A.natNeEval2 q).b y n - (A.natNeEval2 q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg diffExp]
  exact mul_le_mul_of_nonneg_left h diffExp

theorem distSubZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) (hn : (A.natNeEval2 q).intE n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.grpPrimes q S n - A.B.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o := by
  have h := ((A.natNeEval2 q).intgIdL (L2F.ofLatEl S) (L2F.ofLatEl T)).2.2.2.2 n L2Pt.o hn (A.natNeEval2 q).intEqZero
  rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, PrimesSubCond_6.rangeStepGrpOverEq A q n S hn,
    PrimesSubCond_6.rangeStepGrpOverEq A q n T hn] at h
  have hc : dist (L2F.ofLatEl S).negShift (L2F.ofLatEl T).negShift ≤ √(RLat.rkDist S T) := by
    refine (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one _ _).trans_eq ?_
    rw [← L2F.dist19, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end PrimesIntegralEqCond_5

theorem hnPolyLog : PrimesIntegralEqCond_5 := fun A q n n' hn hn' =>
  ⟨PrimesIntegralEqCond_5.polynomialLog_2 A q n n', PrimesIntegralEqCond_5.logDist A q n n' hn hn',
      PrimesIntegralEqCond_5.distSubZero_2 A q n hn⟩

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M53062 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory

theorem finSummableHSClosed : PrimesSubCond_3 :=
  valueNonnegSummable subCond_2 finSummable hSClosed

theorem subBound_26 : PrimesIntegralEqCond_3 := subBound_19 supportMonomNatAbs

end Arithmetic.AllDegreesForm.ColumnAxioms.SummableNeTopOfTsumNeTopTheory
end

/- P.M80086 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open APF APF.Ultralimits RMA NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem appEq_41 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  have hX : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.scaleC _ _ hS)
  simp only [SMS.Sub.nId]
  rw [← a.scale g _ S hS, ← a.degLeN g hn (T.scaleC _ _ hS)]
  unfold CSys.comapNe
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem unfoldAppEqEq (A : SmMask) (q : Nat.Primes) (g : sgEquiv) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (A.cardPos2 g T) (g • n) = A.B.grpPrimes q T n := by
  unfold NumFieldPrimesPlaceDegData.grpPrimes
  rw [← A.B.localAct_realize q g Unit T]
  exact appEq_41 (A.B.localAct q) g (A.B.isPurerank q T).1.1 ((A.natNeEval2 q).T.L_le_C _ n.pt.2)

theorem polynomialLog : PrimesSubgroupEquivCond_3 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [SmMask.poly2, SmMask.poly2, A.cardPosEq g hT, unfoldAppEqEq]
  · rw [SmMask.logAux_2, SmMask.logAux_2]
    change A.D (A.toGsGeo.actFil g y) - Real.log q * (A.natNeEval2 q).b (A.toGsGeo.actFil g y) (g • n) = _
    rw [A.actAbsEq g hy, (A.placeEq q g y y n).2]

end Arithmetic.AllDegreesForm.ColumnAxioms
end
end

/- P.M15186 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.GaussianGeometryMethod

theorem boxSums (sumsA : LogLog) (triangleAux : SubBelowCond) (step : SupportMonomStepCond)
    (extension : SupportMonomDerivationCond)
    (invariant : PrimesSubgroupEquivCond_3) (lipschitz : PrimesIntegralEqCond_5) (indicator : PrimesSubCond_6)
    (triangleAux_4 : PrimesIntegralEqCond_4)
    (fromColsBound : PrimesSubCond_3) (logPos : PrimesIntegralEqCond_3) (mvPEqLam : PrimesMatrixCond_6) (cross : PrimesSupportMonomCond_2)
    (triangleAux_3 : PrimesSubCond_4) (triangle : PrimesSubCond_12) (index : PrimesSubCond_5)
    (cardAux_4 : InjectiveSupportMonomCond) (height : LogFinrankLogCond) (reduction : PrimesBelowCond) (mvP4 : LogCond_7)
    (triangleAux_2 : PrimesLogCond_5) (level : PrimesStepCond) : ModelCondCond_3 := fun A =>
  { nonneg := by norm_num
    box := ⟨sumsA A, triangleAux A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, triangleAux_4 A, fromColsBound A, logPos A, mvPEqLam A, cross A⟩
    len := ⟨triangleAux_3 A, triangle A, index A⟩
    evalEqMap := ⟨cardAux_4 A, @height A, @reduction A, @mvP4 A, @triangleAux_2 A, @level A⟩ }

end Arithmetic.AllDegreesForm.ColumnAxioms
end
