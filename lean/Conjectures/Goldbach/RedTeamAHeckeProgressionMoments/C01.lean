import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.D08
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.B05
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G05
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.H02

-- R28Complex
section
noncomputable section
open scoped ComplexConjugate
namespace R28Linear
def standard : StarModel ℂ ℝ where
  star := conj
  emb := fun r => (r : ℂ)
  sq := Complex.normSq
  star0 := map_zero _
  starAdd := map_add _
  starMul := map_mul _
  twice := starRingEnd_self_apply
  emb0 := Complex.ofReal_zero
  emb1 := Complex.ofReal_one
  embAdd := Complex.ofReal_add
  embMul := Complex.ofReal_mul
  inj := fun _ _ h => Complex.ofReal_injective h
  value := fun _ => Complex.normSq_eq_conj_mul_self
  nonneg := Complex.normSq_nonneg
theorem standardFixed : standard.Fixed := fun x => Complex.conj_ofReal x
end R28Linear
end
end

-- R28Elliptic
section
noncomputable section
namespace R28Linear
open RamanujanPetersson
def enumField (F : Type) [Fintype F] : Grid F where
  points := Finset.univ.toList
  nodup := Finset.nodup_toList _
  full := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
theorem fieldSum {F : Type} [Fintype F] {B : Type} [AddCommMonoid B] (f : F → B) :
    sigma (enumField F).points f = ∑ x : F, f x := Finset.sum_map_toList _ f
theorem fieldSize (F : Type) [Fintype F] :
    weight (enumField F) ℝ = (Fintype.card F : ℝ) := by
  change sigma (enumField F).points (fun _ => (1:ℝ)) = _
  rw [fieldSum]
  simp
theorem fieldMass (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    mass (nz (enumField F)) ℂ = (Fintype.card F : ℂ) - 1 := by
  rw [nzWeight]
  change sigma (enumField F).points (fun _ => (1:ℂ)) - 1 = _
  rw [fieldSum]
  simp
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def quadReal (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : F) : ℝ :=
  quadraticChar F x
theorem trueQuadratic (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Quadratic (quadReal F) := by
  constructor
  · intro x y
    simp only [quadReal, map_mul, Int.cast_mul]
  · intro x hx
    unfold quadReal
    exact_mod_cast quadraticChar_sq_one hx
  · simp [quadReal]
theorem shortTrace (h2 : (2:F) ≠ 0) (a b : F) (hd : 4*a^3+27*b^2 ≠ 0) :
    curveTrace (enumField F) (quadReal F) a b = (traceFrob (shortW a b) : ℝ) := by
  let : (shortW a b).IsElliptic := RamanujanPetersson.Hasse.shortCurve_isElliptic a b h2 hd
  have hr : ringChar F ≠ 2 := fun e => h2 (by
    have : CharP F 2 := ringChar.of_eq e
    simpa using CharP.cast_eq_zero F 2)
  rw [traceFrob_eq_neg_sum hr _ rfl rfl]
  unfold curveTrace
  rw [fieldSum]
  simp [shortW, quadReal, Finset.sum_neg_distrib]
theorem trueHasse (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) :
    R28Linear.Hasse (enumField F) (quadReal F) := by
  intro a b hd
  let : (shortW a b).IsElliptic := RamanujanPetersson.Hasse.shortCurve_isElliptic a b h2 hd
  rw [shortTrace h2 a b hd, fieldSize]
  exact_mod_cast traceFrob_sq_le h2 h3 (shortW a b)
theorem symReal (t q : ℤ) (j : ℕ) :
    R28Linear.symTrace (t : ℝ) (q : ℝ) j = (RamanujanPetersson.symTrace j t q : ℝ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [symTrace, RamanujanPetersson.symTrace]
  | one => simp [symTrace, RamanujanPetersson.symTrace]
  | more n a b =>
    rw [R28Linear.symTrace.eq_3, RamanujanPetersson.symTrace, a, b]
    push_cast
    rfl
theorem tenthReal (h2 : (2:F) ≠ 0) (a b : F) :
    tenth (enumField F) (quadReal F) a b =
      if 4*a^3+27*b^2 ≠ 0 then
        (RamanujanPetersson.symTrace 10 (traceFrob (shortW a b)) (Fintype.card F) : ℝ)
      else 0 := by
  unfold tenth delta
  by_cases hd : 4*a^3+27*b^2 = 0
  · simp [hd]
  rw [ite_eq_right hd, ite_eq_left hd, shortTrace h2 a b hd, fieldSize, ← symReal]
  simp
theorem shortSumReal (h2 : (2:F) ≠ 0) :
    sigma (enumField F).points (fun a =>
      sigma (enumField F).points (fun b => tenth (enumField F) (quadReal F) a b)) =
    ((∑ x : F × F with 4*x.1^3+27*x.2^2 ≠ 0,
      RamanujanPetersson.symTrace 10 (traceFrob (shortW x.1 x.2)) (Fintype.card F) : ℤ) : ℝ) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, fieldSum]
  simp only [fieldSum, tenthReal h2, Int.cast_sum, Int.cast_ite, Int.cast_zero]
end R28Linear
end
end

-- R28Modular
section
noncomputable section
namespace R28Linear
open RamanujanPetersson
variable (p : ℕ) [Fact p.Prime]
theorem goodCharacteristic (hp : 5 ≤ p) (n : ℕ) :
    (2 : GaloisField p n) ≠ 0 ∧ (3 : GaloisField p n) ≠ 0 := by
  constructor
  · intro h
    have hd := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · intro h
    have hd := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
theorem trueSize {n : ℕ} (hn : 0 < n) :
    weight (enumField (GaloisField p n)) ℝ = (p:ℝ)^n := by
  rw [fieldSize, Fintype.card_eq_nat_card, GaloisField.card p n hn.ne', Nat.cast_pow]
theorem trueTrace (hp : 5 ≤ p) (n : ℕ) (hn : 0 < n)
    (α β : ℂ) (hs : α + β = tau p) (hprod : α * β = (p : ℂ)^11) :
    standard.TraceFormula (enumField (GaloisField p n)) (quadReal (GaloisField p n))
      (α^n) (β^n) := by
  obtain ⟨h2,h3⟩ := goodCharacteristic p hp n
  have card : Fintype.card (GaloisField p n) = p^n := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p n hn.ne'
  have hn1 : 1 ≤ p^n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have eq := ellSum_symTrace_ten p hp n hn α β hs hprod
  have cast :
      ellSum (GaloisField p n)
        (fun W => (RamanujanPetersson.symTrace 10 (traceFrob W) (p^n) : ℂ)) =
      ((ellSum (GaloisField p n) (fun W =>
        RamanujanPetersson.symTrace 10 (traceFrob W) (p^n)) : ℤ) : ℂ) := by
    simp only [ellSum, Int.cast_sum]
  rw [cast, ellSum_eq_shortSum h2 h3
    (fun t => RamanujanPetersson.symTrace 10 t (p^n)), card,
    variableChangeCard, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sub hn1, Nat.cast_one] at eq
  unfold StarModel.TraceFormula
  rw [shortSumReal h2, fieldMass, card, Nat.cast_pow]
  simp only [standard, Complex.ofReal_intCast]
  have pos : ((p^n : ℕ) : ℂ)^3 ≠ 0 := by
    exact pow_ne_zero 3 (Nat.cast_ne_zero.mpr (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
  apply mul_left_cancel₀ pos
  push_cast at eq ⊢
  rw [eq]
  ring
end R28Linear
end
end

-- R28Identities
section
noncomputable section
namespace R28Linear
open RamanujanPetersson
variable (p : ℕ) [Fact p.Prime]
def curveWeight (n : ℕ) : GaloisField p n → ℂ :=
  standard.diagonalCurve (enumField (GaloisField p n)) (quadReal (GaloisField p n))
def diagonalTotal (n : ℕ) : ℂ :=
  sigma (enumField (GaloisField p n)).points (curveWeight p n)
end R28Linear
end
end

-- LocalField
section
noncomputable section
namespace R40
open R28Linear R33
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]
def twoLocal (E : Type) [Field E] [Fintype E] [Algebra F E] (χ : F → ℂ) (s : F) :=
  let u := firstPower (fieldGrid F) χ s s
  let v := firstPower (fieldGrid E) (liftedChar E χ) (algebraMap F E s) (algebraMap F E s)
  cutoff (fieldGrid F) χ (delta s s) ^ 2 * symTrace u (detFromTwo u v) 10
def twoGlobal (F E : Type) [Field F] [Field E] [Fintype F] [Fintype E]
    [Algebra F E] (χ : F → ℂ) := ∑ s : F, twoLocal E χ s
theorem sym_complex (a b : ℝ) (n : ℕ) :
    symTrace (a:ℂ) (b:ℂ) n = Complex.ofReal (symTrace a b n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more n i j =>
    rw [symTrace.eq_3,symTrace.eq_3 a b,i,j,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
variable [DecidableEq F]
theorem weight_cast (s : F) :
    tenth (fieldGrid F) (sign ℂ) s s =
      standard.diagonalCurve (enumField F) (quadReal F) s := by
  have h (x : F) : sign ℂ x = (quadReal F x : ℂ) := by
    rw [sign_cast,quadReal,Complex.ofReal_intCast]
  have ct : curveTrace (fieldGrid F) (sign ℂ) s s =
      Complex.ofReal (curveTrace (enumField F) (quadReal F) s s) := by
    unfold curveTrace
    rw [sumGrid,fieldSum,Complex.ofReal_sum]
    simp only [h,Complex.ofReal_sub,Complex.ofReal_zero]
  change _ = Complex.ofReal (tenth (enumField F) (quadReal F) s s)
  have wt : weight (fieldGrid F) ℂ = Complex.ofReal (weight (enumField F) ℝ) := by
    rw [wtGrid,fieldSize,Complex.ofReal_natCast]
  simp only [tenth,ct,wt,sym_complex,apply_ite Complex.ofReal,Complex.ofReal_zero]
theorem twoLocal_eq {χ : F → ℂ} (h : (2:F) ≠ 0)
    (sz : Fintype.card E = Fintype.card F ^ 2) (e : R28Linear.Additive standard χ) (s : F) :
    twoLocal E χ s = (Fintype.card F : ℂ)^6 *
      standard.diagonalCurve (enumField F) (quadReal F) s := by
  obtain ⟨z,ns⟩ := FiniteField.exists_nonsquare (char_ne h)
  have hz : z ≠ 0 := fun h0 => ns (h0 ▸ (show IsSquare (0:F) from ⟨0,by simp⟩))
  dsimp only [twoLocal]
  rw [add_second h sz e ns]
  have ht := traceTen_eq (fieldGrid F) h (two_ne_zero : (2:ℂ) ≠ 0) e hz
    (mt (sq_iff _).mp ns) s s
  rw [weight_cast,wtGrid] at ht
  exact ht
variable (p : ℕ) [Fact p.Prime]
theorem twoGlobal_eq (hp : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    {χ : GaloisField p n → ℂ} (e : R28Linear.Additive standard χ)
    [Algebra (GaloisField p n) E]
    (sz : Fintype.card E = Fintype.card (GaloisField p n)^2) :
    twoGlobal (GaloisField p n) E χ = ((p:ℂ)^n)^6 * diagonalTotal p n := by
  have ht := (goodCharacteristic p hp n).1
  have card : (Fintype.card (GaloisField p n) : ℂ) = (p:ℂ)^n := by
    rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne',Nat.cast_pow]
  unfold twoGlobal diagonalTotal
  rw [fieldSum]
  simp only [twoLocal_eq ht sz e,card,curveWeight,Finset.mul_sum]
theorem actual_both (hp : 5 ≤ p) (n : ℕ) (hn : 0 < n)
    {χ : GaloisField p n → ℂ} (e : R28Linear.Additive standard χ) :
    ∃ j : Algebra (GaloisField p n) (GaloisField p (n*2)),
      letI := j
      twoGlobal (GaloisField p n) (GaloisField p (n*2)) χ =
        ((p:ℂ)^n)^6 * diagonalTotal p n := by
  have hd : Module.finrank (ZMod p) (GaloisField p n) ∣
      Module.finrank (ZMod p) (GaloisField p (n*2)) := by
    rw [GaloisField.finrank p hn.ne',GaloisField.finrank p (by omega)]
    exact dvd_mul_right _ _
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  let alg := i.toRingHom.toAlgebra
  refine ⟨inferInstance,twoGlobal_eq p hp hn e ?_⟩
  rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,GaloisField.card _ _ (by omega),
    GaloisField.card _ _ hn.ne',pow_mul]
end R40
end
end

-- ActualLimit
section
noncomputable section
namespace R41
open R28Linear R40 Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem usable {F : Type} [Field F] [Finite F] [Algebra (ZMod p) F]
    {z : ℂ} (h : IsPrimitiveRoot z p) : R28Linear.Additive standard (absolute h F) := by
  have e := absolute_primitive h F (one_ne_zero : (1:F) ≠ 0)
  rw [AddChar.mulShift_one] at e
  exact ⟨(absolute h F).map_zero_eq_one,(absolute h F).map_add_eq_mul,
    (absolute h F).map_neg_eq_conj,AddChar.ne_one_iff.mp e⟩
variable (p)
def ordinary (n : ℕ) : ℤ :=
  ∑ s : GaloisField p n, if 4*s^3+27*s^2 ≠ 0 then
    RamanujanPetersson.symTrace 10 (RamanujanPetersson.traceFrob
      (RamanujanPetersson.shortW s s)) (Fintype.card (GaloisField p n)) else 0
def scaled (n : ℕ) : ℤ := ((p:ℤ)^n)^6 * ordinary p n
theorem ordinary_eq (large : 5 ≤ p) (n : ℕ) :
    (ordinary p n : ℂ) = diagonalTotal p n := by
  rw [ordinary,diagonalTotal,fieldSum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  change _ = Complex.ofReal (tenth (enumField _) (quadReal _) s s)
  rw [tenthReal (goodCharacteristic p large n).1]
  split <;> simp
variable {p}
theorem complex_diagonal (large : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    [Algebra (GaloisField p n) (GaloisField p (n*2))]
    {z : ℂ} (h : IsPrimitiveRoot z p) :
    diagonal h (GaloisField p n) (GaloisField p (n*2)) = (scaled p n : ℂ) := by
  have hs : Fintype.card (GaloisField p (n*2)) = Fintype.card (GaloisField p n)^2 := by
    rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,GaloisField.card _ _ (by omega),
      GaloisField.card _ _ hn.ne',pow_mul]
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,ordinary_eq p large,
    ← twoGlobal_eq p large hn (usable h) hs]
  have e : liftedChar (GaloisField p (n*2)) (absolute h (GaloisField p n)) =
      absolute h (GaloisField p (n*2)) := funext (tower h)
  simp only [twoGlobal,twoLocal,diagonal,component,e]
theorem cp_diagonal (large : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    [Algebra (GaloisField p n) (GaloisField p (n*2))]
    {z : ℂ_[p]} (h : IsPrimitiveRoot z p) :
    diagonal h (GaloisField p n) (GaloisField p (n*2)) = (scaled p n : ℂ_[p]) := by
  obtain ⟨a,ha,rfl⟩ := pull h
  have e : diagonal ha (GaloisField p n) (GaloisField p (n*2)) = (scaled p n : Common) := by
    apply (into ℂ).injective
    rw [diagonal_map,map_intCast,complex_diagonal large hn]
  have m := congrArg (into ℂ_[p]) e
  rw [diagonal_map,map_intCast] at m
  exact m
theorem actual_limit (D : PAdic.Scale p) (large : 5 ≤ p) {n : ℕ} (hn : 0 < n)
    [Algebra (GaloisField p n) (GaloisField p (n*2))]
    (L : Lift p (GaloisField p n)) (J : Lift p (GaloisField p (n*2))) :
    Tendsto (D.globalCut L J n) atTop (𝓝 (scaled p n : ℂ_[p])) := by
  rw [← cp_diagonal large hn (D.unity_primitive large)]
  exact D.global_limit large L J (GaloisField.finrank p hn.ne')
    (GaloisField.finrank p (by omega)) (GaloisField.card _ _ hn.ne')
    (GaloisField.card _ _ (by omega)) (goodCharacteristic p large n).1
end R41
end
end

-- RealJoint
section
noncomputable section
namespace R53
open R44 R45 R46 R40.PAdic Finset Filter Topology R52 R41 R40.PAdic.Scale
variable {p q m d : ℕ}
open R28Linear R40
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem joint_actual (hm : 0 < m) :
    Joint ((curveChart h).frob D ^ m) (scaled p m : ℂ_[p]) := by
  have g : 5 ≤ p := by omega
  have r := GaloisField.finrank p hm.ne'
  have v := GaloisField.finrank p (show m*2≠0 by omega)
  have dv : Module.finrank (ZMod p) (GaloisField p m) ∣
      Module.finrank (ZMod p) (GaloisField p (m*2)) := by
    rw [r,v]
    exact dvd_mul_right _ _
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd dv
  let alg := i.toRingHom.toAlgebra
  obtain ⟨H⟩ := ordinary_lift p (m*2) (by omega)
  rw [← cp_diagonal g hm (D.unity_primitive g)]
  exact joint D h H hm
    (by rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne'])
    (by rw [Fintype.card_eq_nat_card,GaloisField.card _ _ (by omega)])
    r v (goodCharacteristic p g m).1
end R53
end
end

-- TwistBound
section
noncomputable section
namespace R41
open R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
theorem individual_bound {z : ℂ} (h : IsPrimitiveRoot z p) {a : ZMod p}
    (ha : a ≠ 0) (k : ℕ) :
    ‖moment (fieldGrid F) (twisted h F a) k‖ ≤
      Real.sqrt ((Fintype.card F : ℝ)^(23*k+25)) := by
  have c : a.val.Coprime p :=
    ZMod.val_coe_unit_coprime (Units.mk0 a ha)
  have he := h.pow_of_coprime _ c
  have t : twisted h F a = (absolute he F : F → ℂ) := by
    funext x
    rw [twist_pow,absolute_apply]
  apply Real.le_sqrt_of_sq_le
  rw [t,Complex.sq_norm]
  have b := moment_bound standard (fieldGrid F) (usable he) k
  rw [wtGrid] at b
  exact b
theorem averaged_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    (averaged p F k : ℝ)^2 ≤ ((p:ℝ)-1)^2 * (Fintype.card F:ℝ)^(23*k+25) := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ p
  have e : ‖(averaged p F k : ℂ)‖ ≤ ((p:ℝ)-1)*Real.sqrt ((Fintype.card F:ℝ)^(23*k+25)) := by
    rw [← moment_twist h]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i hi => individual_bound F h (mem_erase.mp hi).1 k)).trans
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at f
  exact f
def wide (p : ℕ) [Fact p.Prime] (k m : ℕ) := averaged p (GaloisField p m) k
theorem wide_bound (k m : ℕ) (hm : 0 < m) :
    (wide p k m : ℝ)^2 ≤ ((p:ℝ)-1)^2 * ((p:ℝ)^(23*k+25))^m := by
  have b := averaged_bound p (GaloisField p m) k
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne',Nat.cast_pow,pow_right_comm] at b
  exact b
end R41
end
end

-- DoubleSums
section
noncomputable section
namespace R41
open R40 Filter Topology Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : PAdic.Scale p)
theorem both_sides (large : 5 ≤ p) :
    ∃ E : ZMod p → PAdic.Scale p, E 1 = D ∧
      ∀ k n : ℕ, 0 < n →
      ∑ a ∈ univ.erase (0:ZMod p), moment (fieldGrid (GaloisField p n))
        (absolute ((E a).unity_primitive large) (GaloisField p n)) k =
        (wide p k n : ℂ_[p]) := by
  have ex (a : ZMod p) : ∃ E : PAdic.Scale p, (a=1 → E=D) ∧
      (a ≠ 0 → E.unity = D.unity^a.val) := by
    by_cases e : a=1
    · exact ⟨D,fun _ => rfl,fun _ => by rw [e,ZMod.val_one,pow_one]⟩
    by_cases f : a=0
    · exact ⟨D,fun _ => rfl,fun g => False.elim (g f)⟩
    obtain ⟨E,h⟩ := D.turn large f
    exact ⟨E,fun g => False.elim (e g),fun _ => h⟩
  choose E h using ex
  refine ⟨E,(h 1).1 rfl,?_⟩
  intro k n _
  unfold wide
  rw [← moment_twist (D.unity_primitive large)]
  apply sum_congr rfl
  intro a ha
  have e : twisted (D.unity_primitive large) (GaloisField p n) a =
      (absolute ((E a).unity_primitive large) (GaloisField p n) : GaloisField p n → ℂ_[p]) := by
    funext x
    rw [twist_pow,absolute_apply,(h a).2 (mem_erase.mp ha).1]
  rw [e]
include D in
theorem realized (large : 5 ≤ p) (n : ℕ) (hn : 0 < n) :
    ∃ i : Algebra (GaloisField p n) (GaloisField p (n*2)),
    ∃ L : Lift p (GaloisField p n), ∃ J : Lift p (GaloisField p (n*2)),
      letI := i
      Tendsto (D.globalCut L J n) atTop (𝓝 (scaled p n : ℂ_[p])) := by
  obtain ⟨L⟩ := ordinary_lift p n hn
  obtain ⟨J⟩ := ordinary_lift p (n*2) (by omega)
  have hd : Module.finrank (ZMod p) (GaloisField p n) ∣
      Module.finrank (ZMod p) (GaloisField p (n*2)) := by
    rw [GaloisField.finrank p hn.ne',GaloisField.finrank p (by omega)]
    exact dvd_mul_right _ _
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hd
  let alg := i.toRingHom.toAlgebra
  exact ⟨alg,L,J,actual_limit D large hn L J⟩
end R41
end
end

-- WideSpectrum
section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic R41 R42 R43
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem wide_spectrum :
    ∃ Z : ZMod p → Scale p, Z 1=D ∧ ∀ k : ℕ, Expands (wide p (k+1)) (bigIndex k h Z) := by
  have l : 5 ≤ p := by omega
  obtain ⟨Z,e,t⟩ := both_sides D l
  refine ⟨Z,e,fun k => ?_⟩
  let f (a : ZMod p) (n : ℕ) :=
    R40.moment (R40.fieldGrid (GaloisField p n))
      (absolute ((Z a).unity_primitive l) (GaloisField p n)) (k+1)
  let b (a : ZMod p) (z : ℂ_[p]) := ((machine k h).euler (Z a) z:ℂ_[p])
  have v := Expansion.sum (univ.erase 0) f b (fun a _ => moments (Z a) k h)
  apply agree v
  · intro n hn
    rw [Finset.sum_apply]
    exact t _ n hn
  intro z _
  simp only [Finset.sum_apply,b,bigIndex,Int.cast_sum]
theorem wide_ceiling {k : ℕ} {Z : ZMod p → Scale p}
    (e : Expands (wide p (k+1)) (bigIndex k h Z)) (x : Hub ℂ_[p])
    (b : bigIndex k h Z (incl ℂ_[p] x) ≠ 0) :
    ‖arch ℂ_[p] x‖^2 ≤ (p:ℝ)^(23*(k+1)+25) := by
  have d : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have u := square_bound (by positivity) (wide_bound (p:=p) (k+1))
  have a := present (a:=bigIndex k h Z) e u.growth
  have y := a.ceiling (x:=arch ℂ_[p] x) u (by positivity) (by rw [coord_at];exact b)
  simpa only [Real.sq_sqrt (show (0:ℝ) ≤ (p:ℝ)^(23*(k+1)+25) by positivity)] using
    pow_le_pow_left₀ (norm_nonneg _) y 2
end R45
end
end

-- R30Frozen
section
noncomputable section
namespace R28Linear
open RamanujanPetersson
variable (p : ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
theorem phase_algebraic_roots :
    ∃ α β : ℂ, α + β = tau p ∧ α * β = (p:ℂ)^11 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((tau p)^2 - 4*(p:ℂ)^11)
    (by decide : 0 < 2)
  exact ⟨(tau p+z)/2,(tau p-z)/2,by ring,by linear_combination -hz / 4⟩
end R28Linear
end
end

-- Scaled
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R28Linear RamanujanPetersson R41
variable (p : ℕ) [Fact p.Prime]
def Transfer := ∃ a : ℂ_[p] → ℤ, Expands (scaled p) a ∧ Sends a (wide p)
def AllTransfers := ∃ N : ℕ, ∀ (r : ℕ) [Fact r.Prime], N ≤ r → Transfer r
theorem scaled_error (large : 5 ≤ p) {x y : ℂ} (e : x+y=tau p) (l : x*y=(p:ℂ)^11) :
    Bound ((p:ℝ)^11) (fun n => (scaled p n:ℂ) + ((p:ℂ)^6*x)^n + ((p:ℂ)^6*y)^n) := by
  refine ⟨23,by norm_num,?_⟩
  intro n hn
  obtain ⟨h2,h3⟩ := goodCharacteristic p large n
  have h := standard.diagonalError standardFixed _ (trueQuadratic _) (trueHasse h2 h3)
    (trueTrace p large n hn x y e l)
  rw [trueSize p hn] at h
  change Complex.normSq (diagonalTotal p n + x^n + y^n) ≤ _ at h
  rw [← Complex.sq_norm] at h
  have a : ‖diagonalTotal p n + x^n + y^n‖ ≤ 23*((p:ℝ)^n)^5 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul]
    exact h
  dsimp only
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,
    ordinary_eq p large,mul_pow,mul_pow,pow_right_comm (p:ℂ) n 6,← mul_add,
    ← mul_add,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left a (by positivity)).trans
  rw [pow_right_comm (p:ℝ) 6 n, pow_right_comm (p:ℝ) 11 n]
  exact le_of_eq (by ring)
theorem pair_bound (large : 5 ≤ p) (h : Transfer p)
    {x y : ℂ} (e : x+y=tau p) (l : x*y=(p:ℂ)^11) : ‖x‖^2 ≤ (p:ℝ)^11 := by
  obtain ⟨a,v,r⟩ := h
  apply shrink
  exact amplify (g:=wide p) (scaled_error p large e l)
    (fun k => square_bound (by positivity) (wide_bound (p:=p) k)) v r
end R43
end
end

-- Coefficient
section
noncomputable section
namespace R43
open Finset Matrix Filter Topology
open R28Linear RamanujanPetersson R41
variable (p : ℕ) [Fact p.Prime]
theorem coefficient (large : 5 ≤ p) (h : Transfer p) :
    HeckeNormalization.frozenTau p ^ 2 ≤ 4*(p:ℤ)^11 := by
  obtain ⟨x,y,e,l⟩ := phase_algebraic_roots p
  have u := pair_bound p large h e l
  have v := pair_bound p large h ((add_comm _ _).trans e) ((mul_comm _ _).trans l)
  have eq : ((HeckeNormalization.frozenTau p:ℝ):ℂ) = x+y := by
    rw [Complex.ofReal_intCast,e,HeckeArithmetic.frozenTau_eq_discriminant_coeff]
    rfl
  have t : (HeckeNormalization.frozenTau p:ℝ)^2 ≤ 4*(p:ℝ)^11 := by
    rw [← sq_abs,← Real.norm_eq_abs,← Complex.norm_real,eq]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith [sq_nonneg (‖x‖-‖y‖)]
  exact_mod_cast t
theorem frozen (h : AllTransfers) : HeckeConclusion.Frozen := by
  obtain ⟨N,v⟩ := h
  apply HeckeNearOneConclusion.of_near_one
  refine ⟨max N 5,0,le_rfl,?_⟩
  intro r hr prime
  let : Fact r.Prime := ⟨prime⟩
  rw [zero_div,Real.exp_zero]
  exact HeckeNormalization.normalized_abs_le_one r prime (coefficient r (by omega) (v r (by omega)))
end R43
end
end

-- Transmit
section
noncomputable section
namespace R51
open Module Module.End Finset
open R44 R45 R46 R47 R48 R49 R40.PAdic Finset Filter Topology R50 R43
variable {k p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
def HasRoot (z : ℂ_[p]) :=
  ∃ x : Box ℂ_[p] Tile, x≠0 ∧ R48.Cycle (curveChart h) D x ∧ (curveChart h).frob D x=z • x
def Original :=
  ∃ a : ℂ_[p] → ℤ, Expands (R41.scaled p) a ∧ ∀ z≠0, a z<0 → HasRoot D h z
theorem sends {a : ℂ_[p] → ℤ} (b : ∀ z≠0, a z<0 → HasRoot D h z) : Sends a (R41.wide p) := by
  obtain ⟨Z,e,t⟩ := wide_spectrum D h
  intro n
  refine ⟨n+1,Nat.le_succ _,bigIndex n h Z,t n,fun z hz m => ?_⟩
  obtain ⟨x,r,w,g⟩ := b z hz m
  exact sent_weight D h hz e n w g r
theorem transfer (e : Original D h) : Transfer p := by
  obtain ⟨a,m,b⟩ := e
  exact ⟨a,m,sends D h b⟩
def Originals := ∀ p [Fact p.Prime] (h : 1344≤p), Original (chooseScale p) h
theorem transfers (u : Originals) : AllTransfers :=
  ⟨1344,fun p _ e => transfer _ _ (u p e)⟩
theorem sufficient (u : Originals) : HeckeConclusion.Frozen := frozen (transfers u)
end R51
end
end

-- Threshold
section
theorem R43.literal (h : R43.AllTransfers) : (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let prog := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun p => p % q=r)
    let x := fun p : ℕ => (tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n-p ∉ U) ∧
          ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let A := E ∩ prog l u q r
            let err := |2*((U ∩ prog l u q r).card:ℝ)-(A.card:ℝ)|
            err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ) ∧
                  ∀ j : ℕ, j ≤ 2*⌊(Real.log n)^(1/8:ℝ)⌋₊ →
                    |∑ p ∈ A, (2*(if p ∈ U then (1:ℝ) else 0)-1)*Real.log p*(x p)^j|
                      ≤ C*(n:ℝ)^(1/4:ℝ)*(Real.log n)^(7/8:ℝ))) :=
  R43.frozen h
end

-- ClosedCurve
section
noncomputable section
namespace R67
open R40.PAdic R41 R43 R51 R53 R66
variable {p : ℕ} [Fact p.Prime] (D : Scale p) (h : 1344 ≤ p)
theorem scaled_series : Expands (scaled p) (countNet D h) :=
  symmetric_series D h (fun m => (scaled p m : ℂ_[p])) (fun _ e => joint_actual D h e)
theorem original : Original D h :=
  ⟨countNet D h,scaled_series D h,fun z hz b => neg_has D h z hz b⟩
theorem originals : Originals := fun p _ h => original (chooseScale p) h
theorem transfer_all : AllTransfers := R51.transfers originals
include h in
theorem tau_bound : HeckeNormalization.frozenTau p ^ 2 ≤ 4*(p:ℤ)^11 :=
  R43.coefficient p (by omega) (R51.transfer (chooseScale p) h (originals p h))
end R67
end
theorem R67.th8004 : (by
  classical
  exact
    let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
      (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
    let prog := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun p => p % q=r)
    let x := fun p : ℕ => (tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ))
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n-p ∉ U) ∧
          ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
            let A := E ∩ prog l u q r
            let err := |2*((U ∩ prog l u q r).card:ℝ)-(A.card:ℝ)|
            err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ) ∧
                  ∀ j : ℕ, j ≤ 2*⌊(Real.log n)^(1/8:ℝ)⌋₊ →
                    |∑ p ∈ A, (2*(if p ∈ U then (1:ℝ) else 0)-1)*Real.log p*(x p)^j|
                      ≤ C*(n:ℝ)^(1/4:ℝ)*(Real.log n)^(7/8:ℝ))) :=
  R43.literal R67.transfer_all
end
