import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.A01
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G03
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.G05
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M02

-- RedA01. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/A01.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
class YoungWuDegree where
  index : ℕ

variable [YoungWuDegree]

abbrev ywHalf : ℕ := YoungWuDegree.index + 1
abbrev ywDegree : ℕ := 2 * ywHalf
abbrev ywWidth : ℕ := 2 * ywDegree + 3
abbrev ywScale : ℕ := ywHalf + 1

section
open R28Linear R33
noncomputable section
namespace R40
variable {I A R : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
def ywPhase (z : Fin ywWidth → I) :=
  let s := z 0
  delta s s * ((z 1)^2 + (z 2)^2) + coordinates ywDegree fun i =>
    form s s (z ⟨2*i.val+3,by unfold ywWidth; omega⟩) (z ⟨2*i.val+4,by unfold ywWidth; omega⟩)
def ywPerturb (b : I) (z : Fin ywWidth → I) :=
  ywPhase z + b * coordinates ywWidth (fun i => (z i)^18)
def ywLiftPhase (k : Nat) (b : I) (z : Fin k → Fin ywWidth → I) :=
  b^7 + rowsPhase (blockDot ywWidth) ywPerturb b k (fun _ => 0) z
def ywMoment [DecidableEq I] (D : Grid I) (χ : I → A) (k : Nat) :=
  sigma D.points fun b => if b = 0 then 0 else
    sigma (vectorGrid (vectorGrid D ywWidth) k).points fun z => χ (ywLiftPhase k b z)
variable [DecidableEq I] (M : StarModel A R) {χ : I → A}
theorem ywMoment_eq (D : Grid I) (e : Additive M χ) (k : Nat) :
    ywMoment D χ k = amplified D (vectorGrid D ywWidth) (blockDot ywWidth) χ ywPerturb
      (fun b => b^7) (fun _ => 0) k := by
  unfold ywMoment amplified ywLiftPhase
  apply congrArg (sigma D.points)
  funext b
  simp only [e.plus,sLeft,M.rowsPhaseTrace _ e]
variable [IsStrictOrderedRing R]
theorem ywMoment_bound (D : Grid I) (e : Additive M χ) (k : Nat) :
    M.sq (ywMoment D χ k) ≤ (weight D R)^(ywWidth*k+(ywWidth+2)) := by
  classical
  rw [ywMoment_eq M D e]
  exact M.amplifiedBound D (vectorGrid D ywWidth) e (blockDotSpans ywWidth) _ _ _ _ ywWidth (vectorSize D ywWidth)
end R40
end
end
end

-- RedB01. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/B01.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
variable [YoungWuDegree]

section
noncomputable section
namespace R40
open R33 R28Linear
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  [DecidableEq F] [DecidableEq E]
omit [Fintype F] [DecidableEq F] in
theorem sq_iff (x : F) : R33.sq x ↔ IsSquare x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,pow_two y⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y,pow_two y⟩
theorem sign_cast {A : Type} [Field A] (x : F) :
    sign A x = (quadraticChar F x : A) := by
  by_cases h : x = 0
  · subst x; rw [zero_sign,quadraticChar_zero,Int.cast_zero]
  by_cases e : R33.sq x
  · rw [pos_sign h e,(quadraticChar_one_iff_isSquare h).mpr ((sq_iff x).mp e)]
    simp only [Int.cast_one]
  rw [neg_sign h e,quadraticChar_neg_one_iff_not_isSquare.mpr (mt (sq_iff x).mpr e)]
  simp only [Int.cast_neg,Int.cast_one]
omit [Fintype F] [DecidableEq F] in
theorem char_ne (h : (2:F) ≠ 0) : ringChar F ≠ 2 := by
  intro eq
  have : CharP F 2 := ringChar.of_eq eq
  exact h (by simpa using CharP.cast_eq_zero F 2)
variable [Algebra F E]
omit [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem char_ext (h : (2:F) ≠ 0) : (2:E) ≠ 0 := by
  have v : algebraMap F E 2 ≠ 0 := by simpa only [ne_eq,map_eq_zero] using h
  simpa only [map_ofNat] using v
omit [Field E] [DecidableEq E] [Algebra F E] [DecidableEq F] in
theorem half_exponent (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2) :
    Fintype.card E / 2 = (Fintype.card F + 1) * (Fintype.card F / 2) := by
  obtain ⟨n,en⟩ : ∃ n, Fintype.card F = 2*n+1 := by
    have v := FiniteField.odd_card_of_char_ne_two (char_ne h)
    exact ⟨Fintype.card F / 2,by omega⟩
  rw [sz,en,show (2*n+1)^2=2*((2*n+1+1)*n)+1 by ring]
  rw [show (2*n+1)/2=n by omega]
  omega
theorem norm_character (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    {x : E} {w : F} (hw : x^(Fintype.card F+1)=algebraMap F E w) :
    quadraticChar E x = quadraticChar F w := by
  by_cases hx : x=0
  · subst x
    rw [zero_pow (by omega)] at hw
    have he : w = 0 := (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp hw.symm
    rw [he,quadraticChar_zero,quadraticChar_zero]
  have nw : w ≠ 0 := by
    intro he
    rw [he,map_zero] at hw
    exact pow_ne_zero _ hx hw
  rw [quadraticChar_eq_pow_of_char_ne_two (char_ne (char_ext h)) hx,
    quadraticChar_eq_pow_of_char_ne_two (char_ne h) nw,half_exponent h sz,pow_mul,hw,
    ← map_pow]
  simp only [show ∀ u : F, algebraMap F E u = 1 ↔ u = 1 from fun u => by
    rw [← map_one (algebraMap F E), (algebraMap F E).injective.eq_iff]]
omit [DecidableEq E] in
theorem sqrt_in_double (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    {z : F} (nz : ¬IsSquare z) :
    ∃ r : E, r^2 = algebraMap F E z ∧ r ≠ 0 ∧ r^(Fintype.card F) = -r := by
  have hz : z ≠ 0 := by intro h0; exact nz (h0 ▸ (show IsSquare (0:F) from ⟨0,by simp⟩))
  have hz' : algebraMap F E z ≠ 0 := by simpa only [ne_eq,map_eq_zero] using hz
  have v := FiniteField.odd_card_of_char_ne_two (char_ne h)
  have pow : z ^ (Fintype.card F/2) = -1 := by
    rw [← quadraticChar_eq_pow_of_char_ne_two' (char_ne h),quadraticChar_neg_one_iff_not_isSquare.mpr nz]
    simp
  have ex := (FiniteField.isSquare_iff (char_ne (char_ext h)) hz').mpr (by
    rw [half_exponent h sz,mul_comm,pow_mul,← map_pow,pow,map_neg,map_one,
      show Fintype.card F+1=2*(Fintype.card F/2+1) by omega,pow_mul,neg_sq,one_pow,one_pow])
  obtain ⟨r,eq⟩ := (sq_iff _).mpr ex
  refine ⟨r,eq,fun h0 => hz' (by rw [← eq,h0];simp),?_⟩
  calc
    r ^ Fintype.card F = (r^2)^(Fintype.card F/2)*r := by
      rw [← pow_mul,← pow_succ,show 2*(Fintype.card F/2)+1=Fintype.card F by omega]
    _ = -r := by rw [eq,← map_pow,pow,map_neg,map_one,neg_one_mul]
end R40
end
end

section
noncomputable section
namespace R40
open R33 R28Linear
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def point (r : E) (u v : F) : E := algebraMap F E u + r * algebraMap F E v
theorem poly_point {z : F} {r : E} (eq : r^2 = algebraMap F E z) (s t u v : F) :
    poly (algebraMap F E s) (algebraMap F E t) (point r u v) =
    point r (con s t u (z*v^2)) (v*lin s u (z*v^2)) := by
  simp only [point,con,poly,lin,map_add,map_mul,map_ofNat,map_pow,← eq]
  ring
variable [Fintype F]
theorem point_frob {r : E} (neg : r^(Fintype.card F) = -r) (u v : F) :
    point r u v ^ (Fintype.card F) = point (-r) u v := by
  change FiniteField.frobeniusAlgHom F E (point r u v) = _
  have e : FiniteField.frobeniusAlgHom F E r = -r := neg
  simp only [point,map_add,map_mul,AlgHom.commutes,e]
theorem point_norm {z : F} {r : E} (eq : r^2 = algebraMap F E z)
    (neg : r^(Fintype.card F) = -r) (u v : F) :
    point r u v ^ (Fintype.card F+1) = algebraMap F E (u^2-z*v^2) := by
  rw [pow_succ,point_frob neg,map_sub,map_mul,map_pow,map_pow,← eq]
  unfold point
  ring
theorem point_inj (h : (2:F) ≠ 0) {r : E} (hr : r ≠ 0)
    (neg : r^(Fintype.card F) = -r) :
    Function.Injective (fun u : F × F => point r u.1 u.2) := by
  rintro ⟨u,v⟩ ⟨a,b⟩ e
  have d : point (-r) u v = point (-r) a b := by
    rw [← point_frob neg, ← point_frob neg]
    exact congrArg (fun x : E => x^(Fintype.card F)) e
  change point r u v = point r a b at e
  unfold point at e d
  apply Prod.ext <;> apply (algebraMap F E).injective <;> dsimp only
  · apply mul_left_cancel₀ (char_ext h)
    linear_combination e + d
  · apply mul_left_cancel₀ (mul_ne_zero (char_ext h) hr)
    linear_combination e - d
variable [Fintype E]
def pointEquiv (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    {r : E} (hr : r ≠ 0) (neg : r^(Fintype.card F) = -r) : (F × F) ≃ E :=
  Equiv.ofBijective (fun u : F × F => point r u.1 u.2)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨point_inj h hr neg,by rw [Fintype.card_prod,sz,pow_two]⟩)
theorem point_sum {B : Type} [AddCommMonoid B] (h : (2:F) ≠ 0)
    (sz : Fintype.card E = Fintype.card F ^ 2) {r : E} (hr : r ≠ 0)
    (neg : r^(Fintype.card F) = -r) (f : E → B) :
    ∑ x : E, f x = ∑ u : F, ∑ v : F, f (point r u v) := by
  rw [← Equiv.sum_comp (pointEquiv h sz hr neg) f,Fintype.sum_prod_type]
  rfl
variable [DecidableEq F] [DecidableEq E]
theorem char_point {z : F} {r : E} (h : (2:F) ≠ 0)
    (sz : Fintype.card E = Fintype.card F ^ 2)
    (eq : r^2 = algebraMap F E z) (neg : r^(Fintype.card F) = -r) (s t u v : F) :
    quadraticChar E (poly (algebraMap F E s) (algebraMap F E t) (point r u v)) =
      quadraticChar F (res s t u (z*v^2)) := by
  apply norm_character h sz
  rw [poly_point eq,point_norm eq neg]
  unfold res
  congr 1
  ring
end R40
end
end

section
noncomputable section
namespace R40
open R28Linear R33
variable {F E A : Type} [Field F] [Field E] [Field A] [Fintype F] [Fintype E]
def fieldGrid (I : Type) [Fintype I] : Grid I where
  points := Finset.univ.toList
  nodup := Finset.nodup_toList _
  full := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
theorem sumGrid {I B : Type} [Fintype I] [AddCommMonoid B] (f : I → B) :
    sigma (fieldGrid I).points f = ∑ i : I, f i := Finset.sum_map_toList _ _
theorem wtGrid {B : Type} [CommRing B] (I : Type) [Fintype I] :
    weight (fieldGrid I) B = (Fintype.card I : B) := by
  unfold weight
  rw [sumGrid]
  simp
variable [Algebra F E]
theorem rank_two (sz : Fintype.card E = Fintype.card F ^ 2) : Module.finrank F E = 2 := by
  apply Nat.pow_right_injective (show 2 ≤ Nat.card F from Finite.one_lt_card)
  change Nat.card F ^ Module.finrank F E = Nat.card F ^ 2
  rw [← Module.natCard_eq_pow_finrank,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,sz]
theorem algebra_trace_two (sz : Fintype.card E = Fintype.card F ^ 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x^Fintype.card F := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow,rank_two sz,Nat.card_eq_fintype_card]
  simp [Finset.sum_range_succ]
theorem base_trace (sz : Fintype.card E = Fintype.card F ^ 2) (a : F) :
    Algebra.trace F E (algebraMap F E a) = 2*a := by
  apply (algebraMap F E).injective
  rw [algebra_trace_two sz,← map_pow,FiniteField.pow_card,map_mul,map_ofNat]
  ring
theorem evaluate_pair (sz : Fintype.card E = Fintype.card F ^ 2)
    {z : F} {r : E} (eq : r^2 = algebraMap F E z)
    (neg : r^Fintype.card F = -r) (u v : F) :
    Algebra.trace F E (point r u v ^ 2) = 2 * (u^2 + z*v^2) := by
  apply (algebraMap F E).injective
  rw [algebra_trace_two sz,pow_right_comm,point_frob neg]
  simp only [point,map_mul,map_pow,map_add,map_ofNat,← eq]
  ring
def liftedChar (E : Type) [Field E] [Algebra F E] (χ : F → A) : E → A :=
  fun x => χ (Algebra.trace F E x)
variable {R : Type} [CommRing R] [LinearOrder R] {M : StarModel A R} {χ : F → A}
theorem liftedAdd (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    (e : R28Linear.Additive M χ) : R28Linear.Additive M (liftedChar E χ) := by
  unfold liftedChar
  refine ⟨by rw [map_zero,e.atZero],fun x y => by rw [map_add,e.plus],
    fun x => by rw [map_neg,e.neg],?_⟩
  obtain ⟨a,ha⟩ := e.nontriv
  exact ⟨algebraMap F E ((2:F)⁻¹*a),by rw [base_trace sz,solve h];exact ha⟩
theorem gaussOverDouble {z : F} (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    (ns : ¬IsSquare z) (χ : F → A) :
    quadGauss (fieldGrid E) (liftedChar E χ) = gaussExt (fieldGrid F) χ z := by
  classical
  obtain ⟨r,eq,hr,neg⟩ := sqrt_in_double h sz ns
  rw [quadGauss,sumGrid,point_sum h sz hr neg]
  simp only [gaussExt,sumGrid,liftedChar,evaluate_pair sz eq neg]
theorem traceOverDouble {z : F} (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    (ns : ¬IsSquare z) (s t : F) :
    curveTrace (fieldGrid E) (sign A) (algebraMap F E s) (algebraMap F E t) =
      0 - twin (fieldGrid F) A s t z := by
  classical
  obtain ⟨r,eq,hr,neg⟩ := sqrt_in_double h sz ns
  unfold curveTrace twin
  rw [sSub,sZero,sumGrid,point_sum h sz hr neg]
  simp only [sumGrid,sign_cast]
  exact congrArg (fun b : A => 0-b) (by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact congrArg (fun b : ℤ => (b:A)) (char_point h sz eq neg s t u v))
theorem add_second (h : (2:F) ≠ 0) (sz : Fintype.card E = Fintype.card F ^ 2)
    (e : R28Linear.Additive M χ) {z : F} (ns : ¬IsSquare z) (s t : F) :
    firstPower (fieldGrid E) (liftedChar E χ) (algebraMap F E s) (algebraMap F E t) =
      nextPower (fieldGrid F) χ s t z := by
  rw [firstPower_eq _ (char_ext h) (liftedAdd h sz e),gaussOverDouble h sz ns,
    traceOverDouble h sz ns,nextPower]
  ring
end R40
end
end

section
noncomputable section
namespace R40.PAdic.Scale
open R41 R28Linear R33 Finset Filter Topology
def xa (i : Fin 3) := if i = 0 then 3 else if i = 1 then 1 else 0
def ua (i : Fin 3) := 6 - 2*xa i
theorem degree_xa (i : Fin 3) : 2*xa i+ua i=6 := by fin_cases i <;> decide
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 5 ≤ p)
variable {F : Type} [Field F]
def coeffs (s : F) (i : Fin 3) := if i=0 then 1 else s
def disc (s : F) : Fin 4 ⊕ Fin 27 → F := Sum.elim (fun _ => s^3) (fun _ => s^2)
theorem coeffs_eq (s x : F) : (∑ i, coeffs s i*x^(xa i)) = poly s s x := by
  rw [Fin.sum_univ_three]
  simp [coeffs,xa,poly]
theorem disc_eq (s : F) : ∑ i, disc s i = delta s s := by
  rw [Fintype.sum_sum_type]
  simp [disc,nsmul_eq_mul,delta]
variable [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (L : Lift p F) {m : ℕ}
theorem first_limit (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) (two : ringChar F ≠ 2) (s : F) :
    Tendsto (fun d => D.projected L m d (coeffs s) xa ua) atTop
      (𝓝 (firstPower (fieldGrid F) (absolute (D.unity_primitive large) F) s s)) := by
  simp only [firstPower,sumGrid,projected_eq D L two _ degree_xa,sign_cast]
  apply tendsto_finsetSum
  intro x _
  apply tendsto_finsetSum
  intro t _
  have h := D.box_lim large L hsize hcard (fun i => coeffs s i*x^(xa i)*t)
  rw [← Finset.sum_mul,coeffs_eq] at h
  exact h.mul_const _
theorem cutoff_limit (hsize : Module.finrank (ZMod p) F = m)
    (hcard : Nat.card F = p^m) (two : ringChar F ≠ 2) (s : F) :
    Tendsto (fun d => D.oddCut L m d (disc s)) atTop
      (𝓝 (cutoff (fieldGrid F) (absolute (D.unity_primitive large) F) (delta s s))) := by
  simp only [cutoff,sumGrid,odd_sum_eq D L two,sign_cast]
  apply tendsto_finsetSum
  intro t _
  have h := D.box_lim large L hsize hcard (fun i => disc s i*t)
  rw [← Finset.sum_mul,disc_eq] at h
  exact h.mul_const _
end R40.PAdic.Scale
end
end

section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic.Scale
variable {F : Type} [Field F]
abbrev Axis := Unit ⊕ Bool ⊕ (Fin ywDegree × Bool)
abbrev Delta := Fin 4 ⊕ Fin 27
abbrev Seed := (Bool × Delta) ⊕ (Fin ywDegree × Fin 3)
def S0 : Axis := .inl ()
def G0 (b : Bool) : Axis := .inr (.inl b)
def B0 (i : Fin ywDegree) (b : Bool) : Axis := .inr (.inr (i,b))
def place : Axis → Fin ywWidth
  | .inl _ => 0
  | .inr (.inl false) => 1
  | .inr (.inl true) => 2
  | .inr (.inr (i,false)) => ⟨2*i.val+3,by unfold ywWidth; omega⟩
  | .inr (.inr (i,true)) => ⟨2*i.val+4,by unfold ywWidth; omega⟩
theorem inject : Function.Injective place := by
  have h1 : (1 : Fin ywWidth).val = 1 := by
    change Nat.mod 1 ywWidth = 1
    exact Nat.mod_eq_of_lt (by unfold ywWidth; omega)
  have h2 : (2 : Fin ywWidth).val = 2 := by
    change Nat.mod 2 ywWidth = 2
    exact Nat.mod_eq_of_lt (by unfold ywWidth; omega)
  rintro (⟨⟩ | ((_ | _) | ⟨i,(_ | _)⟩)) (⟨⟩ | ((_ | _) | ⟨j,(_ | _)⟩)) h <;>
    have e := congrArg Fin.val h <;> simp only [place,h1,h2,Fin.val_zero] at e <;> simp <;> omega
def axisEquiv : Axis ≃ Fin ywWidth := Equiv.ofBijective place (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨inject,by simp [Axis,ywWidth,Fintype.card_sum,Fintype.card_prod] <;> omega⟩)
def powD : Delta → ℕ := Sum.elim (fun _ => 3) (fun _ => 2)
def powS (j : Fin 3) : ℕ := if j=0 then 0 else 1
def curve (i : Fin ywDegree) (j : Fin 3) :=
  atom S0 (powS j) + atom (B0 i false) (xa j) + atom (B0 i true) (ua j)
def gauss (b : Bool) (d : Delta) := atom S0 (powD d)+atom (G0 b) 2
def home : Seed → Axis → ℕ
  | .inl (b,d) => gauss b d
  | .inr (i,j) => curve i j
theorem gauss_value (b : Bool) (d : Delta) (x : Axis → F) :
    monomial (gauss b d) x=disc (x S0) d*(x (G0 b))^2 := by
  cases d <;> simp [gauss,monomial_add,monomial_atom,powD,disc]
theorem curve_value (i : Fin ywDegree) (j : Fin 3) (x : Axis → F) :
    monomial (curve i j) x=coeffs (x S0) j*(x (B0 i false))^(xa j)*(x (B0 i true))^(ua j) := by
  rw [curve,monomial_add,monomial_add,monomial_atom,monomial_atom,monomial_atom]
  by_cases e : j=0 <;> simp [e,powS,coeffs]
end R45
end
end

section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
abbrev Blocks (k : ℕ) := Fin (k+1) × Axis
abbrev Big (k : ℕ) := Option (Blocks k)
abbrev Term (k : ℕ) :=
  (Fin (k+1) × Seed) ⊕ Blocks k ⊕ (Fin k × Axis) ⊕ Unit
def inside (i : Fin (k+1)) (v : Axis) : Big k := some (i,v)
def torus : Big k → Bool := Option.isNone
def gain : Big k → ℕ
  | none => 192
  | some _ => 48
def tie (i : Fin k) (v : Axis) : Big k → ℕ :=
  atom none 1 + atom (inside i.castSucc v) 1 + atom (inside i.succ v) 1
def amp : Term k → Big k → ℕ
  | .inl (i,j) => spread (inside i) (home j)
  | .inr (.inl v) => atom none 1+atom (some v) 18
  | .inr (.inr (.inl (i,v))) => tie i v
  | .inr (.inr (.inr _)) => atom none 7
theorem home_cost (j : Seed) : load (fun _ => 48) (home j) ≤ 336 := by
  rcases j with ⟨b,d⟩|⟨i,j⟩
  · cases d <;> simp [home,gauss,load_add,load_atom,powD]
  rw [home,curve,load_add,load_add,load_atom,load_atom,load_atom]
  have e : powS j ≤ 1 := by rw [powS];split <;> decide
  have := degree_xa j
  omega
theorem amp_cost (j : Term k) : load gain (amp j) ≤ 1344 := by
  rcases j with ⟨i,j⟩|(v| (⟨i,v⟩|_))
  · rw [amp,spread_load]
    exact (home_cost j).trans (by decide)
  · simp [amp,load_add,load_atom,gain]
  · simp [amp,tie,inside,load_add,load_atom,gain]
  simp [amp,load_atom,gain]
def machine (k : ℕ) (h : 1344 ≤ p) :
    Chart p (allowable (@torus _ k)) (@amp _ k) where
  r := gain
  positive := by intro i;cases i <;> simp [gain]
  step := allowed _ _ (by omega)
  price := fun j => (amp_cost j).trans h
  large := by omega
end R45
end
end

section
noncomputable section
namespace R45
open R44 Finset Filter Topology
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : R40.PAdic.Scale p)
abbrev BigKey (k : ℕ) := Key (allowable (@torus _ k))
def depth (x : BigKey k) := (-x.pos none).toNat
theorem depth_step {u n p : ℕ} (hp : 2 ≤ p) (a b : ℤ)
    (e : a+(u:ℤ) = (p:ℤ)*b) (x : (-a).toNat ≤ n+1) : (-b).toNat ≤ n := by
  by_contra y
  have l : b ≤ -((n:ℤ)+1) := by omega
  have e1 : (p:ℤ)*b ≤ 2*b :=
    mul_le_mul_of_nonpos_right (by omega) (by omega)
  omega
theorem falls (a : Term k → ℕ) (i j : BigKey k) (n : ℕ)
    (g : (((machine k h).packet D).flow.rule 1 a).hit i j)
    (e : depth i ≤ n+1) : depth j ≤ n :=
  depth_step hp.out.two_le _ _
    ((((machine k h).first D a i j).mp g).2 none) e
theorem big_pushes (k : ℕ) : Pushes ((machine k h).frob D) depth :=
  ((machine k h).packet D).masked_pushes (falls h D) adjusted
theorem elevate {x : Box ℂ_[p] (BigKey k)} {z : ℂ_[p]} (hz : z ≠ 0)
    (b : Hidden depth ((machine k h).frob D x-z • x) 0) :
    ∃ u : Box ℂ_[p] (BigKey k), Hidden depth u 0 ∧ (machine k h).frob D (x+u)=z • (x+u) :=
  (big_pushes h D k).lift ((machine k h).tight D) hz b
end R45
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
def flat : Region Axis := allowable (fun _ => false)
abbrev Small := Key flat
def plain (h : 1344 ≤ p) : Chart p flat home where
  r := fun _ => 1
  positive := fun _ => by decide
  step := allowed _ _ (by omega)
  price := by
    intro j
    have b : load (fun _ => 1) (home j) ≤ load (fun _ => 48) (home j) :=
      sum_le_sum fun v _ => Nat.mul_le_mul_right _ (show 1≤48 by decide)
    exact b.trans ((home_cost _).trans (by omega))
  large := by omega
def panel (x : BigKey k) (a : Fin (k+1)) : Small where
  face v := x.face (inside a v)
  pos v := x.pos (inside a v)
  valid v := x.valid (inside a v)
def bind (f : Bool) (t : ℤ) (x : Fin (k+1) → Small) : BigKey k where
  face := fun y => match y with
    | none => f
    | some (a,v) => (x a).face v
  pos := fun y => match y with
    | none => t
    | some (a,v) => (x a).pos v
  valid := by
    rintro (_ | ⟨a,v⟩)
    · exact Or.inl rfl
    exact (x a).valid v
theorem panel_bind (f : Bool) (t : ℤ) (x : Fin (k+1) → Small) (a : Fin (k+1)) :
    panel (bind f t x) a=x a := Key.ext rfl rfl
theorem panel_weight (x : BigKey k) :
    (∑ i, degree (fun _ => 1) (panel x i)) ≤ degree gain x := by
  simp only [degree,level,panel]
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro v _
  exact Nat.mul_le_mul_right _ (show 1≤48 by decide)
theorem panel_toll (x : BigKey k) (e : x.face none=true) (K : Type) [Field K] (p : ℕ) :
    toll K p x.face = ∏ i, toll K p (panel x i).face := by
  rw [toll,Fintype.prod_option,Fintype.prod_prod_type,e,ite_eq_left rfl,one_mul]
  rfl
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
open R40.PAdic.Scale
def band (u : Axis → ℤ) : Prop :=
  (∀ b, ∃ n : ℤ, u (G0 b)=2*n+1) ∧
    ∀ i, ∃ n : ℤ, 2*u (B0 i false)+u (B0 i true)=3+6*n
def core : Region Axis := fun f u => flat f u ∧ band u
abbrev Tile := Key core
def forget (x : Tile) : Small := ⟨x.face,x.pos,x.valid.1⟩
theorem home_g (j : Seed) (b : Bool) : 2 ∣ home j (G0 b) := by
  rcases j with ⟨u,d⟩|⟨i,a⟩
  · cases u <;> cases b <;> simp [home,R45.gauss,atom,S0,G0]
  simp [home,curve,atom,S0,B0,G0]
theorem home_b (j : Seed) (i : Fin ywDegree) :
    6 ∣ 2*home j (B0 i false)+home j (B0 i true) := by
  rcases j with ⟨u,d⟩|⟨l,a⟩
  · simp [home,R45.gauss,atom,S0,G0,B0]
  by_cases t : i=l
  · simp [home,curve,atom,S0,B0,t,degree_xa]
  simp [home,curve,atom,S0,B0,t]
theorem move_g (a : Seed → ℕ) (b : Bool) : 2 ∣ move home a (G0 b) :=
  Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (home_g j b) _
theorem move_b (a : Seed → ℕ) (i : Fin ywDegree) :
    6 ∣ 2*move home a (B0 i false)+move home a (B0 i true) := by
  rw [move,move,Finset.mul_sum,← sum_add_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← mul_assoc,← add_mul]
  exact dvd_mul_of_dvd_left (home_b _ _) _
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
def unitSix (q : ℕ) := ∃ n : ℤ, (q:ℤ)=6*n+1 ∨ (q:ℤ)=6*n-1
theorem primeSix [hp : Fact p.Prime] (h : 5 ≤ p) (m : ℕ) : unitSix (p^m) := by
  have e : ¬2 ∣ p^m := fun v => by
    have := hp.out.eq_one_or_self_of_dvd _ (Nat.prime_two.dvd_of_dvd_pow v)
    omega
  have r : ¬3 ∣ p^m := fun v => by
    have := hp.out.eq_one_or_self_of_dvd _ (Nat.prime_three.dvd_of_dvd_pow v)
    omega
  exact ⟨(((p^m:ℕ):ℤ)+1) /6,by omega⟩
theorem six_iff (a : unitSix p) (x y : ℤ) (d : ℕ) (hd : 6 ∣ d)
    (h : x + (d:ℤ) = (p:ℤ)*y) :
    (∃ n : ℤ, x=3+6*n) ↔ ∃ n : ℤ, y=3+6*n := by
  obtain ⟨m,hp|hp⟩ := a <;> simp only [hp,add_mul,sub_mul,one_mul,mul_assoc] at h
  all_goals
    constructor <;> rintro ⟨n,e⟩
    · exact ⟨(y-3)/6,by omega⟩
    · exact ⟨(x-3)/6,by omega⟩
theorem two_iff (a : unitSix p) (x y : ℤ) (d : ℕ) (hd : 2 ∣ d)
    (h : x + (d:ℤ) = (p:ℤ)*y) :
    (∃ n : ℤ, x=2*n+1) ↔ ∃ n : ℤ, y=2*n+1 := by
  obtain ⟨m,hp|hp⟩ := a <;> simp only [hp,add_mul,sub_mul,one_mul,mul_assoc] at h
  all_goals
    constructor <;> rintro ⟨n,e⟩
    · exact ⟨(y-1)/2,by omega⟩
    · exact ⟨(x-1)/2,by omega⟩
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
theorem band_iff {a : Seed → ℕ} {u v : Axis → ℤ} (l : unitSix p)
    (e : Step home p a u v) : band u ↔ band v := by
  apply and_congr
  · exact forall_congr' fun b => two_iff l _ _ _ (move_g a b) (e _)
  apply forall_congr'
  intro i
  apply six_iff l _ _ _ (move_b a i)
  push_cast
  linear_combination 2*e (B0 i false)+e (B0 i true)
theorem core_stays (l : unitSix p) (r : 0<p) : Stays core home p :=
  fun {_ _ _ _} x e => ⟨allowed _ _ r x.1 e,(band_iff l e).mp x.2⟩
variable [hp : Fact p.Prime] (h : 1344≤p)
include h in
theorem strong : unitSix p := by simpa using primeSix (p:=p) (by omega) 1
def curveChart : Chart p core home where
  r := (plain h).r
  positive := (plain h).positive
  price := (plain h).price
  step := core_stays (strong h) hp.out.pos
  large := (plain h).large
end R46
end
end

section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
abbrev Label := Fin ywDegree
abbrev Perm := Equiv.Perm Label
def direction (σ : Perm) : Equiv.Perm Axis :=
  Equiv.sumCongr (.refl _) (Equiv.sumCongr (.refl _) (Equiv.prodCongr σ (.refl _)))
def columns (σ : Perm) : Equiv.Perm Seed :=
  Equiv.sumCongr (.refl _) (Equiv.prodCongr σ (.refl _))
theorem dir_s (σ : Perm) : direction σ S0=S0 := rfl
theorem dir_g (σ : Perm) (b : Bool) : direction σ (G0 b)=G0 b := rfl
theorem dir_b (σ : Perm) (i : Label) (b : Bool) :
    direction σ (B0 i b)=B0 (σ i) b := rfl
theorem home_perm (σ : Perm) (j : Seed) (v : Axis) :
    home (columns σ j) (direction σ v)=home j v := by
  have e (w : Axis) (a : ℕ) : atom (direction σ w) a (direction σ v)=atom w a v :=
    by simp [atom]
  rcases j with ⟨b,d⟩|⟨i,t⟩
  · exact congrArg₂ (·+·) (e S0 (powD d)) (e (G0 b) 2)
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (e S0 (powS t))
    (e (B0 i false) (Scale.xa t))) (e (B0 i true) (Scale.ua t))
def spin (σ : Perm) (x : Tile) : Tile where
  face := x.face ∘ direction σ
  pos := x.pos ∘ direction σ
  valid := ⟨fun v => x.valid.1 (direction σ v),x.valid.2.1,fun i => x.valid.2.2 (σ i)⟩
theorem re_spin (σ : Perm) (x : Tile) : spin σ.symm (spin σ x)=x := by
  have e (i) : direction σ (direction σ.symm i)=i :=
    (direction σ).apply_symm_apply i
  exact Key.ext (funext fun i => congrArg x.face (e i))
    (funext fun i => congrArg x.pos (e i))
def whirl (σ : Perm) : Equiv.Perm Tile :=
  ⟨spin σ,spin σ.symm,re_spin σ,re_spin σ.symm⟩
end R52
end
end

section
noncomputable section
namespace R52
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p q m d : ℕ}
abbrev Pack (I J : Type) := I ⊕ (J × Bool) ≃ Label
variable {I J : Type} (P : Pack I J)
def solo (i : I) := P (.inl i)
def pair (j : J) (b : Bool) := P (.inr (j,b))
def flipOne : Equiv.Perm Bool := ⟨not,not,Bool.not_not,Bool.not_not⟩
def flipAll : Perm :=
  P.symm.trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) flipOne)).trans P)
theorem flip_single (i : I) : flipAll P (solo P i) = solo P i := by
  rw [flipAll,solo,Equiv.trans_apply,P.symm_apply_apply]
  rfl
theorem flip_pair (j : J) (b : Bool) : flipAll P (pair P j b)=pair P j (!b) := by
  rw [flipAll,pair,Equiv.trans_apply,P.symm_apply_apply]
  rfl
theorem split_labels {M : Label → Prop} (a : ∀ i, M (solo P i))
    (b : ∀ j t, M (pair P j t)) (v : Label) : M v := by
  obtain ⟨i|⟨j,t⟩,rfl⟩ := P.surjective v
  · exact a _
  exact b _ _
def combineLabel {L : Type} (f : I → L) (g : J → Bool → L) (v : Label) :=
  Sum.elim f (Function.uncurry g) (P.symm v)
theorem at_solo {L : Type} (f : I → L) (g : J → Bool → L) (i : I) :
    combineLabel P f g (solo P i) = f i := by rw [combineLabel,solo,P.symm_apply_apply];rfl
theorem at_pair {L : Type} (f : I → L) (g : J → Bool → L) (j : J) (b : Bool) :
    combineLabel P f g (pair P j b) = g j b := by rw [combineLabel,pair,P.symm_apply_apply];rfl
def setAxis {L : Type} (s : L) (a : Bool → L) (u : Label → Bool → L) : Axis → L :=
  Sum.elim (fun _ => s) (Sum.elim a (Function.uncurry u))
theorem split_axis {M : Axis → Prop} (s : M S0) (a : ∀ b, M (G0 b))
    (u : ∀ i b, M (B0 i b)) : ∀ v, M v := by
  rintro (⟨⟩ | (b|⟨i,b⟩))
  · exact s
  · exact a _
  exact u _ _
end R52
end
end

section
noncomputable section
namespace R66
open R52 Finset
variable {σ : Perm} (u : Function.Involutive σ)
abbrev Singles (σ : Perm) := {i : Label // σ i=i}
abbrev Pairs (σ : Perm) := {i : Label // i < σ i}
abbrev baseN (σ : Perm) := Fintype.card (Singles σ)
abbrev pairN (σ : Perm) := Fintype.card (Pairs σ)
def project (σ : Perm) : Singles σ ⊕ Pairs σ × Bool → Label :=
  Sum.elim (fun i => i.val) (fun a => if a.2 then σ a.1.val else a.1.val)
def locate (u : Function.Involutive σ) (i : Label) : Singles σ ⊕ Pairs σ × Bool :=
  if a : σ i=i then .inl ⟨i,a⟩ else
    if b : i < σ i then .inr (⟨i,b⟩,false) else
      .inr (⟨σ i,by rw [u];exact (lt_of_le_of_ne (le_of_not_gt b) a)⟩,true)
def bundle (u : Function.Involutive σ) : Pack (Singles σ) (Pairs σ) where
  toFun := project σ
  invFun := locate u
  left_inv := by
    rintro (i|⟨i,t⟩)
    · change locate u i.val=_
      rw [locate,dite_eq_left i.property]
    cases t
    · change locate u i.val=_
      rw [locate,dite_eq_right i.property.ne',dite_eq_left i.property]
    change locate u (σ i.val)=_
    rw [locate,dite_eq_right (show σ (σ i.val)≠σ i.val by rw [u];exact i.property.ne),
      dite_eq_right (show ¬σ i.val < σ (σ i.val) by rw [u];exact i.property.asymm)]
    refine congrArg (fun j : Pairs σ => Sum.inr (α:=Singles σ) (j,true)) ?_
    exact Subtype.ext (u i.val)
  right_inv := by
    intro i
    unfold locate
    split
    · rfl
    split
    · rfl
    exact u i
theorem bundled (u : Function.Involutive σ) : flipAll (bundle u)=σ := by
  apply Equiv.ext
  refine split_labels (bundle u) ?_ ?_
  · intro i
    rw [flip_single]
    exact i.property.symm
  intro j b
  rw [flip_pair]
  cases b
  · rfl
  exact (u _).symm
end R66
end
end

section
noncomputable section
namespace R65
open Module Module.End R51 R52 Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
structure Family (K E : Type) [Field K] [AddCommGroup E] [Module K E] where
  A : Perm → End K E
  one : ∀ x, A 1 x=x
  act : ∀ σ τ x, A (σ*τ) x=A σ (A τ x)
  W : Submodule K E
  inv : ∀ σ, Keeps W (A σ)
  triple : ∀ i j k : Label, i≠j → i≠k → j≠k → ∀ x∈W,
    A (Equiv.swap i j) x= -x → A (Equiv.swap i k) x= -x →
    A (Equiv.swap j k) x= -x → x=0
variable (R : Family K E)
abbrev sw (i j : Label) := R.A (Equiv.swap i j)
theorem sw_id (i : Label) (x : E) : sw R i i x=x := by
  rw [sw,Equiv.swap_self]
  exact R.one x
theorem sw_flip (i j : Label) : sw R i j=sw R j i := by rw [sw,Equiv.swap_comm]
theorem sw_twice (i j : Label) (x : E) : sw R i j (sw R i j x)=x := by
  rw [sw,← R.act,Equiv.swap_mul_self,R.one]
theorem move (σ : Perm) (i j : Label) (x : E) :
    R.A σ (sw R i j x)=sw R (σ i) (σ j) (R.A σ x) := by
  rw [sw,sw,← R.act,Equiv.mul_swap_eq_swap_mul,R.act]
variable {i j : Label} {σ : Perm}
theorem held (a : σ i=i) (b : σ j=j) (x : E) :
    R.A σ (sw R i j x)=sw R i j (R.A σ x) := by rw [move,a,b]
def fixLabels (S : Finset Label) (σ : Perm) := ∀ i∈S, σ i=i
def symmetric (S : Finset Label) :=
  R.W ⊓ ⨅ i∈S, ⨅ j∈S, LinearMap.ker (sw R i j-LinearMap.id)
theorem sym_iff (S : Finset Label) (x : E) :
    x∈symmetric R S ↔ x∈R.W ∧ ∀ i∈S, ∀ j∈S, sw R i j x=x := by
  simp only [symmetric,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,
    LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
def anti (S : Finset Label) (i j : Label) :=
  symmetric R S ⊓ LinearMap.ker (sw R i j+LinearMap.id)
theorem anti_iff (S : Finset Label) (i j : Label) (x : E) :
    x∈anti R S i j ↔ x∈symmetric R S ∧ sw R i j x= -x := by
  rw [anti,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.add_apply,LinearMap.id_apply,
    eq_neg_iff_add_eq_zero]
end R65
end
end

section
noncomputable section
namespace R65
open Module Module.End R51 R52 Finset
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (R : Family K E) {i j k : Label} {x : E} {S : Finset Label}
theorem s_sub (S : Finset Label) : symmetric R S≤R.W := inf_le_left
theorem s_small {V : Finset Label} (e : S ⊆ V) :
    symmetric R V≤symmetric R S := by
  intro x b
  obtain ⟨t,g⟩ := (sym_iff R V x).mp b
  exact (sym_iff R S x).mpr ⟨t,fun i p j q => g i (e p) j (e q)⟩
theorem s_one (e : S.card≤1) : symmetric R S=R.W := by
  apply le_antisymm (s_sub R _)
  intro x b
  refine (sym_iff R S x).mpr ⟨b,?_⟩
  intro i hi j hj
  rw [Finset.card_le_one.mp e i hi j hj,sw_id]
theorem s_keep {σ : Perm} (a : fixLabels S σ) : Keeps (symmetric R S) (R.A σ) := by
  intro x u
  rw [sym_iff] at u ⊢
  exact ⟨R.inv σ _ u.1,fun i b j d => by rw [← held R (a _ b) (a _ d),u.2 _ b _ d]⟩
theorem outside (a : i∉S) (b : j∉S) : fixLabels S (Equiv.swap i j) :=
  fun _ g => Equiv.swap_apply_of_ne_of_ne (fun e => a (e ▸ g)) (fun e => b (e ▸ g))
theorem insert_s (m : x∈symmetric R S) (a : ∀ j∈S, sw R i j x=x) :
    x∈symmetric R (insert i S) := by
  rw [sym_iff] at m ⊢
  refine ⟨m.1,?_⟩
  intro j g k t
  rcases mem_insert.mp g with rfl|b
  · rcases mem_insert.mp t with rfl|t
    · exact sw_id _ _ _
    exact a _ t
  rcases mem_insert.mp t with rfl|t
  · rw [sw_flip]
    exact a _ b
  exact m.2 _ b _ t
theorem hub (m : x∈R.W) (a : ∀ j∈S, sw R i j x=x) :
    x∈symmetric R (insert i S) := by
  apply insert_s R _ a
  refine (sym_iff _ _ _).mpr ⟨m,?_⟩
  intro j g k b
  by_cases e : j=k
  · rw [e,sw_id]
  by_cases f : i=k
  · rw [← f,sw_flip,a _ g]
  have u := move R (Equiv.swap i j) i k x
  change sw R i j (sw R i k x)=sw R _ _ (sw R i j x) at u
  rw [a _ b,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne (Ne.symm f) (Ne.symm e),a _ g] at u
  exact u.symm
end R65
end
end

section
noncomputable section
namespace R66
open R52 Finset
variable {σ : Perm} (u : Function.Involutive σ)
open R65
variable {S : Finset Label} {i j : Label}
def fixes (σ : Perm) := univ.filter fun i => σ i=i
theorem mem_fixes : i∈fixes σ ↔ σ i=i := by simp [fixes]
theorem count_fixes : baseN σ=(fixes σ).card := by
  unfold baseN Singles fixes
  rw [Fintype.card_subtype]
include u in
theorem ten : baseN σ + 2*pairN σ=ywDegree := by
  have g := Fintype.card_congr (bundle u)
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm] at g
  exact g
theorem fixed_min (g : fixLabels S σ) : S.card≤baseN σ := by
  rw [count_fixes]
  exact card_le_card (fun _ h => mem_fixes.mpr (g _ h))
include u in
theorem join_twice (a : σ i=i) (b : σ j=j) : Function.Involutive (Equiv.swap i j * σ) := by
  have e : (Equiv.swap i j * σ)*(Equiv.swap i j * σ)=1 := by
    rw [mul_assoc,← mul_assoc σ,Equiv.mul_swap_eq_swap_mul σ i j,a,b,
      mul_assoc (Equiv.swap i j) σ,show σ * σ=1 from Equiv.ext u,mul_one,Equiv.swap_mul_self]
  intro k
  exact DFunLike.congr_fun e k
theorem join_fixed (a : σ i=i) (b : σ j=j) (c : i≠j) :
    fixes (Equiv.swap i j * σ)=((fixes σ).erase i).erase j := by
  ext k
  rw [mem_erase,mem_erase,mem_fixes,mem_fixes,Equiv.Perm.mul_apply]
  by_cases e : k=i
  · rw [e,a,Equiv.swap_apply_left]
    simp [Ne.symm c]
  by_cases d : k=j
  · rw [d,b,Equiv.swap_apply_right]
    simp [c]
  have m : σ k≠i := by rw [← a];exact σ.injective.ne e
  have n : σ k≠j := by rw [← b];exact σ.injective.ne d
  rw [Equiv.swap_apply_of_ne_of_ne m n]
  simp [e,d]
include u in
theorem join_card (a : σ i=i) (b : σ j=j) (c : i≠j) :
    baseN (Equiv.swap i j * σ)+2=baseN σ ∧
    pairN (Equiv.swap i j * σ)=pairN σ+1 := by
  have m := ten u
  have n := ten (join_twice u a b)
  have t : baseN (Equiv.swap i j * σ)+2=baseN σ := by
    have l := mem_fixes.mpr a
    have w : j∈(fixes σ).erase i := mem_erase.mpr ⟨Ne.symm c,mem_fixes.mpr b⟩
    rw [count_fixes,count_fixes,join_fixed a b c]
    have := card_erase_add_one w
    have v := card_erase_add_one l
    omega
  exact ⟨t,by omega⟩
theorem base_id : baseN 1=ywDegree := by
  rw [count_fixes]
  simp [fixes,Label]
theorem pair_id : pairN 1=0 := by
  have m := ten (σ:=1) (fun _ => rfl)
  rw [base_id] at m
  omega
end R66
end
end

section
noncomputable section
namespace R67
open R52 R65 R66 R28Linear R40 Finset
variable {K : Type} [Field K]
abbrev Eval (K : Type) [Field K] := (K → K → K) →ₗ[K] K
def mon (σ : Perm) (u v : K) := u^baseN σ * v^pairN σ
def term (n : ℕ) (σ : Perm) (u v : K) :=
  u^(baseN σ-n) * v^pairN σ * symTrace u (detFromTwo u v) n
theorem small_term {n : ℕ} {σ : Perm} (e : n≤1) (b : n≤baseN σ) :
    (term n σ : K → K → K)=mon σ := by
  funext u v
  interval_cases n
  · simp [term,mon,symTrace]
  rw [term,mon,symTrace,mul_right_comm,← pow_succ,Nat.sub_add_cancel b]
theorem end_term :
    (term ywDegree 1 : K → K → K)=(fun u v => symTrace u (detFromTwo u v) ywDegree) := by
  funext u v
  rw [term,base_id,pair_id,Nat.sub_self,pow_zero,pow_zero,one_mul,one_mul]
theorem step_term {i j : Label} {σ : Perm} (u : Function.Involutive σ)
    (a : σ i=i) (b : σ j=j) (c : i≠j) {n : ℕ} (s : n+2≤baseN σ) :
    (term (n+2) σ : K → K → K) =
    term (n+1) σ - (2:K)⁻¹ • (term n σ - term n (Equiv.swap i j * σ)) := by
  obtain ⟨l,r⟩ := join_card u a b c
  funext x y
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,term]
  rw [symTrace,r,
    show baseN σ-(n+1)=baseN σ-(n+2)+1 by omega,
    show baseN σ-n=baseN σ-(n+2)+2 by omega,
    show baseN (Equiv.swap i j * σ)-n=baseN σ-(n+2) by omega,
    pow_succ,pow_add x _ 2,pow_succ y,detFromTwo]
  ring
def combine {T : Type} [Fintype T] (C U V : T → K) : R67.Eval K where
  toFun f := ∑ t, C t * f (U t) (V t)
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' a f := by simp [mul_sum,mul_left_comm]
end R67
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable {V J : Type} [Fintype J] (E : Region V) (ν : J → V → ℕ)
def pick {K : Type} [NontriviallyNormedField K] (hp : 0<p) (a : J → ℕ)
    (f : Key E → K) (i : Key E) : K :=
  (jump E ν hp a).row i f
variable {E ν} [Fintype V] [hp : Fact p.Prime] (C : Chart p E ν) (D : Scale p)
theorem rule_one (a : J → ℕ) :
    (C.packet D).flow.rule 1 a=jump E ν hp.out.pos a := by
  simp only [Chart.packet,layout,Chart.table,paths,pow_one]
theorem has_read (x : Box ℂ_[p] (Key E)) (i : Key E) :
    HasSum (fun a => piece D a * pick E ν hp.out.pos a ((C.space D).get x) i)
      ((C.space D).get ((C.packet D).total x) i) := by
  have h := (C.packet D).read_sum x i
  simp only [rule_one] at h
  exact h
def rawCut [DecidableEq J] (d : ℕ) (f : Key E → ℂ_[p]) (i : Key E) :=
  ∑ a : J → Fin d, piece D (expand a)*pick E ν hp.out.pos (expand a) f i
theorem raw_limit [DecidableEq J] (x : Box ℂ_[p] (Key E)) (i : Key E) :
    Tendsto (fun d => rawCut (ν:=ν) D d ((C.space D).get x) i) atTop
      (𝓝 ((C.space D).get ((C.packet D).total x) i)) := by
  apply ((has_read C D x i).comp rect_limit).congr'
  exact Eventually.of_forall fun d => rect_sum _ d
end R46
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
def sample (hp : 0<p) : Slot (V → ℤ) (V → ℤ) where
  hit x y := ∀ i, x i=(p:ℤ)*y i
  unique := by
    intro _ y z e b
    funext i
    exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by positivity) ((e i).symm.trans (b i))
def shove (u : V → ℤ) (w : V → ℕ) (i : V) := u i+(w i:ℤ)
def scan (ν : J → V → ℕ) (hp : 0 < p) (a : J → ℕ) (u : V → ℤ) :=
  (sample (V:=V) hp).row (K:=K) (shove u (move ν a))
theorem scan_hit (hp : 0 < p) {a : J → ℕ} {v : V → ℤ} (e : Step ν p a u v)
    (F : (V → ℤ) → K) : scan ν hp a u F=F v := Slot.get _ e _
theorem scan_nil (hp : 0 < p) {a : J → ℕ} (e : ¬∃ v, Step ν p a u v)
    (F : (V → ℤ) → K) : scan ν hp a u F=0 := Slot.off _ e _
open Classical in
def read (x : Key E → K) (f : V → Bool) (u : V → ℤ) :=
  if h : E f u then x ⟨f,u,h⟩ else 0
theorem read_valid (x : Key E → K) (h : E f u) :
    read x f u=x ⟨f,u,h⟩ := by rw [read,dite_eq_left h]
theorem scan_pick (hp : 0 < p) (c : Stays E ν p) (a : J → ℕ)
    (x : Key E → K) (i : Key E) :
    scan ν hp a i.pos (read x i.face) = pick E ν hp a x i := by
  by_cases e : ∃ v, Step ν p a i.pos v
  · obtain ⟨v,h⟩ := e
    have b := c i.valid h
    have r : (jump E ν hp a).hit i ⟨i.face,v,b⟩ := ⟨rfl,h⟩
    rw [scan_hit hp h,read_valid _ b,pick,Slot.get _ r]
  rw [scan_nil hp e,pick,Slot.off _ (fun ⟨y,g⟩ => e ⟨y.pos,g.2⟩)]
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
variable {I : Type} {E' : Region I} (U : Weight K (Key E)) (B : Weight K (Key E'))
    (g : Key E → I → Bool) (w : Key E → I → ℤ)
def fieldRow : Slot (Key E) (Key E') where
  hit x y := y.face=g x ∧ y.pos=w x
  unique := fun e b => Key.ext (e.1.trans b.1.symm) (e.2.trans b.2.symm)
theorem field_read (x : Key E' → K) (v : Key E) :
    (fieldRow g w).row v x=read x (g v) (w v) := by
  by_cases e : E' (g v) (w v)
  · have t : (fieldRow (E':=E') g w).hit v ⟨g v,w v,e⟩ := ⟨rfl,rfl⟩
    rw [Slot.get _ t,read_valid _ e]
  rw [read,dite_eq_right e]
  apply Slot.off
  rintro ⟨y,h,b⟩
  exact e (by rw [← h,← b];exact y.valid)
theorem field_move {a : Key E → K} {A : ℝ} (h : 0≤A)
    (e : ∀ x y, y.face=g x → y.pos=w x → ‖a x‖*‖B.val y‖ ≤ ‖U.val x‖*A) :
    ∃ T : Box K (Key E') →L[K] Box K (Key E), ‖T‖ ≤ A ∧
      ∀ x v, U.get (T x) v = a v*read (B.get x) (g v) (w v) := by
  obtain ⟨T,t,b⟩ := (fieldRow g w).realize (U:=U) (V:=B) (a:=a)
    h (fun x y q => e x y q.1 q.2)
  exact ⟨T,t,fun x v => (b x v).trans (by rw [field_read])⟩
theorem shove_bound [Fintype V] (r : V → ℕ) (u : V → ℤ) (w : V → ℕ) :
    level r (shove u w) ≤ level r u+load r w := by
  rw [level,level,load,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  have h := Int.natAbs_add_le (u i) (w i)
  rw [Int.natAbs_natCast] at h
  exact Nat.mul_le_mul_left _ h
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq J]
variable (j : J) (r : ℕ)
def up (a : J → ℕ) (l : J) := if l=j then a l+r else a l
def down (a : J → ℕ) (l : J) := if l=j then a l-r else a l
theorem up_at (a : J → ℕ) : up j r a j=a j+r := by simp [up]
theorem down_at (a : J → ℕ) : down j r a j=a j-r := by simp [down]
theorem down_up (a : J → ℕ) : down j r (up j r a)=a := by
  funext i
  by_cases e : i=j <;> simp [up,down,e]
theorem up_down {a : J → ℕ} (h : r≤a j) : up j r (down j r a)=a := by
  funext i
  by_cases e : i=j <;> simp [up,down,e,Nat.sub_add_cancel h]
theorem bump_sum {K : Type} [NormedAddCommGroup K] {x : K} {f : (J → ℕ) → K}
    (e : HasSum f x) :
    HasSum (fun a => if r≤a j then f (down j r a) else 0) x := by
  have t := Function.LeftInverse.injective (show Function.LeftInverse (down j r) (up j r)
    from down_up j r)
  apply (t.hasSum_iff (fun a ha => ite_eq_right
    (fun b => ha ⟨_,up_down j r b⟩))).mp
  simpa only [Function.comp_def,up_at,Nat.le_add_left,ite_true,down_up] using e
variable [Fintype J]
theorem move_up (ν : J → V → ℕ) (a : J → ℕ) (i : V) :
    move ν (up j r a) i=move ν a i+ν j i*r := by
  have t : ∀ l, ν l i*up j r a l=ν l i*a l+(if l=j then ν j i*r else 0) := by
    intro l
    by_cases e : l=j <;> simp [e,up,mul_add]
  simp only [move,t,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
variable [DecidableEq J] (ν : J → V → ℕ) (hp : 0 < p)
    (a : J → ℕ) (u : V → ℤ) (F : (V → ℤ) → K)
theorem addShift (j : J) : scan ν hp (up j 1 a) u F=scan ν hp a (shove u (ν j)) F := by
  have h : shove u (move ν (up j 1 a)) = shove (shove u (ν j)) (move ν a) := by
    funext i
    rw [shove,shove,shove,move_up,mul_one,Nat.cast_add,add_comm (↑(move ν a i) : ℤ),add_assoc]
  rw [scan,scan,h]
theorem step_p (j : J) (v : V → ℤ) :
    Step ν p (up j p a) u (shove v (ν j)) ↔ Step ν p a u v := by
  apply forall_congr'
  intro i
  rw [move_up,Nat.cast_add,Nat.cast_mul,mul_comm (↑(ν j i):ℤ),shove,mul_add,← add_assoc]
  exact add_left_inj _
theorem timesShift (j : J) :
    scan ν hp (up j p a) u F=scan ν hp a u (fun v => F (shove v (ν j))) := by
  by_cases b : ∃ v, Step ν p a u v
  · obtain ⟨v,h⟩ := b
    rw [scan_hit hp h,scan_hit hp ((step_p ν a u j v).mpr h)]
  have t : ¬∃ v, Step ν p (up j p a) u v := by
    rintro ⟨v,c⟩
    apply b
    refine ⟨fun i => v i-(ν j i:ℤ),(step_p ν a u j _).mp ?_⟩
    have h : shove (fun i => v i-(ν j i:ℤ)) (ν j) = v :=
      funext fun i => sub_add_cancel _ _
    rwa [h]
  rw [scan_nil hp b,scan_nil hp t]
omit [DecidableEq J] in
theorem scan_mul (i : V) :
    (p:K)*scan ν hp a u (fun v => (v i:K)*F v) =
      ((u i:K)+move ν a i)*scan ν hp a u F := by
  by_cases b : ∃ v, Step ν p a u v
  · obtain ⟨v,h⟩ := b
    rw [scan_hit hp h,scan_hit hp h,← mul_assoc]
    have c := congrArg (Int.cast (R:=K)) (h i)
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at c
    rw [c]
  rw [scan_nil hp b,scan_nil hp b,mul_zero,mul_zero]
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ}
variable [hp : Fact p.Prime] (D : Scale p)
open R41 PowerSeries
theorem digit_deriv (n : ℕ) : (n:ℂ_[p]) * digit D n =
    D.pi * (if 1 ≤ n then digit D (n-1) else 0) -
      (p:ℂ_[p])*D.pi * (if p ≤ n then digit D (n-p) else 0) := by
  have h := congrArg (coeff n) (log_theta (p:=p) D.pi)
  rw [log_coeff,map_sub,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul'] at h
  exact h
variable {J : Type} [Fintype J] [DecidableEq J]
def prior (j : J) (r : ℕ) (a : J → ℕ) :=
  if r≤a j then piece D (down j r a) else 0
theorem factor_piece (j : J) (a : J → ℕ) :
    piece D a = digit D (a j)* ∏ l ∈ univ.erase j, digit D (a l) :=
  (mul_prod_erase _ _ (mem_univ _)).symm
theorem prior_factor (j : J) (r : ℕ) (a : J → ℕ) :
    prior D j r a = (if r≤a j then digit D (a j-r) else 0) *
      ∏ l ∈ univ.erase j, digit D (a l) := by
  unfold prior
  split
  · rw [factor_piece D j,down_at]
    congr 1
    apply prod_congr rfl
    intro l hl
    rw [down,ite_eq_right (mem_erase.mp hl).1]
  rw [zero_mul]
theorem piece_deriv (a : J → ℕ) (j : J) :
    (a j:ℂ_[p])*piece D a = D.pi * prior D j 1 a - (p:ℂ_[p])*D.pi * prior D j p a := by
  rw [factor_piece D j,← mul_assoc,digit_deriv,sub_mul,prior_factor,prior_factor,
    mul_assoc,mul_assoc]
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
variable (ν : J → V → ℕ) [hp : Fact p.Prime] (D : Scale p) (i : V)
def leg (c : K) (j : J) (F : (V → ℤ) → K) (v : V → ℤ) :=
  c*(ν j i : K)*F (shove v (ν j))
def direct (c : K) (F : (V → ℤ) → K) (v : V → ℤ) :=
  (v i : K)*F v+∑ j, leg ν i c j F v
variable [DecidableEq J] (a : J → ℕ)
theorem deriv_move : (move ν a i : ℂ_[p])*piece D a =
    (∑ j, D.pi*(ν j i:ℂ_[p])*prior D j 1 a) -
    ∑ j, (p:ℂ_[p])*(D.pi*(ν j i:ℂ_[p]))*prior D j p a := by
  rw [move,Nat.cast_sum,Finset.sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_mul,mul_assoc,piece_deriv]
  ring
omit [DecidableEq J] in
theorem scan_direct (u : V → ℤ) (F : (V → ℤ) → ℂ_[p]) :
    (p:ℂ_[p])*scan ν hp.out.pos a u (direct ν i D.pi F) =
      ((u i:ℂ_[p])+move ν a i)*scan ν hp.out.pos a u F +
        ∑ j, (p:ℂ_[p])*scan ν hp.out.pos a u (leg ν i D.pi j F) := by
  rw [← scan_mul]
  have t : direct ν i D.pi F =
      (fun v => (v i:ℂ_[p])*F v) + ∑ j, leg ν i D.pi j F := by
    funext v
    rw [Pi.add_apply,Finset.sum_apply]
    rfl
  rw [t,map_add,map_sum,mul_add,Finset.mul_sum]
omit hp in
theorem scan_leg (j : J) (u : V → ℤ) (F : (V → ℤ) → K) (h : 0<p) (c : K) :
    scan ν h a u (leg ν i c j F) =
      c*(ν j i:K)*scan ν h (up j p a) u F := by
  rw [timesShift]
  exact map_smul (scan ν h a u) (c*(ν j i:K)) (fun v => F (shove v (ν j)))
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
def setAt (i : V) (b : Bool) (f : V → Bool) := Function.update f i b
theorem set_self (i : V) (b : Bool) (f : V → Bool) : setAt i b f i=b :=
  Function.update_self _ _ _
theorem set_else {i j : V} (h : j ≠ i) (b : Bool) (f : V → Bool) :
    setAt i b f j=f j := Function.update_of_ne h _ _
theorem set_no {i : V} {b : Bool} {f : V → Bool} (h : f i=b) : setAt i b f=f := by
  subst b
  exact Function.update_eq_self _ _
theorem set_twice (i : V) (b c : Bool) (f : V → Bool) :
    setAt i b (setAt i c f)=setAt i b f := Function.update_idem _ _ _
theorem set_swap {i j : V} (h : i ≠ j) (b c : Bool) (f : V → Bool) :
    setAt i b (setAt j c f) = setAt j c (setAt i b f) := by
  funext v
  by_cases e : v=i
  · rw [e,set_self,set_else h,set_self]
  by_cases t : v=j
  · rw [t,set_else h.symm,set_self,set_self]
  rw [set_else e,set_else t,set_else t,set_else e]
structure Ready (E : Region V) (ν : J → V → ℕ) : Prop where
  keep : ∀ {f u} i, E f u → u i ≠ 0 → E (setAt i true f) u
  grow : ∀ {f u} i j, E f u → ν j i ≠ 0 → E (setAt i true f) (shove u (ν j))
theorem affine_ready (tor : V → Bool) (ν : J → V → ℕ) : Ready (allowable tor) ν := by
  constructor
  · intro f u i e h v
    rcases e v with t|t
    · exact Or.inl t
    right
    by_cases b : v=i
    · subst v
      split at t <;> split <;> omega
    rw [set_else b]
    exact t
  intro f u i j e h v
  rcases e v with t|t
  · exact Or.inl t
  right
  rw [shove]
  by_cases b : v=i
  · subst v
    split at t <;> split <;> omega
  rw [set_else b]
  omega
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
theorem tap_exists (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (h : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) :
    ∃ T : Op ℂ_[p] (Key E), ‖T‖ ≤ A*base D^load C.r w ∧
      ∀ x v, (C.space D).get (T x) v =
        a v * read ((C.space D).get x) (g v) (shove v.pos w) := by
  have b := base_pos D
  apply field_move (C.space D) (C.space D) g (fun v => shove v.pos w) (by positivity)
  intro v y _ l
  rw [Chart.norm_space,Chart.norm_space,degree,degree,l,mul_left_comm,← pow_add]
  exact mul_le_mul (e v) (pow_le_pow_right₀ (base_large D).le (shove_bound _ _ _))
    (by positivity) h
def tap (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (h : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) := (tap_exists C D g w h e).choose
theorem tap_get (g : Key E → V → Bool) (w : V → ℕ) {a : Key E → ℂ_[p]} {A : ℝ}
    (h : 0 ≤ A) (e : ∀ v, ‖a v‖ ≤ A) (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (tap C D g w h e x) v =
      a v * read ((C.space D).get x) (g v) (shove v.pos w) :=
  (tap_exists C D g w h e).choose_spec.2 x v
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
def raised (v : Key E) := setAt i true v.face
def vertical := tap C D (raised i) (fun _ => 0) (a:=fun v => (v.pos i : ℂ_[p]))
  zero_le_one (fun _ => IsUltrametricDist.norm_intCast_le_one _ _)
def toe (j : J) := tap C D (raised i) (ν j) (a:=fun _ => D.pi*(ν j i:ℂ_[p]))
  (norm_nonneg _) (fun _ => le_refl _)
def fullOp := vertical C D i + ∑ j, toe C D i j
variable (x : Box ℂ_[p] (Key E)) (v : Key E)
theorem vertical_get :
    (C.space D).get (vertical C D i x) v =
      (v.pos i : ℂ_[p])*read ((C.space D).get x) (raised i v) v.pos := by
  have h : shove v.pos (fun _ => 0)=v.pos := by funext j;simp [shove]
  rw [vertical,tap_get,h]
theorem toe_get (j : J) :
    (C.space D).get (toe C D i j x) v =
      leg ν i D.pi j (read ((C.space D).get x) (raised i v)) v.pos := by
  rw [toe,tap_get]
  rfl
theorem full_get :
    (C.space D).get (fullOp C D i x) v =
      direct ν i D.pi (read ((C.space D).get x) (raised i v)) v.pos := by
  have r : (C.space D).get ((∑ j, toe C D i j) x) v =
      ∑ j, (C.space D).get (toe C D i j x) v := by
    change (C.space D).read v _ = ∑ j, (C.space D).read v _
    rw [sum_apply,map_sum]
  rw [fullOp,add_apply,Weight.get_add,vertical_get,r,direct]
  simp only [toe_get]
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable {K : Type} [NontriviallyNormedField K]
def sectionOp (K : Type) [NontriviallyNormedField K] (E : Region V) (b : (V → Bool) → Prop) :
    Op K (Key E) := by
  classical
  exact (exists_pull (Equiv.refl (Key E)) (c:=fun v => if b v.face then (1:K) else 0)
    (fun v => by split <;> simp)).choose
open Classical in
theorem section_get (b : (V → Bool) → Prop) (x : Box K (Key E)) (v : Key E) :
    sectionOp K E b x v = if b v.face then x v else 0 := by
  have r : Pull (sectionOp K E b) (Equiv.refl _)
      (fun v => if b v.face then (1:K) else 0) := by
    unfold sectionOp
    exact (exists_pull (Equiv.refl (Key E)) (c:=fun v => if b v.face then (1:K) else 0)
      (fun _ => by split <;> simp)).choose_spec
  rw [r,Equiv.refl_apply,ite_mul,one_mul,zero_mul]
open Classical in
theorem section_read (b : (V → Bool) → Prop) (x : Box K (Key E)) (v : Key E)
    (U : Weight K (Key E)) :
    U.get (sectionOp K E b x) v = if b v.face then U.get x v else 0 := by
  rw [Weight.get,section_get,mul_ite,mul_zero,Weight.get]
variable [DecidableEq V]
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
def diff := sectionOp ℂ_[p] E (fun f => f i=false) * fullOp C D i
theorem diff_get (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (diff C D i x) v =
      if v.face i then 0 else direct ν i D.pi (read ((C.space D).get x) (raised i v)) v.pos := by
  rw [diff,mul_apply_eq_comp,section_read,full_get]
  cases e : v.face i <;> simp
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
variable (ν : J → V → ℕ) (i j : V) (c : K) (F : (V → ℤ) → K) (u : V → ℤ)
def mixed (a : J) := c*(ν a i:K)*(ν a j:K)*F (shove u (ν a))
theorem expand_direct :
    direct ν i c (direct ν j c F) u =
      (u i:K)*(u j:K)*F u+
      ((u i:K)*(∑ a, leg ν j c a F u)+(u j:K)*(∑ a, leg ν i c a F u))+
      (∑ a, mixed ν i j c F u a)+
      ∑ a, ∑ b, leg ν i c a (leg ν j c b F) u := by
  have t (a) : leg ν i c a (direct ν j c F) u =
      (u j:K)*leg ν i c a F u+mixed ν i j c F u a+
      ∑ b, leg ν i c a (leg ν j c b F) u := by
    simp only [leg,mixed,direct,shove,Int.cast_add,Int.cast_natCast,← Finset.mul_sum]
    ring
  rw [direct,direct]
  simp only [t,sum_add_distrib,← Finset.mul_sum]
  ring
theorem mixed_swap :
    direct ν i c (direct ν j c F) u=direct ν j c (direct ν i c F) u := by
  rw [expand_direct,expand_direct,mul_comm (u i:K) (u j:K), add_comm ((u i:K)*∑ a, leg ν j c a F u)]
  congr 1
  · congr 1
    exact sum_congr rfl fun _ _ => by unfold mixed;ring
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have e : shove (shove u (ν b)) (ν a) = shove (shove u (ν a)) (ν b) := by
    funext v
    simp only [shove]
    ring
  rw [leg,leg,leg,leg,e]
  ring
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
omit [Fintype V] in
theorem change_direct {K : Type} [NontriviallyNormedField K] (s : Ready E ν)
    (c : K) (x : Key E → K) (v : Key E) (G : (V → ℤ) → K)
    (e : ∀ y (h : E (raised i v) y), x ⟨raised i v,y,h⟩=G y) :
    direct ν i c (read x (raised i v)) v.pos = direct ν i c G v.pos := by
  rw [direct,direct]
  congr 1
  · by_cases b : v.pos i=0
    · rw [b,Int.cast_zero,zero_mul,zero_mul]
    rw [read_valid (f:=raised i v) x (s.keep i v.valid b)]
    exact congrArg (_*·) (e _ _)
  apply sum_congr rfl
  intro a _
  by_cases b : ν a i=0
  · rw [leg,leg,b,Nat.cast_zero,mul_zero,zero_mul,zero_mul]
  rw [leg,leg,read_valid (f:=raised i v) x (s.grow i a v.valid b)]
  exact congrArg (_*·) (e _ _)
theorem diff_change (s : Ready E ν) (x : Box ℂ_[p] (Key E)) (v : Key E)
    (G : (V → ℤ) → ℂ_[p]) (e : ∀ y (h : E (raised i v) y),
      (C.space D).get x ⟨raised i v,y,h⟩=G y) :
    (C.space D).get (diff C D i x) v =
      if v.face i then 0 else direct ν i D.pi G v.pos := by
  rw [diff_get,change_direct i s D.pi _ v G e]
theorem twice (s : Ready E ν) (j : V) (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (diff C D i (diff C D j x)) v =
      if v.face i then 0 else if raised i v j then 0 else direct ν i D.pi
        (direct ν j D.pi (read ((C.space D).get x) (setAt j true (raised i v)))) v.pos := by
  by_cases e : raised i v j=true
  · rw [diff_change C D i s _ _ (fun _ => 0) (by
      intro y b
      rw [diff_get,ite_eq_left e]),ite_eq_left e]
    simp [direct,leg]
  rw [ite_eq_right e]
  apply diff_change _ _ _ s
  intro y _
  rw [diff_get,ite_eq_right e]
  rfl
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
theorem diff_swap (s : Ready E ν) (j : V) :
    Commute (diff C D i) (diff C D j) := by
  by_cases b : i=j
  · rw [b]
  apply op_ext
  intro x v
  apply mul_left_cancel₀ ((C.space D).nz v)
  change (C.space D).get _ v=(C.space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,twice C D i s,twice C D j s]
  simp only [raised,set_else b,set_else (Ne.symm b),set_swap b]
  cases v.face i <;> cases v.face j <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  exact mixed_swap _ _ _ _ _ _
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
variable (ν : J → V → ℕ) [hp : Fact p.Prime] (D : Scale p) (i : V)
variable (u : V → ℤ) (F : (V → ℤ) → ℂ_[p])
def walk (a : J → ℕ) := piece D a*scan ν hp.out.pos a u F
variable [DecidableEq J]
def due (r : ℕ) (j : J) (a : J → ℕ) :=
  D.pi*(ν j i:ℂ_[p])*prior D j r a *scan ν hp.out.pos a u F
theorem balance (a : J → ℕ) :
    (u i:ℂ_[p])*walk ν D u F a + (∑ j, due ν D i u F 1 j a) +
      (p:ℂ_[p])*(∑ j, walk ν D u (leg ν i D.pi j F) a) =
    (p:ℂ_[p])*walk ν D u (direct ν i D.pi F) a +
      (p:ℂ_[p])*(∑ j, due ν D i u F p j a) := by
  unfold walk due
  rw [mul_left_comm (p:ℂ_[p]) (piece D a),scan_direct,
    ← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum]
  have h := deriv_move ν D i a
  simp only [mul_assoc (p:ℂ_[p]),← Finset.mul_sum] at h
  linear_combination -scan ν hp.out.pos a u F * h
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V K : Type} [Fintype J] [NontriviallyNormedField K]
    {E : Region V} {ν : J → V → ℕ} {f : V → Bool} {u : V → ℤ}
variable (ν : J → V → ℕ) [hp : Fact p.Prime] (D : Scale p) (i : V)
variable (u : V → ℤ) (F : (V → ℤ) → ℂ_[p])
variable [DecidableEq J] (j : J)
theorem due_sum (r : ℕ) {z : ℂ_[p]}
    (t : HasSum (fun a => D.pi*(ν j i:ℂ_[p])*piece D a*
      scan ν hp.out.pos (up j r a) u F) z) :
    HasSum (due ν D i u F r j) z := by
  convert bump_sum j r t using 1
  funext a
  rw [due,prior]
  split
  next h => rw [up_down j r h]
  rw [mul_zero,zero_mul]
theorem due_one {z : ℂ_[p]}
    (t : HasSum (fun a => D.pi*(ν j i:ℂ_[p])*walk ν D (shove u (ν j)) F a) z) :
    HasSum (due ν D i u F 1 j) z := by
  apply due_sum
  simpa only [walk,addShift,mul_assoc] using t
theorem due_p {z : ℂ_[p]} (t : HasSum (walk ν D u (leg ν i D.pi j F)) z) :
    HasSum (due ν D i u F p j) z := by
  apply due_sum
  convert t using 1
  funext a
  rw [walk,scan_leg]
  ring
omit [DecidableEq J] in
theorem combine_walk {G : (V → ℤ) → ℂ_[p]} {z : ℂ_[p]}
    (a : HasSum (fun r => (u i:ℂ_[p])*walk ν D u F r) ((u i:ℂ_[p])*G u))
    (b : ∀ l, HasSum (fun r => D.pi*(ν l i:ℂ_[p])*walk ν D (shove u (ν l)) F r)
      (leg ν i D.pi l G u))
    (c : ∀ l, Summable (walk ν D u (leg ν i D.pi l F)))
    (e : HasSum (walk ν D u (direct ν i D.pi F)) z) :
    direct ν i D.pi G u=(p:ℂ_[p])*z := by
  classical
  let t := fun l => ∑' r, walk ν D u (leg ν i D.pi l F) r
  have l := (a.add (hasSum_sum (s:=univ) fun j _ => due_one ν D i u F j (b j))).add
    ((hasSum_sum (s:=univ) fun j _ => (c j).hasSum).mul_left (p:ℂ_[p]))
  have r := (e.mul_left (p:ℂ_[p])).add
    ((hasSum_sum (s:=univ) fun j _ => due_p ν D i u F j (c j).hasSum).mul_left (p:ℂ_[p]))
  exact add_right_cancel (b:=(p:ℂ_[p])*∑ j, t j)
    (l.unique (by convert r using 1;exact funext (balance ν D i u F)))
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable {f : V → Bool} {u : V → ℤ}
    (x : Box ℂ_[p] (Key E))
theorem walk_sum (e : E f u) (F : (V → ℤ) → ℂ_[p])
    (b : ∀ y (t : E f y), F y=(C.space D).get x ⟨f,y,t⟩) :
    HasSum (walk ν D u F) ((C.space D).get ((C.packet D).total x) ⟨f,u,e⟩) := by
  convert has_read C D x ⟨f,u,e⟩ using 1
  funext a
  rw [walk,← scan_pick (E:=E) hp.out.pos C.step]
  change piece D a*scan ν hp.out.pos a u F=piece D a*scan ν hp.out.pos a u (read ((C.space D).get x) f)
  apply congrArg (piece D a * ·)
  by_cases t : ∃ v, Step ν p a u v
  · obtain ⟨v,h⟩ := t
    rw [scan_hit _ h,scan_hit _ h,read_valid _ (C.step e h)]
    exact b v _
  rw [scan_nil _ t,scan_nil _ t]
theorem walk_weight (c : ℂ_[p]) (e : c ≠ 0 → E f u) :
    HasSum (fun a => c*walk ν D u (read ((C.space D).get x) f) a)
      (c * read ((C.space D).get ((C.packet D).total x)) f u) := by
  by_cases t : c=0
  · simp only [t,zero_mul]
    exact hasSum_zero
  rw [read_valid _ (e t)]
  exact (walk_sum C D x (e t) _ (fun _ h => read_valid _ h)).mul_left _
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
variable (s : Ready E ν) (x : Box ℂ_[p] (Key E)) (v : Key E)
theorem leg_sum (j : J) :
    Summable (walk ν D v.pos (leg ν i D.pi j (read ((C.space D).get x) (raised i v)))) := by
  exact (walk_sum C D (toe C D i j x) v.valid _
    (fun y hy => (toe_get C D i x ⟨v.face,y,hy⟩ j).symm)).summable
include s in
theorem full_link :
    (C.space D).get (fullOp C D i ((C.packet D).total x)) v =
    (p:ℂ_[p])*(C.space D).get ((C.packet D).total (fullOp C D i x)) v := by
  rw [full_get]
  apply combine_walk ν D i v.pos (read ((C.space D).get x) (raised i v))
  · exact walk_weight C D x _ (fun a =>
      s.keep i v.valid fun e => a (by rw [e,Int.cast_zero]))
  · intro j
    exact walk_weight C D x _ fun a =>
      s.grow i j v.valid fun e => a (by rw [e,Nat.cast_zero,mul_zero])
  · exact leg_sum C D i x v
  exact walk_sum C D (fullOp C D i x) v.valid _
    (fun y hy => (full_get C D i x ⟨v.face,y,hy⟩).symm)
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
theorem pull_total {T : Op ℂ_[p] (Key E)} {c : (V → Bool) → ℂ_[p]}
    (e : Pull T (Equiv.refl _) (fun x => c x.face)) :
    Commute T (C.packet D).total := by
  let f := C.packet D
  have t (a) := ((f.spec a).1.comm e
    (fun i j h => congrArg c (((C.first D a i j).mp h).1)))
  exact Commute.tsum_right (f:=f.part) T t
open Classical in
omit [Fintype V] in
theorem section_pull (K : Type) [NontriviallyNormedField K] (E : Region V)
    (b : (V → Bool) → Prop) :
    Pull (sectionOp K E b) (Equiv.refl _) (fun x => if b x.face then (1:K) else 0) := by
  intro x i
  rw [section_get,Equiv.refl_apply,ite_mul,one_mul,zero_mul]
theorem section_total (b : (V → Bool) → Prop) :
    Commute (sectionOp ℂ_[p] E b) (C.packet D).total := by
  classical
  exact pull_total C D (c:=fun f => if b f then 1 else 0) (section_pull _ _ _)
theorem section_frob (b : (V → Bool) → Prop) :
    Commute (sectionOp ℂ_[p] E b) (C.frob D) := by
  have y : Commute (sectionOp ℂ_[p] E b) (adjust p E) := by
    apply op_ext
    intro x i
    rw [mul_apply_eq_comp,mul_apply_eq_comp,section_get,adjusted,adjusted,Equiv.refl_apply,
      section_get,mul_ite,mul_zero]
  exact y.mul_right (section_total C D _)
theorem read_adjust (x : Box ℂ_[p] (Key E)) (f : V → Bool) (u : V → ℤ) :
    read ((C.space D).get (adjust p E x)) f u =
      toll ℂ_[p] p f * read ((C.space D).get x) f u := by
  unfold read
  split
  · exact adjusted.read (C.space D) (fun _ => rfl) _ _
  rw [mul_zero]
end R47
end
end

section
noncomputable section
namespace R47
open R44 R45 R46 R40.PAdic Finset Filter Topology
variable {p : ℕ} {J V : Type} [DecidableEq V] {E : Region V} {ν : J → V → ℕ}
variable [Fintype J] [Fintype V] [hp : Fact p.Prime]
    (C : Chart p E ν) (D : Scale p) (i : V)
theorem toll_raised (v : Key E) (t : v.face i=false) :
    toll ℂ_[p] p v.face=(p:ℂ_[p])*toll ℂ_[p] p (raised i v) := by
  rw [toll,toll,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _
    (show i ∈ (univ : Finset V) from mem_univ i)]
  simp only [t,raised,set_self,Bool.false_eq_true,ite_false,ite_true,one_mul]
  apply congrArg (_*·)
  exact prod_congr rfl fun j hj => by simp only [set_else (mem_erase.mp hj).1]
theorem full_adjust (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get (fullOp C D i (adjust p E x)) v =
      toll ℂ_[p] p (raised i v)*(C.space D).get (fullOp C D i x) v := by
  rw [full_get,full_get,direct,direct,mul_add,Finset.mul_sum]
  congr 1
  · rw [read_adjust,mul_left_comm]
  apply sum_congr rfl
  intro j _
  rw [leg,leg,read_adjust,mul_left_comm]
theorem diff_total (x : Box ℂ_[p] (Key E)) (v : Key E) :
    (C.space D).get ((C.packet D).total (diff C D i x)) v =
      if v.face i then 0 else (C.space D).get ((C.packet D).total (fullOp C D i x)) v := by
  rw [diff,mul_apply_eq_comp,← mul_apply_eq_comp,← (section_total C D _).eq,
    mul_apply_eq_comp,section_read]
  cases v.face i <;> simp
theorem diff_link (s : Ready E ν) : Commute (diff C D i) (C.frob D) := by
  apply op_ext
  intro x v
  apply mul_left_cancel₀ ((C.space D).nz v)
  change (C.space D).get _ v = (C.space D).get _ v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Chart.frob,mul_apply_eq_comp,mul_apply_eq_comp,
    adjusted.read _ (fun _ => rfl),Equiv.refl_apply,diff_total]
  conv_lhs => rw [diff,mul_apply_eq_comp,section_read,full_adjust,full_link C D i s]
  cases b : v.face i
  · simp only [toll_raised i v b,Bool.false_eq_true,ite_true,ite_false]
    ring
  simp
end R47
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
abbrev Extra (k : ℕ) := Blocks k ⊕ (Fin k × Axis) ⊕ Unit
abbrev Columns (k : ℕ) (T : Type) := Fin (k+1) → Seed → T
def merge {T : Type} (o : T) (x : Columns k T) : Term k → T
  | .inl (i,j) => x i j
  | .inr _ => o
theorem merge_inj {T : Type} (o : T) : Function.Injective (merge (k:=k) o) := by
  intro x y h
  funext i j
  exact congrFun h (.inl (i,j))
open Classical in
theorem merge_sum {A : Type} [AddCommMonoid A]
    {T : Type} [Fintype T] (o : T) (f : (Term k → T) → A)
    (h : ∀ x : Term k → T, (∃ j : Extra k, x (.inr j) ≠ o) → f x=0) :
    ∑ x : Term k → T, f x=∑ x : Columns k T, f (merge o x) := by
  classical
  rw [← sum_image (merge_inj o).injOn]
  symm
  apply sum_subset (subset_univ _)
  intro x _ hx
  apply h
  by_contra! m
  refine hx (mem_image.mpr ⟨fun i j => x (.inl (i,j)),mem_univ _,?_⟩)
  funext j
  cases j with
  | inl => rfl
  | inr j => exact (m j).symm
theorem inside_eq (i j : Fin (k+1)) (v : Axis) (a : Seed) :
    amp (.inl (i,a)) (inside j v) = if i=j then home a v else 0 := by
  rw [amp]
  split
  next h =>
    subst j
    apply spread_at
    intro u r e
    simpa [inside] using e
  next h =>
    apply spread_off
    intro b
    simp [inside,Ne.symm h]
theorem free_none (a : Fin (k+1) × Seed) : amp (.inl a) none=0 := by
  rw [amp]
  exact spread_off _ _ (by simp [inside])
theorem extra_pos (j : Extra k) : 0 < amp (.inr j) none := by
  rcases j with v|(⟨i,w⟩|_)
  · simp [amp,atom]
  · simp [amp,tie,atom,inside]
  simp [amp,atom]
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
theorem none_move (a : Columns k ℕ) : move amp (merge 0 a) none=0 := by
  rw [move,Fintype.sum_sum_type]
  simp only [free_none,merge,zero_mul,mul_zero,sum_const_zero,add_zero]
theorem inside_move (a : Columns k ℕ) (i : Fin (k+1)) (v : Axis) :
    move amp (merge 0 a) (inside i v)=move home (a i) v := by
  rw [move,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [merge,inside_eq,ite_mul,zero_mul,mul_zero,sum_const_zero,add_zero]
  rw [sum_eq_single i]
  · simp [move]
  · intro j _ e
    simp [e]
  simp
theorem extra_move (a : Term k → ℕ) (u : ∃ j : Extra k, a (.inr j) ≠ 0) :
    0 < move amp a none := by
  obtain ⟨j,hj⟩ := u
  exact lt_of_lt_of_le (Nat.mul_pos (extra_pos j) (Nat.pos_of_ne_zero hj))
    (single_le_sum (f:=fun t => amp t none * a t) (fun _ _ => Nat.zero_le _) (mem_univ _))
theorem piece_merge [Fact p.Prime] (D : Scale p) (a : Columns k ℕ) :
    piece D (merge 0 a)=∏ i, piece D (a i) := by
  rw [piece,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp [merge,digit_zero,piece]
theorem expand_merge (o : Fin d) (h : o.val=0) (a : Columns k (Fin d)) :
    expand (merge o a)=merge 0 (fun i => expand (a i)) := by
  funext j
  cases j
  · rfl
  exact h
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
def frontier (x : BigKey k) := x.pos none=0 ∧ x.face none=true
open Classical in
def sheet {K : Type} [CommMonoidWithZero K] (f : Small → K) (x : BigKey k) :=
  if frontier x then ∏ i, f (panel x i) else 0
theorem sheet_at {K : Type} [CommMonoidWithZero K] (f : Small → K) {x : BigKey k}
    (h : frontier x) : sheet f x = ∏ i, f (panel x i) := by
  rw [sheet,ite_eq_left h]
theorem sheet_off {K : Type} [CommMonoidWithZero K] (f : Small → K) {x : BigKey k}
    (h : ¬frontier x) : sheet f x = 0 := by rw [sheet,ite_eq_right h]
abbrev wide (k : ℕ) := allowable (@torus _ k)
variable {x y : BigKey k} {a : Term k → ℕ} {hp : 0 < p}
theorem hits_sheet (e : 0≤x.pos none)
    (s : (jump (wide k) amp hp a).hit x y) (b : frontier y) :
    frontier x ∧ move amp a none=0 := by
  have h := s.2 none
  rw [b.1,mul_zero] at h
  exact ⟨⟨by omega,(congrFun s.1 none).trans b.2⟩,by omega⟩
theorem hits_inside {a : Columns k ℕ}
    (s : (jump (wide k) amp hp (merge 0 a)).hit x y) (i : Fin (k+1)) :
    (jump flat home hp (a i)).hit (panel x i) (panel y i) := by
  refine ⟨funext fun v => congrFun s.1 (inside i v),fun v => ?_⟩
  have h := s.2 (inside i v)
  rw [inside_move] at h
  exact h
theorem hits_bind {a : Columns k ℕ} (b : frontier x)
    {g : Fin (k+1) → Small} (s : ∀ i, (jump flat home hp (a i)).hit (panel x i) (g i)) :
    (jump (wide k) amp hp (merge 0 a)).hit x (bind true 0 g) := by
  constructor
  · funext v
    rcases v with _|⟨i,v⟩
    · exact b.2
    exact congrFun (s i).1 v
  rintro (_|⟨i,v⟩)
  · rw [none_move,b.1]
    change (0:ℤ)+↑(0:ℕ)=↑p*(0:ℤ)
    simp
  change x.pos (inside i v)+↑(move amp (merge 0 a) (inside i v))=(p:ℤ)*(g i).pos v
  rw [inside_move]
  exact (s i).2 v
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable [hp : Fact p.Prime] (h : 1344 ≤ p) (D : Scale p)
    (f : Box ℂ_[p] Small)
theorem sheet_size (x : BigKey k) :
    ‖sheet (((plain h).space D).get f) x‖ ≤ ‖((machine k h).space D).val x‖*‖f‖^(k+1) := by
  by_cases e : frontier x
  · rw [sheet_at _ e,norm_prod]
    apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i (_ : i ∈ (univ : Finset (Fin (k+1)))) =>
      ((plain h).space D).size f (panel x i))).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [Chart.norm_space,prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (base_large D).le (panel_weight x)
  rw [sheet_off _ e,norm_zero]
  positivity
def embed (k : ℕ) := ((machine k h).space D).build
  (sheet (((plain h).space D).get f)) (sheet_size h D f)
theorem embed_get (k : ℕ) :
    ((machine k h).space D).get (embed h D f k) = sheet (((plain h).space D).get f) :=
  Weight.build_get _ _ _
theorem sheet_smul {K : Type} [NormedField K] (g : Small → K) (c : K) (x : BigKey k) :
    sheet (fun i => c*g i) x=c^(k+1)*sheet g x := by
  by_cases e : frontier x
  · rw [sheet_at _ e,sheet_at _ e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [sheet_off _ e,sheet_off _ e,mul_zero]
end R46
end
end

section
noncomputable section
namespace R46
open R44 R45 R40.PAdic Finset Filter Topology
variable {p k d : ℕ}
variable {K : Type} [NontriviallyNormedField K] (hp : 0 < p)
    (f : Small → K) {x : BigKey k}
theorem sheet_else (e : 0≤x.pos none) (u : ¬frontier x) (a : Term k → ℕ) :
    pick (wide k) amp hp a (sheet f) x=0 := by
  apply Slot.zero_if
  exact fun _ s => sheet_off f fun b => u (hits_sheet e s b).1
theorem sheet_extra (e : 0≤x.pos none) (a : Term k → ℕ)
    (u : ∃ j : Extra k, a (.inr j) ≠ 0) :
    pick (wide k) amp hp a (sheet f) x=0 := by
  apply Slot.zero_if
  exact fun _ s => sheet_off f fun b => (extra_move a u).ne' (hits_sheet e s b).2
theorem sheet_pick (b : frontier x) (a : Columns k ℕ) :
    pick (wide k) amp hp (merge 0 a) (sheet f) x=
      ∏ i, pick flat home hp (a i) f (panel x i) := by
  classical
  by_cases e : ∀ i, ∃ y, (jump flat home hp (a i)).hit (panel x i) y
  · choose g s using e
    rw [pick,Slot.get _ (hits_bind b s),sheet_at _ (show frontier (bind true 0 g) from ⟨rfl,rfl⟩)]
    apply prod_congr rfl
    intro i _
    rw [panel_bind,pick,Slot.get _ (s i)]
  push Not at e
  obtain ⟨i,c⟩ := e
  have n : ¬∃ y, (jump (wide k) amp hp (merge 0 a)).hit x y :=
    fun ⟨_,s⟩ => c _ (hits_inside s i)
  rw [pick,Slot.off _ n]
  symm
  exact prod_eq_zero (mem_univ i) (Slot.off _ (not_exists.mpr c) _)
end R46
end
end
end

-- RedCurve. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/A01.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
variable [YoungWuDegree]
noncomputable section
namespace R28Linear
variable {I R : Type} [Field I] [Field R]
def ywTenth [DecidableEq I] (D : Grid I) (ν : I → R) (a b : I) :=
  if delta a b = 0 then 0 else symTrace (curveTrace D ν a b) (weight D R) ywDegree

variable [DecidableEq I]
theorem ywTenthTwist (D : Grid I) {ν : I → R} (quad : Quadratic ν) {c : I} (hc : c ≠ 0)
    (a b : I) : ywTenth D ν (c^2*a) (c^3*b) = ywTenth D ν a b := by
  unfold ywTenth
  simp only [twistDelta hc, quadraticTwist D quad hc]
  rw [(traceTwist (curveTrace D ν a b) (weight D R) (ν c) (quad.unit c hc) ywHalf).1]
theorem ywTenthZero (D : Grid I) (ν : I → R) : ywTenth D ν 0 0 = 0 := by
  unfold ywTenth
  rw [ite_eq_left (show delta (0:I) 0 = 0 by unfold delta; grind)]
theorem ywModelSum (D : Grid I) {ν : I → R} (quad : Quadratic ν) :
    sigma D.points (fun a => sigma D.points (fun b => ywTenth D ν a b)) =
      mass (nz D) R * sigma D.points (fun x => ywTenth D ν x x) +
      sigma (nz D) (fun x => ywTenth D ν x 0 + ywTenth D ν 0 x) :=
  diagonalSum D _ (ywTenthZero D ν) (fun _ hc x => ywTenthTwist D quad hc x x)
end R28Linear
namespace R28Linear
variable {I R A : Type} [Field I] [Field R] [Field A] [DecidableEq I] [LinearOrder R]

namespace StarModel
variable (M : StarModel A R)
def ywDiagonalCurve (D : Grid I) (ν : I → R) (x : I) := M.emb (ywTenth D ν x x)
def ywTraceFormula (D : Grid I) (ν : I → R) (a b : A) : Prop :=
  M.emb (sigma D.points (fun x => sigma D.points (fun y => ywTenth D ν x y))) =
    mass (nz D) A * (0 - 1 - a - b)
def ywAxis (D : Grid I) (ν : I → R) (x : I) := M.emb (0 - 1 - ywTenth D ν x 0 - ywTenth D ν 0 x)
theorem ywAxisMean (D : Grid I) {ν : I → R} (quad : Quadratic ν) {a b : A}
    (tr : M.ywTraceFormula D ν a b) :
    mass (nz D) A * (sigma D.points (M.ywDiagonalCurve D ν) + a + b) =
      sigma (nz D) (M.ywAxis D ν) := by
  unfold ywTraceFormula at tr
  have e : M.emb (mass (nz D) R) = mass (nz D) A := by simp only [mass, M.embSigma, M.emb1]
  rw [ywModelSum D quad, M.embAdd, M.embMul, e, M.embSigma, M.embSigma] at tr
  simp only [M.embAdd, sAdd] at tr
  unfold ywDiagonalCurve ywAxis
  simp only [M.embSub, M.emb0, M.emb1, sSub, sZero]
  unfold mass at *
  grind
variable [IsStrictOrderedRing R]

theorem ywCopies (n : ℕ) : (copies n : R) = (n : R) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,ih,Nat.cast_succ]

theorem ywTenthSmall (D : Grid I) {ν : I → R} (ht : Hasse D ν) (a b : I) :
    Within (ywTenth D ν a b) ((2*(ywHalf:R)+1) * (weight D R)^ywHalf) := by
  unfold ywTenth
  split
  next =>
    have hn : 0 ≤ weight D R := weightPos D
    have h : 0 ≤ (2*(ywHalf:R)+1)*(weight D R)^ywHalf := by positivity
    exact ⟨sub_nonpos.mpr h,h⟩
  next h =>
    have e := evenHasse (weightPos D) (ht a b h) ywHalf
    rw [ywCopies] at e
    exact e

theorem ywAxisSmall (fixed : M.Fixed) (D : Grid I) {ν : I → R} (ht : Hasse D ν) (x : I) :
    M.sq (M.ywAxis D ν x) ≤ ((4*(ywHalf:R)+3) * (weight D R)^ywHalf)^2 := by
  unfold ywAxis
  rw [M.realSquare _ (fixed _)]
  apply withinSq
  have one := one_le_pow₀ (weightAtLeast (R := R) D) (n:=ywHalf)
  obtain ⟨h1,h2⟩ := ywTenthSmall D ht x 0
  obtain ⟨h3,h4⟩ := ywTenthSmall D ht 0 x
  unfold Within
  constructor <;> linarith only [one,h1,h2,h3,h4]

theorem ywDiagonalError (fixed : M.Fixed) (D : Grid I) {ν : I → R} (quad : Quadratic ν)
    (ht : Hasse D ν) {a b : A} (tr : M.ywTraceFormula D ν a b) :
    M.sq (sigma D.points (M.ywDiagonalCurve D ν) + a + b) ≤ (4*(ywHalf:R)+3)^2 * (weight D R)^ywDegree := by
  have hn := (memNZ D 1).mpr (Ne.symm zero_ne_one)
  have h := M.meanBound hn (fun x _ => M.ywAxisSmall fixed D ht x) (M.ywAxisMean D quad tr)
  rw [mul_pow, ← powerProduct (weight D R)] at h
  rw [mul_comm ywHalf 2] at h
  exact h
end StarModel
end R28Linear

namespace R40
open R28Linear R33
variable {I R A : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
variable {M : StarModel A R} {χ : I → A}

theorem ywGauss (D : Grid I) (two : (2:I) ≠ 0) (e : Additive M χ) :
    quadGauss D χ ^ (ywDegree+2) = (sign A (-1:I) * weight D A) ^ ywScale := by
  rw [show ywDegree + 2 = 2 * ywScale by unfold ywDegree ywScale; omega,
      pow_mul, gauss_square D two e]

def ywTrace (D : Grid I) (χ : I → A) (s t z : I) :=
  let a := firstPower D χ s t
  let b := nextPower D χ s t z
  cutoff D χ (delta s t) ^ 2 * symTrace a (detFromTwo a b) ywDegree
theorem ywTrace_eq [DecidableEq I] (D : Grid I) (two : (2:I) ≠ 0)
    (a2 : (2:A) ≠ 0) (e : Additive M χ) {z : I} (hz : z ≠ 0) (ns : ¬sq z) (s t : I) :
    ywTrace D χ s t z = (sign A (-1:I) * weight D A) ^ ywScale * ywTenth D (sign A) s t := by
  dsimp only [ywTrace,cutoff]
  rw [gauss_linear D two e]
  by_cases sep : delta s t = 0
  · rw [ywTenth,ite_eq_left sep,sep,zero_sign]
    grind
  rw [ywTenth,ite_eq_right sep,det_eq D two a2 e hz ns sep,firstPower_eq D two e]
  have u := (signed (R := A) D two).unit (delta s t) sep
  have h : (sign A (delta s t) * quadGauss D χ)^2 = quadGauss D χ ^ 2 := by grind
  rw [h,show quadGauss D χ ^ 2 = (-quadGauss D χ)^2 by grind,scale_trace]
  have even : Even ywDegree := ⟨ywHalf, two_mul ywHalf⟩
  rw [even.neg_pow,neg_sq,← ywGauss D two e, pow_add, mul_comm (_ ^ ywDegree) (_ ^ 2), mul_assoc]

end R40

end
end

-- RedPower. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/G05.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
noncomputable section
namespace R43
open Finset Filter Topology R42
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {f : ℕ → ℤ} {a : ℂ_[p] → ℤ}
variable {x : ℂ} {D : ℝ} {S : Multiset ℂ}

def ywSpec (S : Multiset ℂ) (n : ℕ) := (S.map (· ^ n)).sum / 2

theorem ywSpec_sum (S : Multiset ℂ) (n : ℕ) :
    ywSpec S n = ∑ z ∈ S.toFinset, ((S.count z:ℂ)/2) * z^n := by
  rw [ywSpec, Finset.sum_multiset_map_count, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [nsmul_eq_mul]
  ring

theorem ywGrowth (b : Bound D (fun n => (f n:ℂ) + ywSpec S n)) (d : 0 ≤ D) :
    Growth f := by
  let M := D + ∑ z ∈ S.toFinset, ‖z‖
  have dm : D ≤ M := le_add_of_nonneg_right (by positivity)
  have mz (z : ℂ) (hz : z ∈ S.toFinset) : ‖z‖ ≤ M :=
    (single_le_sum (f:=fun y : ℂ => ‖y‖) (fun _ _ => norm_nonneg _) hz).trans
      (le_add_of_nonneg_left d)
  obtain ⟨C,hC,h⟩ := b
  suffices t : Bound M (fun n => (f n : ℂ)) from t.growth
  refine ⟨C + ∑ z ∈ S.toFinset, ‖(S.count z:ℂ)/2‖,by positivity,?_⟩
  intro n hn
  have t := norm_sub_le ((f n:ℂ) + ywSpec S n) (ywSpec S n)
  rw [add_sub_cancel_right] at t
  rw [add_mul,Finset.sum_mul]
  refine t.trans (add_le_add ((h n hn).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d dm n) hC
  rw [ywSpec_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mz z hz) _)
    (norm_nonneg _)

theorem Presented.ywSign (h : Presented f a)
    (u : Bound D (fun n => (f n:ℂ) + ywSpec S n)) (d : 0 < D)
    (hx : x ∈ S) (b : D < ‖x‖) :
    coord a x < 0 := by
  obtain ⟨s,t,v⟩ := h.complex
  let r := s ∪ S.toFinset
  let c (z : ℂ) := (coord a z : ℂ) + (S.count z:ℂ)/2
  have e : ∀ᶠ n in atTop, (f n:ℂ) + ywSpec S n = powers r c n := by
    filter_upwards [v,eventually_gt_atTop 0] with n hn h0
    rw [hn,ywSpec_sum]
    simp only [powers,c,add_mul,sum_add_distrib]
    congr 1
    · apply sum_subset (show s ⊆ r from subset_union_left)
      intro z _ hz
      by_cases h : z = 0
      · rw [h,zero_pow h0.ne',mul_zero]
      rw [t z hz h,Int.cast_zero,zero_mul]
    apply sum_subset (show S.toFinset ⊆ r from subset_union_right)
    intro z _ hz
    simp [Multiset.count_eq_zero_of_notMem (show z ∉ S by simpa using hz)]
  have j : c x = 0 := force u d e (show x ∈ r by simp [r,hx]) b
  have l : (coord a x:ℂ)*2 + (S.count x:ℂ) = 0 := by
    dsimp only [c] at j
    linear_combination 2 * j
  have z : coord a x * 2 + (S.count x:ℤ) = 0 := by exact_mod_cast l
  have q : 0 < S.count x := Multiset.count_pos.mpr hx
  omega
variable [YoungWuDegree]

theorem ywAmplify {g : ℕ → ℕ → ℤ}
    (b : Bound ((p:ℝ)^(ywDegree+1)) (fun n => (f n:ℂ) + ywSpec S n))
    (w : ∀ k, Bound (Real.sqrt ((p:ℝ)^(ywWidth*k+(ywWidth+2)))) (fun n => (g k n:ℂ)))
    (h : Expands f a) (r : Sends a g) (hx : x ∈ S) : ‖x‖^2 ≤ (p:ℝ)^ywWidth := by
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  have pp := zero_lt_one.trans_le p1
  by_cases m : ‖x‖ ≤ (p:ℝ)^(ywDegree+1)
  · apply (pow_le_pow_left₀ (norm_nonneg _) m 2).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ p1 (by unfold ywWidth; omega)
  have u := present (a:=a) h (ywGrowth b (by positivity))
  have v := lt_of_not_ge m
  have d := u.ywSign b (by positivity) hx v
  refine root_cut (C:=(p:ℝ)^(ywWidth+2)) (by positivity) ?_
  intro n
  obtain ⟨k,hk,c,hc,t⟩ := r n
  have l := present (a:=c) hc (w k).growth
  have z := l.descend (w k) (by positivity) d (norm_pos_iff.mp (lt_trans (by positivity) v)) t
  refine ⟨k,hk,?_⟩
  have y := pow_le_pow_left₀ (by positivity) z 2
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm k,pow_mul,pow_add,pow_mul,
    mul_comm _ ((p:ℝ)^(ywWidth+2))] at y
  exact y

def ywTwistedPrime (p : ℕ) : ℤ := ZMod.χ₄ p * (p:ℤ)

theorem ywTwistedPrime_norm (hp : 3 ≤ p) : ‖(ywTwistedPrime p:ℂ)‖ = (p:ℝ) := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rw [ywTwistedPrime, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ho)]
  simp [norm_mul,norm_pow]

theorem ywShrink (hp : 3 ≤ p) {z : ℂ}
    (h : ‖(ywTwistedPrime p:ℂ)^ywScale*z‖^2 ≤ (p:ℝ)^ywWidth) :
    ‖z‖^2 ≤ (p:ℝ)^(ywDegree+1) := by
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul,norm_pow,ywTwistedPrime_norm hp,mul_pow,← pow_mul,
    show ywWidth=ywScale*2+(ywDegree+1) by unfold ywWidth ywScale ywDegree; omega,pow_add] at h
  exact le_of_mul_le_mul_left h (by positivity)

def ywScaledSpec (p : ℕ) (S : Multiset ℂ) := S.map (fun z => (ywTwistedPrime p:ℂ)^ywScale*z)

theorem ywSpec_scaled (p : ℕ) (S : Multiset ℂ) (n : ℕ) :
    ywSpec (ywScaledSpec p S) n = ((ywTwistedPrime p:ℂ)^ywScale)^n * ywSpec S n := by
  unfold ywSpec ywScaledSpec
  rw [Multiset.map_map, ← mul_div_assoc, ← Multiset.sum_map_mul_left]
  simp [Function.comp_def, mul_pow]

end R43
end
end

-- RedTrace. Generalization to arbitrary positive even degree.
-- Modified from CGandGameEngineLearner/goldbach-proofs 678b40a3141e83178ebcb6e3d2623892d908981c,
-- RedTeamAHeckeProgressionMoments/C01.lean. Apache-2.0.
-- The factor one half remains explicit in the trace identity.
section
variable [YoungWuDegree]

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
    ywTenth (enumField F) (quadReal F) a b =
      if 4*a^3+27*b^2 ≠ 0 then
        (RamanujanPetersson.symTrace ywDegree (traceFrob (shortW a b)) (Fintype.card F) : ℝ)
      else 0 := by
  unfold ywTenth delta
  by_cases hd : 4*a^3+27*b^2 = 0
  · simp [hd]
  rw [ite_eq_right hd, ite_eq_left hd, shortTrace h2 a b hd, fieldSize, ← symReal]
  simp
theorem shortSumReal (h2 : (2:F) ≠ 0) :
    sigma (enumField F).points (fun a =>
      sigma (enumField F).points (fun b => ywTenth (enumField F) (quadReal F) a b)) =
    ((∑ x : F × F with 4*x.1^3+27*x.2^2 ≠ 0,
      RamanujanPetersson.symTrace ywDegree (traceFrob (shortW x.1 x.2)) (Fintype.card F) : ℤ) : ℝ) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, fieldSum]
  simp only [fieldSum, tenthReal h2, Int.cast_sum, Int.cast_ite, Int.cast_zero]
end R28Linear
end
end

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

def ywFormula (S : Multiset ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (ellSum (GaloisField p n) (fun W => RamanujanPetersson.symTrace ywDegree (traceFrob W) (p ^ n)) : ℂ) =
      -(variableChangeCard (p ^ n) : ℂ) * (R43.ywSpec S n + 1)

theorem trueTrace (hp : 5 ≤ p) (n : ℕ) (hn : 0 < n)
    {S : Multiset ℂ} (e : ywFormula p S) :
    standard.ywTraceFormula (enumField (GaloisField p n)) (quadReal (GaloisField p n))
      (R43.ywSpec S n) 0 := by
  obtain ⟨h2,h3⟩ := goodCharacteristic p hp n
  have card : Fintype.card (GaloisField p n) = p^n := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p n hn.ne'
  have hn1 : 1 ≤ p^n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have eq := e n hn
  have cast :
      ellSum (GaloisField p n)
        (fun W => (RamanujanPetersson.symTrace ywDegree (traceFrob W) (p^n) : ℂ)) =
      ((ellSum (GaloisField p n) (fun W =>
        RamanujanPetersson.symTrace ywDegree (traceFrob W) (p^n)) : ℤ) : ℂ) := by
    simp only [ellSum, Int.cast_sum]
  rw [cast, ellSum_eq_shortSum h2 h3
    (fun t => RamanujanPetersson.symTrace ywDegree t (p^n)), card,
    variableChangeCard, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sub hn1, Nat.cast_one] at eq
  unfold StarModel.ywTraceFormula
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

section
noncomputable section
namespace R28Linear
open RamanujanPetersson
variable (p : ℕ) [Fact p.Prime]
def curveWeight (n : ℕ) : GaloisField p n → ℂ :=
  standard.ywDiagonalCurve (enumField (GaloisField p n)) (quadReal (GaloisField p n))
def diagonalTotal (n : ℕ) : ℂ :=
  sigma (enumField (GaloisField p n)).points (curveWeight p n)
end R28Linear
end
end

section
noncomputable section
namespace R41
open R28Linear
variable (p : ℕ) [Fact p.Prime]
def ordinary (n : ℕ) : ℤ :=
  ∑ s : GaloisField p n, if 4*s^3+27*s^2 ≠ 0 then
    RamanujanPetersson.symTrace ywDegree (RamanujanPetersson.traceFrob
      (RamanujanPetersson.shortW s s)) (Fintype.card (GaloisField p n)) else 0
def scaled (n : ℕ) : ℤ := ((R43.ywTwistedPrime p:ℤ)^n)^ywScale * ordinary p n
theorem ordinary_eq (large : 5 ≤ p) (n : ℕ) :
    (ordinary p n : ℂ) = diagonalTotal p n := by
  rw [ordinary,diagonalTotal,fieldSum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  change _ = Complex.ofReal (ywTenth (enumField _) (quadReal _) s s)
  rw [tenthReal (goodCharacteristic p large n).1]
  split <;> simp

end R41
end
end

section
noncomputable section
namespace R43
open R28Linear R41
variable (p : ℕ) [Fact p.Prime]
theorem scaled_error (large : 5 ≤ p) {S : Multiset ℂ} (e : ywFormula p S) :
    Bound ((p:ℝ)^(ywDegree+1))
      (fun n => (scaled p n:ℂ) + ywSpec (ywScaledSpec p S) n) := by
  refine ⟨4*(ywHalf:ℝ)+3,by positivity,?_⟩
  intro n hn
  obtain ⟨h2,h3⟩ := goodCharacteristic p large n
  have h := standard.ywDiagonalError standardFixed _ (trueQuadratic _) (trueHasse h2 h3)
    (trueTrace p large n hn e)
  rw [trueSize p hn] at h
  change Complex.normSq (diagonalTotal p n + ywSpec S n + 0) ≤ _ at h
  rw [add_zero, ← Complex.sq_norm] at h
  have a : ‖diagonalTotal p n + ywSpec S n‖ ≤ (4*(ywHalf:ℝ)+3)*((p:ℝ)^n)^ywHalf := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul, mul_comm ywHalf 2]
    exact h
  dsimp only
  rw [scaled,Int.cast_mul,Int.cast_pow,Int.cast_pow,ordinary_eq p large,ywSpec_scaled,
    pow_right_comm (ywTwistedPrime p:ℂ) n ywScale,← mul_add,norm_mul,norm_pow,norm_pow,
    ywTwistedPrime_norm (by omega : 3 ≤ p)]
  apply (mul_le_mul_of_nonneg_left a (by positivity)).trans
  rw [pow_right_comm (p:ℝ) ywScale n, pow_right_comm (p:ℝ) (ywDegree+1) n,
      show ywDegree+1 = ywScale+ywHalf by unfold ywDegree ywScale; omega,pow_add]
  exact le_of_eq (by ring)
end R43
end
end
end
