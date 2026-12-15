import Conjectures.Erdos.Oai14Nagell.BinTail
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring

namespace NagellCubes

structure C where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

namespace C

theorem ext {v w : C} (hx : v.x = w.x) (hy : v.y = w.y) (hz : v.z = w.z) : v = w := by
  cases v
  cases w
  simp_all

def prod (a b : C) : C :=
  ⟨a.x*b.x - a.y*b.z - a.z*b.y,
    a.x*b.y + a.y*b.x + 3*a.y*b.z + 3*a.z*b.y - a.z*b.z,
    a.x*b.z + a.y*b.y + a.z*b.x + 3*a.z*b.z⟩

instance : Zero C := ⟨⟨0,0,0⟩⟩
instance : One C := ⟨⟨1,0,0⟩⟩
instance : Add C := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Neg C := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
instance : Mul C := ⟨prod⟩
instance : NatCast C := ⟨fun n => ⟨n,0,0⟩⟩
instance : IntCast C := ⟨fun n => ⟨n,0,0⟩⟩

theorem mul_def (a b : C) : a*b = prod a b := rfl
theorem addDef (a b : C) : a+b = ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩ := rfl
theorem negDef (a : C) : -a = ⟨-a.x,-a.y,-a.z⟩ := rfl
theorem one_def : (1 : C) = ⟨1,0,0⟩ := rfl
theorem zero_def : (0 : C) = ⟨0,0,0⟩ := rfl
theorem int_def (n : ℤ) : (n : C) = ⟨n,0,0⟩ := rfl
theorem nat_def (n : ℕ) : (n : C) = ⟨n,0,0⟩ := rfl

instance : CommRing C :=
  { nsmul := nsmulRec
    zsmul := zsmulRec
    natCast_zero := by rfl
    natCast_succ := by intros; apply ext <;> simp [nat_def,addDef,one_def]
    intCast_ofNat := by intros; rfl
    intCast_negSucc := by intros; apply ext <;> simp [nat_def,int_def,negDef] <;> omega
    , add_assoc := by intros; apply ext <;> simp only [addDef] <;> ring
    , add_comm := by intros; apply ext <;> simp only [addDef] <;> ring
    , add_zero := by intros; apply ext <;> simp [addDef,zero_def]
    zero_add := by intros; apply ext <;> simp [addDef,zero_def]
    neg_add_cancel := by intros; apply ext <;> simp [addDef,negDef,zero_def]
    mul_comm := by intros; apply ext <;> simp only [mul_def,prod] <;> ring
    mul_assoc := by intros; apply ext <;> simp only [mul_def,prod] <;> ring
    one_mul := by intros; apply ext <;> simp [mul_def,prod,one_def]
    mul_one := by intros; apply ext <;> simp [mul_def,prod,one_def]
    zero_mul := by intros; apply ext <;> simp [mul_def,prod,zero_def]
    mul_zero := by intros; apply ext <;> simp [mul_def,prod,zero_def]
    left_distrib := by intros; apply ext <;> simp only [mul_def,addDef,prod] <;> ring
    right_distrib := by intros; apply ext <;> simp only [mul_def,addDef,prod] <;> ring }

theorem subDef (a b : C) : a-b = ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩ := by
  rw [sub_eq_add_neg,addDef,negDef]
  simp only [sub_eq_add_neg]

def t : C := ⟨0,1,0⟩
def sig (a : C) : C := ⟨a.x-2*a.y+4*a.z,-a.z,a.y-a.z⟩
def tr (a : C) : ℤ := 3*(a.x+2*a.z)
def norm (a : C) : ℤ :=
  a.x^3 + 6*a.x^2*a.z - 3*a.x*a.y^2 + 3*a.x*a.y*a.z + 9*a.x*a.z^2 -
    a.y^3 + 3*a.y*a.z^2 + a.z^3

theorem sig_add (a b : C) : sig (a+b) = sig a + sig b := by
  apply ext <;> simp only [sig,addDef] <;> ring
theorem sig_mul (a b : C) : sig (a*b) = sig a * sig b := by
  apply ext <;> simp only [sig,mul_def,prod] <;> ring
theorem sig_three (a : C) : sig (sig (sig a)) = a := by
  apply ext <;> simp only [sig] <;> ring
theorem sig_one : sig 1 = 1 := by decide
theorem norm_formula (a : C) : (norm a : C) = a * sig a * sig (sig a) := by
  apply ext <;> simp only [sig,mul_def,prod,norm,int_def] <;> ring
theorem norm_mul (a b : C) : norm (a*b) = norm a * norm b := by
  have h : (norm (a*b) : C) = (norm a : C) * (norm b : C) := by
    simp only [norm_formula,sig_mul]
    ring
  have e := congrArg x h
  simpa only [mul_def,prod,int_def,zero_mul,mul_zero,sub_zero] using e
theorem tr_sq (a : C) :
    tr (a^2) = 3*((a.x+2*a.z)^2+2*(a.y^2-a.y*a.z+a.z^2)) := by
  simp only [tr,pow_two,mul_def,prod]
  ring
theorem sig_cast (n : ℤ) : sig (n : C) = n := by
  apply ext <;> simp only [sig,int_def] <;> ring

end C
end NagellCubes

namespace NagellCubes.C

noncomputable section

def val (u : ℝ) (a : C) : ℝ := a.x + a.y*u + a.z*u^2
def Root (u : ℝ) : Prop := u^3 = 3*u-1

theorem val_mul {u : ℝ} (h : Root u) (a b : C) : val u (a*b) = val u a * val u b := by
  simp only [val,mul_def,prod]
  push_cast
  unfold Root at h
  linear_combination -((a.y:ℝ)*b.z+(a.z:ℝ)*b.y+(a.z:ℝ)*b.z*u) * h

theorem val_sig {u : ℝ} (h : Root u) (a : C) : val u (sig a) = val (u^2-2) a := by
  simp only [val,sig]
  push_cast
  unfold Root at h
  linear_combination -(a.z:ℝ)*u*h

theorem val_one (u : ℝ) : val u 1 = 1 := by simp [val,one_def]
theorem val_int (u : ℝ) (n : ℤ) : val u (n:C) = (n:ℝ) := by simp [val,int_def]
theorem val_add (u : ℝ) (a b : C) : val u (a+b) = val u a + val u b := by
  simp only [val,addDef]
  push_cast
  ring

theorem val_pow_two {u : ℝ} (h : Root u) (a : C) : val u (a^2) = val u a ^ 2 := by
  rw [pow_two, val_mul h, pow_two]

structure Roots where
  i : ℝ
  j : ℝ
  k : ℝ
  ri : Root i
  rj : Root j
  rk : Root k
  ij : i^2 - 2 = j
  jk : j^2 - 2 = k
  ki : k^2 - 2 = i
  bi : -1.880 < i ∧ i < -1.879
  bj : 1.532 < j ∧ j < 1.533
  bk : 0.347 < k ∧ k < 0.348

theorem roots_exist : Nonempty Roots := by
  let f (z : ℝ) := z^3-3*z+1
  have cont : Continuous f := by unfold f; continuity
  obtain ⟨r,hr,hf⟩ := intermediate_value_Icc
    (show (-1.87939:ℝ) ≤ -1.87938 by norm_num) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (-1.87939)) (f (-1.87938)) by
      constructor <;> norm_num [f])
  unfold f at hf
  obtain ⟨l,h⟩ := hr
  have sl := mul_self_le_mul_self (show 0 ≤ -r by linarith) (show -r ≤ 1.87939 by linarith)
  have sh := mul_self_le_mul_self (show (0:ℝ) ≤ 1.87938 by norm_num) (show 1.87938 ≤ -r by linarith)
  refine ⟨⟨r,r^2-2,2-r-r^2,?_,?_,?_,rfl,?_,?_,?_,?_,?_⟩⟩
  · unfold Root; linarith
  · unfold Root; linear_combination (r^3-3*r-1)*hf
  · unfold Root; linear_combination (-r^3-3*r^2+3)*hf
  · linear_combination r*hf
  · linear_combination (r+2)*hf
  all_goals constructor <;> linarith

theorem trace_formula (a : C) : (tr a : C) = a + sig a + sig (sig a) := by
  apply ext <;> simp only [tr,int_def,addDef,sig] <;> ring

theorem roots_tr (r : Roots) (a : C) :
    (tr a : ℝ) = val r.i a + val r.j a + val r.k a := by
  rw [← val_int r.i, trace_formula, val_add, val_add, val_sig r.ri, val_sig r.ri, r.ij,
    val_sig r.rj, r.jk]

theorem roots_norm (r : Roots) (a : C) :
    (norm a : ℝ) = val r.i a * val r.j a * val r.k a := by
  rw [← val_int r.i, norm_formula, val_mul r.ri, val_mul r.ri, val_sig r.ri,
    val_sig r.ri, r.ij, val_sig r.rj, r.jk]

theorem roots_tr_sq (r : Roots) (a : C) :
    (tr (a^2) : ℝ) = val r.i a^2 + val r.j a^2 + val r.k a^2 := by
  rw [roots_tr r, val_pow_two r.ri, val_pow_two r.rj, val_pow_two r.rk]

end
end NagellCubes.C

namespace NagellCubes.C

def wt : C := ⟨9,-1,-3⟩

def atXYZ (u b c : ℤ) : C := ⟨u-2*c,b,c⟩

set_option maxRecDepth 6000 in
theorem pos_table :
    ∀ i : Fin 6, ∀ j k : Fin 13,
    let a := atXYZ ((i.val : ℤ)+1) ((j.val : ℤ)-6) ((k.val : ℤ)-6)
    norm a = 1 → tr (a^2) < tr a ^ 2 →
    tr a ≤ tr (a*wt) → tr a ≤ tr (a*sig wt) →
    tr a ≤ tr (a*sig (sig wt)) → a = 1 := by
  decide +kernel

theorem norm_one (a : C) (ha : norm a = 1) (htr : 0 < tr a)
    (ht : tr a ≤ 18) (ht2 : tr (a^2) < tr a ^ 2)
    (h0 : tr a ≤ tr (a*wt)) (h1 : tr a ≤ tr (a*sig wt))
    (h2 : tr a ≤ tr (a*sig (sig wt))) : a = 1 := by
  let u := a.x + 2*a.z
  have hu : 1 ≤ u ∧ u ≤ 6 := by unfold tr at htr ht; unfold u; omega
  have sq : u^2 ≤ 36 := by nlinarith [hu.1,hu.2]
  have hq : a.y^2 - a.y*a.z + a.z^2 < u^2 := by
    rw [tr_sq] at ht2
    change 3*(u^2 + 2*(a.y^2-a.y*a.z+a.z^2)) < (3*u)^2 at ht2
    nlinarith
  have hy : -6 ≤ a.y ∧ a.y ≤ 6 := by
    have h : a.y^2 < 48 := by nlinarith [sq_nonneg (2*a.z-a.y)]
    constructor <;> nlinarith
  have hz : -6 ≤ a.z ∧ a.z ≤ 6 := by
    have h : a.z^2 < 48 := by nlinarith [sq_nonneg (2*a.y-a.z)]
    constructor <;> nlinarith
  let i : Fin 6 := ⟨(u-1).toNat,by omega⟩
  let j : Fin 13 := ⟨(a.y+6).toNat,by omega⟩
  let k : Fin 13 := ⟨(a.z+6).toNat,by omega⟩
  have he : atXYZ ((i.val : ℤ)+1) ((j.val : ℤ)-6) ((k.val : ℤ)-6) = a := by
    apply ext <;> simp only [atXYZ,i,j,k,u] <;> omega
  have h := pos_table i j k
  dsimp only at h
  rw [he] at h
  exact h ha ht2 h0 h1 h2

def Positive (r : Roots) (a : C) : Prop :=
  0 < val r.i a ∧ 0 < val r.j a ∧ 0 < val r.k a

theorem Positive.trace {r : Roots} {a : C} (ha : Positive r a) : 0 < tr a := by
  have h : (0:ℝ) < tr a := by
    rw [roots_tr r]
    exact add_pos (add_pos ha.1 ha.2.1) ha.2.2
  exact_mod_cast h

theorem Positive.trace_sq {r : Roots} {a : C} (ha : Positive r a) : tr (a^2) < tr a ^ 2 := by
  have h : (tr (a^2) : ℝ) < (tr a : ℝ)^2 := by
    rw [roots_tr_sq r, roots_tr r]
    nlinarith only [mul_pos ha.1 ha.2.1, mul_pos ha.1 ha.2.2, mul_pos ha.2.1 ha.2.2]
  exact_mod_cast h

theorem val_t (r : ℝ) : val r t = r := by simp [val,t]

theorem wt_pos {s : ℝ} (hr : Root s) : 0 < val s wt := by
  have h := val_mul hr wt (t^2)
  rw [show wt*t^2=1 by decide,val_one,val_pow_two hr,val_t] at h
  by_contra! hle
  nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg s)]

theorem wt_est {s : ℝ} (hr : Root s) {c : ℝ} (hc : 1 ≤ c * s^2) : val s wt ≤ c := by
  have h := val_mul hr wt (t^2)
  rw [show wt*t^2=1 by decide,val_one,val_pow_two hr,val_t] at h
  have hh := mul_le_mul_of_nonneg_left hc (wt_pos hr).le
  nlinarith only [hh,congrArg (fun z => c*z) h]

theorem wt_all (r : Roots) :
    val r.i wt ≤ 1/2 ∧ val r.j wt ≤ 1/2 ∧ val r.k wt ≤ 9 := by
  exact ⟨wt_est r.ri (by nlinarith [r.bi.2]),wt_est r.rj (by nlinarith [r.bj.1]),
    wt_est r.rk (by nlinarith [r.bk.1])⟩

theorem pos_trace_bound (r : Roots) (a : C) (ha : Positive r a) (hn : norm a = 1)
    (h0 : tr a ≤ tr (a*wt)) (h1 : tr a ≤ tr (a*sig wt))
    (h2 : tr a ≤ tr (a*sig (sig wt))) : tr a ≤ 18 := by
  have ne : val r.i a * val r.j a * val r.k a = 1 := by rw [← roots_norm,hn]; norm_num
  have alt : val r.i a ≤ 1 ∨ val r.j a ≤ 1 ∨ val r.k a ≤ 1 := by
    by_contra! h
    exact (ne.symm.not_lt (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le h.1 h.2.1.le) h.2.2.le))
  have hi : (tr a : ℝ) ≤ tr (a*wt) := by exact_mod_cast h0
  have hj : (tr a : ℝ) ≤ tr (a*sig wt) := by exact_mod_cast h1
  have hk : (tr a : ℝ) ≤ tr (a*sig (sig wt)) := by exact_mod_cast h2
  simp only [roots_tr r,val_mul r.ri,val_mul r.rj,val_mul r.rk,val_sig r.ri,val_sig r.rj,
    val_sig r.rk,r.ij,r.jk,r.ki] at hi hj hk
  obtain ⟨wi,wj,wk⟩ := wt_all r
  have hb : (tr a : ℝ) ≤ 18 := by
    rw [roots_tr r]
    obtain ⟨ai,aj,ak⟩ := ha
    rcases alt with z|z|z
    · nlinarith only [hk, z, ai, mul_le_mul_of_nonneg_left wk ai.le,
        mul_le_mul_of_nonneg_left wi aj.le, mul_le_mul_of_nonneg_left wj ak.le]
    · nlinarith only [hj, z, aj, mul_le_mul_of_nonneg_left wj ai.le,
        mul_le_mul_of_nonneg_left wk aj.le, mul_le_mul_of_nonneg_left wi ak.le]
    · nlinarith only [hi, z, ak, mul_le_mul_of_nonneg_left wi ai.le,
        mul_le_mul_of_nonneg_left wj aj.le, mul_le_mul_of_nonneg_left wk ak.le]
  exact_mod_cast hb


theorem wt_positive (r : Roots) : Positive r wt :=
  ⟨wt_pos r.ri, wt_pos r.rj, wt_pos r.rk⟩

theorem Positive.sigma {r : Roots} {v : C} (hv : Positive r v) : Positive r (sig v) := by
  unfold Positive
  rw [val_sig r.ri,val_sig r.rj,val_sig r.rk,r.ij,r.jk,r.ki]
  exact ⟨hv.2.1,hv.2.2,hv.1⟩

theorem Positive.mul {r : Roots} {a b : C} (ha : Positive r a) (hb : Positive r b) :
    Positive r (a*b) := by
  unfold Positive
  rw [val_mul r.ri,val_mul r.rj,val_mul r.rk]
  exact ⟨mul_pos ha.1 hb.1,mul_pos ha.2.1 hb.2.1,mul_pos ha.2.2 hb.2.2⟩

theorem positive_square (r : Roots) (a : C) (ha : Positive r a) (hn : norm a = 1) :
    ∃ z : C, z^2 = a := by
  suffices hh : ∀ n : ℕ, ∀ w : C, tr w ≤ (n : ℤ) → Positive r w → norm w = 1 →
      ∃ z : C, z^2 = w by
    exact hh (tr a).toNat a (by omega) ha hn
  intro n
  induction n with
  | zero =>
    intro w ht hw _
    have := hw.trace
    omega
  | succ n ih =>
    intro w ht hw hnw
    have go (b c : C) (hp : Positive r b) (hn' : norm b = 1)
        (hi : b*c^2=1) (lt : tr (w*b) < tr w) : ∃ z : C, z^2 = w := by
      obtain ⟨z,hz⟩ := ih (w*b) (by omega) (hw.mul hp) (by rw [norm_mul,hnw,hn',one_mul])
      exact ⟨z*c,by rw [mul_pow,hz,mul_assoc,hi,mul_one]⟩
    by_cases h0 : tr w ≤ tr (w*wt)
    · by_cases h1 : tr w ≤ tr (w*sig wt)
      · by_cases h2 : tr w ≤ tr (w*sig (sig wt))
        · have hu := pos_trace_bound r w hw hnw h0 h1 h2
          have he := norm_one w hnw hw.trace hu hw.trace_sq h0 h1 h2
          exact ⟨1,by rw [he,one_pow]⟩
        · exact go (sig (sig wt)) (sig (sig t)) (wt_positive r).sigma.sigma
            (by decide) (by decide) (lt_of_not_ge h2)
      · exact go (sig wt) (sig t) (wt_positive r).sigma (by decide) (by decide)
          (lt_of_not_ge h1)
    · exact go wt t (wt_positive r) (by decide) (by decide) (lt_of_not_ge h0)

end NagellCubes.C

namespace NagellCubes

open C

abbrev S := QuadraticAlgebra C t 0

def A : S := ⟨⟨1,1,0⟩,⟨2,-1,-1⟩⟩
def B : S := ⟨⟨5,-1,-2⟩,⟨8,-1,-3⟩⟩
def genA : Sˣ := ⟨A,star A,by decide,by decide⟩
def genB : Sˣ := ⟨B,star B,by decide,by decide⟩

def U (w : S) : C := w.re+t*w.im
def V (w : S) : C := w.re+w.im
def F (w : S) : C := V w * C.sig (C.sig (U w)) - 1
def G (w : S) : C := U w * C.sig (U w) - V w

theorem norm_rel (w : S) : w.norm = w.re^2 - t*w.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem norm_genA : (genA.val).norm = 1 := by decide
theorem norm_genB : (genB.val).norm = 1 := by decide

theorem norm_inv {w : Sˣ} (h : w.val.norm = 1) : (w⁻¹).val.norm = 1 := by
  change w.inv.norm = 1
  have e := congrArg QuadraticAlgebra.norm w.val_inv
  simpa only [map_mul,h,one_mul,map_one] using e

theorem norm_zpow {w : Sˣ} (h : w.val.norm = 1) (n : ℤ) : (w^n).val.norm = 1 := by
  cases n with
  | ofNat m => simp [zpow_natCast,map_pow,h]
  | negSucc m =>
    rw [zpow_negSucc,← inv_pow]
    simp [norm_inv h]

def tiny (w : S) : Prop :=
  w = 1 ∨ w = -1 ∨ w = A ∨ w = -A ∨ w = star A ∨ w = -star A

instance (w : S) : Decidable (tiny w) := by unfold tiny; infer_instance

def point (u b c : ℤ) : C := ⟨u-2*c,b,c⟩
def qform (u b c : ℤ) : ℤ := u^2 + 2*(b^2-b*c+c^2)

theorem ball {u b c : ℤ} (hq : qform u b c ≤ 5) :
    -2 ≤ u ∧ u ≤ 2 ∧ -1 ≤ b ∧ b ≤ 1 ∧ -1 ≤ c ∧ c ≤ 1 := by
  unfold qform at hq
  have hu : u^2 ≤ 5 := by nlinarith [sq_nonneg (b-c),sq_nonneg b,sq_nonneg c]
  have hb : b^2 < 4 := by nlinarith [sq_nonneg (2*c-b),sq_nonneg u]
  have hc : c^2 < 4 := by nlinarith [sq_nonneg (2*b-c),sq_nonneg u]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

set_option maxRecDepth 6000 in
theorem tiny_table :
    ∀ i j : Fin 5, ∀ k l m n : Fin 3,
    let x := point ((i.val:ℤ)-2) ((k.val:ℤ)-1) ((l.val:ℤ)-1)
    let y := point ((j.val:ℤ)-2) ((m.val:ℤ)-1) ((n.val:ℤ)-1)
    C.tr (x^2) ≤ 9 → C.tr (y^2) ≤ 15 →
    (⟨x,y⟩ : S).norm = 1 → tiny ⟨x,y⟩ := by
  decide +kernel

theorem point_of_bound (a : C) (ha : C.tr (a^2) ≤ 15) :
    ∃ (i : Fin 5) (k l : Fin 3),
      point ((i.val:ℤ)-2) ((k.val:ℤ)-1) ((l.val:ℤ)-1) = a := by
  rw [C.tr_sq] at ha
  have h := ball (u:=a.x+2*a.z) (b:=a.y) (c:=a.z) (by unfold qform; omega)
  refine ⟨⟨(a.x+2*a.z+2).toNat,by omega⟩,⟨(a.y+1).toNat,by omega⟩,
    ⟨(a.z+1).toNat,by omega⟩,?_⟩
  apply C.ext <;> simp only [point] <;> omega

theorem tiny_of_bound (w : S) (hn : w.norm = 1) (hx : C.tr (w.re^2) ≤ 9)
    (hy : C.tr (w.im^2) ≤ 15) : tiny w := by
  obtain ⟨i,k,l,h⟩ := point_of_bound w.re (by omega)
  obtain ⟨j,m,n,e⟩ := point_of_bound w.im hy
  have t := tiny_table i j k l m n
  dsimp only at t
  rw [h,e] at t
  exact t hx hy hn

end NagellCubes

namespace NagellCubes

variable {R : Type} [CommRing R]

def factor (R : Type) [CommRing R] (k : ℕ) : R := 4 * 2^k

def Pulse (x : Rˣ) (k : ℕ) (h : R) : Prop :=
  ∃ z : R, (x:R) = 1 + factor R k * (h + 2*z)

theorem factor_succ (k : ℕ) : factor R (k+1) = 2 * factor R k := by
  unfold factor
  ring

theorem Pulse.square {x : Rˣ} {k : ℕ} {h : R} (hx : Pulse x k h) : Pulse (x^2) (k+1) h := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨z + 2^k * (h+2*z)^2,?_⟩
  rw [Units.val_pow_eq_pow_val,hz,factor_succ]
  unfold factor
  ring

theorem Pulse.mul {x y : Rˣ} {k : ℕ} {h g : R} (hx : Pulse x k h) (hy : Pulse y k g) :
    Pulse (x*y) k (h+g) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z+w+2*2^k*(h+2*z)*(g+2*w),?_⟩
  rw [Units.val_mul,hz,hw]
  unfold factor
  ring

def Near (x : Rˣ) (k : R) : Prop :=
  ∃ z : R, (x:R) = 1 + k * z

theorem Near.mul {x y : Rˣ} {k : R} (hx : Near x k) (hy : Near y k) : Near (x*y) k := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  exact ⟨z+w+k*z*w,by rw [Units.val_mul,hz,hw]; ring⟩

theorem Near.inv {x : Rˣ} {k : R} (hx : Near x k) : Near (x⁻¹) k := by
  obtain ⟨z,hz⟩ := hx
  have hh : (x:R)*(x⁻¹:Rˣ).val = 1 := x.val_inv
  rw [hz] at hh
  exact ⟨-z*(x⁻¹:Rˣ).val,by linear_combination hh⟩

theorem Near.pow {x : Rˣ} {k : R} (hx : Near x k) (n : ℕ) : Near (x^n) k := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem Near.zpow {x : Rˣ} {k : R} (hx : Near x k) (n : ℤ) : Near (x^n) k := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact hx.pow m
  | negSucc m => rw [zpow_negSucc]; exact (hx.pow _).inv

theorem Pulse.even {x : Rˣ} {k : ℕ} {h : R} (hx : Pulse x k h) (n : ℤ) :
    Pulse (x^(2*n)) k 0 := by
  have hh : Near (x^2) (factor R (k+1)) := by
    obtain ⟨z,hz⟩ := hx.square
    exact ⟨_,hz⟩
  obtain ⟨z,hz⟩ := hh.zpow n
  refine ⟨z,?_⟩
  rw [zpow_mul,zpow_ofNat,hz,factor_succ]
  ring

theorem Pulse.odd {x : Rˣ} {k : ℕ} {h : R} (hx : Pulse x k h) (n : ℤ) :
    Pulse (x^(2*n+1)) k h := by
  rw [zpow_add,zpow_one]
  simpa only [zero_add] using (hx.even n).mul hx

theorem pulse_cases (h g : R) (x y : Rˣ) (k : ℕ) (hx : Pulse x k h) (hy : Pulse y k g)
    (m n : ℤ) (ne : m ≠ 0 ∨ n ≠ 0) :
    ∃ l : ℕ, Pulse (x^m*y^n) l h ∨ Pulse (x^m*y^n) l g ∨ Pulse (x^m*y^n) l (h+g) := by
  suffices aux : ∀ N : ℕ, ∀ (x y : Rˣ) (k : ℕ), Pulse x k h → Pulse y k g →
      ∀ m n : ℤ, m.natAbs+n.natAbs ≤ N → (m≠0 ∨ n≠0) →
      ∃ l : ℕ, Pulse (x^m*y^n) l h ∨ Pulse (x^m*y^n) l g ∨ Pulse (x^m*y^n) l (h+g) from
    aux _ x y k hx hy m n le_rfl ne
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    intro a b j ha hb u v bound nonzero
    have h1 : u=2*(u/2) ∨ u=2*(u/2)+1 := by omega
    have h2 : v=2*(v/2) ∨ v=2*(v/2)+1 := by omega
    rcases h1 with hu|hu <;> rcases h2 with hv|hv
    · rw [hu,hv,zpow_mul,zpow_mul,zpow_ofNat,zpow_ofNat]
      exact ih _ _ _ ha.square hb.square _ _ (by omega) (by omega)
    · rw [hu,hv]
      exact ⟨j,.inr (.inl (by simpa only [zero_add] using (ha.even (u/2)).mul (hb.odd (v/2))))⟩
    · rw [hu,hv]
      exact ⟨j,.inl (by simpa only [add_zero] using (ha.odd (u/2)).mul (hb.even (v/2)))⟩
    · rw [hu,hv]
      exact ⟨j,.inr (.inr ((ha.odd _).mul (hb.odd _)))⟩

end NagellCubes

namespace NagellCubes

open C

def Z4 (a : C) : Prop := a.x % 4 = 0 ∧ a.y % 4 = 0 ∧ a.z % 4 = 0
def Z2 (a : C) : Prop := a.x % 2 = 0 ∧ a.y % 2 = 0 ∧ a.z % 2 = 0
instance (a : C) : Decidable (Z4 a) := by unfold Z4; infer_instance
instance (a : C) : Decidable (Z2 a) := by unfold Z2; infer_instance

theorem Z4_of_eq (x y : C) (h : x + (4:C)*y = 0) : Z4 x := by
  rw [show (4:C) = ⟨4,0,0⟩ by decide, C.mul_def, C.addDef,C.zero_def] at h
  have hx := congrArg C.x h
  have hy := congrArg C.y h
  have hz := congrArg C.z h
  simp [C.prod] at hx hy hz
  unfold Z4
  omega

theorem Z2_of_eq (x y : C) (h : x + (2:C)*y = 0) : Z2 x := by
  rw [show (2:C) = ⟨2,0,0⟩ by decide, C.mul_def, C.addDef,C.zero_def] at h
  have hx := congrArg C.x h
  have hy := congrArg C.y h
  have hz := congrArg C.z h
  simp [C.prod] at hx hy hz
  unfold Z2
  omega

theorem c_cancel (a : C) (n : ℤ) (hn : n ≠ 0) (h : (n:C)*a=0) : a=0 := by
  rw [C.int_def,C.mul_def,C.zero_def] at h
  have hx := congrArg C.x h
  have hy := congrArg C.y h
  have hz := congrArg C.z h
  simp [C.prod,hn] at hx hy hz
  exact C.ext hx hy hz

theorem u_shift (v w : S) (n : ℤ) :
    U (v + (n:S)*w) = U v + (n:C)*U w := by
  simp only [U,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  ring
theorem v_shift (v w : S) (n : ℤ) :
    V (v + (n:S)*w) = V v + (n:C)*V w := by
  simp only [V,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_add,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast]
  ring

def dF (v w : S) : C := V w * sig (sig (U v)) + V v * sig (sig (U w))
def qF (w : S) : C := V w * sig (sig (U w))
theorem dF_shift (v u w : S) (n : ℤ) :
    dF v (u+(n:S)*w) = dF v u + (n:C)*dF v w := by
  simp only [dF,u_shift,v_shift,C.sig_add,C.sig_mul,C.sig_cast]
  ring
theorem F_shift (v w : S) (n : ℤ) :
    F (v+(n:S)*w) = F v+(n:C)*(dF v w+(n:C)*qF w) := by
  simp only [F,dF,qF,u_shift,v_shift,C.sig_add,C.sig_mul,C.sig_cast]
  ring
theorem G_shift (v w : S) (n : ℤ) :
    G (v+(n:S)*w) = G v+(n:C)*(U v*sig (U w)+U w*sig (U v)-V w+(n:C)*U w*sig (U w)) := by
  simp only [G,u_shift,v_shift,C.sig_add,C.sig_mul,C.sig_cast]
  ring

theorem base_shift (w v : S) (hf : F (v * (1+4*w))=0) (hg : G (v * (1+4*w))=0) :
    Z4 (F v) ∧ Z4 (G v) := by
  have eq : v*(1+4*w) = v+((4:ℤ):S)*(v*w) := by push_cast; ring
  rw [eq,F_shift] at hf
  rw [eq,G_shift] at hg
  push_cast at hf hg
  exact ⟨Z4_of_eq _ _ hf,Z4_of_eq _ _ hg⟩

theorem pulse_excluded (v h : S) (h0 : F v = 0) (ht : ¬ Z2 (dF v (v*h)))
    {x : Sˣ} {k : ℕ} (hx : Pulse x k h) (hf : F (v*(x:S)) = 0) : False := by
  obtain ⟨w,hw⟩ := hx
  let n : ℤ := 4*2^k
  have hn : n ≠ 0 := by unfold n; positivity
  let z := v*h+((2:ℤ):S)*(v*w)
  have eq : v*(x:S) = v+(n:S)*z := by
    rw [hw]
    unfold z n factor
    push_cast
    ring
  rw [eq,F_shift,h0,zero_add] at hf
  have hh := c_cancel _ n hn hf
  unfold z at hh
  rw [dF_shift] at hh
  unfold n at hh
  push_cast at hh
  apply ht
  refine Z2_of_eq _ (dF v (v*w)+2*2^k*qF (v*h+2*(v*w))) ?_
  linear_combination hh

def Z3 (a : C) : Prop := a.x % 3 = 0 ∧ a.y % 3 = 0 ∧ a.z % 3 = 0
instance (a : C) : Decidable (Z3 a) := by unfold Z3; infer_instance

theorem Z3_of_eq (x y : C) (h : x + (3:C)*y = 0) : Z3 x := by
  rw [show (3:C) = ⟨3,0,0⟩ by decide,C.mul_def,C.addDef,C.zero_def] at h
  have hx := congrArg C.x h
  have hy := congrArg C.y h
  have hz := congrArg C.z h
  simp [C.prod] at hx hy hz
  unfold Z3
  omega

theorem f_neg (w : S) : F (-w) = F w := by
  have e (v : C) : sig (-v) = -sig v := by
    apply C.ext <;> simp only [sig,C.negDef] <;> ring
  have u : U (-w) = -U w := by
    simp only [U,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]; ring
  have v : V (-w) = -V w := by
    simp only [V,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg]; ring
  rw [F,v,u,e,e,neg_mul_neg,F]

theorem base3 (w v : S) (hf : F (v*(1+3*w)) = 0) : Z3 (F v) := by
  have eq : v*(1+3*w) = v+((3:ℤ):S)*(v*w) := by push_cast; ring
  rw [eq,F_shift] at hf
  push_cast at hf
  exact Z3_of_eq _ _ hf

theorem periodA : Near (genA^(12:ℕ)) 3 :=
  ⟨⟨⟨-4651104,10924344,7129536⟩,⟨3765308,-8826712,-5762624⟩⟩,by decide +kernel⟩
theorem periodB : Near (genB^(3:ℕ)) 3 :=
  ⟨⟨⟨120,-15,-42⟩,⟨204,-25,-71⟩⟩,by decide +kernel⟩

set_option maxRecDepth 5000 in
theorem mod3_table :
    ∀ i : Fin 12, ∀ j : Fin 3, Z3 (F (A^i.val * B^j.val)) → i.val % 2 = 0 := by
  decide +kernel

theorem exponent_even (a b : ℤ) (hf : F ((genA^a*genB^b).val) = 0) : a % 2=0 := by
  let i : Fin 12 := ⟨(a % 12).toNat,by omega⟩
  let j : Fin 3 := ⟨(b % 3).toNat,by omega⟩
  let g := (genA^(12:ℕ))^(a/12) * (genB^(3:ℕ))^(b/3)
  have hg : Near g 3 := (periodA.zpow _).mul (periodB.zpow _)
  obtain ⟨w,hw⟩ := hg
  have eq : genA^a*genB^b = (genA^i.val*genB^j.val)*g := by
    unfold g
    rw [mul_mul_mul_comm,← zpow_natCast,← zpow_natCast genB j.val,
      ← zpow_natCast genA 12,← zpow_natCast genB 3,← zpow_mul,← zpow_mul,
      ← zpow_add,← zpow_add]
    congr 2 <;> simp only [i,j] <;> norm_num <;> omega
  rw [eq] at hf
  change F ((↑(genA^i.val*genB^j.val):S)*(g:S))=0 at hf
  rw [hw] at hf
  have he := mod3_table i j (base3 w (A^i.val*B^j.val) hf)
  change (a % 12).toNat % 2 = 0 at he
  omega

end NagellCubes

namespace NagellCubes

def D : Sˣ := genA^(4:ℤ)
def E : Sˣ := genA^(2:ℤ)*genB^(-2:ℤ)
def leftPulse : S := ⟨0,1⟩
def rightPulse : S := ⟨0,⟨0,1,1⟩⟩

theorem dp : Pulse D 0 leftPulse := by
  exact ⟨⟨⟨-4,13,8⟩,⟨7,-11,-8⟩⟩,by decide +kernel⟩

theorem ep : Pulse E 0 rightPulse := by
  exact ⟨⟨⟨0,2,1⟩,⟨-1,-2,-1⟩⟩,by decide +kernel⟩

def base (s d b : Bool) : S :=
  let v := ((if d then A^2 else 1)*(if b then star B else 1))
  if s then -v else v

def Class (v : S) : Prop :=
  v = 1 ∨ v = star B ∨ v = -(A^2 * star B)

instance (v : S) : Decidable (Class v) := by unfold Class; infer_instance

def Regular (v : S) : Prop :=
  F v = 0 ∧ ¬ Z2 (dF v (v*leftPulse)) ∧ ¬ Z2 (dF v (v*rightPulse)) ∧
    ¬ Z2 (dF v (v*(leftPulse+rightPulse)))

instance (v : S) : Decidable (Regular v) := by unfold Regular; infer_instance

set_option maxRecDepth 6000 in
theorem base_table : ∀ s d b : Bool, let v := base s d b;
    Z4 (F v) → Z4 (G v) → Class v ∧ Regular v := by
  decide +kernel

theorem resolve (s d b : Bool) (m n : ℤ)
    (hf : F (base s d b * (D^m * E^n).val) = 0)
    (hg : G (base s d b * (D^m * E^n).val) = 0) :
    Class (base s d b * (D^m * E^n).val) := by
  have hd : Near D 4 := by
    obtain ⟨z,hz⟩ := dp
    exact ⟨leftPulse+2*z,by simpa [factor] using hz⟩
  have he : Near E 4 := by
    obtain ⟨z,hz⟩ := ep
    exact ⟨rightPulse+2*z,by simpa [factor] using hz⟩
  obtain ⟨w,hw⟩ := (hd.zpow m).mul (he.zpow n)
  have h : Z4 (F (base s d b)) ∧ Z4 (G (base s d b)) := by
    apply base_shift w
    · simpa only [← hw] using hf
    · simpa only [← hw] using hg
  obtain ⟨hc,h0,hl,hr,hb⟩ := base_table s d b h.1 h.2
  by_cases nz : m ≠ 0 ∨ n ≠ 0
  · obtain ⟨k,hh⟩ := pulse_cases _ _ _ _ _ dp ep m n nz
    rcases hh with h|h|h
    · exact (pulse_excluded _ _ h0 hl h hf).elim
    · exact (pulse_excluded _ _ h0 hr h hf).elim
    · exact (pulse_excluded _ _ h0 hb h hf).elim
  · push Not at nz
    simpa [nz.1,nz.2] using hc

def digit (d : Bool) : ℤ := if d then 1 else 0

theorem split_exponents (i j : ℤ) (he : i % 2=0) :
    ∃ (d b : Bool) (m n : ℤ), i=2*digit d+4*m+2*n ∧ j= -digit b+(-2)*n := by
  have bit (u : ℤ) : ∃ (b : Bool) (v : ℤ), u=digit b + 2*v := by
    by_cases h : u % 2=0
    · exact ⟨false,u/2,by simp only [digit,Bool.false_eq_true,ite_false]; omega⟩
    · exact ⟨true,u/2,by simp only [digit,ite_true]; omega⟩
  obtain ⟨b,n,hb⟩ := bit (-j)
  obtain ⟨d,m,hd⟩ := bit (i/2-n)
  exact ⟨d,b,m,n,by omega,by omega⟩

theorem exp_eq (i j m n : ℤ) (d b : Bool) (hi : i=2*digit d+4*m+2*n)
    (hj : j= -digit b+(-2)*n) :
    genA^i*genB^j = (genA^(2*digit d)*genB^(-digit b))*(D^m*E^n) := by
  rw [hi,hj,D,E,mul_zpow,← zpow_mul,← zpow_mul,← zpow_mul]
  simp only [zpow_add]
  have aux (x y z u v : Sˣ) : x*y*z*(u*v)=x*u*(y*(z*v)) := by
    simp only [mul_assoc,mul_left_comm,mul_comm]
  exact aux _ _ _ _ _

theorem classify_unit (w : S) (i j : ℤ) (hw : w = (genA^i*genB^j).val ∨ w = -(genA^i*genB^j).val)
    (hf : F w = 0) (hg : G w = 0) : Class w := by
  have h : F ((genA^i*genB^j).val) = 0 := by
    rcases hw with hh|hh
    · rwa [← hh]
    · rwa [← f_neg,← hh]
  obtain ⟨d,b,m,n,hi,hj⟩ := split_exponents i j (exponent_even i j h)
  have ee : ∃ s : Bool, w = base s d b * (D^m*E^n).val := by
    rw [exp_eq i j m n d b hi hj] at hw
    have eb : (genA^(2*digit d)*genB^(-digit b)).val = base false d b := by
      cases d <;> cases b <;> decide +kernel
    rcases hw with hh|hh
    · exact ⟨false,by rw [hh,Units.val_mul,eb]⟩
    · have en : base true d b = -base false d b := by rfl
      exact ⟨true,by rw [hh,Units.val_mul,eb,en,neg_mul]⟩
  obtain ⟨s,rfl⟩ := ee
  exact resolve s d b m n hf hg

end NagellCubes

namespace NagellCubes
noncomputable section

theorem close_integer (x : ℝ) : ∃ m : ℤ, |x-(m:ℝ)| ≤ 1/2 := by
  refine ⟨⌊x+1/2⌋,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Int.floor_le (x+1/2)]
  · linarith [Int.lt_floor_add_one (x+1/2)]

theorem residual (x a b u v : ℝ) (m n : ℤ) (he : x = a*u+b*v)
    (hm : |u-(m:ℝ)| ≤ 1/2) (hn : |v-(n:ℝ)| ≤ 1/2) :
    2*|x-a*(m:ℝ)-b*(n:ℝ)| ≤ |a|+|b| := by
  rw [show x-a*(m:ℝ)-b*(n:ℝ) = a*(u-(m:ℝ))+b*(v-(n:ℝ)) by rw [he]; ring]
  have h := abs_add_le (a*(u-(m:ℝ))) (b*(v-(n:ℝ)))
  rw [abs_mul,abs_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left hm (abs_nonneg a),
    mul_le_mul_of_nonneg_left hn (abs_nonneg b)]

theorem balance (a b c d x y : ℝ) (ha : a<0) (hb : 0< b) (hc : 0< c) (hd : 0< d) :
    ∃ m n : ℤ, 2*|x-a*(m:ℝ)-b*(n:ℝ)| ≤ |a|+|b| ∧
      2*|y-c*(m:ℝ)-d*(n:ℝ)| ≤ |c|+|d| := by
  have h : a*d-b*c ≠ 0 := by nlinarith [mul_neg_of_neg_of_pos ha hd,mul_pos hb hc]
  let u := (x*d-b*y)/(a*d-b*c)
  let v := (a*y-c*x)/(a*d-b*c)
  obtain ⟨m,hm⟩ := close_integer u
  obtain ⟨n,hn⟩ := close_integer v
  have e1 : x = a*u+b*v := by unfold u v; field_simp; ring
  have e2 : y = c*u+d*v := by
    unfold u v
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,eq_div_iff h]
    ring
  exact ⟨m,n,residual _ _ _ _ _ _ _ e1 hm hn,residual _ _ _ _ _ _ _ e2 hm hn⟩

def place (r : ℝ) (w : S) := C.val r w.re + Real.sqrt r * C.val r w.im

theorem place_mul {r : ℝ} (hr : C.Root r) (hp : 0 < r) (u v : S) :
    place r (u*v) = place r u * place r v := by
  simp only [place,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,
    C.val_add,C.val_mul hr,C.val_t]
  linear_combination -C.val r u.im * C.val r v.im * (Real.sq_sqrt hp.le)

theorem place_one (r : ℝ) : place r 1 = 1 := by
  simp [place,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
    C.val_one,C.val,C.zero_def,C.one_def]

theorem place_norm {r : ℝ} (hr : C.Root r) (hp : 0 < r) (w : S) (hn : w.norm=1) :
    place r w * (C.val r w.re-Real.sqrt r*C.val r w.im) = 1 := by
  rw [norm_rel] at hn
  have h := congrArg (C.val r) hn
  have vsub (a b : C) : C.val r (a-b) = C.val r a - C.val r b := by
    simp only [C.val,C.subDef]; push_cast; ring
  rw [vsub,C.val_one,C.val_pow_two hr,C.val_mul hr,C.val_t,C.val_pow_two hr] at h
  unfold place
  linear_combination h - C.val r w.im^2 * (Real.sq_sqrt hp.le)

theorem place_nonzero {r : ℝ} (hr : C.Root r) (hp : 0 < r) (u : Sˣ) :
    place r (u:S) ≠ 0 := by
  intro h
  have e := place_mul hr hp (u:S) (u⁻¹:Sˣ).val
  rw [show (u:S)*(u⁻¹:Sˣ).val = 1 from u.val_inv,place_one,h,zero_mul] at e
  exact one_ne_zero e

def logPlace (r : ℝ) (u : Sˣ) := Real.log (place r (u:S))

theorem lp_mul {r : ℝ} (hr : C.Root r) (hp : 0 < r) (u v : Sˣ) :
    logPlace r (u*v) = logPlace r u + logPlace r v := by
  unfold logPlace
  rw [Units.val_mul,place_mul hr hp,Real.log_mul (place_nonzero hr hp u) (place_nonzero hr hp v)]

theorem lp_zpow {r : ℝ} (hr : C.Root r) (hp : 0 < r) (u : Sˣ) (n : ℤ) :
    logPlace r (u^n) = n * logPlace r u := by
  have ho : logPlace r 1 = 0 := by simp [logPlace,place_one]
  have hpow (v : Sˣ) (m : ℕ) : logPlace r (v^m) = (m:ℝ)*logPlace r v := by
    induction m with
    | zero => simp [ho]
    | succ m ih => rw [pow_succ,lp_mul hr hp,ih]; push_cast; ring
  have hi := lp_mul hr hp u u⁻¹
  rw [mul_inv_cancel,ho] at hi
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast,zpow_natCast,hpow,Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc,← inv_pow,hpow]
    rw [show logPlace r u⁻¹ = -logPlace r u by linarith]
    simp [Int.cast_negSucc]
    ring

theorem norm_quad {r : ℝ} (hr : C.Root r) (w : S) (h : w.norm=1) :
    C.val r w.re^2-r*C.val r w.im^2 = 1 := by
  have vsub (a b : C) : C.val r (a-b) = C.val r a - C.val r b := by
    simp only [C.val,C.subDef]; push_cast; ring
  rw [norm_rel] at h
  have q := congrArg (C.val r) h
  rwa [vsub,C.val_one,C.val_pow_two hr,C.val_mul hr,C.val_t,C.val_pow_two hr] at q

theorem log_pair_bound (x y R : ℝ) (he : x*y=1) (hr : 0< R)
    (hlog : 2*|Real.log x| ≤ Real.log R) : x^2+y^2 ≤ R+1 := by
  have hx : x ≠ 0 := by intro hz; simp [hz] at he
  have hy : y ≠ 0 := by intro hz; simp [hz] at he
  have hs : Real.log x + Real.log y = 0 := by rw [← Real.log_mul hx hy,he,Real.log_one]
  have h1 : x^2 ≤ R := by
    apply (Real.log_le_log_iff (sq_pos_of_ne_zero hx) hr).mp
    rw [Real.log_pow]
    norm_num
    linarith [le_abs_self (Real.log x)]
  have h2 : y^2 ≤ R := by
    apply (Real.log_le_log_iff (sq_pos_of_ne_zero hy) hr).mp
    rw [Real.log_pow]
    norm_num
    linarith [neg_le_abs (Real.log x)]
  by_cases h : x^2 ≤ 1
  · linarith
  · have : y^2 ≤ 1 := by
      have hh : x^2*y^2 = 1 := by rw [← mul_pow,he,one_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sq_nonneg y)]
    linarith

theorem bounded_place {r : ℝ} (hr : C.Root r) (hp : 0 < r) (w : S) (hn : w.norm = 1)
    (R : ℝ) (hrp : 0< R) (hlog : 2*|Real.log (place r w)| ≤ Real.log R) :
    4*(C.val r w.re)^2 ≤ R+3 := by
  have h := log_pair_bound _ _ R (place_norm hr hp w hn) hrp hlog
  have h1 := place_norm hr hp w hn
  unfold place at h h1
  nlinarith only [h,h1]

theorem place_A (r : ℝ) :
    place r A = 1+r+Real.sqrt r*(2-r-r^2) := by
  simp only [place,A,C.val]
  push_cast
  ring

theorem place_B (r : ℝ) :
    place r B = 5-r-2*r^2+Real.sqrt r*(8-r-3*r^2) := by
  simp only [place,B,C.val]
  push_cast
  ring

theorem place_j_bounds (r : C.Roots) :
    1/6 < place r.j A ∧ place r.j A < 1 ∧ -2 < place r.j B ∧ place r.j B < -1 := by
  rw [place_A,place_B]
  obtain ⟨hl,hh⟩ := r.bj
  have he := Real.sq_sqrt (show 0≤ r.j by linarith)
  have hp := Real.sqrt_nonneg r.j
  have hl' : 1.237 < Real.sqrt r.j := by nlinarith
  have hh' : Real.sqrt r.j < 1.239 := by nlinarith
  have u : 1.532^2 < r.j^2 := by nlinarith
  have v : r.j^2 < 1.533^2 := by nlinarith
  have a : 1.87 ≤ r.j+r.j^2-2 := by linarith
  have b : r.j+r.j^2-2 ≤ 1.884 := by linarith
  have c : 0.57 ≤ r.j+3*r.j^2-8 := by linarith
  have d : r.j+3*r.j^2-8 ≤ 0.59 := by linarith
  have la := mul_le_mul hl'.le a (by norm_num) hp
  have ua := mul_le_mul hh'.le b (by linarith) (by norm_num)
  have lb := mul_le_mul hl'.le c (by norm_num) hp
  have ub := mul_le_mul hh'.le d (by linarith) (by norm_num)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem place_k_bounds (r : C.Roots) :
    1 < place r.k A ∧ place r.k A < 23/10 ∧ 1 < place r.k B ∧ place r.k B < 9 := by
  rw [place_A,place_B]
  obtain ⟨hl,hh⟩ := r.bk
  have he := Real.sq_sqrt (show 0≤ r.k by linarith)
  have hp := Real.sqrt_nonneg r.k
  have hh' : Real.sqrt r.k < 0.590 := by nlinarith
  have u : 0.347^2 < r.k^2 := by nlinarith
  have v : r.k^2 < 0.348^2 := by nlinarith
  have a : 0 ≤ 2-r.k-r.k^2 := by linarith
  have b : 2-r.k-r.k^2 ≤ 1.54 := by linarith
  have c : 0 ≤ 8-r.k-3*r.k^2 := by linarith
  have d : 8-r.k-3*r.k^2 ≤ 7.3 := by linarith
  have ua := mul_le_mul hh'.le b a (by norm_num)
  have ub := mul_le_mul hh'.le d c (by norm_num)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [mul_nonneg hp a,mul_nonneg hp c]

theorem log_j (r : C.Roots) :
    logPlace r.j genA < 0 ∧ 0 < logPlace r.j genB ∧
      |logPlace r.j genA|+|logPlace r.j genB| ≤ Real.log 12 := by
  obtain ⟨a,b,c,d⟩ := place_j_bounds r
  change Real.log (place r.j A) < 0 ∧ 0 < Real.log (place r.j B) ∧
      |Real.log (place r.j A)|+|Real.log (place r.j B)| ≤ Real.log 12
  have hpa : 0 < place r.j A := by linarith
  have ha := Real.log_neg hpa b
  have hb := Real.log_pos_of_lt_neg_one d
  refine ⟨ha,hb,?_⟩
  rw [abs_of_neg ha,abs_of_pos hb,← Real.log_inv,← Real.log_neg_eq_log (place r.j B),
    ← Real.log_mul (by positivity) (by linarith)]
  have hpb : 0 < -place r.j B := by linarith
  apply Real.log_le_log (mul_pos (inv_pos.mpr hpa) hpb)
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

theorem log_k (r : C.Roots) :
    0 < logPlace r.k genA ∧ 0 < logPlace r.k genB ∧
      |logPlace r.k genA|+|logPlace r.k genB| ≤ Real.log 21 := by
  obtain ⟨a,b,c,d⟩ := place_k_bounds r
  change 0 < Real.log (place r.k A) ∧ 0 < Real.log (place r.k B) ∧
      |Real.log (place r.k A)|+|Real.log (place r.k B)| ≤ Real.log 21
  have ha := Real.log_pos a
  have hb := Real.log_pos c
  have pa : 0 < place r.k A := by linarith
  have pb : 0 < place r.k B := by linarith
  refine ⟨ha,hb,?_⟩
  rw [abs_of_pos ha,abs_of_pos hb,← Real.log_mul pa.ne' pb.ne']
  apply Real.log_le_log (by positivity)
  linarith [mul_le_mul b.le d.le pb.le (by norm_num)]

theorem tiny_log (r : C.Roots) (w : Sˣ) (hn : w.val.norm=1)
    (hj : 2*|logPlace r.j w| ≤ Real.log 12)
    (hk : 2*|logPlace r.k w| ≤ Real.log 21) : tiny w.val := by
  have ji : 0 < r.j := by linarith [r.bj.1]
  have ki : 0 < r.k := by linarith [r.bk.1]
  have hjr := bounded_place r.rj ji w.val hn 12 (by norm_num) hj
  have hkr := bounded_place r.rk ki w.val hn 21 (by norm_num) hk
  have hi := norm_quad r.ri w.val hn
  have hji := norm_quad r.rj w.val hn
  have hki := norm_quad r.rk w.val hn
  have hri : C.val r.i w.val.re ^ 2 ≤ 1 := by
    nlinarith only [hi,mul_nonpos_of_nonpos_of_nonneg
      (show r.i ≤ 0 by linarith [r.bi.2]) (sq_nonneg (C.val r.i w.val.im))]
  have hii : C.val r.i w.val.im ^ 2 ≤ 1 := by
    nlinarith only [hi,sq_nonneg (C.val r.i w.val.re),
      mul_le_mul_of_nonneg_right (show r.i ≤ -1 by linarith [r.bi.2]) (sq_nonneg (C.val r.i w.val.im))]
  have hij : C.val r.j w.val.im ^ 2 ≤ 1.9 := by
    nlinarith only [hji,hjr,mul_le_mul_of_nonneg_right r.bj.1.le (sq_nonneg (C.val r.j w.val.im))]
  have hik : C.val r.k w.val.im ^ 2 ≤ 15 := by
    nlinarith only [hki,hkr,mul_le_mul_of_nonneg_right r.bk.1.le (sq_nonneg (C.val r.k w.val.im))]
  have hh : (C.tr (w.val.re^2) : ℝ) < 12 := by rw [C.roots_tr_sq r]; linarith
  have ht : (C.tr (w.val.im^2) : ℝ) < 18 := by rw [C.roots_tr_sq r]; linarith
  have hh' : C.tr (w.val.re^2) < 12 := by exact_mod_cast hh
  have ht' : C.tr (w.val.im^2) < 18 := by exact_mod_cast ht
  apply tiny_of_bound _ hn <;> unfold C.tr at * <;> omega

theorem balanced (r : C.Roots) (w : Sˣ) (hn : w.val.norm = 1) :
    ∃ m n : ℤ, tiny (w*genA^(-m)*genB^(-n)).val := by
  obtain ⟨aj,bj,lj⟩ := log_j r
  obtain ⟨ak,bk,lk⟩ := log_k r
  have pj : 0 < r.j := by linarith [r.bj.1]
  have pk : 0 < r.k := by linarith [r.bk.1]
  obtain ⟨m,n,hj,hk⟩ := balance _ _ _ _ (logPlace r.j w) (logPlace r.k w) aj bj ak bk
  refine ⟨m,n,tiny_log r _ ?_ ?_ ?_⟩
  · rw [Units.val_mul,Units.val_mul,map_mul,map_mul,hn,norm_zpow norm_genA,
      norm_zpow norm_genB,one_mul,one_mul]
  · simp only [lp_mul r.rj pj,lp_zpow r.rj pj,Int.cast_neg]
    rw [show logPlace r.j w + -(m:ℝ)*logPlace r.j genA + -(n:ℝ)*logPlace r.j genB =
        logPlace r.j w-logPlace r.j genA*(m:ℝ)-logPlace r.j genB*(n:ℝ) by ring]
    exact hj.trans lj
  · simp only [lp_mul r.rk pk,lp_zpow r.rk pk,Int.cast_neg]
    rw [show logPlace r.k w + -(m:ℝ)*logPlace r.k genA + -(n:ℝ)*logPlace r.k genB =
        logPlace r.k w-logPlace r.k genA*(m:ℝ)-logPlace r.k genB*(n:ℝ) by ring]
    exact hk.trans lk

theorem unit_form (w : S) (hn : w.norm = 1) :
    ∃ i j : ℤ, w = (genA^i*genB^j).val ∨ w = -(genA^i*genB^j).val := by
  obtain ⟨r⟩ := C.roots_exist
  have hv : w*star w=1 := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,map_one]
  let v : Sˣ := ⟨w,star w,hv,by rw [mul_comm,hv]⟩
  obtain ⟨m,n,hm⟩ := balanced r v hn
  let u := v*genA^(-m)*genB^(-n)
  have eq : v = u * (genA^m * genB^n) := by
    unfold u
    rw [zpow_neg,zpow_neg]
    have go (a b : Sˣ) : v = v*a⁻¹*b⁻¹*(a*b) := by
      rw [mul_assoc v a⁻¹, mul_assoc v, mul_mul_mul_comm,
        inv_mul_cancel,inv_mul_cancel,mul_one,mul_one]
    exact go _ _
  have hv' : w = u.val * (genA^m * genB^n).val := congrArg Units.val eq
  have reduced : ∃ d : ℤ, u.val = (genA^d).val ∨ u.val = -(genA^d).val := by
    change tiny u.val at hm
    rcases hm with h|h|h|h|h|h
    · exact ⟨0,.inl (by rw [h,zpow_zero]; rfl)⟩
    · exact ⟨0,.inr (by rw [h,zpow_zero]; rfl)⟩
    · exact ⟨1,.inl (by rw [h,zpow_one]; rfl)⟩
    · exact ⟨1,.inr (by rw [h,zpow_one]; rfl)⟩
    · exact ⟨-1,.inl (by rw [h,zpow_neg,zpow_one]; rfl)⟩
    · exact ⟨-1,.inr (by rw [h,zpow_neg,zpow_one]; rfl)⟩
  obtain ⟨d,hd⟩ := reduced
  refine ⟨d+m,n,?_⟩
  rw [hv',zpow_add,mul_assoc]
  rcases hd with h|h
  · exact .inl (by rw [h] <;> rfl)
  · exact .inr (by rw [h,neg_mul] <;> rfl)

theorem all_classes (w : S) (hn : w.norm=1) (hf : F w=0) (hg : G w=0) : Class w := by
  obtain ⟨i,j,h⟩ := unit_form w hn
  exact classify_unit w i j h hf hg

end
end NagellCubes
