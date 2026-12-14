import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsToricBound
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsRootBounds

/- The one- and two-parameter families describing the four factors.
The equations on each face imply the critical-point and horizon
conditions counted in KmsRootBounds. -/

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
abbrev Axes (n : ℕ) (T : Type) := (Fin 4 × Fin n) ⊕ T
abbrev Terms (n : ℕ) (T : Type) := (Fin 4 × Fin n) ⊕ (Fin 4 × T) ⊕ T

variable {n : ℕ} {T : Type} [DecidableEq T]

def Z (i : Fin 4) (j : Fin n) : Terms n T := .inl (i,j)
def V (i : Fin 4) (t : T) : Terms n T := .inr (.inl (i,t))
def X (t : T) : Terms n T := .inr (.inr t)

def axis (w : Axes n T) : Lat (Axes n T) := Pi.single w 1

def row (i : Fin 4) : Lat (Axes n T) := ∑ j, axis (.inl (i,j))

def support (n : ℕ) (T : Type) [DecidableEq T] (app : Bool) :
    Terms n T → Lat (Axes n T) :=
  Sum.elim (fun u => axis (.inl u)) (Sum.elim
    (fun v => axis (.inr v.2) - row v.1)
    (fun t => if app then axis (.inr t) else 0))

def basisTerm : Axes n T → Terms n T := Sum.elim Sum.inl (fun t => V 0 t)

lemma row_left (i a : Fin 4) (b : Fin n) :
    row (T:=T) i (.inl (a,b)) = if a = i then 1 else 0 := by
  rw [row,Finset.sum_apply, sum_eq_single_of_mem b (mem_univ _)]
  · simp [axis,Pi.single_apply]
  intro j _ hj
  simp [axis, Ne.symm hj]

lemma row_right (i : Fin 4) (t : T) : row (n:=n) i (.inr t) = 0 := by
  simp [row,axis]

lemma support_bound (app : Bool) (j : Terms n T) (i : Axes n T) :
    |support n T app j i| ≤ (1:ℕ) := by
  rcases j with ⟨a,b⟩|(⟨a,t⟩|t) <;> rcases i with ⟨c,d⟩|s <;>
    cases app <;> simp [support,Pi.sub_apply,row_left,row_right,axis,Pi.single_apply] <;>
    split_ifs <;> norm_num

variable [Fintype T]

lemma basis_right (app : Bool) (x : Axes n T → ℕ) (t : T) :
    lin (support n T app ∘ basisTerm) x (.inr t) = (x (.inr t) : ℤ) := by
  rw [lin_apply,Fintype.sum_sum_type]
  simp [basisTerm,V,support,row_right,axis,Pi.single_apply]

lemma basis_left (app : Bool) (x : Axes n T → ℕ) (a : Fin 4) (b : Fin n) :
    lin (support n T app ∘ basisTerm) x (.inl (a,b)) =
      (x (.inl (a,b)):ℤ) - ∑ t, (x (.inr t):ℤ) * (if a = 0 then 1 else 0) := by
  rw [lin_apply,Fintype.sum_sum_type]
  simp [basisTerm,V,support,row_left,axis,Pi.single_apply,sub_eq_add_neg,sum_neg_distrib]

lemma support_full (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] (app : Bool) :
    FullRank (support n T app) := by
  refine ⟨basisTerm,?_⟩
  intro x y he
  have hr (t : T) : x (.inr t) = y (.inr t) := by
    have h := congrFun he (.inr t)
    rw [basis_right,basis_right] at h
    exact_mod_cast h
  funext j
  rcases j with ⟨a,b⟩|t
  · have h := congrFun he (.inl (a,b))
    rw [basis_left,basis_left] at h
    simp only [hr] at h
    exact_mod_cast sub_left_inj.mp h
  exact hr t

variable {K : Type} [Field K]

lemma axis_laurent (i : Axes n T) (x : Axes n T → Kˣ) : laurent (axis i) x = (x i : K) := by
  rw [laurent,monVal,prod_eq_single_of_mem i (mem_univ i),axis,Pi.single_eq_same,zpow_one]
  intro j _ hj
  rw [axis,Pi.single_eq_of_ne hj,zpow_zero]

def rowProd (x : Axes n T → Kˣ) (i : Fin 4) : K := ∏ j, (x (.inl (i,j)) : K)

omit [DecidableEq T] [Fintype T] in
lemma rowProd_ne (x : Axes n T → Kˣ) (i : Fin 4) : rowProd x i ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

lemma row_laurent (x : Axes n T → Kˣ) (i : Fin 4) : laurent (row i) x = rowProd x i := by
  rw [row,laurent,monVal_sum _ _ (fun j => (x j).ne_zero)]
  exact prod_congr rfl fun j _ => axis_laurent _ _

lemma v_laurent (app : Bool) (x : Axes n T → Kˣ) (i : Fin 4) (t : T) :
    laurent (support n T app (V i t)) x = (x (.inr t) : K) / rowProd x i := by
  rw [eq_div_iff (rowProd_ne x i),← row_laurent,← laurent_plus]
  change laurent (axis (.inr t) - row i + row i) x = _
  rw [sub_add_cancel,axis_laurent]

lemma support_coords (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] (app : Bool) :
    ToricCoords (support n T app) basisTerm := by
  intro K _ x y h
  have hl (i : Fin 4) (j : Fin n) : x (.inl (i,j)) = y (.inl (i,j)) := by
    have he := congrFun h (.inl (i,j))
    change laurent (axis (.inl (i,j))) x = laurent (axis (.inl (i,j))) y at he
    rw [axis_laurent,axis_laurent] at he
    exact Units.ext he
  have hp : rowProd x 0 = rowProd y 0 := prod_congr rfl fun j _ => by rw [hl]
  funext a
  rcases a with ⟨i,j⟩|t
  · exact hl i j
  have he := congrFun h (.inr t)
  change laurent (support _ _ app (V 0 t)) x = laurent (support _ _ app (V 0 t)) y at he
  rw [v_laurent,v_laurent,hp] at he
  exact Units.ext ((div_left_inj₀ (rowProd_ne y 0)).mp he)
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
variable {n : ℕ} {T K : Type} [Fintype T] [DecidableEq T] [Field K] {app : Bool}

abbrev Pt (n : ℕ) (T : Type) [Fintype T] [DecidableEq T] (app : Bool)
    (K : Type) [Field K] := PointAt (support n T app) K

variable (P : Pt n T app K)

lemma two_terms {a b c d : Terms n T}
    (h : support n T app a + support n T app b =
      support n T app c + support n T app d) :
    P.value a * P.value b = P.value c * P.value d := by
  rw [PointAt.value,PointAt.value,PointAt.value,PointAt.value,← P.add,← P.add]
  apply congrArg P.atMon
  apply Subtype.ext
  funext i
  cases i with
  | none => rfl
  | some i => exact congrFun h i

lemma v_minor (i j : Fin 4) (t u : T) :
    P.value (V i t) * P.value (V j u) = P.value (V j t) * P.value (V i u) := by
  apply two_terms
  change axis (.inr t) - row i + (axis (.inr u) - row j) =
    axis (.inr t) - row j + (axis (.inr u) - row (n:=n) i)
  abel

lemma x_vanish (P : Pt n T false K) (t : T) : P.value (X t) = 0 := P.at_zero _ rfl

lemma x_minor (i : Fin 4) (t u : T) :
    P.value (V i t) * P.value (X u) = P.value (V i u) * P.value (X t) := by
  cases app with
  | false => rw [x_vanish,x_vanish,mul_zero,mul_zero]
  | true =>
    apply two_terms
    change axis (.inr t) - row i + axis (.inr u) =
      axis (.inr u) - row i + axis (n:=n) (.inr t)
    abel

def many (app : Bool) (t : T) (i : Fin 4) : sat (cols (support n T app)) :=
  atom _ (some (V i t)) + ∑ j : Fin n, atom _ (some (Z i j))

lemma many_value (t : T) (i : Fin 4) :
    P.atMon (many app t i) = P.value (V i t) * ∏ j : Fin n, P.value (Z i j) := by
  rw [many,P.add,P.product]
  rfl

lemma many_val (app : Bool) (t : T) (i : Fin 4) :
    (many (n:=n) app t i).val = tower (1+(n:ℤ)) (axis (.inr t)) := by
  let S := sat (cols (support n T app))
  change S.subtype (atom _ (some (V i t)) + ∑ j : Fin n, atom _ (some (Z i j))) = _
  rw [map_add,map_sum]
  funext x
  rw [Pi.add_apply,Finset.sum_apply]
  cases x with
  | none =>
    change (1:ℤ) + ∑ _ : Fin n, (1:ℤ) = 1 + (n:ℤ)
    simp
  | some x =>
    change (axis (.inr t) - row i : Lat (Axes n T)) x + (∑ j : Fin n, axis (.inl (i,j)) x) = axis (.inr t) x
    rw [← Finset.sum_apply]
    change ((axis (.inr t) - row i) + row i : Lat (Axes n T)) x = _
    rw [sub_add_cancel]

lemma across (i j : Fin 4) (t : T) :
    P.value (V i t) * (∏ l : Fin n, P.value (Z i l)) =
      P.value (V j t) * (∏ l : Fin n, P.value (Z j l)) := by
  rw [← many_value,← many_value]
  apply congrArg P.atMon
  exact Subtype.ext ((many_val _ _ _).trans (many_val _ _ _).symm)

lemma vanish_across (P : Pt n T true K) (hn : 0 < n) (i : Fin 4) (t : T) :
    P.value (V i t) * (∏ l : Fin n, P.value (Z i l)) = 0 := by
  let e := support n T true
  have he : many (n:=n) true t i =
      atom (cols e) (some (X t)) + n • atom (cols e) none := by
    apply Subtype.ext
    rw [many_val,AddSubmonoid.coe_add]
    funext x
    cases x with
    | none =>
      change 1+(n:ℤ) = 1+n • (1:ℤ)
      rw [nsmul_eq_mul,mul_one]
    | some x =>
      change axis (.inr t) x = axis (.inr t) x + n • (0:ℤ)
      rw [smul_zero,add_zero]
  rw [← many_value,he,P.add,P.scale,P.border,zero_pow hn.ne',mul_zero]
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
variable {n : ℕ} {T K : Type} [Fintype T] [DecidableEq T] [Field K] {app : Bool}

omit [DecidableEq T] in
lemma total_terms {F : Type} [AddCommMonoid F] (y : Terms n T → F) :
    ∑ j, y j = (∑ i, ∑ j : Fin n, y (Z i j)) +
      ((∑ i, ∑ t, y (V i t)) + ∑ t, y (X t)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

lemma horizontal {y : Terms n T → K} (hy : Relates (support n T app) y)
    (i : Fin 4) (j : Fin n) :
    y (Z i j) = ∑ t, y (V i t) := by
  have h := hy (.inl (i,j))
  have hx (t : T) : support n T app (X t) (.inl (i,j)) = 0 := by
    cases app <;> simp [support,X,axis]
  have hv (s : Fin 4) (t : T) :
      support n T app (V s t) (.inl (i,j)) = if s = i then -1 else 0 := by
    by_cases hs : s = i <;> simp [V,support,axis,row_left,hs,Ne.symm]
  have hz : (∑ u, ∑ v : Fin n, y (Z u v) *
      (support n T app (Z u v) (.inl (i,j)) : K)) = y (Z i j) := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [Z,support,axis,Pi.single_apply]
    · intro a _ ha; simp [Z,support,axis,Ne.symm ha]
  rw [total_terms,hz] at h
  simp only [hv,hx,Int.cast_zero,apply_ite Int.cast,Int.cast_neg,Int.cast_one,mul_zero,
    mul_ite,mul_neg,mul_one,sum_const_zero,add_zero] at h
  rw [sum_eq_single_of_mem i (mem_univ _)] at h
  · simpa [sub_eq_add_neg,← sub_eq_zero] using h
  · intro a _ ha; simp [ha]

lemma vertical {y : Terms n T → K} (hy : Relates (support n T app) y) (t : T) :
    (∑ i, y (V i t)) + (if app then y (X t) else 0) = 0 := by
  have h := hy (.inr t)
  rw [total_terms] at h
  cases app <;> simpa [support,Z,V,X,row_right,axis,Pi.single_apply] using h
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
variable {n : ℕ} {T K : Type} [Fintype T] [DecidableEq T] [Field K] {app : Bool}

def weights (n : ℕ) (a : Four → T → K) (l : K) : Terms n T → K :=
  Sum.elim (fun j => sign K j.1) (Sum.elim (fun j => sign K j.1 * a j.1 j.2) (fun _ => l))

structure State (n : ℕ) (app : Bool) (a : Four → T → K) (l : K) where
  r : Four → K
  v : Four → T → K
  w : T → K
  h : T → K
  line : ∀ i, r i = ∑ t, a i t * v i t
  col : ∀ t, signed (fun i => a i t * v i t) + l * w t = 0
  across : ∀ i t, v i t * (r i)^n = h t
  minor : ∀ i j t u, v i t * v j u = v j t * v i u
  cross : ∀ i t u, v i t * w u = v i u * w t
  stop : app = true → ∀ t, h t = 0
  off : app = false → ∀ t, w t = 0

def Rigid (n : ℕ) (app : Bool) (a : Four → T → K) (l : K) : Prop :=
  ∀ F : State n app a l, (∀ i t, F.v i t = 0) ∧ ∀ t, F.w t = 0

section Construction
variable (a : Four → T → K) (l : K) (P : Pt n T app K)

def profile (a : Four → T → K) (P : Pt n T app K) (i : Four) :=
  ∑ t, a i t * P.value (V i t)

variable (hy : Relates (support n T app) (fun j => weights n a l j * P.value j))
include hy

lemma row_value (i : Four) (j : Fin n) : P.value (Z i j) = profile a P i := by
  apply mul_left_cancel₀ (sign_ne i)
  change weights n a l (Z i j) * P.value (Z i j) = _
  refine Eq.trans (horizontal hy i j) ?_
  rw [profile,mul_sum]
  exact sum_congr rfl fun t _ => mul_assoc (sign K i) (a i t) (P.value (V i t))

lemma row_power (i : Four) : ∏ j : Fin n, P.value (Z i j) = (profile a P i)^n := by
  simp only [row_value a l P hy, prod_const, card_univ, Fintype.card_fin]

lemma column_value (t : T) :
    signed (fun i => a i t * P.value (V i t)) + l * P.value (X t) = 0 := by
  refine Eq.trans ?_ (vertical hy t)
  congr 1
  · exact sum_congr rfl fun i _ => (mul_assoc (sign K i) (a i t) (P.value (V i t))).symm
  cases app with
  | true => rfl
  | false => rw [x_vanish, mul_zero]; rfl

def pointState (hn : 0 < n) : State n app a l where
  r := profile a P
  v i t := P.value (V i t)
  w t := P.value (X t)
  h t := P.value (V 0 t) * (profile a P 0)^n
  line _ := rfl
  col := column_value a l P hy
  across i t := by rw [← row_power a l P hy,← row_power a l P hy]; exact across _ _ _ _
  minor := v_minor P
  cross := x_minor P
  stop := by
    intro ha t
    subst app
    rw [← row_power a l P hy]
    exact vanish_across P hn 0 t
  off := by intro ha;subst app; exact x_vanish P

end Construction

lemma rigid_smooth (hn : 0 < n) {a : Four → T → K} {l : K}
    (h : ∀ (L : Type) [Field L] [IsAlgClosed L] (f : K →+* L),
      Rigid n app (fun i t => f (a i t)) (f l)) :
    Smooth (support n T app) (weights n a l) := by
  intro L _ _ f P hy
  let b := fun i t => f (a i t)
  have hmap (j : Terms n T) : f (weights n a l j) = weights n b (f l) j := by
    rcases j with _|(_|_) <;> simp [weights,b,map_sign]
  simp only [hmap] at hy
  let F := pointState b (f l) P hy hn
  obtain ⟨hv,hw⟩ := h L f F
  have hv' (i t) : P.value (V i t) = 0 := hv i t
  rintro (⟨i,j⟩|⟨i,t⟩|t)
  · change P.value (Z i j) = _
    rw [row_value b (f l) P hy,profile]
    simp [hv']
  · exact hv i t
  exact hw t
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots

variable {T K : Type} [Fintype T] [Field K] {n : ℕ} {app : Bool}
  {a : Four → T → K} {l : K}

namespace State

variable (F : State n app a l)

lemma raised (i : Four) : (F.r i)^(n+1) = ∑ t, a i t * F.h t := by
  rw [pow_succ',F.line i]
  rw [sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_assoc,← F.line i, F.across]

lemma r_vanish (h : ∀ t, F.h t = 0) (i : Four) : F.r i = 0 := by
  by_contra hi
  apply pow_ne_zero (n+1) hi
  simp [F.raised,h]

lemma r_unit (h : ∃ t, F.h t ≠ 0) (hn : 0 < n) (i : Four) : F.r i ≠ 0 := by
  obtain ⟨t,ht⟩ := h
  intro hi
  exact ht (by rw [← F.across i t,hi,zero_pow hn.ne',mul_zero])

lemma signed_zero (ho : app = false) : signed F.r = 0 := by
  unfold signed
  simp only [F.line,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  have h := F.col t
  rw [F.off ho t,mul_zero,add_zero] at h
  exact h

lemma signed_rev (ho : app = false) (hn : 0 < n) (t : T) (ht : F.h t ≠ 0) :
    signed (fun i => a i t * rev (n+1) (F.r i)) = 0 := by
  have hv (i) : F.v i t = rev (n+1) (F.r i) * F.h t := by
    have hr := rev_mul (Nat.succ_pos n) (F.r_unit ⟨t,ht⟩ hn i)
    rw [Nat.succ_sub_one] at hr
    rw [← F.across i t, mul_comm (F.v i t), ← mul_assoc,hr,one_mul]
  have h := F.col t
  rw [F.off ho t,mul_zero,add_zero] at h
  apply mul_right_cancel₀ ht
  rw [zero_mul,signed,sum_mul]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h
  simp only [hv,mul_assoc]

end State
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots

variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] {b : Four → ZMod p}

def axisOne (b : Four → K) (d : K) (i : Four) (_ : Fin 1) := d + b i

def axisTwo (b : Four → K) (d e : K) (i : Four) : Fin 2 → K := ![d + b i,e + b i]

lemma one_smooth (hn : 0 < n) {d : ZMod p} (hd : Usable (n+1) b d) :
    Smooth (support n (Fin 1) false) (weights n (axisOne b d) 0) := by
  apply rigid_smooth hn
  intro L _ _ f F
  have hh : F.h 0 = 0 := by
    by_contra h
    apply usable_contradiction (Nat.succ_pos n) hd f F.r (F.h 0) h _ (F.signed_zero rfl)
    intro i
    rw [F.raised,Fintype.sum_unique,axisOne,map_add]
    rfl
  refine ⟨fun i t => ?_, F.off rfl⟩
  have hr := F.r_vanish (fun t => by rw [Subsingleton.elim t 0];exact hh) i
  rw [F.line,Fintype.sum_unique] at hr
  have hne : f (axisOne b d i (default : Fin 1)) ≠ 0 :=
    (map_ne_zero_iff f f.injective).mpr (hd.1 i)
  rw [Subsingleton.elim t (default : Fin 1)]
  exact (mul_eq_zero.mp hr).resolve_left hne

lemma signed_affine (b z : Four → K) (d : K) :
    signed (fun i => (d + b i) * z i) = d * signed z + signed (fun i => b i * z i) := by
  simp only [signed,add_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma affinity (b z : Four → K) (d e : K) (hne : d ≠ e)
    (hd : signed (fun i => (d + b i) * z i) = 0)
    (he : signed (fun i => (e + b i) * z i) = 0) :
    signed z = 0 ∧ signed (fun i => b i * z i) = 0 := by
  rw [signed_affine] at hd he
  have hz : (d-e) * signed z = 0 := by linear_combination hd - he
  have ht := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  rw [ht,mul_zero,zero_add] at hd
  exact ⟨ht,hd⟩

lemma two_zero [IsAlgClosed K] (hn : 0 < n) {d e : ZMod p}
    (hd : Usable (n+1) b d) (he : Usable (n+1) b e) (hde : d ≠ e)
    (hg : ¬Outlier (n+1) b) (f : ZMod p →+* K) {l : K}
    (F : State n false (fun i t => f (axisTwo b d e i t)) l) :
    ∀ t, F.h t = 0 := by
  have hr (i) : F.r i ^ (n+1) =
      (f d + f (b i)) * F.h 0 + (f e + f (b i)) * F.h 1 := by
    rw [F.raised,Fin.sum_univ_two]
    change f (d+b i) * F.h 0 + f (e+b i) * F.h 1 = _
    rw [map_add,map_add]
  have hb := F.signed_zero rfl
  by_cases h0 : F.h 0 = 0
  · by_cases h1 : F.h 1 = 0
    · intro t;fin_cases t
      · exact h0
      exact h1
    exact (usable_contradiction (Nat.succ_pos n) he f F.r _ h1
      (fun i => by rw [hr,h0,mul_zero,zero_add]) hb).elim
  by_cases h1 : F.h 1 = 0
  · exact (usable_contradiction (Nat.succ_pos n) hd f F.r _ h0
      (fun i => by rw [hr,h1,mul_zero,add_zero]) hb).elim
  have hu := F.signed_rev rfl hn 0 h0
  have hv := F.signed_rev rfl hn 1 h1
  change signed (fun i => f (d+b i) * rev (n+1) (F.r i)) = 0 at hu
  change signed (fun i => f (e+b i) * rev (n+1) (F.r i)) = 0 at hv
  simp only [map_add] at hu hv
  obtain ⟨hm,hw⟩ := affinity (f ∘ b) (fun i => rev (n+1) (F.r i)) (f d) (f e)
    (f.injective.ne hde) hu hv
  apply False.elim
  apply hg
  apply outlier_of_critical (Nat.succ_pos n) f F.r (f d * F.h 0 + f e * F.h 1)
    (F.h 0 + F.h 1) _ (F.r_unit ⟨0,h0⟩ hn) hb ((moment_one _).trans hm) hw
  intro i
  rw [hr]
  ring
end KmsFkm.Pencil

end
end

section
open Finset Filter KmsFkm.Toric
noncomputable section
namespace KmsFkm.Pencil
open Roots
variable {K : Type} [Field K] {n p : ℕ} [Fact p.Prime] {b : Four → ZMod p}

lemma no_pair {a : Four → Fin 2 → K} {app : Bool} {l : K}
    (F : State n app a l)
    (hA : ∀ i, a i 0 ≠ 0) (hB : ∀ i, a i 1 ≠ 0) (hN : ∀ i, a i 0 ≠ a i 1)
    (hD : ∀ i j, i ≠ j → a i 0*a j 1 - a j 0*a i 1 ≠ 0)
    (hh : ∀ t, F.h t = 0) :
    ∀ i t, F.v i t = 0 := by
  classical
  have h (i) : a i 0 * F.v i 0 + a i 1 * F.v i 1 = 0 := by
    have hu := F.r_vanish hh i
    rw [F.line,Fin.sum_univ_two] at hu
    exact hu
  have hz (i) : F.v i 0 = 0 ↔ F.v i 1 = 0 := by
    constructor
    · intro ht
      have he := h i
      rw [ht,mul_zero,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left (hB i)
    · intro ht
      have he := h i
      rw [ht,mul_zero,add_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (hA i)
  have hv (i) : F.v i 0 = 0 := by
    by_contra hn
    have hu : F.v i 1 ≠ 0 := mt (hz i).mpr hn
    have hx (j) (hj : j ≠ i) : F.v j 1 = 0 := by
      have hm : (a i 0*a j 1 - a j 0*a i 1) * (F.v i 0 * F.v j 1) = 0 := by
        linear_combination a j 1 * F.v j 1 * h i - a i 1 * F.v i 1 * h j -
          a i 1 * a j 0 * F.minor i j 0 1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left
        (hD i j (Ne.symm hj)))).resolve_left hn
    have hc (t) : sign K i * (a i t * F.v i t) + l * F.w t = 0 := by
      have ht := F.col t
      rw [signed,sum_eq_single_of_mem i (mem_univ _)] at ht
      · exact ht
      · intro j _ hj
        have ht' : F.v j t = 0 := by
          fin_cases t
          · exact (hz j).mpr (hx j hj)
          exact hx j hj
        simp [ht']
    apply mul_ne_zero (mul_ne_zero (sign_ne i) (sub_ne_zero.mpr (hN i))) (mul_ne_zero hn hu)
    linear_combination F.v i 1 * hc 0 - F.v i 0 * hc 1 + l * F.cross i 0 1
  intro i t
  fin_cases t
  · exact hv i
  exact (hz i).mp (hv i)

lemma two_smooth (hn : 0 < n) {d e : ZMod p} (hb : Function.Injective b)
    (hd : Usable (n+1) b d) (he : Usable (n+1) b e) (hne : d ≠ e)
    (app : Bool) (l : ZMod p) (hl : app = true → l ≠ 0)
    (hg : app = false → ¬Outlier (n+1) b) :
    Smooth (support n (Fin 2) app) (weights n (axisTwo b d e) l) := by
  apply rigid_smooth hn
  intro L _ _ f F
  have h0 (i) : f (axisTwo b d e i 0) ≠ 0 := (map_ne_zero_iff f f.injective).mpr (hd.1 i)
  have h1 (i) : f (axisTwo b d e i 1) ≠ 0 := (map_ne_zero_iff f f.injective).mpr (he.1 i)
  have h2 (i) : f (axisTwo b d e i 0) ≠ f (axisTwo b d e i 1) :=
    f.injective.ne (fun h => hne (add_right_cancel h))
  have h3 (i j) (hij : i ≠ j) :
      f (axisTwo b d e i 0)*f (axisTwo b d e j 1) -
      f (axisTwo b d e j 0)*f (axisTwo b d e i 1) ≠ 0 := by
    change f (d+b i)*f (e+b j) - f (d+b j)*f (e+b i) ≠ 0
    rw [← map_mul,← map_mul,← map_sub,map_ne_zero_iff f f.injective,
      show (d+b i)*(e+b j)-(d+b j)*(e+b i) = (d-e)*(b j-b i) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr (hb.ne (Ne.symm hij)))
  have hh : ∀ t, F.h t = 0 := by
    cases app
    · exact two_zero hn hd he hne (hg rfl) f F
    exact F.stop rfl
  have hv := no_pair F h0 h1 h2 h3 hh
  refine ⟨hv,fun t => ?_⟩
  by_cases ht : app = true
  · have hx := F.col t
    simp only [signed,hv,mul_zero,sum_const_zero,zero_add] at hx
    exact (mul_eq_zero.mp hx).resolve_left ((map_ne_zero_iff f f.injective).mpr (hl ht))
  exact F.off (Bool.eq_false_iff.mpr ht) t
end KmsFkm.Pencil

end
end
