import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

-- The closure argument and the finite reduction use the same integral row pairing.
namespace HomogeneousRows
open Finset
open scoped Classical
noncomputable section

abbrev Row (n : ℕ) := Fin n → ℤ
abbrev Vec (n : ℕ) := Fin n → ℚ
variable {n m l d : ℕ}

def dot (h x : Row n) : ℤ := ∑ j, h j * x j
def rat (h : Row n) : Vec n := fun j => (h j : ℚ)
def pairing (h : Vec n) (x : Row n) : ℚ := ∑ j, h j * (x j : ℚ)
def ordered (x : Row n) : Prop :=
  (∀ j, 0 < x j) ∧ ∀ j k, j ≤ k → x j ≤ x k
def closed (ds ls : Fin m → Row n) (i : Fin m) (f : Vec n) : Prop :=
  ∀ U : Submodule ℚ (Vec n), rat (ds i) ∈ U →
    (∀ j, rat (ds j) ∈ U → rat (ls j) ∈ U) → f ∈ U
def rel (ds ls : Fin m → Row n) (x : Row n) :=
  ∀ j, dot (ds j) x ∣ dot (ls j) x

lemma pair_rat (h x : Row n) : pairing (rat h) x = (dot h x : ℚ) := by
  simp [pairing,rat,dot]
lemma pair_add (h k : Vec n) (x : Row n) :
    pairing (h+k) x = pairing h x + pairing k x := by
  simp [pairing,add_mul,sum_add_distrib]
lemma pair_scale (c : ℚ) (h : Vec n) (x : Row n) :
    pairing (c • h) x = c * pairing h x := by
  simp [pairing, mul_assoc, Finset.mul_sum]
lemma rat_clear (c : ℚ) : (c.den : ℚ) * c = (c.num : ℚ) := by
  exact (mul_comm _ _).trans ((div_eq_iff (by exact_mod_cast c.den_nz : (c.den : ℚ) ≠ 0)).mp
    c.num_div_den).symm

def integralSpace (ds ls : Fin m → Row n) (i : Fin m) : Submodule ℚ (Vec n) := by
  let V : Set (Vec n) := {a | ∃ C : ℕ, 0 < C ∧ ∀ x, rel ds ls x → ∃ z : ℤ,
    (C : ℚ) * pairing a x = (dot (ds i) x : ℚ) * z}
  refine ⟨⟨⟨V,?_⟩,?_⟩,?_⟩
  · rintro a b ⟨C,hC,ha⟩ ⟨D,hD,hb⟩
    refine ⟨C*D,Nat.mul_pos hC hD,fun x hx => ?_⟩
    obtain ⟨t,ht⟩ := ha x hx
    obtain ⟨z,hz⟩ := hb x hx
    refine ⟨D*t+C*z,?_⟩
    rw [pair_add]
    push_cast
    linear_combination (D : ℚ)*ht + (C : ℚ)*hz
  · exact ⟨1,by decide, fun x _ => ⟨0,by simp [pairing]⟩⟩
  · rintro c a ⟨C,hC,ha⟩
    refine ⟨c.den*C,Nat.mul_pos (Nat.pos_of_ne_zero c.den_nz) hC,fun x hx => ?_⟩
    obtain ⟨t,ht⟩ := ha x hx
    refine ⟨c.num*t,?_⟩
    rw [pair_scale]
    push_cast
    calc
      _ = ((c.den : ℚ) * c) * ((C : ℚ) * pairing a x) := by ring
      _ = _ := by rw [rat_clear,ht];ring

lemma space_iff (ds ls : Fin m → Row n) (i : Fin m) (h : Row n) :
    rat h ∈ integralSpace ds ls i ↔
    ∃ C : ℕ, 0 < C ∧ ∀ x, rel ds ls x → dot (ds i) x ∣ (C : ℤ) * dot h x := by
  constructor
  · rintro ⟨C,hC,ha⟩
    refine ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨z,hz⟩ := ha x hx
    rw [pair_rat] at hz
    exact ⟨z,by exact_mod_cast hz⟩
  · rintro ⟨C,hC,ha⟩
    refine ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨z,hz⟩ := ha x hx
    exact ⟨z,by rw [pair_rat];exact_mod_cast hz⟩

lemma multiplier (ds ls : Fin m → Row n) (i : Fin m) (f : Row n)
    (hf : closed ds ls i (rat f)) :
    ∃ C : ℕ, 0 < C ∧ ∀ x, rel ds ls x → dot (ds i) x ∣ (C : ℤ) * dot f x := by
  apply (space_iff ds ls i f).mp
  apply hf
  · exact (space_iff ..).mpr ⟨1,by decide,fun x _ => by simp⟩
  · intro j hj
    obtain ⟨C,hC,h⟩ := (space_iff ..).mp hj
    refine (space_iff ..).mpr ⟨C,hC,fun x hx => ?_⟩
    exact (h x hx).trans (mul_dvd_mul_left _ (hx j))

def size (f : Row n) : ℕ := ∑ j, (f j).natAbs

lemma denom_ge (a x : Row n) (k : Fin n) (ha : ∀ j, 0 ≤ a j) (hk : 0 < a k)
    (hx : ordered x) : x k ≤ dot a x := by
  calc
    _ ≤ a k * x k := by simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a k from hk) (hx.1 k).le
    _ ≤ _ := Finset.single_le_sum (f := fun j => a j * x j)
      (fun j _ => mul_nonneg (ha j) (hx.1 j).le) (mem_univ k)

lemma size_bound (f x : Row n) (k : Fin n) (hf : ∀ j, k < j → f j = 0)
    (hx : ordered x) : |dot f x| ≤ (size f : ℤ) * x k := by
  unfold size dot
  rw [Nat.cast_sum,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum ?_
  intro j _
  by_cases h : k < j
  · simp [hf _ h]
  · rw [abs_mul,abs_of_pos (hx.1 j), Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (hx.2 _ _ (le_of_not_gt h)) (abs_nonneg _)

lemma quotientBound (ds ls : Fin m → Row n) (i : Fin m) (k : Fin n) (f : Row n)
    (ha : ∀ j, 0 ≤ ds i j) (hk : 0 < ds i k) (he : ∀ j, k < j → ds i j = 0 ∧ f j = 0)
    (hc : closed ds ls i (rat f))
    (hne : ¬ ∃ c : ℚ, rat f = fun j => c * rat (ds i) j) :
    ∃ C : ℕ, 0 < C ∧
      (∀ x, ordered x → rel ds ls x →
        ∃ q : ℤ, q.natAbs ≤ C * size f ∧ (C : ℤ) * dot f x = q * dot (ds i) x) ∧
      (∀ q : ℤ, ∃ j, (C : ℤ) * f j - q * ds i j ≠ 0) := by
  obtain ⟨C,hC,hm⟩ := multiplier ds ls i f hc
  refine ⟨C,hC,?_,?_⟩
  · intro x hx hrel
    obtain ⟨q,hq⟩ := hm x hrel
    rw [mul_comm _ q] at hq
    refine ⟨q,?_,hq⟩
    have hd := denom_ge (ds i) x k ha hk hx
    have hp := lt_of_lt_of_le (hx.1 k) hd
    have ht : (q.natAbs : ℤ) ≤ (C : ℤ) * (size f : ℤ) := by
      apply le_of_mul_le_mul_right _ hp
      rw [Int.natCast_natAbs]
      conv_lhs => rhs; rw [← abs_of_pos hp]
      rw [← abs_mul,← hq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (C:ℤ)),mul_assoc]
      exact mul_le_mul_of_nonneg_left ((size_bound f x k (fun j hj => (he j hj).2) hx).trans
        (mul_le_mul_of_nonneg_left hd (by positivity))) (by positivity)
    exact_mod_cast ht
  · intro q
    by_contra! h
    apply hne
    refine ⟨(q : ℚ) / C, ?_⟩
    funext j
    have hz : (C : ℚ) * f j = q * (ds i j : ℚ) := by exact_mod_cast sub_eq_zero.mp (h j)
    change (f j : ℚ) = (q : ℚ) / C * (ds i j : ℚ)
    field_simp
    linarith only [hz]

-- Clear denominators of a rational row with a single positive factor.
lemma commonDen (f : Vec n) :
    ∃ (D : ℕ) (u : Row n), 0 < D ∧ rat u = (D : ℚ) • f := by
  let D := ∏ j, (f j).den
  have hp : 0 < D := Finset.prod_pos fun j _ => (f j).den_pos
  have h (j : Fin n) : ∃ m : ℤ, (m : ℚ) = D * f j := by
    obtain ⟨k,hk⟩ := show (f j).den ∣ D from
      Finset.dvd_prod_of_mem (fun l => (f l).den) (mem_univ j)
    refine ⟨(f j).num * (k : ℤ),?_⟩
    rw [hk]
    push_cast
    rw [← rat_clear]
    ring
  choose u hu using h
  exact ⟨D,u,hp,funext hu⟩

lemma closed_scale (ds ls : Fin m → Row n) (i : Fin m) (f : Vec n)
    (hc : closed ds ls i f) (a : ℚ) : closed ds ls i (a • f) :=
  fun U hu h => U.smul_mem a (hc U hu h)

def axis (i : Fin n) : Row n := fun j => if i = j then 1 else 0
lemma axis_eval (i : Fin n) (x : Row n) : dot (axis i) x = x i := by simp [axis,dot]
lemma dot_sub (a b x : Row n) : dot (a - b) x = dot a x - dot b x := by
  simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul (a x : Row n) (c : ℤ) : dot (c • a) x = c * dot a x := by
  simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_swap (a b : Row n) : dot a b = dot b a := by
  simp only [dot,mul_comm]

def lin (h : Row n) : Vec n →ₗ[ℚ] ℚ where
  toFun v := pairing v h
  map_add' := fun x y => pair_add x y h
  map_smul' := fun a x => pair_scale a x h

lemma ker_iff (h x : Row n) : rat x ∈ (lin h).ker ↔ dot h x = 0 := by
  rw [LinearMap.mem_ker]
  change pairing (rat x) h = 0 ↔ _
  rw [pair_rat,dot_swap]
  norm_cast

lemma ker_bound (h : Row n) (hne : ∃ j, h j ≠ 0) :
    Module.finrank ℚ (lin h).ker < n := by
  obtain ⟨j,hj⟩ := hne
  have hlt : (lin h).ker < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro e
    have hw : rat (axis j) ∈ (lin h).ker := by rw [e]; trivial
    exact hj (by simpa only [dot_swap h,axis_eval] using (ker_iff ..).mp hw)
  simpa only [finrank_top, Vec, Module.finrank_pi, Fintype.card_fin] using
    Submodule.finrank_lt_finrank_of_lt hlt

-- Weak sign agreement allows zeros along the boundary of a cone.
def follows (a b : ℤ) := (0 ≤ a → 0 ≤ b) ∧ (a ≤ 0 → b ≤ 0)

lemma follows.trans {a b c : ℤ} (h : follows a b) (k : follows b c) :
    follows a c := ⟨k.1 ∘ h.1,k.2 ∘ h.2⟩

lemma follows.zero {a b : ℤ} (h : follows a b) (ha : a = 0) : b = 0 :=
  le_antisymm (h.2 ha.le) (h.1 ha.ge)

def equalSigns (H : Finset (Row n)) (x y : Row n) :=
  ∀ h ∈ H, follows (dot h x) (dot h y) ∧ follows (dot h y) (dot h x)

def signature (H : Finset (Row n)) (x : Row n) : H → Bool × Bool :=
  fun h => (decide (0 ≤ dot h.1 x),decide (dot h.1 x ≤ 0))

lemma signPool (U : Submodule ℚ (Vec n)) (H : Finset (Row n)) :
    ∃ V : Finset (Row n), ∀ x, rat x ∈ U → ∃ r ∈ V, rat r ∈ U ∧ equalSigns H x r := by
  classical
  let pick := fun s : H → Bool × Bool =>
    Classical.epsilon fun x : Row n => rat x ∈ U ∧ signature H x = s
  refine ⟨univ.image pick,fun x hx => ?_⟩
  let r := pick (signature H x)
  have hr : rat r ∈ U ∧ signature H r = signature H x :=
    Classical.epsilon_spec (show ∃ y, rat y ∈ U ∧ signature H y = signature H x from ⟨x,hx,rfl⟩)
  refine ⟨r,mem_image_of_mem pick (mem_univ _),hr.1,?_⟩
  intro h hh
  have he := congrFun hr.2 ⟨h,hh⟩
  simp only [signature, Prod.mk.injEq, decide_eq_decide] at he
  exact ⟨⟨he.1.mpr,he.2.mpr⟩,⟨he.1.mp,he.2.mp⟩⟩

def face (U : Submodule ℚ (Vec n)) (H : Finset (Row n)) (x : Row n) :=
  U ⊓ ⨅ h : H, ⨅ _ : dot h.1 x = 0, (lin h.1).ker

lemma face_iff (U : Submodule ℚ (Vec n)) (H : Finset (Row n)) (x : Row n)
    (v : Vec n) : v ∈ face U H x ↔ v ∈ U ∧ ∀ h ∈ H, dot h x = 0 → v ∈ (lin h).ker := by
  simp only [face, Submodule.mem_inf, Submodule.mem_iInf, Subtype.forall]

lemma face_drop {U : Submodule ℚ (Vec n)} {H : Finset (Row n)} {x z : Row n}
    (hx : rat x ∈ U) (hf : ∀ h ∈ H, follows (dot h x) (dot h z))
    (kill : ∃ h ∈ H, dot h x ≠ 0 ∧ dot h z = 0) :
    Module.finrank ℚ (face U H z) < Module.finrank ℚ (face U H x) := by
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · intro y hy
    obtain ⟨hu,h⟩ := (face_iff ..).mp hy
    exact (face_iff ..).mpr ⟨hu,fun a ha e => h a ha ((hf a ha).zero e)⟩
  · intro hle
    obtain ⟨a,ha,hx',hz⟩ := kill
    have hm : rat x ∈ face U H x :=
      (face_iff ..).mpr ⟨hx,fun a _ e => (ker_iff ..).mpr e⟩
    exact hx' ((ker_iff ..).mp (((face_iff ..).mp (hle hm)).2 a ha hz))

lemma separate {H : Finset (Row n)} (hH : ∀ i, axis i ∈ H) {x : Row n} (hx : x ≠ 0) :
    ∃ h ∈ H, dot h x ≠ 0 := by
  by_contra! h
  exact hx (funext fun i => by simpa [axis_eval] using h _ (hH i))

-- Subtract a maximal rational multiple of a representative. Clearing before
-- subtraction keeps the remainder integral, with at least one extra equality.
lemma peel {U : Submodule ℚ (Vec n)} {H : Finset (Row n)} {x r : Row n}
    (hH : ∀ i, axis i ∈ H) (hx : x ≠ 0) (hu : rat x ∈ U) (hr : rat r ∈ U)
    (hs : equalSigns H x r) :
    ∃ (A B : ℤ) (z : Row n), 0 < A ∧ 0 < B ∧ rat z ∈ U ∧
      (∀ h ∈ H, follows (dot h x) (dot h z)) ∧
      Module.finrank ℚ (face U H z) < Module.finrank ℚ (face U H x) ∧
      ∀ j, z j = A*x j - B*r j := by
  let T := H.filter (fun h => dot h x ≠ 0)
  obtain ⟨h,hh,hh'⟩ := separate hH hx
  have ht : T.Nonempty := ⟨h,mem_filter.mpr ⟨hh,hh'⟩⟩
  obtain ⟨p,hp,hmin⟩ := T.exists_min_image
    (fun a => ((|dot a x| : ℤ) : ℚ) / (|dot a r| : ℤ)) ht
  obtain ⟨hpH,hpx⟩ := mem_filter.mp hp
  have hpr : dot p r ≠ 0 := fun hz => hpx ((hs p hpH).2.zero hz)
  let A := |dot p r|
  let B := |dot p x|
  have ha : 0 < A := abs_pos.mpr hpr
  have hb : 0 < B := abs_pos.mpr hpx
  let z := A • x - B • r
  have he (a) : dot a z = A * dot a x - B * dot a r := by
    rw [dot_swap a z, dot_sub, dot_smul, dot_smul,dot_swap x,dot_swap r]
  have hz : rat z ∈ U := by
    have heq : rat z = (A : ℚ) • rat x - (B : ℚ) • rat r := by
      ext j
      simp [z,rat]
    rw [heq]
    exact U.sub_mem (U.smul_mem _ hu) (U.smul_mem _ hr)
  have hf : ∀ a ∈ H, follows (dot a x) (dot a z) := by
    intro a hall
    have hsig := (hs a hall).1
    rw [he]
    by_cases heq : dot a x = 0
    · rw [heq,hsig.zero heq]; simp [follows]
    have hne : dot a r ≠ 0 := fun hz => heq ((hs a hall).2.zero hz)
    have hmul : B * |dot a r| ≤ |dot a x| * A := by
      have he' : (B : ℚ) / A ≤ ((|dot a x| : ℤ) : ℚ) / (|dot a r| : ℤ) :=
        hmin a (mem_filter.mpr ⟨hall,heq⟩)
      have hq := (div_le_div_iff₀ (by exact_mod_cast ha)
        (by exact_mod_cast abs_pos.mpr hne : (0 : ℚ) < (|dot a r| : ℤ))).mp he'
      exact_mod_cast hq
    constructor
    · intro han
      rw [abs_of_nonneg (hsig.1 han),abs_of_nonneg han] at hmul
      linarith only [hmul]
    · intro han
      rw [abs_of_nonpos (hsig.2 han),abs_of_nonpos han] at hmul
      linarith only [hmul]
  have hk : dot p z = 0 := by
    rw [he]
    dsimp only [A,B]
    rcases le_total 0 (dot p x) with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg ((hs p hpH).1.1 h)]
      ring
    · rw [abs_of_nonpos h,abs_of_nonpos ((hs p hpH).1.2 h)]
      ring
  exact ⟨A,B,z,ha,hb,hz,hf,face_drop hu hf ⟨p,hpH,hpx,hk⟩,fun j => rfl⟩

-- Columns are integral generators. Reading them by rows gives the output map.
def act (A : Fin d → Row n) (x : Row d) : Row n := fun j => ∑ i, A i j * x i
def pull (A : Fin d → Row n) (h : Row n) : Row d := fun i => dot h (A i)
def outMat (A : Fin d → Row n) : Fin n → Row d := fun i j => A j i

lemma pull_eval (A : Fin d → Row n) (h : Row n) (x : Row d) :
    dot h (act A x) = dot (pull A h) x := by
  simp only [dot,act,pull,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma act_comp (A : Fin d → Row n) (B : Fin m → Row d) (z : Row m) :
    act A (act B z) = act (act A ∘ B) z := by
  funext j
  exact pull_eval B (outMat A j) z

lemma act_scale (A : Fin d → Row n) (r : ℤ) (x : Row d) :
    act A (r • x) = r • act A x := by
  funext j
  simp only [act,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma act_axes (x : Row n) : act (fun i => axis i) x = x := by
  ext j
  simp [axis,act]

lemma act_reorder (A : Fin d → Row n) (y : Row d) (e : Equiv.Perm (Fin d)) :
    act (A ∘ e) (y ∘ e) = act A y := by
  funext j
  exact Equiv.sum_comp e (fun i => A i j * y i)

def aligns (H : Finset (Row n)) (x : Row n) (A : Fin d → Row n) : Prop :=
  ∀ h ∈ H, ∀ i, follows (dot h x) (dot h (A i))

lemma generate {H : Finset (Row n)} {U : Submodule ℚ (Vec n)} {V : Finset (Row n)}
    (hH : ∀ i, axis i ∈ H)
    (hv : ∀ x, rat x ∈ U → ∃ r ∈ V, rat r ∈ U ∧ equalSigns H x r)
    (k : ℕ) (x : Row n) (hu : rat x ∈ U)
    (hK : Module.finrank ℚ (face U H x) ≤ k) :
    ∃ (d : ℕ) (A : Fin d → Row n) (y : Row d) (C : ℕ),
      d ≤ k ∧ (∀ i, A i ∈ V) ∧ aligns H x A ∧
      (∀ i, 0 < y i) ∧ 0 < C ∧ act A y = (C : ℤ) • x := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hx : x = 0
    · refine ⟨0,Fin.elim0,Fin.elim0,1,Nat.zero_le _,fun i => Fin.elim0 i,
        fun _ _ i => Fin.elim0 i,fun i => Fin.elim0 i,by decide,?_⟩
      ext j
      simp [act,hx]
    obtain ⟨r,hV,hr,hs⟩ := hv x hu
    obtain ⟨a,b,z,ha,hb,hz,hf,hlt,he⟩ := peel hH hx hu hr hs
    obtain ⟨d,A,y,C,hd,hA,hf',hp,hC,hact⟩ := ih _
      (lt_of_lt_of_le hlt hK) z hz le_rfl
    refine ⟨d+1,Fin.cons r A,Fin.cons ((C : ℤ)*b) y,C*a.toNat,by omega,?_,?_,?_,
      Nat.mul_pos hC (by omega),?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hV
      | succ i => simpa using hA i
    · intro h hh i
      cases i using Fin.cases with
      | zero => simpa using (hs _ hh).1
      | succ i => simpa using (hf _ hh).trans (hf' _ hh i)
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; positivity
      | succ i => simpa using hp i
    · funext j
      have heq := congrFun hact j
      simp only [act, Pi.smul_apply,smul_eq_mul,he] at heq
      simp only [act, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,
        smul_eq_mul, Nat.cast_mul, Int.toNat_of_nonneg ha.le, heq]
      ring

lemma generators (U : Submodule ℚ (Vec n)) (H : Finset (Row n)) (hH : ∀ i, axis i ∈ H) :
    ∃ V : Finset (Row n), ∀ x, x ≠ 0 → rat x ∈ U →
      ∃ (d : ℕ) (A : Fin d → Row n) (y : Row d) (C : ℕ),
        0 < d ∧ d ≤ Module.finrank ℚ U ∧ (∀ i, A i ∈ V) ∧ aligns H x A ∧
        ordered y ∧ 0 < C ∧ act A y = (C : ℤ) • x := by
  obtain ⟨V,hV⟩ := signPool U H
  refine ⟨V,?_⟩
  intro x hx hu
  have hm : Module.finrank ℚ (face U H x) ≤ Module.finrank ℚ U :=
    Submodule.finrank_mono (show face U H x ≤ U from inf_le_left)
  obtain ⟨d,A,y,C,hd,hA,hf,hy,hC,he⟩ := generate hH hV _ x hu hm
  have hd0 : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    subst d
    apply hx
    funext j
    have hj := congrFun he j
    simp [act] at hj
    exact hj.resolve_left (by omega)
  let e := Tuple.sort y
  refine ⟨d,A ∘ e,y ∘ e,C,hd0,hd,fun i => hA _,fun h hh i => hf h hh _,?_,hC,?_⟩
  · exact ⟨fun i => hy _,fun i j h => Tuple.monotone_sort y h⟩
  · exact (act_reorder A y e).trans he

def NN (a : Row d) := ∀ i, 0 ≤ a i
def Live (a : Row d) := ∃ i, 0 < a i
def Pos (z : Row d) := ∀ j, 0 < z j
def magn (A : Fin d → Row n) (h : Row n) : Row d := fun i => |pull A h i|

lemma dot_nn {a z : Row d} (ha : NN a) (hz : Pos z) : 0 ≤ dot a z :=
  sum_nonneg fun i _ => mul_nonneg (ha i) (hz i).le

lemma dot_pos {a z : Row d} (ha : NN a) (hz : Pos z) :
    0 < dot a z ↔ Live a := by
  constructor
  · intro he
    by_contra hn
    have h : a = 0 := by
      funext i
      exact le_antisymm (le_of_not_gt fun h => hn ⟨i,h⟩) (ha i)
    simp [h,dot] at he
  · rintro ⟨j,hj⟩
    exact sum_pos' (fun i _ => mul_nonneg (ha i) (hz i).le)
      ⟨j,mem_univ _,mul_pos hj (hz j)⟩

lemma dot_neg (a z : Row d) : dot (-a) z = -dot a z := by
  simp [dot,sum_neg_distrib]

lemma signed_abs {a z : Row d} (ha : NN a ∨ NN (-a)) (hz : Pos z) :
    |dot a z| = dot (fun i => |a i|) z := by
  rcases ha with h|h
  · rw [abs_of_nonneg (dot_nn h hz)]
    have he : (fun i => |a i|) = a := funext fun i => abs_of_nonneg (h i)
    rw [he]
  · have hn := dot_nn h hz
    rw [dot_neg] at hn
    have he : (fun i => |a i|) = -a := by
      funext i
      have hh : 0 ≤ -a i := h i
      exact abs_of_nonpos (by omega)
    rw [he,dot_neg,abs_of_nonpos (by omega)]

lemma constSign {A : Fin d → Row n} {H : Finset (Row n)} {x h : Row n}
    (ha : aligns H x A) (hh : h ∈ H) : NN (pull A h) ∨ NN (-(pull A h)) := by
  rcases le_total 0 (dot h x) with h0|h0
  · exact Or.inl fun i => (ha h hh i).1 h0
  · exact Or.inr fun i => neg_nonneg.mpr ((ha h hh i).2 h0)

lemma movable {a y z : Row d} (ha : NN a ∨ NN (-a)) (hy : Pos y) (hz : Pos z) :
    follows (dot a y) (dot a z) := by
  rcases ha with h|h
  · refine ⟨fun _ => dot_nn h hz, fun hh => ?_⟩
    exact le_of_not_gt fun hpos =>
      (not_lt_of_ge hh) ((dot_pos h hy).mpr ((dot_pos h hz).mp hpos))
  · have hneg := dot_nn h hz
    rw [dot_neg] at hneg
    refine ⟨fun hh => ?_,fun _ => by omega⟩
    by_contra! he
    have hpos := (dot_pos h hy).mpr ((dot_pos h hz).mp (by rw [dot_neg];omega))
    rw [dot_neg] at hpos
    omega

lemma signChange {A : Fin d → Row n} {H : Finset (Row n)} {x : Row n}
    (ha : aligns H x A) {y z : Row d} (hy : Pos y) (hz : Pos z) :
    equalSigns H (act A y) (act A z) := by
  intro h hh
  rw [pull_eval,pull_eval]
  exact ⟨movable (constSign ha hh) hy hz,movable (constSign ha hh) hz hy⟩

def Stable (P : Row n → Prop) := ∃ H, ∀ x y, P x → equalSigns H x y → P y

lemma sign_transfer {a b : ℤ} (h : follows a b ∧ follows b a) :
    (a = 0 → b = 0) ∧ (0 < a → 0 < b) ∧ (0 ≤ a → 0 ≤ b) :=
  ⟨fun he => h.1.zero he,fun ha => lt_of_not_ge fun hb => (not_le.mpr ha) (h.2.2 hb), h.1.1⟩

lemma stable_atom (h : Row n) (P : ℤ → Prop)
    (hp : ∀ a b, (follows a b ∧ follows b a) → P a → P b) :
    Stable (fun x => P (dot h x)) :=
  ⟨{h},fun _ _ hx he => hp _ _ (he h (mem_singleton_self h)) hx⟩

lemma stable_zero (h : Row n) : Stable (fun x => dot h x = 0) :=
  stable_atom h (· = 0) (fun _ _ hs => (sign_transfer hs).1)
lemma stable_pos (h : Row n) : Stable (fun x => 0 < dot h x) :=
  stable_atom h (0 < ·) (fun _ _ hs => (sign_transfer hs).2.1)

lemma stable_and {P Q : Row n → Prop} (hp : Stable P) (hq : Stable Q) :
    Stable fun x => P x ∧ Q x := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  exact ⟨A ∪ B,fun x y hx h => ⟨hA x y hx.1 (fun a ha => h a (mem_union_left _ ha)),
    hB x y hx.2 (fun a ha => h a (mem_union_right _ ha))⟩⟩

lemma stable_all {ι : Type} [Fintype ι] {P : ι → Row n → Prop} (h : ∀ i, Stable (P i)) :
    Stable (fun x => ∀ i, P i x) := by
  choose A hA using h
  exact ⟨univ.biUnion A,fun x y hx he i =>
    hA i x y (hx i) (fun a ha => he a (mem_biUnion.mpr ⟨i,mem_univ _,ha⟩))⟩

lemma stable_ordered : Stable (@ordered n) := by
  have hp : Stable (fun x : Row n => ∀ i, 0 < x i) := by
    apply stable_all (P := fun i x => 0 < x i)
    intro i
    simpa only [axis_eval] using stable_pos (axis i)
  apply stable_and hp
  apply stable_all (P := fun i x => ∀ j, i ≤ j → x i ≤ x j)
  intro i
  apply stable_all (P := fun j x => i ≤ j → x i ≤ x j)
  intro j
  refine ⟨{axis j - axis i},fun x y h he hij => ?_⟩
  have h1 := (he _ (mem_singleton_self _)).1.1
  simp only [dot_sub,axis_eval] at h1
  exact sub_nonneg.mp (h1 (sub_nonneg.mpr (h hij)))

abbrev Rules (n : ℕ) := Finset (Row n × Row n)
def checks (E : Rules n) (x : Row n) := ∀ p ∈ E, dot p.1 x ∣ dot p.2 x

lemma checks_scale {E : Rules n} {x : Row n} (hx : checks E x) (C : ℤ) :
    checks E (C • x) := by
  intro p hp
  rw [dot_swap _ (C • x), dot_swap p.2, dot_smul, dot_smul, dot_swap x, dot_swap x]
  exact mul_dvd_mul_left _ (hx p hp)

def ruleForms (E : Rules n) := E.image Prod.fst ∪ E.image Prod.snd

lemma mag_nn (A : Fin d → Row n) (h : Row n) : NN (magn A h) := fun _ => abs_nonneg _

lemma mag_div {A : Fin d → Row n} {E : Rules n} {x : Row n} (ha : aligns (ruleForms E) x A)
    (p : Row n × Row n) (hp : p ∈ E) (z : Row d) (hz : Pos z) :
    dot (magn A p.1) z ∣ dot (magn A p.2) z ↔ dot p.1 (act A z) ∣ dot p.2 (act A z) := by
  have h1 := constSign ha (show p.1 ∈ ruleForms E from mem_union_left _ (mem_image_of_mem _ hp))
  have h2 := constSign ha (show p.2 ∈ ruleForms E from mem_union_right _ (mem_image_of_mem _ hp))
  rw [pull_eval,pull_eval,show dot (magn A p.1) z = _ from (signed_abs h1 hz).symm,
    show dot (magn A p.2) z = _ from (signed_abs h2 hz).symm]
  simp only [Int.abs_eq_natAbs,Int.natCast_dvd_natCast,Int.natAbs_dvd_natAbs]

lemma orient {A : Fin d → Row n} {E : Rules n} {x : Row n} (ha : aligns (ruleForms E) x A)
    (y : Row d) (hy : Pos y) (he : checks E (act A y)) :
    ∃ (m : ℕ) (ds ls : Fin m → Row d),
      (∀ i, NN (ds i) ∧ NN (ls i) ∧ Live (ds i) ∧ Live (ls i)) ∧
      ∀ z : Row d, Pos z → (rel ds ls z ↔ checks E (act A z)) := by
  let J := E.filter (fun p => Live (magn A p.2))
  let e := J.equivFin.symm
  refine ⟨J.card,fun i => magn A (e i).val.1,fun i => magn A (e i).val.2,?_,?_⟩
  · intro i
    obtain ⟨hp,hl⟩ := mem_filter.mp (e i).property
    refine ⟨mag_nn _ _,mag_nn _ _,?_,hl⟩
    have hdiv := (mag_div ha _ hp y hy).mpr (he _ hp)
    have hpos := (dot_pos (mag_nn _ _) hy).mpr hl
    apply (dot_pos (mag_nn _ _) hy).mp
    have hn := dot_nn (mag_nn A (e i).val.1) hy
    by_contra! hz
    rw [le_antisymm hz hn,zero_dvd_iff] at hdiv
    omega
  · intro z hz
    constructor
    · intro hr p hp
      apply (mag_div ha p hp z hz).mp
      by_cases hl : Live (magn A p.2)
      · obtain ⟨i,hi⟩ := e.surjective ⟨p,mem_filter.mpr ⟨hp,hl⟩⟩
        have h := hr i
        dsimp only at h
        rw [hi] at h
        exact h
      · have hz0 := mt (dot_pos (mag_nn A p.2) hz).mp hl
        rw [le_antisymm (le_of_not_gt hz0) (dot_nn (mag_nn A p.2) hz)]
        exact dvd_zero _
    · intro he' i
      have hp := (mem_filter.mp (e i).property).1
      exact (mag_div ha _ hp z hz).mpr (he' _ hp)

-- For a last nonzero coefficient, resolve a failed closure test by finitely
-- many genuine homogeneous equations.
def finalAt (ds ls : Fin m → Row n) (i : Fin m) (k : Fin n) :=
  (∀ j, 0 ≤ ds i j ∧ 0 ≤ ls i j) ∧
  0 < ds i k ∧ Live (ls i) ∧ (∀ j, k < j → ds i j = 0) ∧
  (∀ f : Vec n, closed ds ls i f → (∀ j, k < j → f j = 0) →
    ∃ c : ℚ, f = fun j => c * rat (ds i) j)

lemma splitRows (ds ls : Fin m → Row n)
    (hn : ∀ i, NN (ds i) ∧ NN (ls i) ∧ Live (ds i) ∧ Live (ls i)) :
    (∃ last : Fin m → Fin n, ∀ i, finalAt ds ls i (last i)) ∨
      ∃ W : Finset (Row n), (∀ w ∈ W, ∃ j, w j ≠ 0) ∧
        ∀ x, ordered x → rel ds ls x → ∃ w ∈ W, dot w x = 0 := by
  have hl (i) : ∃ k, 0 < ds i k ∧ ∀ j, k < j → ds i j = 0 := by
    let S := univ.filter (fun j => 0 < ds i j)
    obtain ⟨j,hj⟩ := (hn i).2.2.1
    have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    refine ⟨S.max' hs,(mem_filter.mp (S.max'_mem hs)).2,fun l h => ?_⟩
    exact le_antisymm (le_of_not_gt fun hx => (not_le.mpr h)
      (S.le_max' l (mem_filter.mpr ⟨mem_univ _,hx⟩))) ((hn i).1 l)
  choose k hk he using hl
  by_cases hall : ∀ i, ∀ f : Vec n, closed ds ls i f → (∀ j, k i < j → f j = 0) →
      ∃ c : ℚ, f = fun j => c * rat (ds i) j
  · exact Or.inl ⟨k,fun i => ⟨fun j => ⟨(hn i).1 j,(hn i).2.1 j⟩,
      hk i,(hn i).2.2.2,he i,hall i⟩⟩
  right
  push Not at hall
  obtain ⟨i,f,hc,hz,hno⟩ := hall
  obtain ⟨D,u,hD,hu⟩ := commonDen f
  have hcl : closed ds ls i (rat u) := hu.symm ▸ closed_scale ds ls i f hc (D : ℚ)
  have hu0 (j) (hj : k i < j) : u j = 0 := by
    have h := congrFun hu j
    simpa [rat, hz j hj] using h
  have hnu : ¬ ∃ c : ℚ, rat u = fun j => c * rat (ds i) j := by
    rintro ⟨q,hq⟩
    apply hno (q / (D : ℚ))
    funext j
    have ha : (D : ℚ) * f j = q * rat (ds i) j := congrFun (hu.symm.trans hq) j
    change f j = q / (D : ℚ) * rat (ds i) j
    field_simp
    linarith only [ha]
  obtain ⟨C,_,hquot,hne⟩ := quotientBound ds ls i (k i) u (hn i).1 (hk i)
    (fun j hj => ⟨he i j hj,hu0 j hj⟩) hcl hnu
  let b : ℤ := (C * size u : ℕ)
  let row := fun q : ℤ => (C : ℤ) • u - q • ds i
  refine ⟨(Icc (-b) b).image row, ?_, ?_⟩
  · intro w hw
    obtain ⟨q,_,rfl⟩ := mem_image.mp hw
    exact hne q
  · intro x hx hr
    obtain ⟨q,hq,heq⟩ := hquot x hx hr
    have hqb : |q| ≤ b := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hq
    refine ⟨row q,mem_image_of_mem _ (mem_Icc.mpr (abs_le.mp hqb)),?_⟩
    dsimp only [row]
    rw [dot_sub,dot_smul,dot_smul,heq,sub_self]

structure Branch (n : ℕ) where
  d : ℕ
  m : ℕ
  ds : Fin m → Row d
  ls : Fin m → Row d
  last : Fin m → Fin d
  rays : Fin d → Row n

def term (t : Branch n) (y : Row t.d) := ordered y ∧ rel t.ds t.ls y

def sound (N : ℕ) (P Q : Row n → Prop) (t : Branch n) :=
  (0 < t.d ∧ t.d ≤ N) ∧ (∀ y, ordered y → P (act t.rays y)) ∧
  (∀ i, finalAt t.ds t.ls i (t.last i)) ∧
  ∀ y, term t y → Q (act t.rays y)

def represents (t : Branch n) (x : Row n) :=
  ∃ (y : Row t.d) (C : ℕ), 0 < C ∧ term t y ∧ act t.rays y = (C : ℤ) • x

lemma represents_scale {t : Branch n} {x : Row n} {C : ℕ} (hp : 0 < C)
    (h : represents t ((C : ℤ) • x)) : represents t x := by
  obtain ⟨y,D,hD,ht,he⟩ := h
  exact ⟨y,D*C,Nat.mul_pos hD hp,ht,by rw [he,smul_smul,Nat.cast_mul]⟩

def covers (N : ℕ) (P Q : Row n → Prop) (A : Fin d → Row n) (T : Row d → Prop) :=
  ∃ F : Finset (Branch n), ∀ x, T x →
    ∃ t ∈ F, sound N P Q t ∧ represents t (act A x)

def rules (ds ls : Fin m → Row d) : Rules d := univ.image (fun i => (ds i,ls i))
lemma rules_iff (ds ls : Fin m → Row d) (x : Row d) :
    checks (rules ds ls) x ↔ rel ds ls x := by
  constructor
  · intro h i
    exact h _ (mem_image_of_mem (fun i => (ds i,ls i)) (mem_univ i))
  · intro h p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact h i

def Reduce (N : ℕ) (P Q : Row n → Prop) (k : ℕ) :=
  ∀ (m : ℕ) (A : Fin m → Row n) (U : Submodule ℚ (Vec m)) (T : Row m → Prop)
    (E : Rules m), Module.finrank ℚ U ≤ k →
    Stable T → (∀ x, T x → x ≠ 0) → (∀ x, T x → P (act A x)) →
    (∀ x, T x → checks E x → Q (act A x)) →
    covers N P Q A (fun x => T x ∧ rat x ∈ U ∧ checks E x)

-- Either stop at this system or call the reduction on strict subspaces.
lemma onOrdered {N k : ℕ} {P Q : Row n → Prop}
    (ih : ∀ l < k, Reduce N P Q l)
    (A : Fin d → Row n) (ds ls : Fin m → Row d)
    (hd : 0 < d) (hdk : d ≤ k) (hk : k ≤ N)
    (hn : ∀ i, NN (ds i) ∧ NN (ls i) ∧ Live (ds i) ∧ Live (ls i))
    (hp : ∀ y, ordered y → P (act A y))
    (hq : ∀ y, ordered y → rel ds ls y → Q (act A y)) :
    covers N P Q A (fun y => ordered y ∧ rel ds ls y) := by
  rcases splitRows ds ls hn with ⟨last,ht⟩|⟨W,hw,hcut⟩
  · let b : Branch n := ⟨d,m,ds,ls,last,A⟩
    refine ⟨{b},fun y hy => ⟨b,mem_singleton_self _,?_,?_⟩⟩
    · exact ⟨⟨hd,hdk.trans hk⟩,hp,ht,fun y h => hq y h.1 h.2⟩
    · exact ⟨y,1,by decide,hy,by simp [b]⟩
  · have each (w : W) :
        covers N P Q A (fun y => ordered y ∧ rat y ∈ (lin w.val).ker ∧ checks (rules ds ls) y) := by
      have hl := ker_bound w.val (hw _ w.property)
      apply ih _ (lt_of_lt_of_le hl hdk) d A (lin w.val).ker ordered (rules ds ls) le_rfl
        stable_ordered _ hp
      · exact fun y hy hr => hq y hy ((rules_iff ..).mp hr)
      · intro y hy he
        have h := hy.1 ⟨0,hd⟩
        simp [he] at h
    unfold covers at each
    choose F hf using each
    refine ⟨univ.biUnion F,?_⟩
    rintro y ⟨hy,hr⟩
    obtain ⟨w,hmem,he⟩ := hcut y hy hr
    obtain ⟨t,hm,ht⟩ := hf ⟨w,hmem⟩ y ⟨hy,(ker_iff ..).mpr he,(rules_iff ..).mpr hr⟩
    exact ⟨t,mem_biUnion.mpr ⟨_,mem_univ _,hm⟩,ht⟩

lemma scaleSigns (H : Finset (Row m)) (x : Row m) {C : ℕ} (hc : 0 < C) :
    equalSigns H x ((C : ℤ) • x) := by
  intro h _
  have hp : 0 < (C : ℤ) := by exact_mod_cast hc
  rw [dot_swap h ((C : ℤ) • x),dot_smul,dot_swap x]
  exact ⟨⟨fun he => mul_nonneg hp.le he,fun he => mul_nonpos_of_nonneg_of_nonpos hp.le he⟩,
    ⟨fun he => nonneg_of_mul_nonneg_right he hp,
     fun he => nonpos_of_mul_nonpos_right he hp⟩⟩

lemma covers_mono {N : ℕ} {P Q : Row n → Prop} {A : Fin d → Row n}
    {T U : Row d → Prop} (h : covers N P Q A U) (le : ∀ x, T x → U x) :
    covers N P Q A T := by
  obtain ⟨F,hf⟩ := h
  exact ⟨F,fun x hx => hf x (le x hx)⟩

-- One tuple of generators suffices for its whole positive cone.
lemma coneCover {N k : ℕ} {P Q : Row n → Prop} (ih : ∀ l < k, Reduce N P Q l)
    (hk : k ≤ N) (A : Fin m → Row n) (T : Row m → Prop) (E : Rules m)
    (hp : ∀ x, T x → P (act A x)) (hq : ∀ x, T x → checks E x → Q (act A x))
    (H : Finset (Row m)) (hs : ∀ x y, T x → equalSigns H x y → T y)
    (B : Fin d → Row m) (hd : d ≤ k) :
    covers N P Q (act A ∘ B) (fun y =>
      0 < d ∧ ordered y ∧ T (act B y) ∧ checks E (act B y) ∧
      ∃ x, aligns (H ∪ ruleForms E) x B) := by
  by_cases h : ∃ y, 0 < d ∧ ordered y ∧ T (act B y) ∧ checks E (act B y) ∧
      ∃ x, aligns (H ∪ ruleForms E) x B
  · obtain ⟨y,hd0,hy,ht,he,x,ha⟩ := h
    have hs' (z) (hz : ordered z) : T (act B z) :=
      hs _ _ ht (signChange (show aligns H x B from
        fun h hh => ha h (mem_union_left _ hh)) hy.1 hz.1)
    obtain ⟨r,ds,ls,hn,hr⟩ := orient (show aligns (ruleForms E) x B from
        fun h hh => ha h (mem_union_right _ hh)) y hy.1 he
    have hP (z) (hz : ordered z) : P (act (act A ∘ B) z) := by
      rw [← act_comp]
      exact hp _ (hs' z hz)
    have hQ (z) (hz : ordered z) (hrel : rel ds ls z) : Q (act (act A ∘ B) z) := by
      rw [← act_comp]
      exact hq _ (hs' z hz) ((hr z hz.1).mp hrel)
    exact covers_mono (onOrdered ih _ ds ls hd0 hd hk hn hP hQ)
      (fun z hz => ⟨hz.2.1,(hr z hz.2.1.1).mpr hz.2.2.2.1⟩)
  · exact ⟨∅,fun y hy => (h ⟨y,hy⟩).elim⟩

lemma reduction (N : ℕ) (P Q : Row n → Prop) (k : ℕ) (hk : k ≤ N) :
    Reduce N P Q k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m A U T E hdim hst hne hp hq
    obtain ⟨H,hH⟩ := hst
    let R := (univ.image (@axis m)) ∪ (H ∪ ruleForms E)
    have hR (i) : axis i ∈ R := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    obtain ⟨V,hV⟩ := generators U R hR
    let Idx := Σ d : Fin (k+1), Fin d.val → ↥V
    let rays (i : Idx) := fun j => (i.2 j).val
    have each (i : Idx) := coneCover
      (fun l hl => ih l hl (le_trans hl.le hk)) hk A T E hp hq H hH (rays i)
      (Nat.le_of_lt_succ i.1.isLt)
    unfold covers at each
    choose F hf using each
    refine ⟨univ.biUnion F,?_⟩
    rintro x ⟨ht,hu,he⟩
    obtain ⟨d,B,y,C,hd,hdu,hb,ha,hy,hC,hact⟩ := hV x (hne _ ht) hu
    let ix : Idx := ⟨⟨d,Nat.lt_succ_of_le (hdu.trans hdim)⟩,fun j => ⟨B j,hb j⟩⟩
    have ht' : T (act B y) := by rw [hact];exact hH _ _ ht (scaleSigns H x hC)
    have he' : checks E (act B y) := by rw [hact];exact checks_scale he _
    have ha' : aligns (H ∪ ruleForms E) x B := fun h hh => ha h (mem_union_right _ hh)
    obtain ⟨t,hm,hs,hr⟩ := hf ix y ⟨hd,hy,ht',he',x,ha'⟩
    refine ⟨t,mem_biUnion.mpr ⟨ix,mem_univ _,hm⟩,hs,represents_scale hC ?_⟩
    change represents t (act (act A ∘ B) y) at hr
    rw [← act_comp,hact,act_scale] at hr
    exact hr

-- Positive gcd tests use a sum of coordinatewise multiples. The accumulator
-- in the fold contributes a separate summand, zero at the root.
def gcdAt (r : List (Row n)) (x : Row n) : ℕ :=
  (r.map (fun h => (dot h x).natAbs)).foldl Nat.gcd 0

lemma fold_div (a : ℕ) (r : List (Row n)) (x : Row n) (D : ℤ) :
    D ∣ ((r.map (fun h => (dot h x).natAbs)).foldl Nat.gcd a : ℕ) ↔
      D ∣ (a : ℤ) ∧ ∀ h ∈ r, D ∣ dot h x := by
  induction r generalizing a with
  | nil => simp
  | cons h r ih =>
    simp only [List.map_cons, List.foldl_cons, ih, List.forall_mem_cons]
    have e : D ∣ (↑(a.gcd (dot h x).natAbs) : ℤ) ↔ D ∣ (a : ℤ) ∧ D ∣ dot h x := by
      simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.dvd_gcd_iff]
    rw [e,and_assoc]

lemma combination (a : ℕ) (r : List (Row n)) (x : Row n) (N : ℤ)
    (hd : (↑((r.map (fun h => (dot h x).natAbs)).foldl Nat.gcd a) : ℤ) ∣ N) :
    ∃ (w : ℤ) (z : Fin r.length → ℤ), (a : ℤ) ∣ w ∧
      (∀ j, dot (r.get j) x ∣ z j) ∧ N = w + ∑ j, z j := by
  induction r generalizing a with
  | nil =>
    refine ⟨N,fun _ => 0,hd,?_,by simp⟩
    exact fun j => Fin.elim0 j
  | cons h r ih =>
    let b := (dot h x).natAbs
    obtain ⟨u,z,hu,hz,he⟩ := ih (a.gcd b) hd
    obtain ⟨k,hk⟩ := hu
    let s := (a : ℤ) * Nat.gcdA a b * k
    let t := (b : ℤ) * Nat.gcdB a b * k
    have hut : u = s+t := by rw [hk,Nat.gcd_eq_gcd_ab,add_mul]
    refine ⟨s,Fin.cons t z,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        have hv : dot h x ∣ (b : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
        simpa using (show dot h x ∣ t from dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv _) _)
      | succ j => simpa using hz j
    · change N = s + ∑ j : Fin (r.length+1), Fin.cons t z j
      rw [he,hut, Fin.sum_univ_succ]
      simp [add_assoc]

lemma gcd_yes (r : List (Row n)) (x : Row n) (N : ℤ) :
    (gcdAt r x : ℤ) ∣ N ↔
      ∃ z : Fin r.length → ℤ, N = ∑ j, z j ∧ ∀ j, dot (r.get j) x ∣ z j := by
  constructor
  · intro hd
    obtain ⟨w,z,hw,hz,he⟩ := combination 0 r x N hd
    simp only [Nat.cast_zero,zero_dvd_iff] at hw
    exact ⟨z,by simpa [hw] using he,hz⟩
  · rintro ⟨z,he,hz⟩
    rw [he]
    have ha := ((fold_div 0 r x (gcdAt r x : ℤ)).mp (dvd_refl _)).2
    exact Finset.dvd_sum fun j _ => (ha _ (r.get_mem j)).trans (hz j)

lemma gcd_no (r : List (Row n)) (x : Row n) (N : ℤ) :
    (¬ (gcdAt r x : ℤ) ∣ N) ↔
      ∃ D R : ℤ, 0 < R ∧ 0 < D-R ∧ D ∣ N-R ∧ ∀ j, D ∣ dot (r.get j) x := by
  constructor
  · intro hn
    have ex : ∃ D : ℤ, 0 < D ∧ D ∣ (gcdAt r x : ℤ) ∧ ¬ D ∣ N := by
      by_cases h : gcdAt r x = 0
      · simp only [h,Nat.cast_zero,zero_dvd_iff] at hn
        refine ⟨((N.natAbs + 1 : ℕ) : ℤ), by positivity, by simp [h],?_⟩
        intro hu
        have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hu)
        omega
      · exact ⟨_,by positivity,dvd_refl _,hn⟩
    obtain ⟨D,hD,hd,hnd⟩ := ex
    have hr := Int.emod_nonneg N hD.ne'
    have hs := Int.emod_lt_of_pos N hD
    have hz : N % D ≠ 0 := fun he => hnd (Int.dvd_iff_emod_eq_zero.mpr he)
    refine ⟨D,N % D,by omega,by omega,?_,?_⟩
    · refine ⟨N / D,?_⟩
      linarith only [Int.emod_add_mul_ediv N D]
    · exact fun j => ((fold_div 0 r x D).mp hd).2 _ (r.get_mem j)
  · rintro ⟨D,R,hr,hD,hd,h⟩ hm
    have hh : D ∣ (gcdAt r x : ℤ) := by
      apply (fold_div 0 r x D).mpr
      refine ⟨by simp,?_⟩
      intro a ha
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
      exact h j
    have hR : D ∣ R := by simpa using dvd_sub (hh.trans hm) hd
    have he := Int.le_of_dvd hr hR
    omega

-- Conjunctions of homogeneous sign conditions and ordinary divisibilities.
def basic (P : Row m → Prop) :=
  ∃ (T : Row m → Prop) (E : Rules m), Stable T ∧ ∀ x, P x ↔ T x ∧ checks E x

lemma trivial_basic {P : Row m → Prop} (hp : Stable P) : basic P :=
  ⟨P,∅,hp,fun x => by simp [checks]⟩

lemma basic_div (a b : Row m) : basic (fun x => dot a x ∣ dot b x) := by
  refine ⟨fun _ => True,{(a,b)},⟨∅,fun _ _ _ _ => trivial⟩,?_⟩
  intro x
  simp [checks]

lemma basic_and {P Q : Row m → Prop} (hp : basic P) (hq : basic Q) :
    basic fun x => P x ∧ Q x := by
  obtain ⟨A,E,hA,hE⟩ := hp
  obtain ⟨B,F,hB,hF⟩ := hq
  refine ⟨_,E ∪ F,stable_and hA hB,?_⟩
  intro x
  have he : checks (E ∪ F) x ↔ checks E x ∧ checks F x := by
    constructor
    · exact fun h => ⟨fun p hp => h p (mem_union_left _ hp), fun p hp => h p (mem_union_right _ hp)⟩
    · rintro ⟨h,h'⟩ p hp
      exact (mem_union.mp hp).elim (h p) (h' p)
  dsimp only
  rw [he,hE,hF]
  exact and_and_and_comm

lemma basic_all {ι : Type} [Fintype ι] {P : ι → Row m → Prop} (h : ∀ i, basic (P i)) :
    basic (fun x => ∀ i, P i x) := by
  choose T E hT hE using h
  refine ⟨_,univ.biUnion E,stable_all hT,?_⟩
  intro x
  constructor
  · intro hx
    refine ⟨fun i => ((hE i x).mp (hx i)).1,?_⟩
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact ((hE i x).mp (hx i)).2 p hi
  · rintro ⟨ht,he⟩ i
    exact (hE i x).mpr ⟨ht i,fun p hp => he p (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)⟩

lemma dot_total {ι : Type} [Fintype ι] (u : ι → Row m) (x : Row m) :
    dot (∑ j, u j) x = ∑ j, dot (u j) x := by
  simp only [dot,Finset.sum_apply,Finset.sum_mul]
  rw [sum_comm]

abbrev Slot (r : List (Row n)) := Fin r.length ⊕ Fin 2

def certificate (r : List (Row n)) (b : Row n) (flag : Bool)
    (x : Row n) (u : Slot r → ℤ) : Prop :=
  if flag = true then
    dot b x = ∑ j : Fin r.length, u (.inl j) ∧
      ∀ j, dot (r.get j) x ∣ u (.inl j)
  else
    0 < u (.inr 1) ∧ 0 < u (.inr 0) - u (.inr 1) ∧
    u (.inr 0) ∣ dot b x - u (.inr 1) ∧
    ∀ j, u (.inr 0) ∣ dot (r.get j) x

lemma cert_iff (r : List (Row n)) (b : Row n) (flag : Bool) (x : Row n) :
    ((gcdAt r x : ℤ) ∣ dot b x ↔ flag = true) ↔ ∃ u, certificate r b flag x u := by
  cases flag with
  | true =>
    simp only [certificate,↓reduceIte,iff_true]
    rw [gcd_yes]
    constructor
    · rintro ⟨z,hz,hd⟩
      exact ⟨Sum.elim z (fun _ => 0),hz,hd⟩
    · rintro ⟨u,hu,hd⟩
      exact ⟨fun j => u (.inl j),hu,hd⟩
  | false =>
    simp only [certificate,Bool.false_eq_true,↓reduceIte,iff_false]
    rw [gcd_no]
    constructor
    · rintro ⟨D,R,hr,hD,hdr,h⟩
      let u : Slot r → ℤ := Sum.elim (fun _ => 0) (fun j => if j = 0 then D else R)
      exact ⟨u,by simpa [u] using And.intro hr (And.intro hD (And.intro hdr h))⟩
    · rintro ⟨u,h⟩
      exact ⟨u (.inr 0),u (.inr 1),h⟩

lemma cert_basic (A : Fin m → Row n) (r : List (Row n)) (b : Row n) (flag : Bool)
    (w : Slot r → Fin m) :
    basic (fun z => certificate r b flag (act A z) (fun j => z (w j))) := by
  let u (i : Slot r) := axis (w i)
  cases flag with
  | true =>
    let a := pull A b - ∑ j : Fin r.length, u (.inl j)
    have ha := trivial_basic (stable_zero a)
    have hd := basic_all (P := fun (j : Fin r.length) z =>
      dot (pull A (r.get j)) z ∣ dot (u (.inl j)) z) (fun j => basic_div _ _)
    simpa only [a,u,certificate,↓reduceIte,pull_eval,dot_sub,dot_total,axis_eval,sub_eq_zero]
      using basic_and ha hd
  | false =>
    have h1 := trivial_basic (stable_pos (u (.inr 1)))
    have h2 := trivial_basic (stable_pos (u (.inr 0) - u (.inr 1)))
    have h3 := basic_div (u (.inr 0)) (pull A b - u (.inr 1))
    have h4 := basic_all (P := fun (j : Fin r.length) z =>
      dot (u (.inr 0)) z ∣ dot (pull A (r.get j)) z) (fun j => basic_div _ _)
    simpa only [certificate, Bool.false_eq_true,↓reduceIte,pull_eval,u,dot_sub,axis_eval]
      using basic_and h1 (basic_and h2 (basic_and h3 h4))

def baseOK (zero pos : List (Row n)) (x : Row n) :=
  (∀ j, 0 < x j) ∧ (∀ h ∈ zero, dot h x = 0) ∧ (∀ h ∈ pos, 0 < dot h x)
def target (zero pos : List (Row n)) (r : Fin l → List (Row n))
    (b : Fin l → Row n) (flag : Fin l → Bool) (x : Row n) :=
  (∀ j, 0 < x j) ∧ (∀ h ∈ zero, dot h x = 0) ∧ (∀ h ∈ pos, 0 < dot h x) ∧
    ∀ i, ((gcdAt (r i) x : ℤ) ∣ dot (b i) x ↔ flag i = true)

lemma base_stable (A : Fin m → Row n) (zero pos : List (Row n)) :
    Stable (fun z => baseOK zero pos (act A z)) := by
  have h₁ := stable_all (P := fun j z => 0 < dot (outMat A j) z)
    (fun j => stable_pos _)
  have h₂ := stable_all (P := fun j z => dot (pull A (zero.get j)) z = 0)
    (fun j => stable_zero _)
  have h₃ := stable_all (P := fun j z => 0 < dot (pull A (pos.get j)) z)
    (fun j => stable_pos _)
  have he : (fun z => baseOK zero pos (act A z)) =
      (fun z => (∀ j, 0 < dot (outMat A j) z) ∧
        (∀ j, dot (pull A (zero.get j)) z = 0) ∧ ∀ j, 0 < dot (pull A (pos.get j)) z) := by
    funext z
    apply propext
    constructor
    · rintro ⟨h0,hh,hp⟩
      exact ⟨h0,fun j => (pull_eval A _ z).symm.trans (hh _ (zero.get_mem j)),
        fun j => by rw [← pull_eval]; exact hp _ (pos.get_mem j)⟩
    · rintro ⟨h0,hh,hp⟩
      refine ⟨h0,?_,?_⟩
      · intro a ha
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
        rw [pull_eval]
        exact hh j
      · intro a ha
        obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
        rw [pull_eval]
        exact hp j
  rw [he]
  exact stable_and h₁ (stable_and h₂ h₃)

def allowance (r : Fin l → List (Row n)) : ℕ := n + ∑ i, (2 * (r i).length + 2)

-- Use one slot per summand and two slots for a divisor and remainder.
abbrev AllSlots (r : Fin l → List (Row n)) :=
  Fin n ⊕ (Σ i : Fin l, Slot (r i))

lemma allocate (r : Fin l → List (Row n)) :
    Fintype.card (AllSlots r) ≤ allowance r := by
  simp only [AllSlots, Slot, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, allowance]
  exact Nat.add_le_add_left (sum_le_sum (fun i _ => by omega)) _

lemma family (zero pos : List (Row n)) (r : Fin l → List (Row n))
    (b : Fin l → Row n) (flag : Fin l → Bool) (hn : 0 < n) :
    ∃ F : Finset (Branch n),
      (∀ t ∈ F, sound (allowance r) (baseOK zero pos) (target zero pos r b flag) t) ∧
      ∀ x, target zero pos r b flag x → ∃ t ∈ F, represents t x := by
  classical
  let m := Fintype.card (AllSlots r)
  let e : AllSlots r ≃ Fin m := Fintype.equivFin _
  let A := fun (j : Fin m) (i : Fin n) => axis (e (.inl i)) j
  let w := fun (i : Fin l) (j : Slot (r i)) => e (.inr ⟨i,j⟩)
  have recover (z : Row m) (i : Fin n) : act A z i = z (e (.inl i)) :=
    axis_eval (e (.inl i)) z
  let P := baseOK zero pos
  let Q := target zero pos r b flag
  let test (i : Fin l) (z : Row m) :=
    certificate (r i) (b i) (flag i) (act A z) (fun j => z (w i j))
  have ht (i) : basic (test i) := cert_basic A (r i) (b i) (flag i) (w i)
  obtain ⟨T,E,hs,he⟩ := basic_all ht
  let T' := fun z => P (act A z) ∧ T z
  have hst : Stable T' := stable_and (base_stable A zero pos) hs
  have hnz (z) (hz : T' z) : z ≠ 0 := by
    intro hz0
    have hpos := hz.1.1 ⟨0,hn⟩
    simp [hz0,act] at hpos
  have hsound (z) (hz : T' z) (hrel : checks E z) : Q (act A z) := by
    refine ⟨hz.1.1,hz.1.2.1,hz.1.2.2,fun i => ?_⟩
    exact (cert_iff ..).mpr ⟨_, ((he z).mpr ⟨hz.2,hrel⟩) i⟩
  have htop : Module.finrank ℚ (⊤ : Submodule ℚ (Vec m)) ≤ m := by
    simp [finrank_top, Vec]
  obtain ⟨F,hF⟩ := reduction (allowance r) P Q m (allocate r) m A ⊤ T' E
    htop hst hnz (fun _ h => h.1) hsound
  refine ⟨F.filter (sound (allowance r) P Q),fun t ht => (mem_filter.mp ht).2,?_⟩
  intro x hx
  choose u hu using fun i => (cert_iff (r i) (b i) (flag i) x).mp (hx.2.2.2 i)
  let data : AllSlots r → ℤ := Sum.elim x (fun s => u s.1 s.2)
  let z : Row m := fun j => data (e.symm j)
  have ha : act A z = x := by
    funext j
    rw [recover]
    simp [z,data]
  have htest (i) : test i z := by
    have heq : (fun j => z (w i j)) = u i := by
      funext j
      simp [z,w,data]
    unfold test
    rw [heq,ha]
    exact hu i
  obtain ⟨hz,hrel⟩ := (he z).mp htest
  have hz' : T' z := ⟨by rw [ha]; exact ⟨hx.1,hx.2.1,hx.2.2.1⟩,hz⟩
  obtain ⟨t,ht,hvalid,hw⟩ := hF z ⟨hz',by trivial,hrel⟩
  rw [ha] at hw
  exact ⟨t,mem_filter.mpr ⟨ht,hvalid⟩,hw⟩

end
end HomogeneousRows
open HomogeneousRows

theorem Conjectures.LonelyRunner.HomogeneousDivisibilityReduction : (by
  classical
  exact
    let Row : ℕ → Type := fun n => Fin n → ℤ
    let dot : (n : ℕ) → Row n → Row n → ℤ := fun n h x => ∑ j, h j * x j
    let rat : (n : ℕ) → Row n → (Fin n → ℚ) := fun n h j => (h j : ℚ)
    let ordered : (n : ℕ) → Row n → Prop := fun n x =>
      (∀ j, 0 < x j) ∧ ∀ j k, j ≤ k → x j ≤ x k
    let closure : (n m : ℕ) → (Fin m → Row n) → (Fin m → Row n) →
        Fin m → (Fin n → ℚ) → Prop :=
      fun n m ds ls i f => ∀ U : Submodule ℚ (Fin n → ℚ),
        rat n (ds i) ∈ U →
        (∀ j, rat n (ds j) ∈ U → rat n (ls j) ∈ U) → f ∈ U
    (∀ (n m : ℕ) (ds ls : Fin m → Row n) (i : Fin m) (f : Row n),
      closure n m ds ls i (rat n f) →
      ∃ C : ℕ, 0 < C ∧ ∀ x : Row n,
        (∀ j, dot n (ds j) x ∣ dot n (ls j) x) →
        dot n (ds i) x ∣ (C : ℤ) * dot n f x) ∧
    (∀ (n m : ℕ) (ds ls : Fin m → Row n) (i : Fin m) (k : Fin n) (f : Row n),
      (∀ j, 0 ≤ ds i j) → 0 < ds i k →
      (∀ j, k < j → ds i j = 0 ∧ f j = 0) →
      closure n m ds ls i (rat n f) →
      (¬ ∃ c : ℚ, rat n f = fun j => c * rat n (ds i) j) →
      ∃ C : ℕ, 0 < C ∧
        (∀ x : Row n, ordered n x →
          (∀ j, dot n (ds j) x ∣ dot n (ls j) x) →
          ∃ q : ℤ, q.natAbs ≤ C * (∑ j, (f j).natAbs) ∧
            (C : ℤ) * dot n f x = q * dot n (ds i) x) ∧
        (∀ q : ℤ, ∃ j, (C : ℤ) * f j - q * ds i j ≠ 0)) ∧
    (∀ (n l : ℕ) (zero pos : List (Row n))
        (gRows : Fin l → List (Row n)) (num : Fin l → Row n) (tag : Fin l → Bool),
      0 < n →
      let g : List (Row n) → Row n → ℕ := fun rows x =>
        (rows.map (fun h => (dot n h x).natAbs)).foldl Nat.gcd 0
      let holds : Row n → Prop := fun x =>
        (∀ j, 0 < x j) ∧ (∀ h ∈ zero, dot n h x = 0) ∧ (∀ h ∈ pos, 0 < dot n h x) ∧
        (∀ i, (((g (gRows i) x : ℤ) ∣ dot n (num i) x) ↔ tag i = true))
      ∃ (s : ℕ) (d m : Fin s → ℕ)
        (ds ls : (j : Fin s) → Fin (m j) → Row (d j))
        (last : (j : Fin s) → Fin (m j) → Fin (d j))
        (out : (j : Fin s) → Fin n → Row (d j)),
        let eval : (j : Fin s) → Row (d j) → Row n :=
          fun j y i => dot (d j) (out j i) y
        let term : (j : Fin s) → Row (d j) → Prop :=
          fun j y => ordered (d j) y ∧
            ∀ i, dot (d j) (ds j i) y ∣ dot (d j) (ls j i) y
        (∀ j, 0 < d j ∧ d j ≤ n + ∑ i, (2 * (gRows i).length + 2)) ∧
        (∀ j, ∀ y : Row (d j), ordered (d j) y →
          (∀ i, 0 < dot (d j) (out j i) y) ∧
          (∀ h ∈ zero, dot n h (eval j y) = 0) ∧
          (∀ h ∈ pos, 0 < dot n h (eval j y))) ∧
        (∀ j i, (∀ k, 0 ≤ ds j i k ∧ 0 ≤ ls j i k) ∧
          0 < ds j i (last j i) ∧ (∃ k, 0 < ls j i k) ∧
          (∀ k, last j i < k → ds j i k = 0) ∧
          (∀ f : Fin (d j) → ℚ,
            closure (d j) (m j) (ds j) (ls j) i f →
            (∀ k, last j i < k → f k = 0) →
            ∃ c : ℚ, f = fun k => c * rat (d j) (ds j i) k)) ∧
        (∀ x : Row n, holds x →
          ∃ (j : Fin s) (y : Row (d j)) (C : ℕ), 0 < C ∧ term j y ∧
            ∀ i, eval j y i = (C : ℤ) * x i) ∧
        (∀ (j : Fin s) (y : Row (d j)), term j y → holds (eval j y)))) := by
  classical
  intro Row₀ dot₀ rat₀ ord₀ closure₀
  refine ⟨?_,?_,?_⟩
  · intro n m ds ls i f hc
    exact multiplier ds ls i f hc
  · intro n m ds ls i k f ha hk he hc hne
    exact quotientBound ds ls i k f ha hk he hc hne
  intro n l zero pos gRows num tag hn g holds
  obtain ⟨F,hF,hx⟩ := family zero pos gRows num tag hn
  let e := F.equivFin.symm
  let t := fun i => (e i).val
  refine ⟨F.card,fun i => (t i).d,fun i => (t i).m,fun i => (t i).ds,
    fun i => (t i).ls,fun i => (t i).last,fun i => outMat (t i).rays,?_⟩
  intro eval test
  have valid (j) := hF (t j) (e j).property
  refine ⟨fun j => (valid j).1, fun j => (valid j).2.1,
    fun j => (valid j).2.2.1, ?_, fun j => (valid j).2.2.2⟩
  intro x h
  obtain ⟨u,hu,hw⟩ := hx x h
  obtain ⟨j,hj⟩ := e.surjective ⟨u,hu⟩
  have ht : t j = u := congrArg Subtype.val hj
  rw [← ht] at hw
  obtain ⟨y,C,hC,hterm,he⟩ := hw
  exact ⟨j,y,C,hC,hterm,fun i => congrFun he i⟩
