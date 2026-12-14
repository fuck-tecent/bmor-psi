import Mathlib
import Conjectures.Erdos.P52.Part034

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ChartExpansion
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading AuxiliaryVariable
open Finsupp (weight)

abbrev R (ι K : Type) [Field K] := MvPolynomial (Slot ι) K
abbrev S (ι K : Type) [Field K] := MvPolynomial (Slot ι ⊕ Unit) K
abbrev Ex (ι : Type) := Slot ι →₀ ℕ

variable {ι α β K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {g : GroupAt ι p (R ι K)} {d a : ℤ} {w : α → ℤ}

def pull (g : GroupAt ι p (Poly α K)) := aeval (R:=K) (project g)

def expand (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) :=
  pull (integral p (R ι K) g * chart p X)

def withVar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) (e : Option ι) :=
  pull (integral p (S ι K) g * move e (root ι p (axis _ _)) * chart p (side K))

def term (K : Type) [Field K] (v : α →₀ ℕ) : Poly α K := monomial v 1

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma pull_map (φ : Poly α K →+* Poly β K) (hc : ∀ a, φ (C a) = C a)
    (g : GroupAt ι p (Poly α K)) (f : R ι K) :
    φ (pull g f) = pull (act φ g) f := by
  have he : φ.comp (pull g).toRingHom = (pull (act φ g)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [pull,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        aeval_C,algebraMap_eq,hc]
    intro i
    simp [pull,act_project]
  exact DFunLike.congr_fun he f

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma sub (b : G ι ℤ) (u : Slot ι → Poly α K)
    (f : R ι K) :
    aeval u (expand p K b f) = pull (integral p (Poly α K) b * chart p u) f := by
  let φ := (aeval (R:=K) u).toRingHom
  have hc (a : K) : φ (C a) = C a := aeval_C _ _
  rw [expand]
  change φ _ = _
  rw [pull_map φ hc,map_mul,integral_map,act_chart]
  rw [show φ ∘ X = u from funext (fun i => aeval_X _ _)]

set_option maxHeartbeats 4000000 in
lemma project_sub (g : G ι ℤ) (u : GroupAt ι p (Poly α K)) (f : R ι K) :
    aeval (project u) (expand p K g f) = pull (integral p (Poly α K) g * u) f := by
  rw [sub,pull,WittChart.replace]
  rfl

set_option maxHeartbeats 4000000 in
lemma degree_bound (g : GroupAt ι p (Poly α K)) (h : Wide w 1 1 g)
    {f : R ι K} (hf : Bound (deg p) d f) : Bound w d (pull g f) :=
  hf.substitute (h.normal le_rfl)

set_option maxHeartbeats 4000000 in
lemma expansion_degree (g : G ι ℤ) {f : R ι K} (hf : Bound (deg p) d f) :
    Bound (deg p) d (expand p K g f) :=
  degree_bound _ ((at_integer p K _ _).mul
    (chart_bound le_rfl (fun i => Bound.var (deg p) i)) le_rfl) hf

set_option maxHeartbeats 4000000 in
lemma line_degree (g : G ι ℤ) (e : Option ι) {f : R ι K} {D : ℕ} (hf : Bound (deg p) D f)
    (x : Ex ι) : (AuxiliaryVariable.read (withVar p K g e f) x).natDegree ≤ D := by
  apply AuxiliaryVariable.degree
  apply degree_bound _ _ hf
  refine Wide.mul (Wide.mul (at_integer p K _ _) (step e (Range.base _ _ ?_) 1) le_rfl)
    (chart_bound le_rfl ?_) le_rfl
  · exact Bound.var (plus (fun _ => 0) 1) (.inr ())
  intro i
  apply (Bound.var _ (Sum.inl i)).mono
  rcases i with j|⟨I,k⟩
  · exact zero_le_one
  change 0 ≤ (1+I.card*1)*(p:ℤ)^k.val
  positivity

def around (g : GroupAt ι p K) :=
  pull (act (C : K →+* R ι K) g * chart p X)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma expand_as (g : G ι ℤ) : expand p K g = around (integral p K g) := by
  rw [around,integral_map]
  rfl

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma evaluate (g : G ι ℤ) (e : Option ι) (f : R ι K) (t : K) :
    atConst _ t (withVar p K g e f) =
      around (integral p K g * move e (root ι p t)) f := by
  rw [withVar,pull_map (atConst _ t) (at_C _ t),map_mul,map_mul,integral_map,act_move,act_chart,
    root,change_digit,at_axis,show atConst (Slot ι) t ∘ side K = X from funext (at_side t),
    around,map_mul,integral_map,act_move,root,change_digit]

def replacement (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (e : Option ι) (t : ℤ) :=
  project (bend (chart p (side K)) e t (axis (Slot ι) K))

set_option maxHeartbeats 4000000 in
lemma shifted (g : G ι ℤ) (e : Option ι) (f : R ι K) (t : ℤ) :
    shift _ (t:K) (withVar p K g e f) =
      aeval (replacement p K e t) (expand p K (g*move e t) f) := by
  have he : shift (Slot ι) (t:K) ∘ side K = side K := funext (shift_side _)
  rw [withVar,pull_map _ (fun v => shift_C _ v (t:K)),map_mul,map_mul,integral_map,act_move,
    act_chart,he,root,change_digit,shift_axis,replacement,project_sub,map_mul,integer_move]
  rw [map_intCast,pull,pull]
  exact congrArg (fun u => aeval u f)
    (perturb (integral p (S ι K) g) (chart p (side K)) e t (axis _ _))

def negative (p : ℕ) : Slot ι ⊕ Unit → ℤ := plus (fun i => -ord p i) (-1)

omit [DecidableEq ι] [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma order_pos (i : Slot ι) (p : ℕ) [Fact p.Prime] : 0 < ord p i := by
  rcases i with a|⟨I,j⟩
  · exact zero_lt_one
  have hp := (Fact.out : p.Prime).pos
  simp only [ord,GroupGrading.measure,Sum.elim_inr,mul_zero,add_zero,one_mul]
  positivity

set_option maxHeartbeats 4000000 in
lemma replacement_order (p : ℕ) [Fact p.Prime] [CharP K p] (e : Option ι) (t : ℤ) (i : Slot ι) :
    Bound (negative p) (-ord p i) (replacement p K e t i) := by
  apply ConjugateOrder.order_estimate
  apply ConjugateOrder.bent
  · exact Bound.var (negative p) (.inr ())
  · apply chart_bound (by decide)
    intro j
    have he : GroupGrading.measure p (-1) 0 j = -ord p j := by
      cases j <;> simp [ord,GroupGrading.measure]
    rw [he]
    exact Bound.var (negative p) (.inl j)
  rintro (j|j)
  · exact neg_nonpos.mpr (order_pos j p).le
  exact neg_nonpos.mpr zero_le_one

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma at_zero (g : G ι ℤ) (e : Option ι) (f : R ι K) (t : K) (x : Ex ι) :
    (Polynomial.taylor t (AuxiliaryVariable.read (withVar p K g e f) x)).coeff 0 =
    (around (integral p K g * move e (root ι p t)) f).coeff x := by
  rw [Polynomial.taylor_coeff_zero,← at_coeff,evaluate]

set_option maxHeartbeats 4000000 in
lemma high (e : Option ι) (t : ℤ) (x : Ex ι) (h : ℕ)
    {f : R ι K} (hf : Bound (fun i => -ord p i) a f)
    (hx : a < -(weight (ord p) x) - h) :
    (AuxiliaryVariable.read (aeval (replacement p K e t) f) x).coeff h = 0 := by
  by_contra hn
  have hb := hf.substitute (replacement_order p e t)
  have hl := read_bound (w:=fun i => -ord p i) (a:=-1) hb x hn
  have he : weight (fun i => -ord p i) x = -weight (ord p) x := by
    simpa using stat_mul (ord p) x (-1)
  rw [he,mul_neg_one] at hl
  omega

end
end ChartExpansion
end

section
namespace ChartTriangle
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading AuxiliaryVariable ChartExpansion
open Finsupp (weight)

variable {ι α K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p n : ℕ} [Fact p.Prime] [CharP K p]

def scale (α : Type) (d : ℕ) (x : W p n K) : W p n (MvPolynomial (α ⊕ Unit) K) :=
  TruncatedWittVector.mk p (fun i => C (x.coeff i) * axis α K ^ (d*p^i.val))

def variableCenter (g : GroupAt ι p K) : GroupAt ι p (S ι K) :=
  ⟨fun i => scale _ 1 (g.x i),fun I => scale _ (I.card+1) (g.z I)⟩

def grading (p : ℕ) : Slot ι ⊕ Unit → ℤ := plus (deg p) 1

omit [CharP K p] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma bound {w : α → ℤ} (d : ℕ) (x : W p n K) :
    Range (plus w 1) d (scale α d x) := by
  rw [precise]
  intro i
  rw [scale,TruncatedWittVector.coeff_mk]
  have hh := (Bound.const (plus w 1) (x.coeff i)).mul
    ((Bound.var (plus w 1) (.inr ())).pow (d*p^i.val))
  simpa only [plus,Sum.elim_inr,mul_one,zero_add,Nat.cast_mul,Nat.cast_pow,axis] using hh

omit [CharP K p] [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma within (g : GroupAt ι p K) : Wide (grading p) 1 1 (variableCenter g) := by
  constructor
  · intro i
    exact (bound (w:=deg p) 1 (g.x i)).mono (by simp)
  intro I
  exact (bound (w:=deg p) (I.card+1) (g.z I)).mono (by simp)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma origin (d : ℕ) (hd : 0 < d) (x : W p n K) :
    change p n (atConst α (0:K)) (scale α d x) = 0 := by
  apply TruncatedWittVector.ext
  intro i
  rw [change_apply,scale,TruncatedWittVector.coeff_mk,map_mul,map_pow,at_axis,map_zero,
    zero_pow (Nat.mul_pos hd (pow_pos (Fact.out : Nat.Prime p).pos _)).ne',mul_zero,
    TruncatedWittVector.coeff_zero]

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma endpoint (d : ℕ) (x : W p n K) :
    change p n (atConst α (1:K)) (scale α d x) = change p n C x := by
  apply TruncatedWittVector.ext
  intro i
  rw [change_apply,scale,TruncatedWittVector.coeff_mk,map_mul,map_pow,at_axis,map_one,
    one_pow,mul_one,at_C,change_apply]

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma start (g : GroupAt ι p K) :
    act (atConst _ (0:K)) (variableCenter g) = 1 := by
  apply G.ext
  · exact funext fun i => origin 1 (by decide) (g.x i)
  exact funext fun I => origin _ (Nat.succ_pos _) (g.z I)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma finish (g : GroupAt ι p K) :
    act (atConst _ (1:K)) (variableCenter g) = act C g := by
  apply G.ext
  · exact funext fun i => endpoint 1 (g.x i)
  exact funext fun I => endpoint (I.card+1) (g.z I)

set_option maxHeartbeats 4000000 in
theorem triangular (g : GroupAt ι p K) (v x : Ex ι)
    (hw : weight (deg p) v ≤ weight (deg p) x) :
    (around g (term K v)).coeff x = if v = x then 1 else 0 := by
  let z := variableCenter g * chart p (side K)
  have hz : Wide (grading p) 1 1 z :=
    (within g).mul (chart_bound le_rfl (fun i => Bound.var (grading p) (.inl i))) le_rfl
  have he := highest (degree_bound z hz (atom (deg p) v 1)) hw 1 0
  have hs (a : K) : atConst (Slot ι) a ∘ side K = X := funext (at_side _)
  rw [pull_map _ (at_C _ 1),pull_map _ (at_C _ 0)] at he
  unfold z at he
  rw [map_mul,map_mul,finish,start,act_chart,act_chart,hs,hs,one_mul] at he
  unfold pull at he
  rw [project_chart] at he
  change (around g (term K v)).coeff x = _
  refine he.trans ?_
  rw [aeval_X_left]
  exact coeff_monomial _ _ _

set_option maxHeartbeats 4000000 in
lemma minimal {B : Type} [Fintype B] (v : B → B → K) (d : B → ℤ)
    (h : ∀ x y, d x ≤ d y → v y x = if x = y then 1 else 0)
    (w : B → K) (hw : ∀ x, ∑ y, w y * v y x = 0) :
    ∀ x, w x = 0 := by
  by_contra! hn
  let T := univ.filter (fun x => w x ≠ 0)
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image T d ht
  have he := hw x
  rw [sum_eq_single_of_mem x (mem_univ _),h x x le_rfl,ite_eq_left rfl,mul_one] at he
  · exact (mem_filter.mp hx).2 he
  intro y _ hy
  by_cases h₀ : w y = 0
  · rw [h₀,zero_mul]
  rw [h _ _ (hm y (mem_filter.mpr ⟨mem_univ _,h₀⟩)),ite_eq_right (Ne.symm hy),mul_zero]

end
end ChartTriangle
end

section
namespace JetRecurrence
noncomputable section
open Classical Finset Polynomial

variable {m l a b : ℕ} {P Q : ℤ[X]}

def node (i : Fin m) : ℤ := i.val
def term (t : ℤ) (k : ℕ) (P : ℤ[X]) := (taylor t P).coeff k
def shift (i : Fin m) : ℤ[X] := X - C (node i)

set_option maxHeartbeats 4000000 in
lemma at_base (u : Fin m) (h k : ℕ) :
    term (node u) k (shift u ^ h) = if k = h then 1 else 0 := by
  rw [term,shift,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right,coeff_X_pow]

set_option maxHeartbeats 4000000 in
lemma scaled (t : ℤ) (k : ℕ) (c : ℤ) (P : ℤ[X]) :
    term t k (C c * P) = c * term t k P := by
  rw [term,taylor_mul,taylor_C,coeff_C_mul,term]

set_option maxHeartbeats 4000000 in
lemma difference (t : ℤ) (k : ℕ) (P Q : ℤ[X]) :
    term t k (P-Q) = term t k P - term t k Q := by
  simp [term]

set_option maxHeartbeats 4000000 in
lemma recurrence (t : ℤ) (k : ℕ) (i : Fin m) (P : ℤ[X]) :
    term t k (shift i * P) =
      (if k = 0 then 0 else term t (k-1) P) + (t-node i)*term t k P := by
  unfold term shift
  rw [taylor_mul,map_sub,taylor_X,taylor_C,sub_mul,add_mul,coeff_sub,
    coeff_add,coeff_C_mul,coeff_C_mul]
  cases k with
  | zero =>
    rw [ite_eq_left rfl,coeff_X_mul_zero]
    ring
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one,coeff_X_mul]
    ring

set_option maxHeartbeats 4000000 in
lemma narrow (t : ℤ) (b : ℕ) (hp : ∀ i, (term t i P).natAbs ≤ b) (j : Fin m)
    (k : ℕ) :
    (term t k (shift j * P)).natAbs ≤ (t.natAbs + m + 1)*b := by
  have hn : (t-node j).natAbs ≤ t.natAbs + m :=
    (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_left (by simp [node]) _)
  rw [recurrence]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,add_mul,one_mul,add_comm _ b]
  exact Nat.add_le_add (by split; simp; exact hp _) (Nat.mul_le_mul hn (hp _))

set_option maxHeartbeats 4000000 in
lemma shift_bound (t : ℤ) (j : Fin m) (l k : ℕ) :
    (term t k (shift j ^ l)).natAbs ≤ (t.natAbs+m+1)^l := by
  induction l generalizing k with
  | zero =>
    rw [pow_zero,term,← C_1 (R:=ℤ),taylor_C,coeff_C,pow_zero]
    split <;> simp
  | succ l ih =>
    rw [pow_succ',pow_succ']
    exact narrow _ _ ih _ _

set_option maxHeartbeats 4000000 in
lemma clear {i j : Fin m} (hne : i ≠ j) :
    ∃ d : ℤ, d.natAbs ≤ m.factorial ∧ d * (node j-node i) = (m.factorial:ℤ) := by
  have hn : 0 < (node j-node i).natAbs := by
    have h := mt Fin.ext hne
    unfold node
    omega
  have ht : (node j-node i).natAbs ≤ m := by unfold node; omega
  have hd : node j-node i ∣ (m.factorial:ℤ) := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.dvd_factorial hn ht
  obtain ⟨d,hd⟩ := hd
  have hz : (m.factorial:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m)
  refine ⟨d,?_,by rw [mul_comm,← hd]⟩
  have hdv : d ∣ (m.factorial:ℤ) := by rw [hd]; exact dvd_mul_left _ _
  simpa using Int.natAbs_le_of_dvd_ne_zero hdv hz

def budget (m : ℕ) (t : ℤ) := 2*m.factorial*(t.natAbs+m+1)

structure Modest (m l : ℕ) (P : ℤ[X]) : Prop where
  deg : P.natDegree < l
  height : ∀ t k, (term t k P).natAbs ≤ budget m t ^ l

set_option maxHeartbeats 4000000 in
lemma seed (u : Fin m) (hb : b < l) :
    Modest m l (C ((m.factorial:ℤ)^l) * shift u^b) := by
  constructor
  · have hd : (shift u).natDegree = 1 := natDegree_X_sub_C _
    refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_pow_le) ?_
    rw [hd,mul_one]
    exact hb
  intro t k
  rw [scaled,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,budget,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide)) _)
    ((shift_bound t u b k).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hb.le))

set_option maxHeartbeats 4000000 in
lemma vanish (m : ℕ) (hl : 0 < l) : Modest m l 0 := by
  constructor
  · simpa
  · simp [term]

set_option maxHeartbeats 4000000 in
lemma splice (i j : Fin m) {d : ℤ} (hd : d.natAbs ≤ m.factorial)
    (hp : Modest m l P) (hq : Modest m l Q) :
    Modest m (l+1) (C d * (shift i * P - shift j * Q)) := by
  constructor
  · have hh {k : Fin m} {R : ℤ[X]} (hr : Modest m l R) :
        (shift k * R).natDegree < l+1 := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [shift,natDegree_X_sub_C,add_comm]
      exact Nat.add_lt_add_right hr.deg 1
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _)
      (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (hh hp) (hh hq)))
  intro t k
  rw [scaled,difference,Int.natAbs_mul]
  refine (Nat.mul_le_mul hd ((Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (narrow t _ (hp.height t) i k) (narrow t _ (hq.height t) j k)))).trans ?_
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

def decrease (n : Fin m → ℕ) (i : Fin m) (k : Fin m) :=
  if k = i then n k-1 else n k

set_option maxHeartbeats 4000000 in
lemma decrement {n : Fin m → ℕ} {i : Fin m} (hi : 0 < n i) :
    (∑ k, decrease n i k) + 1 = ∑ k, n k := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ n (mem_univ i),add_assoc]
  congr 1
  · exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.mp hk).1
  · simp [decrease]; omega

def Agrees (n : Fin m → ℕ) (f : Fin m → ℕ → ℤ) (P : ℤ[X]) :=
  ∀ u k, k < n u → term (node u) k P = f u k

set_option maxHeartbeats 4000000 in
lemma increase {n : Fin m → ℕ} {i u : Fin m} {f : Fin m → ℕ → ℤ}
    (hp : Agrees (decrease n i) f P) {k : ℕ} (hk : k < n u) :
    term (node u) k (shift i * P) =
      (if k = 0 then 0 else f u (k-1)) + (node u-node i)*f u k := by
  rw [recurrence]
  congr 1
  · split
    · rfl
    · exact hp _ _ (by unfold decrease; split <;> omega)
  by_cases h : u = i
  · simp [h]
  rw [hp u k (by simpa [decrease,h])]

def impulse (l : ℕ) (u : Fin m) (h : ℕ) (v : Fin m) (k : ℕ) : ℤ :=
  if v = u ∧ k = h then (m.factorial:ℤ)^l else 0

set_option maxHeartbeats 4000000 in
theorem interpolate (u : Fin m) (a : ℕ) {n : Fin m → ℕ} (hl : 0 < l)
    (hs : (∑ i, n i) = l) : ∃ P, Modest m l P ∧ Agrees n (impulse l u a) P := by
  induction l generalizing n with
  | zero => omega
  | succ l ih =>
    by_cases ha : a < n u
    · by_cases hex : ∃ j, j ≠ u ∧ 0 < n j
      · obtain ⟨j,hj,hp⟩ := hex
        have hu : 0 < n u := by omega
        have hx := decrement hu
        have hy := decrement hp
        have hsu : (∑ i, decrease n u i) = l := by omega
        have hsj : (∑ i, decrease n j i) = l := by omega
        have hpos : 0 < l := by
          rw [← hsu]
          refine lt_of_lt_of_le (show 0 < decrease n u j from by simpa [decrease,hj]) ?_
          exact single_le_sum (f:=decrease n u) (fun _ _ => Nat.zero_le _) (mem_univ j)
        obtain ⟨P,bP,hP⟩ := ih hpos hsu
        obtain ⟨Q,bQ,hQ⟩ := ih hpos hsj
        obtain ⟨d,hd,he⟩ := clear hj.symm
        refine ⟨_,splice u j hd bP bQ,?_⟩
        intro v k hk
        rw [scaled,difference,increase hP hk,increase hQ hk]
        have he' : impulse (l+1) u a v k = m.factorial * impulse l u a v k := by
          unfold impulse
          split <;> simp [pow_succ']
        rw [he',← he]
        ring
      push Not at hex
      have hh : a < l+1 :=
        ha.trans_le ((single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ u)).trans_eq hs)
      refine ⟨_,seed u hh,?_⟩
      intro v k hk
      have hv : v = u := by by_contra he; have := hex v he; omega
      subst v
      rw [scaled,at_base,impulse]
      simp only [true_and]
      split <;> simp
    refine ⟨0,vanish _ hl,?_⟩
    intro v k hk
    have he : ¬(v = u ∧ k = a) := by rintro ⟨rfl,rfl⟩; omega
    simp [term,impulse,he]

abbrev Index (m b : ℕ) := Fin m × Fin b

set_option maxHeartbeats 4000000 in
theorem uniform (u : Index m b) :
    ∃ P, Modest m (m*b) P ∧ ∀ v : Index m b, term (node v.1) v.2.val P =
      if v = u then (m.factorial:ℤ)^(m*b) else 0 := by
  have h := Nat.mul_pos (Nat.zero_lt_of_lt u.1.isLt) (Nat.zero_lt_of_lt u.2.isLt)
  obtain ⟨P,hP,hQ⟩ := interpolate u.1 u.2.val (n:=fun _ => b) h (by simp)
  refine ⟨P,hP,?_⟩
  intro v
  rw [hQ v.1 v.2.val v.2.isLt,impulse]
  simp [Prod.ext_iff,Fin.val_inj]

end
end JetRecurrence
end

section
namespace JetTranslation
noncomputable section
open Classical Finset Polynomial JetRecurrence

variable {m b h : ℕ} {K : Type} [Field K]

def poly (u : Index m b) := Classical.choose (uniform u)
def factor (m b : ℕ) := (m.factorial:ℤ)^(m*b)
def matrix (m b : ℕ) (t : ℤ) : Matrix (Index m b) (Index m b) ℤ :=
  Matrix.of fun u v => term (node u.1+t) u.2 (poly v)

set_option maxHeartbeats 4000000 in
lemma modest (u : Index m b) : Modest m (m*b) (poly u) := (Classical.choose_spec (uniform u)).1

set_option maxHeartbeats 4000000 in
lemma origin (v u : Index m b) :
    term (node v.1) v.2 (poly u) = if v = u then factor m b else 0 :=
  (Classical.choose_spec (uniform u)).2 v

set_option maxHeartbeats 4000000 in
lemma factor_ne (m b : ℕ) : factor m b ≠ 0 :=
  pow_ne_zero _ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))

set_option maxHeartbeats 4000000 in
lemma upper (t : ℤ) (v u : Index m b) :
    (matrix m b t v u).natAbs ≤ (2*m.factorial*(t.natAbs + 2*m+1))^(m*b) := by
  refine ((modest u).height _ _).trans (Nat.pow_le_pow_left ?_ _)
  unfold budget
  apply Nat.mul_le_mul_left
  have hn : (node v.1).natAbs < m := by simp [node]
  have := Int.natAbs_add_le (node v.1) t
  omega

set_option maxHeartbeats 4000000 in
lemma small {p : K[X]} (hd : p.natDegree < h) : p ∈ degreeLT K h := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hd)

def packets (K : Type) [Field K] (u : Index m b) : degreeLT K (m*b) :=
  ⟨(poly u).map (Int.castRingHom K),small (lt_of_le_of_lt natDegree_map_le (modest u).deg)⟩

def extract (m b : ℕ) (t : K) : degreeLT K (m*b) →ₗ[K] (Index m b → K) :=
  LinearMap.pi (fun u => (lcoeff K u.2).comp
    ((taylor ((node u.1:K)+t)).comp (degreeLT K (m*b)).subtype))

set_option maxHeartbeats 4000000 in
lemma entry (t : ℤ) (u v : Index m b) :
    extract m b (t:K) (packets K v) u = (matrix m b t u v:K) := by
  change (taylor ((node u.1:K)+(t:K)) ((poly v).map (Int.castRingHom K))).coeff u.2 =
    Int.castRingHom K ((taylor (node u.1+t) (poly v)).coeff u.2)
  rw [← coeff_map, map_taylor, map_add]
  rfl

set_option maxHeartbeats 4000000 in
lemma at_zero (v u : Index m b) :
    extract m b (0:K) (packets K v) u = if u = v then (factor m b:K) else 0 := by
  have h := entry (K:=K) 0 u v
  rw [Int.cast_zero] at h
  rw [h,matrix,Matrix.of_apply,add_zero,origin]
  split <;> simp

set_option maxHeartbeats 4000000 in
lemma combine (x : Index m b → K) :
    extract m b (0:K) (∑ v, x v • packets K v) = (factor m b:K) • x := by
  rw [map_sum]
  funext u
  simp [Finset.sum_apply,at_zero,mul_ite,mul_comm]

set_option maxHeartbeats 4000000 in
lemma bijective (hf : (factor m b:K) ≠ 0) :
    Function.Bijective (extract m b (0:K)) := by
  have hs : Function.Surjective (extract m b (0:K)) := by
    intro x
    exact ⟨_,(combine ((factor m b:K)⁻¹ • x)).trans (smul_inv_smul₀ hf x)⟩
  let := (degreeLTEquiv K (m*b)).symm.finiteDimensional
  have hdim : Module.finrank K (degreeLT K (m*b)) = Module.finrank K (Index m b → K) := by
    rw [(degreeLTEquiv K (m*b)).finrank_eq]
    simp [Index]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs,hs⟩

def reduce (m b : ℕ) (K : Type) [Field K] (t : ℤ) :=
  (matrix m b t).map (Int.castRingHom K)

set_option maxHeartbeats 4000000 in
lemma act (hf : (factor m b:K) ≠ 0) (t : ℤ) (p : degreeLT K (m*b)) :
    (reduce m b K t).mulVec (extract m b 0 p) =
      (factor m b:K) • (extract m b (t:K) p) := by
  have he : ∑ v, extract m b 0 p v • packets K v = (factor m b:K) • p := by
    apply (bijective hf).1
    rw [combine,map_smul]
  rw [← map_smul,← he,map_sum]
  funext u
  rw [Matrix.mulVec,dotProduct,Finset.sum_apply]
  apply sum_congr rfl
  intro v _
  rw [map_smul,Pi.smul_apply,smul_eq_mul,entry,mul_comm]
  rfl

set_option maxHeartbeats 4000000 in
lemma entries (t : ℤ) (v : Index m b) :
    (reduce m b K t).col v = extract m b (t:K) (packets K v) := by
  funext u
  rw [entry]
  rfl

def slide (t : K) (p : degreeLT K h) : degreeLT K h :=
  ⟨taylor t p.val,by rw [mem_degreeLT,degree_taylor]; exact mem_degreeLT.mp p.property⟩

set_option maxHeartbeats 4000000 in
lemma slide_extract (s t : K) (p : degreeLT K (m*b)) :
    extract m b s (slide t p) = extract m b (s+t) p := by
  funext u
  change (taylor ((node u.1:K)+s) (taylor t p.val)).coeff u.2 =
    (taylor ((node u.1:K)+(s+t)) p.val).coeff u.2
  rw [taylor_taylor,add_assoc]

set_option maxHeartbeats 4000000 in
theorem commute (hf : (factor m b:K) ≠ 0) (s t : ℤ) :
    reduce m b K s * reduce m b K t = (factor m b:K) • reduce m b K (s+t) := by
  apply Matrix.ext_of_mulVec_single
  intro v
  rw [← Matrix.mulVec_mulVec,Matrix.mulVec_single_one,entries,Matrix.smul_mulVec,
    Matrix.mulVec_single_one,entries,Int.cast_add]
  have h := act hf s (slide (t:K) (packets K v))
  rwa [slide_extract,zero_add,slide_extract] at h

set_option maxHeartbeats 4000000 in
lemma zero_matrix (K : Type) [Field K] (m b : ℕ) :
    reduce m b K 0 = (factor m b:K) • 1 := by
  ext u v
  change (matrix m b 0 u v:K) = _
  rw [← entry,Int.cast_zero,at_zero,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

set_option maxHeartbeats 4000000 in
lemma inverse (hf : (factor m b:K) ≠ 0) (t : ℤ) :
    reduce m b K t * reduce m b K (-t) = (factor m b:K)^2 • 1 := by
  rw [commute hf,add_neg_cancel,zero_matrix,smul_smul,sq]

set_option maxHeartbeats 4000000 in
lemma unit_det (hf : (factor m b:K) ≠ 0) (t : ℤ) :
    (reduce m b K t).det ≠ 0 := by
  have ht := congrArg Matrix.det (inverse hf t)
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at ht
  intro he
  rw [he,zero_mul] at ht
  exact (pow_ne_zero _ (pow_ne_zero _ hf)) ht.symm

set_option maxHeartbeats 4000000 in
theorem det (m b : ℕ) (t : ℤ) : (matrix m b t).det ≠ 0 := by
  intro h
  apply unit_det (K:=ℚ) (Int.cast_ne_zero.mpr (factor_ne m b)) t
  exact (RingHom.map_det (Int.castRingHom ℚ) (matrix m b t)).symm.trans (by simp [h])

set_option maxHeartbeats 4000000 in
theorem inverse_int (m b : ℕ) (t : ℤ) :
    matrix m b t * matrix m b (-t) = factor m b ^ 2 • 1 := by
  have he := inverse (K:=ℚ) (Int.cast_ne_zero.mpr (factor_ne m b)) t
  unfold reduce at he
  rw [← Matrix.map_mul] at he
  ext u v
  have h := congrArg (fun M => M u v) he
  simp only [Matrix.map_apply,Int.coe_castRingHom,Matrix.smul_apply,Matrix.one_apply,
    smul_eq_mul] at h ⊢
  exact_mod_cast h

end
end JetTranslation
end

section
namespace ArrayActions
noncomputable section
open Classical Finset Module
variable {I J U V B K : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B]
  [Fintype I] [Fintype J] [Fintype U]

def lift (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A : Matrix I J ℤ) :
    (J → V) →ₗ[K] (I → V) where
  toFun x i := ∑ j, (A i j:K) • x j
  map_add' x y := by ext i; simp [smul_add,sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.smul_sum,smul_comm c]

def diag (s : I → B →ₗ[K] V) : (I → B) →ₗ[K] (I → V) where
  toFun x i := s i (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

def error (A : Matrix I J ℤ) (s : J → B →ₗ[K] V) (t : I → B →ₗ[K] V) :=
  (lift K V A).comp (diag s) - (diag t).comp (lift K B A)

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma lift_eval (A : Matrix I J ℤ) (x : J → V) (i : I) :
    lift K V A x i = ∑ j, (A i j:K) • x j := rfl

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma diag_eval (s : I → B →ₗ[K] V) (x : I → B) (i : I) :
    diag s x i = s i (x i) := rfl

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma lift_mul (A : Matrix I J ℤ) (C : Matrix J U ℤ) :
    lift K V (A*C) = (lift K V A).comp (lift K V C) := by
  ext x i
  simp only [lift_eval,LinearMap.comp_apply,Matrix.mul_apply,Int.cast_sum,
    Int.cast_mul,sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma split_error (A : Matrix I J ℤ) (C : Matrix J U ℤ)
    (s : U → B →ₗ[K] V) (t : J → B →ₗ[K] V) (u : I → B →ₗ[K] V) :
    error (A*C) s u =
      (lift K V A).comp (error C s t) + (error A t u).comp (lift K B C) := by
  ext x i
  simp only [error,lift_mul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_sub,Pi.add_apply,Pi.sub_apply]
  abel

def cost (A : Matrix I J ℤ) (s : J → B →ₗ[K] V) (t : I → B →ₗ[K] V) :=
  finrank K (LinearMap.range (error A s t))

variable [FiniteDimensional K B]

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma total_rank (A : Matrix I J ℤ) (s : J → B →ₗ[K] V) (t : I → B →ₗ[K] V) :
    cost A s t + finrank K (LinearMap.ker (error A s t)) = Fintype.card J * finrank K B := by
  rw [cost,LinearMap.finrank_range_add_finrank_ker,finrank_pi_fintype]
  simp

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma chain (A : Matrix I J ℤ) (C : Matrix J U ℤ)
    (s : U → B →ₗ[K] V) (t : J → B →ₗ[K] V) (u : I → B →ₗ[K] V) :
    cost (A*C) s u ≤ cost C s t + cost A t u := by
  unfold cost
  rw [split_error A C s t u]
  let L := (lift K V A).comp (error C s t)
  let R := (error A t u).comp (lift K B C)
  have ha : finrank K (LinearMap.range L) ≤ finrank K (LinearMap.range (error C s t)) := by
    unfold L
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hb := Submodule.finrank_mono (LinearMap.range_comp_le_range (lift K B C) (error A t u))
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (LinearMap.range R)
  refine (Submodule.finrank_mono (LinearMap.range_add_le L R)).trans ?_
  exact (Nat.le_add_right _ _).trans (hc.le.trans (Nat.add_le_add ha hb))

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma independent_bound {A : Matrix I J ℤ} {s : J → B →ₗ[K] V} {t : I → B →ₗ[K] V}
    {x : U → (J → B)} (hi : LinearIndependent K x)
    (he : ∀ u, error A s t (x u) = 0) :
    cost A s t + Fintype.card U ≤ Fintype.card J * finrank K B := by
  let z : U → LinearMap.ker (error A s t) := fun i => ⟨x i,LinearMap.mem_ker.mpr (he i)⟩
  have hz : LinearIndependent K z :=
    LinearIndependent.of_comp (LinearMap.ker (error A s t)).subtype hi
  exact (Nat.add_le_add_left hz.fintype_card_le_finrank _).trans_eq (total_rank A s t)

omit [Fintype I] [FiniteDimensional K B] in
set_option maxHeartbeats 4000000 in
lemma projection (p : V →ₗ[K] B) (A : Matrix I J ℤ) (x : J → V) :
    lift K B A (fun j => p (x j)) = fun i => p (lift K V A x i) := by
  funext i
  simp only [lift_eval,map_sum,map_smul]

omit [FiniteDimensional K B] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma in_image {p : V →ₗ[K] B} {s : I → B →ₗ[K] V} (hs : ∀ i, Function.LeftInverse p (s i))
    {x : I → V} (hx : ∀ i, x i ∈ LinearMap.range (s i)) :
    diag s (fun i => p (x i)) = x := by
  funext i
  rw [diag_eval]
  obtain ⟨b,hb⟩ := hx i
  rw [← hb,hs i b]

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
theorem image_bound {A : Matrix I J ℤ} {s : J → B →ₗ[K] V} {t : I → B →ₗ[K] V}
    (p : V →ₗ[K] B) (hs : ∀ j, Function.LeftInverse p (s j))
    (ht : ∀ i, Function.LeftInverse p (t i))
    {x : U → (J → V)} (hi : LinearIndependent K x)
    (hx : ∀ u j, x u j ∈ LinearMap.range (s j))
    (hy : ∀ u i, lift K V A (x u) i ∈ LinearMap.range (t i)) :
    cost A s t + Fintype.card U ≤ Fintype.card J * finrank K B := by
  let w : U → (J → B) := fun u j => p (x u j)
  have hw : (diag s) ∘ w = x := funext (fun u => in_image hs (hx u))
  have hh : LinearIndependent K w := LinearIndependent.of_comp (diag s) (by rw [hw]; exact hi)
  apply independent_bound hh
  intro u
  rw [error,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    show diag s (w u) = x u from congrFun hw u]
  dsimp only [w]
  rw [projection,in_image ht (hy u),sub_self]

end
end ArrayActions
end

section
namespace PolynomialVectors
noncomputable section
open Classical Finset Module Polynomial JetRecurrence JetTranslation ArrayActions

variable {K V B C : Type} [Field K] {m b n l : ℕ}
variable [Fintype V] [Fintype C]
def atWord (u : K) (k : ℕ) (w : V → K[X]) := fun v => (taylor u (w v)).coeff k
def read (m b : ℕ) (t : K) (w : V → K[X]) : Index m b → (V → K) :=
  fun i => atWord ((node i.1:K)+t) i.2 w

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma apply_matrix (hf : (factor m b:K) ≠ 0) (w : V → K[X])
    (hw : ∀ v, (w v).natDegree < m*b) (t : ℤ) :
    lift K (V → K) (matrix m b t) (read m b 0 w) =
      (factor m b:K) • read m b (t:K) w := by
  funext i v
  rw [lift_eval,Finset.sum_apply]
  have hi := congrFun (act hf t ⟨w v,small (hw v)⟩) i
  exact hi

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma product (P : K[X]) (w : V → K[X]) (t : K) (k : ℕ) :
    atWord t k (fun i => P * w i) =
      ∑ j ∈ range (k+1), (taylor t P).coeff j • atWord t (k-j) w := by
  funext i
  simp only [atWord,taylor_mul,coeff_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun j u =>
      (taylor t P).coeff j * (taylor t (w i)).coeff u)]

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma product_inside (P : K[X]) {w : V → K[X]} {t : K} (k : ℕ)
    {U : Submodule K (V → K)} (hw : ∀ j ≤ k, atWord t j w ∈ U) :
    atWord t k (fun i => P * w i) ∈ U := by
  rw [product]
  exact U.sum_mem fun j _ => U.smul_mem _ (hw _ (Nat.sub_le _ _))

def piece (u : Index n b) (w : V → K[X]) := fun i => (packets K u).val * w i

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma inside {w : V → K[X]} {z : K} {U : Submodule K (V → K)}
    (u : Index n b) (k : Fin b) (hw : ∀ h < b, atWord z h w ∈ U) :
    atWord z k (piece u w) ∈ U :=
  product_inside _ _ (fun _ hh => hw _ (hh.trans_lt k.isLt))

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma small_piece {w : V → K[X]} (hw : ∀ i, (w i).natDegree ≤ l)
    (hs : n*b + l ≤ m*b) (u : Index n b) (i : V) :
    (piece u w i).natDegree < m*b := by
  have hP : (packets K u).val.natDegree < n*b :=
    lt_of_le_of_lt natDegree_map_le (modest u).deg
  exact lt_of_le_of_lt natDegree_mul_le ((Nat.add_lt_add_of_lt_of_le hP (hw i)).trans_le hs)

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma principal (u : Index n b) (i : Fin n) (k : Fin b) (w : V → K[X])
    (hk : k ≤ u.2) :
    atWord (node i:K) k (piece u w) =
      if (i,k) = u then (factor n b:K) • atWord (node i:K) 0 w else 0 := by
  have hc (j : Fin b) : (taylor (node i:K) (packets K u).val).coeff j =
      if (i,j) = u then (factor n b:K) else 0 := by
    have h := at_zero (K:=K) u (i,j)
    change (taylor ((node i:K)+0) (packets K u).val).coeff j = _ at h
    rwa [add_zero] at h
  unfold piece
  rw [product,sum_eq_single_of_mem k.val (by simp)]
  · rw [hc k,Nat.sub_self]
    split <;> simp
  intro j hj hne
  have hl : j < k.val := by rw [mem_range] at hj; omega
  let d : Fin b := ⟨j,hl.trans k.isLt⟩
  have hn : (i,d) ≠ u := by
    intro e
    have he : d = u.2 := congrArg Prod.snd e
    exact (not_lt_of_ge hk) (he ▸ (show d < k from hl))
  rw [show j = d.val from rfl,hc d,ite_eq_right hn,zero_smul]

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma triangular {a : K} (ha : a ≠ 0)
    {X : Index n b × C → Index m b → (V → K)}
    (at_node : Index n b → Index m b)
    {Y : Index n b → C → V → K} (hy : ∀ u, LinearIndependent K (Y u))
    (hx : ∀ (u v : Index n b) (c : C), u.2 ≤ v.2 →
      X (v,c) (at_node u) = if u = v then a • Y u c else 0) :
    LinearIndependent K X := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hz : ∀ j, ∀ u : Index n b, u.2.val = j → ∀ c, g (u,c) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro u hu
      have he := congrFun hg (at_node u)
      rw [Finset.sum_apply,Fintype.sum_prod_type,sum_eq_single_of_mem u (mem_univ _)] at he
      · have ht : ∑ c, (g (u,c) * a) • Y u c = 0 := by
          simpa only [Pi.smul_apply,hx u u _ le_rfl,ite_true,← mul_smul,Pi.zero_apply] using he
        intro c
        exact (mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp (hy u)) _ ht c)).resolve_right ha
      intro v _ hv
      apply sum_eq_zero
      intro c _
      by_cases h : u.2 ≤ v.2
      · rw [Pi.smul_apply,hx u v c h,ite_eq_right (Ne.symm hv),smul_zero]
      have hj : v.2.val < j := hu ▸ (show v.2.val < u.2.val from lt_of_not_ge h)
      rw [ih _ hj v rfl c,zero_smul,Pi.zero_apply]
  exact fun i => hz _ i.1 rfl i.2

omit [Fintype V] in
set_option maxHeartbeats 4000000 in
lemma independent (hn : n ≤ m) (hf : (factor n b:K) ≠ 0)
    (w : Fin n → C → V → K[X])
    (hi : ∀ i, LinearIndependent K (fun c => atWord (node i:K) 0 (w i c))) :
    LinearIndependent K (fun z : Index n b × C =>
      read m b (0:K) (piece z.1 (w z.1.1 z.2))) := by
  refine triangular hf (fun u => (u.1.castLE hn,u.2))
    (Y:=fun u c => atWord (node u.1:K) 0 (w u.1 c)) (fun u => hi _) ?_
  intro u v c h
  change atWord ((node (u.1.castLE hn):K)+0) u.2 (piece v (w v.1 c)) = _
  rw [add_zero,show node (u.1.castLE hn) = node u.1 from rfl,principal v _ _ _ h]
  change (if u = v then _ else _) = _
  split
  · rename_i e; subst v; rfl
  rfl

variable [Fintype B]
omit [Fintype V] in
set_option maxHeartbeats 4000000 in
theorem apply_nodes (t : ℤ) (hn : n ≤ m) (hs : n*b+l ≤ m*b)
    (hf : (factor n b:K) ≠ 0) (hg : (factor m b:K) ≠ 0)
    (s u : Index m b → (B → K) →ₗ[K] (V → K))
    (p : (V → K) →ₗ[K] (B → K)) (hl : ∀ j, Function.LeftInverse p (s j))
    (hr : ∀ i, Function.LeftInverse p (u i))
    (w : Fin n → C → V → K[X])
    (hw : ∀ i c z, (w i c z).natDegree ≤ l)
    (hi : ∀ i, LinearIndependent K (fun c => atWord (node i:K) 0 (w i c)))
    (hx : ∀ i c (j : Index m b), ∀ k < b,
      atWord (node j.1:K) k (w i c) ∈ LinearMap.range (s j))
    (hy : ∀ i c (j : Index m b), ∀ k < b,
      atWord ((node j.1:K)+t) k (w i c) ∈ LinearMap.range (u j)) :
    cost (matrix m b t) s u + n*b*Fintype.card C ≤ m*b*Fintype.card B := by
  have hx' (z : Index n b × C) (j : Index m b) :
      read m b (0:K) (piece z.1 (w z.1.1 z.2)) j ∈ LinearMap.range (s j) := by
    unfold read
    rw [add_zero]
    exact inside _ _ (hx _ _ _)
  have hy' (z : Index n b × C) (j : Index m b) :
      lift K (V → K) (matrix m b t) (read m b 0 (piece z.1 (w z.1.1 z.2))) j ∈
        LinearMap.range (u j) := by
    rw [apply_matrix hg _ (small_piece (hw _ _) hs _),Pi.smul_apply]
    exact (LinearMap.range (u j)).smul_mem _ (inside _ _ (hy _ _ _))
  simpa [Index] using image_bound p hl hr (independent hn hf w hi) hx' hy'

end
end PolynomialVectors
end

section
namespace SmoothSections
noncomputable section
open Classical Finset Polynomial JetRecurrence JetTranslation PolynomialVectors
  ArrayActions SubsetShift

variable {ι K B V I : Type} [DecidableEq ι] [Field K] [Fintype B]
  {q c C z b : ℕ}

structure Smooth (q c C : ℕ) (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) : Prop where
  sections : ∃ π : (V → K) →ₗ[K] (B → K), ∀ g, Function.LeftInverse π (F g)
  regular : ∀ m ≤ c*q^2, ∀ b : ℕ, (factor m b:K) ≠ 0
  lines : ∀ z, 0 < z → C ≤ z → z ∣ q → ∀ g : G ι ℤ, ∀ e : Option ι,
    ∃ (S : Type) (_ : Fintype S), (Fintype.card B - Fintype.card S)*z ≤ C*Fintype.card B ∧
      ∃ w : ℤ → S → V → K[X],
        (∀ i a v, (w i a v).natDegree ≤ c*q) ∧
        (∀ i : ℤ, LinearIndependent K (fun a => atWord (i:K) 0 (w i a))) ∧
        (∀ i a (t : ℤ) j, j < q/z →
          atWord (t:K) j (w i a) ∈ LinearMap.range (F (g*move e t)))

def line (m b : ℕ) (g : G ι ℤ) (e : Option ι) (t : ℤ) :
    Index m b → G ι ℤ := fun j => g * move e (node j.1 + t)

set_option maxHeartbeats 4000000 in
lemma shrink (hz : 0 < z) (hd : z ∣ q) (c : ℕ) :
    (c*z^2-c*z)*(q/z)+c*q ≤ c*z^2*(q/z) := by
  have hm : c*z ≤ c*z^2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hz)
  have he : c*z*(q/z) = c*q := by rw [mul_assoc,Nat.mul_div_cancel' hd]
  rw [Nat.sub_mul,he]
  exact (Nat.sub_add_cancel (he ▸ Nat.mul_le_mul_right (q/z) hm)).le

set_option maxHeartbeats 4000000 in
lemma fraction {R x y : ℕ}
    (hu : R + (c*z^2-c*z)*b*y ≤ c*z^2*b*x)
    (hy : (x-y)*z ≤ C*x) :
    R*z ≤ (C+1)*(c*z^2*b)*x := by
  have hv : R ≤ c*z*b*x + (c*z^2-c*z)*b*(x-y) := by
    rw [Nat.mul_sub]
    rw [Nat.sub_mul,Nat.sub_mul] at hu
    simp only [Nat.sub_mul]
    omega
  have hs := Nat.mul_le_mul_left ((c*z^2-c*z)*b) hy
  have hs' := hs.trans (Nat.mul_le_mul_right (C*x)
    (Nat.mul_le_mul_right b (Nat.sub_le (c*z^2) (c*z))))
  refine (Nat.mul_le_mul_right z hv).trans ?_
  rw [add_mul,mul_assoc ((c*z^2-c*z)*b)]
  refine (Nat.add_le_add_left hs' _).trans_eq ?_
  ring

set_option maxHeartbeats 4000000 in
lemma by_ratio {u v n : ℕ} (hd : z ∣ q) (h : u*z ≤ v*n) :
    u*q ≤ (v*(q/z))*n := by
  calc
    _ = u*z*(q/z) := by rw [mul_assoc,Nat.mul_div_cancel' hd]
    _ ≤ v*n*(q/z) := Nat.mul_le_mul_right _ h
    _ = _ := mul_right_comm .. 

set_option maxHeartbeats 4000000 in
theorem sample {F : G ι ℤ → (B → K) →ₗ[K] (V → K)} (hF : Smooth q c C F)
    (hq : 0 < q) (hz : 0 < z) (hC : C ≤ z) (hd : z ∣ q)
    (g : G ι ℤ) (e : Option ι) (t : ℤ) :
    cost (matrix (c*z^2) (q/z) t) (F ∘ line (c*z^2) (q/z) g e 0)
      (F ∘ line (c*z^2) (q/z) g e t) * q ≤
      (C+1)*(q/z) * (Fintype.card (Index (c*z^2) (q/z)) * Fintype.card B) := by
  obtain ⟨π,hπ⟩ := hF.sections
  obtain ⟨S,fS,hs,w,hw,hi,hx⟩ := hF.lines z hz hC hd g e
  have hm := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_of_dvd hq hd) 2)
  have hn := Nat.sub_le (c*z^2) (c*z)
  apply by_ratio hd
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← mul_assoc (C+1)]
  refine fraction ?_ hs
  refine apply_nodes t hn (shrink hz hd c) (hF.regular _ (hn.trans hm) _) (hF.regular _ hm _)
    _ _ π (fun _ => hπ _) (fun _ => hπ _) (fun i => w (node i)) (fun i => hw (node i))
      (fun i => hi (node i)) ?_ ?_
  · intro i a j k hk
    simpa only [Function.comp_apply,line,add_zero] using hx (node i) a (node j.1) k hk
  intro i a j k hk
  simpa only [Function.comp_apply,line,Int.cast_add] using hx (node i) a (node j.1+t) k hk

end
end SmoothSections
end

section
namespace ChartSections
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartTriangle
open Finsupp (weight)

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {B V U : Finset (Ex ι)}

def col (g : GroupAt ι p K) (V : Finset (Ex ι)) (x : Ex ι) :=
  fun v : ↥V => (around g (term K v.val)).coeff x

def projectTo (K : Type) [Field K] (h : B ⊆ V) : (↥V → K) →ₗ[K] (↥B → K) where
  toFun f i := f ⟨i,h i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def raw (g : GroupAt ι p K) (B V : Finset (Ex ι)) : (↥B → K) →ₗ[K] (↥V → K) :=
  { toFun := fun b => ∑ x : ↥B, b x • col g V x
    map_add' := by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }

set_option maxHeartbeats 4000000 in
lemma vanish (g : GroupAt ι p K) (h : B ⊆ V) (b : ↥B → K)
    (he : projectTo K h (raw g B V b) = 0) : b = 0 := by
  funext v
  refine minimal (fun (y x : ↥B) => (around g (term K x.val)).coeff y)
    (fun x => weight (deg p) x.val) ?_ b ?_ v
  · intro x y hh
    rw [triangular g x.val y.val hh]
    simp
  intro x
  have hh := congrFun he x
  change (∑ a : ↥B, b a • col g V a) ⟨x,h x.property⟩ = 0 at hh
  rw [Finset.sum_apply] at hh
  exact hh

set_option maxHeartbeats 4000000 in
lemma free (g : GroupAt ι p K) (h : B ⊆ V) :
    LinearIndependent K (fun x : ↥B => col g V x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb x
  have he : raw g B V b = 0 := hb
  exact congrFun (vanish g h b (by rw [he,map_zero])) x

set_option maxHeartbeats 4000000 in
lemma coordinates (g : GroupAt ι p K) (h : B ⊆ V) :
    Function.Bijective ((projectTo K h).comp (raw g B V)) := by
  have hi : Function.Injective ((projectTo K h).comp (raw g B V)) := by
    rw [injective_iff_map_eq_zero]
    exact vanish g h
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

def coordinatesEquiv (g : GroupAt ι p K) (h : B ⊆ V) : (↥B → K) ≃ₗ[K] (↥B → K) :=
  LinearEquiv.ofBijective _ (coordinates g h)

def sectionAt (g : GroupAt ι p K) (h : B ⊆ V) :=
  (raw g B V).comp (coordinatesEquiv g h).symm.toLinearMap

def family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (h : B ⊆ V) (g : G ι ℤ) := sectionAt (integral p K g) h

set_option maxHeartbeats 4000000 in
lemma sections (g : GroupAt ι p K) (h : B ⊆ V) : Function.LeftInverse (projectTo K h) (sectionAt g h) :=
  fun b => (coordinatesEquiv g h).apply_symm_apply b

set_option maxHeartbeats 4000000 in
lemma raw_inside (g : GroupAt ι p K) (h : B ⊆ V) (b : ↥B → K) :
    raw g B V b ∈ LinearMap.range (sectionAt g h) := by
  refine ⟨coordinatesEquiv g h b,?_⟩
  change raw g B V ((coordinatesEquiv g h).symm (coordinatesEquiv g h b)) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 4000000 in
lemma eval_formula (g : G ι ℤ) (h : B ⊆ V) (b : ↥B → K) (v : ↥V) :
    family p K h g b v = ∑ x : ↥B, (coordinatesEquiv (integral p K g) h).symm b x *
      (expand p K g (term K v.val)).coeff x.val := by
  rw [expand_as]
  change (∑ x : ↥B, (coordinatesEquiv (integral p K g) h).symm b x • col (integral p K g) V x) v = _
  rw [Finset.sum_apply]
  rfl

end
end ChartSections
end

section
namespace CartierLines
noncomputable section
open Classical Polynomial PolynomialVectors

variable {K V : Type} [Field K] {p s P d b : ℕ} [Fact p.Prime] [CharP K p]

def Kept (P : ℕ) (f u : K[X]) :=
  ∀ (t : ℤ) (j : ℕ), (taylor (t:K) u).coeff j =
    (taylor (t:K) f).coeff (j*P+(P-1))

omit [Fact p.Prime] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma short {f : K[X]} (h : f.natDegree < P) : Kept P f (C (f.coeff (P-1))) := by
  intro t j
  rw [taylor_C]
  cases j with
  | zero =>
    rw [coeff_C_zero,zero_mul,zero_add]
    by_cases he : f.natDegree = P-1
    · have hl := leadingCoeff_taylor (t:K) f
      unfold leadingCoeff at hl
      rw [natDegree_taylor,he] at hl
      exact hl.symm
    rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]
  | succ j =>
    rw [coeff_C,ite_eq_right (Nat.succ_ne_zero _),coeff_eq_zero_of_natDegree_lt]
    rw [natDegree_taylor,Nat.succ_mul]
    omega

set_option maxHeartbeats 4000000 in
lemma more {f u : K[X]} (h : Kept (p^s) f u) :
    Kept (p^s) (X^(p^s)*f) (X*u) := by
  intro t j
  have ht : (t:K)^(p^s) = t := (iterateFrobenius_def p s (t:K)).symm.trans
    (map_intCast (iterateFrobenius K p s) _)
  have hp : 0 < p^s := pow_pos (Fact.out : Nat.Prime p).pos _
  rw [taylor_mul,taylor_mul,taylor_pow,taylor_X,add_pow_char_pow,← map_pow,ht, add_mul,add_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,h t j]
  cases j with
  | zero =>
    rw [zero_mul,zero_add,coeff_X_mul_zero,coeff_X_pow_mul',ite_eq_right (by omega)]
  | succ j =>
    have he : (j+1)*p^s + (p^s-1) = j*p^s+(p^s-1)+p^s := by rw [Nat.succ_mul]; omega
    rw [he,coeff_X_pow_mul,coeff_X_mul,h t j]

set_option maxHeartbeats 4000000 in
lemma monomial_keep (p s : ℕ) [Fact p.Prime] [CharP K p] (a : K) (n : ℕ) :
    ∃ u, Kept (p^s) (X^n*C a) u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < p^s
    · refine ⟨_,short (lt_of_le_of_lt natDegree_mul_le ?_)⟩
      rwa [natDegree_X_pow,natDegree_C,add_zero]
    have hp := pow_pos (Fact.out : Nat.Prime p).pos s
    obtain ⟨u,hu⟩ := ih (n-p^s) (by omega)
    have hh := more hu
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (le_of_not_gt hlt)] at hh
    exact ⟨_,hh⟩

set_option maxHeartbeats 4000000 in
theorem keep (p s : ℕ) [Fact p.Prime] [CharP K p] (f : K[X]) :
    ∃ u, Kept (p^s) f u := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    refine ⟨u+v,fun t j => ?_⟩
    rw [map_add,map_add (taylor (t:K)) f g,coeff_add,coeff_add,hu,hv]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comm]
    exact monomial_keep p s a n

set_option maxHeartbeats 4000000 in
lemma limited {f u : K[X]} (h : Kept P f u) (hP : 0 < P) (hf : f.natDegree ≤ d*P+(P-1)) :
    u.natDegree ≤ d := by
  by_contra! he
  have ht := h 0 u.natDegree
  rw [Int.cast_zero,taylor_zero,taylor_zero] at ht
  have hh := Nat.mul_lt_mul_of_pos_right he hP
  have hu : u ≠ 0 := fun h0 => by rw [h0,natDegree_zero] at he; omega
  exact (leadingCoeff_ne_zero.mpr hu) (ht.trans (coeff_eq_zero_of_natDegree_lt (by omega)))

def focus (P : ℕ) (t : ℤ) (w : V → K[X]) :=
  fun i => (X - C (t:K))^(P-1) * w i

set_option maxHeartbeats 4000000 in
lemma focused {t : ℤ} {u w : V → K[X]} (hu : ∀ i, Kept P (focus P t w i) (u i)) :
    atWord (t:K) 0 u = atWord (t:K) 0 w := by
  funext i
  rw [atWord,atWord,hu i t,focus,taylor_mul,taylor_pow,map_sub,taylor_C,taylor_X, add_sub_cancel_right,zero_mul,coeff_X_pow_mul]

set_option maxHeartbeats 4000000 in
theorem compress (p s : ℕ) [Fact p.Prime] [CharP K p] (t : ℤ)
    (w : V → K[X]) (hw : ∀ i, (w i).natDegree ≤ d*p^s) :
    ∃ u : V → K[X], (∀ i, (u i).natDegree ≤ d) ∧
      atWord (t:K) 0 u = atWord (t:K) 0 w ∧
      ∀ (x : ℤ) (U : Submodule K (V → K)) (b : ℕ),
        (∀ j < b*p^s, atWord (x:K) j w ∈ U) →
          ∀ h < b, atWord (x:K) h u ∈ U := by
  choose u hu using fun i => keep p s (focus (p^s) t w i)
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  refine ⟨u,fun i => limited (hu i) hp ?_, focused hu,?_⟩
  · unfold focus
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one,add_comm]
    exact Nat.add_le_add_right (hw i) _
  intro x U b h h₁ hh
  have he : atWord (x:K) h₁ u =
      atWord (x:K) (h₁*p^s + (p^s-1)) (focus (p^s) t w) :=
    funext fun i => hu i x h₁
  rw [he]
  have ht := Nat.mul_le_mul_right (p^s) (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at ht
  unfold focus
  exact product_inside _ _ (fun j hj => h j (by omega))

end
end CartierLines
end

section
namespace SectionLines
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartSections PolynomialVectors
open Finsupp (weight)

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {B V U : Finset (Ex ι)}
  {r b d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma functional (L : R ι K →ₗ[K] K)
    (h : ∀ y ∉ B, L (term K y) = 0) (f : R ι K) :
    L f = ∑ y : ↥B, L (term K y.val) * f.coeff y.val := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  have he (x : Ex ι) : L (monomial x (f.coeff x)) = L (term K x) * f.coeff x := by
    rw [mul_comm,← smul_eq_mul,← map_smul]
    congr 1
    ext z
    simp [term,coeff_monomial,mul_ite]
  simp_rw [he]
  let g := fun x => L (term K x) * f.coeff x
  calc
    _ = ∑ x ∈ f.support ∪ B, g x := by
      apply sum_subset subset_union_left
      intro i _ hi
      simp [notMem_support_iff.mp hi]
    _ = ∑ x ∈ B, g x := by
      symm
      apply sum_subset subset_union_right
      intro i _ hi
      simp [g,h i hi]
    _ = _ := (sum_attach B g).symm

def functionalAt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (e : Option ι) (t : ℤ)
    (x : Ex ι) (j : ℕ) : R ι K →ₗ[K] K :=
  (MvPolynomial.lcoeff K (x.sumElim (Finsupp.single () j))).comp
    (aeval (R:=K) (replacement p K e t)).toLinearMap

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma apply_at (p : ℕ) [Fact p.Prime] (e : Option ι) (t : ℤ) (x : Ex ι) (j : ℕ) (f : R ι K) :
    functionalAt p K e t x j f =
      (AuxiliaryVariable.read (aeval (replacement p K e t) f) x).coeff j := by
  rw [AuxiliaryVariable.coeff]
  rfl

def Through (p r : ℕ) (B : Finset (Ex ι)) :=
  ∀ x, weight (ord p) x ≤ (r:ℤ) → x ∈ B

set_option maxHeartbeats 4000000 in
lemma ignored (K : Type) [Field K] [CharP K p] (hB : Through p r B)
    (e : Option ι) (t : ℤ) (x : Ex ι) (j : ℕ) (hj : weight (ord p) x + j ≤ (r:ℤ)) :
    ∀ y ∉ B, functionalAt p K e t x j (term K y) = 0 := by
  intro y hy
  rw [apply_at]
  apply ChartExpansion.high _ _ _ _ (atom (fun i => -ord p i) y 1)
  have he : weight (fun i => -ord p i) y = -weight (ord p) y := by
    simpa using stat_mul (ord p) y (-1)
  have := mt (hB y) hy
  omega

def vector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (V : Finset (Ex ι))
    (g : G ι ℤ) (e : Option ι) (x : Ex ι) :=
  fun v : ↥V => AuxiliaryVariable.read (withVar p K g e (term K v.val)) x

set_option maxHeartbeats 4000000 in
lemma inside (K : Type) [Field K] [CharP K p] (h : B ⊆ V) (hB : Through p r B)
    (g : G ι ℤ) (e : Option ι) (t : ℤ) (x : Ex ι) (j : ℕ) (hj : weight (ord p) x + j ≤ (r:ℤ)) :
    atWord (t:K) j (vector p K V g e x) ∈ LinearMap.range (family p K h (g*move e t)) := by
  let z := integral p K (g*move e t)
  let b := fun y : ↥B => functionalAt p K e t x j (term K y.val)
  suffices he : atWord (t:K) j (vector p K V g e x) = raw z B V b by
    rw [he]
    exact raw_inside z h b
  funext v
  rw [atWord,vector,← AuxiliaryVariable.shift_read,shifted,← apply_at]
  rw [functional _ (ignored K hB e t x j hj),expand_as]
  change _ = (∑ y : ↥B, b y • col z V y) v
  rw [Finset.sum_apply]
  rfl

def MaxDegree (p d : ℕ) (V : Finset (Ex ι)) :=
  ∀ v ∈ V, weight (deg p) v ≤ ((d*p^Dim ι:ℕ):ℤ)
def Margin (p r b : ℕ) (U : Finset (Ex ι)) :=
  ∀ x ∈ U, weight (ord p) x + ((b*p^Dim ι:ℕ):ℤ) ≤ (r:ℤ)

set_option maxHeartbeats 4000000 in
theorem extension (K : Type) [Field K] [CharP K p] (h : B ⊆ V) (hB : Through p r B)
    (hV : MaxDegree p d V) (hu : U ⊆ V) (hU : Margin p r b U) (g : G ι ℤ) (e : Option ι) :
    ∃ w : ℤ → ↥U → ↥V → Polynomial K,
      (∀ i a v, (w i a v).natDegree ≤ d) ∧
      (∀ i : ℤ, LinearIndependent K (fun a => atWord (i:K) 0 (w i a))) ∧
      (∀ i a (t : ℤ) j, j < b →
        atWord (t:K) j (w i a) ∈ LinearMap.range (family p K h (g*move e t))) := by
  have hv (x : ↥U) (v : ↥V) : (vector p K V g e x v).natDegree ≤ d*p^Dim ι :=
    line_degree g e ((atom (deg p) v.val (1:K)).mono (hV v v.property)) _
  choose w hd he hi using fun (i : ℤ) (x : ↥U) => CartierLines.compress p (Dim ι) i
    (vector p K V g e x) (hv x)
  refine ⟨w,hd,?_,?_⟩
  · intro i
    have hs (x : ↥U) : atWord (i:K) 0 (w i x) =
        col (integral p K g * move e (root ι p (i:K))) V x.val := by
      rw [he]
      funext v
      exact ChartExpansion.at_zero _ _ _ _ _
    simp_rw [hs]
    exact ChartSections.free _ hu
  intro i x t j hj
  apply hi i x t _ b _ _ hj
  intro k hk
  exact inside K h hB g e t x k (by have := hU x x.property; omega)

set_option maxHeartbeats 4000000 in
lemma regular (K : Type) [Field K] [CharP K p] {m : ℕ} (hm : m < p) (b : ℕ) :
    (JetTranslation.factor m b:K) ≠ 0 := by
  rw [JetTranslation.factor,Int.cast_pow,Int.cast_natCast]
  apply pow_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
  exact not_le.mpr hm

set_option maxHeartbeats 4000000 in
theorem smooth (K : Type) [Field K] [CharP K p] {q c C : ℕ}
    (h : B ⊆ V) (hB : Through p r B)
    (hV : MaxDegree p (c*q) V) (hp : c*q^2 < p)
    (hm : ∀ z, 0 < z → C ≤ z → z ∣ q → ∃ U ⊆ V,
      (B.card - U.card)*z ≤ C*B.card ∧ Margin p r (q/z) U) :
    SmoothSections.Smooth q c C (family p K h) := by
  refine ⟨⟨projectTo K h,fun g => sections (integral p K g) h⟩,
    fun _ hl b => regular K (hl.trans_lt hp) b,?_⟩
  intro z hz hC hd g e
  obtain ⟨U,hu,hs,hU⟩ := hm z hz hC hd
  exact ⟨↥U,inferInstance,by simpa only [Fintype.card_coe] using hs,
    extension K h hB hV hu hU g e⟩

end
end SectionLines
end

section
namespace JetBall
noncomputable section
open Classical Finset
open Finsupp (weight)

variable {α : Type} [Fintype α] {u w : α → ℕ} {P r b t z n q : ℕ}

structure Scales (w u : α → ℕ) (P : ℕ) : Prop where
  positive : 0 < P
  exact : ∀ i, w i * u i = P

def cube (u : α → ℕ) (t : ℕ) : Finset (α →₀ ℕ) :=
  (Fintype.piFinset (fun i => range (t*u i))).map Finsupp.equivFunOnFinite.symm.toEmbedding

def ball (w u : α → ℕ) (P r : ℕ) := (cube u (r+1)).filter (fun x => weight w x ≤ r*P)

set_option maxHeartbeats 4000000 in
lemma cube_member {x : α →₀ ℕ} : x ∈ cube u t ↔ ∀ i, x i < t*u i := by
  rw [cube,mem_map_equiv,Fintype.mem_piFinset]
  simp

set_option maxHeartbeats 4000000 in
lemma cube_size (u : α → ℕ) (t : ℕ) : (cube u t).card = t^Fintype.card α * ∏ i, u i := by
  rw [cube,card_map,Fintype.card_piFinset]
  simp only [card_range,prod_mul_distrib,prod_const,card_univ]

omit [Fintype α] in
set_option maxHeartbeats 4000000 in
lemma friendly (h : Scales w u P) (i : α) : 0 < w i ∧ 0 < u i := by
  have hp := h.positive
  rw [← h.exact i] at hp
  exact ⟨Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp⟩

set_option maxHeartbeats 4000000 in
lemma member (h : Scales w u P) {x : α →₀ ℕ} :
    x ∈ ball w u P r ↔ weight w x ≤ r*P := by
  rw [ball,mem_filter,and_iff_right_of_imp]
  intro hl
  apply cube_member.mpr
  intro i
  apply Nat.lt_of_mul_lt_mul_left (a:=w i)
  calc
    _ ≤ weight w x := by
      rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
      simpa [smul_eq_mul,mul_comm] using single_le_sum
        (f:=fun j => x j • w j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    _ ≤ r*P := hl
    _ < _ := by rw [mul_left_comm,h.exact,Nat.succ_mul]; exact Nat.lt_add_of_pos_right h.positive

set_option maxHeartbeats 4000000 in
lemma inner (h : Scales w u P) (hl : Fintype.card α * t ≤ r) :
    cube u t ⊆ ball w u P r := by
  intro x hx
  apply (member h).mpr
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : α, t*P := by
      apply sum_le_sum
      intro i _
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ (cube_member.mp hx i).le).trans_eq
        (by rw [mul_assoc,mul_comm (u i),h.exact])
    _ ≤ _ := by
      rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
      exact Nat.mul_le_mul_right _ hl

set_option maxHeartbeats 4000000 in
lemma upper (w u : α → ℕ) (P r : ℕ) :
    (ball w u P r).card ≤ (r+1)^Fintype.card α * ∏ i, u i :=
  (card_filter_le _ _).trans_eq (cube_size ..)

set_option maxHeartbeats 4000000 in
lemma increasing (h : Scales w u P) (h' : b ≤ r) :
    ball w u P b ⊆ ball w u P r := by
  intro x hx
  exact (member h).mpr (((member h).mp hx).trans (Nat.mul_le_mul_right _ h'))

set_option maxHeartbeats 4000000 in
lemma comparison (h : Scales w u P) (hl : Fintype.card α * t ≤ r)
    (hs : q+1 ≤ n*t) :
    (ball w u P q).card ≤ n^Fintype.card α * (ball w u P r).card := by
  refine (upper w u P q).trans ?_
  have hu := card_le_card (inner h hl)
  rw [cube_size] at hu
  refine le_trans ?_ (Nat.mul_le_mul_left _ hu)
  rw [← mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)

def layer (w u : α → ℕ) (P r b : ℕ) := ball w u P r \ ball w u P (r-b)

omit [Fintype α] in
set_option maxHeartbeats 4000000 in
lemma shift_weight (h : Scales w u P) (i : α) (j : ℕ) (x : α →₀ ℕ) :
    weight w (x + Finsupp.single i (j*b*u i)) = weight w x + j*(b*P) := by
  rw [map_add,Finsupp.weight_single,smul_eq_mul,mul_assoc,mul_comm (u i),h.exact,mul_assoc]

set_option maxHeartbeats 4000000 in
lemma ordered (h : Scales w u P) (hb : b ≤ r)
    {x y : α →₀ ℕ} (hx : x ∈ layer w u P r b) (hy : y ∈ layer w u P r b)
    {j k : ℕ} (hl : j < k) : weight w x + j*(b*P) < weight w y + k*(b*P) := by
  have hi := (member h).mp (mem_sdiff.mp hx).1
  have lo := lt_of_not_ge (mt (member h).mpr (mem_sdiff.mp hy).2)
  rw [Nat.sub_mul] at lo
  have aux := Nat.mul_le_mul_right (b*P) (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at aux
  have := Nat.mul_le_mul_right P hb
  omega

set_option maxHeartbeats 4000000 in
lemma packing (h : Scales w u P) (hb : b ≤ r) (i : α) (z : ℕ) :
    ((ball w u P r).card - (ball w u P (r-b)).card) * z ≤
      (ball w u P (r+z*b)).card := by
  rw [← card_sdiff_of_subset (increasing h (Nat.sub_le _ _))]
  let f := fun a : (α →₀ ℕ) × ℕ => a.1 + Finsupp.single i (a.2*b*u i)
  have hc : ((layer w u P r b) ×ˢ range z).card = (layer w u P r b).card * z := by
    rw [card_product,card_range]
  change (layer w u P r b).card * z ≤ _
  rw [← hc]
  apply card_le_card_of_injOn f
  · rintro ⟨x,j⟩ hx
    obtain ⟨hx,hj⟩ := mem_product.mp hx
    have hi := (member h).mp (mem_sdiff.mp hx).1
    have ht := (mem_range.mp hj).le
    apply (member h).mpr
    dsimp only [f]
    rw [shift_weight h,add_mul,mul_assoc]
    exact Nat.add_le_add hi (Nat.mul_le_mul_right _ ht)
  rintro ⟨x,j⟩ hx ⟨y,k⟩ hy he
  have ex := (mem_product.mp hx).1
  have ey := (mem_product.mp hy).1
  have hs := congrArg (weight w) he
  simp only [f,shift_weight h] at hs
  have hh : j = k := by
    rcases lt_trichotomy j k with hl|hl|hl
    · exact ((ordered h hb ex ey hl).ne hs).elim
    · exact hl
    · exact ((ordered h hb ey ex hl).ne hs.symm).elim
  subst k
  exact Prod.ext (add_right_cancel he) rfl

set_option maxHeartbeats 4000000 in
lemma positive (h : Scales w u P) (r : ℕ) : 0 < (ball w u P r).card :=
  Finset.card_pos.mpr ⟨0,(member h).mpr (by simp)⟩

set_option maxHeartbeats 4000000 in
lemma bounded (h : Scales w u P) (r : ℕ) :
    (ball w u P r).card ≤ ((r+1)*P)^Fintype.card α := by
  refine (upper w u P r).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  have hh : (∏ _i : α, P) = P^Fintype.card α := by simp
  rw [← hh]
  apply Finset.prod_le_prod
  intro i _
  exact (Nat.le_mul_of_pos_left _ (friendly h i).1).trans_eq (h.exact i)

set_option maxHeartbeats 4000000 in
lemma ratio (h : Scales w u P) {A : ℕ} (hn : 0 < n)
    (hl : Fintype.card α*n ≤ r) (hr : q ≤ A*n) :
    (ball w u P q).card ≤ (A+1)^Fintype.card α * (ball w u P r).card := by
  apply comparison h hl
  rw [Nat.succ_mul]
  omega

set_option maxHeartbeats 4000000 in
lemma loss (h : Scales w u P) (i : α) {A L : ℕ} (hn : 0 < n)
    (hl : Fintype.card α*n ≤ r) (hr : r ≤ L*n) (hq : q ≤ A*n)
    (hz : z ∣ q) (ht : q ≤ z*r) :
    ((ball w u P r).card - (ball w u P (r-q/z)).card) * z ≤
      (L+A+1)^Fintype.card α * (ball w u P r).card := by
  have hh : q/z ≤ r := by
    by_cases he : z = 0
    · simp [he]
    exact (Nat.div_le_div_right ht).trans (by rw [Nat.mul_div_cancel_left _ (by omega)])
  refine (packing h hh i z).trans (ratio h hn hl ?_)
  rw [Nat.mul_div_cancel' hz,add_mul]
  exact Nat.add_le_add hr hq

end
end JetBall
end
