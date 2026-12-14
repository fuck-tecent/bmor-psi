import Mathlib
import Conjectures.Erdos.P52.Part036

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace JetCutoff
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues ResidueJets

variable {ι H Q K A α : Type} [Field K] [CommRing A]
variable {p s b n N : ℕ} [Fact p.Prime] {f : Scalar ι s K}
variable {c : Chart ι H Q}

abbrev Expr (α : Type) (p s : ℕ) (K : Type) [Field K] := WP p (s+1) (Slot α s) K
abbrev Tuple (ι α : Type) (p s : ℕ) (K : Type) [Field K] := ι → Expr α p s K
variable {v u : Tuple ι α p s K} {w : Slot α s → ℤ}

def prodSlots (u : Tuple ι α p s K) (x : Expn ι s) :=
  x.prod (fun i r => ((u i.1).coeff i.2)^r)

def term (v u : Tuple ι α p s K) (f : Scalar ι s K) (x : Expn ι s) :=
  subst v (jet p x f) * prodSlots u x

def cutAt (N : ℕ) (v u : Tuple ι α p s K) (f : Scalar ι s K) :=
  ∑ x ∈ (series C v f).support with weight (SlotCounts.wt p) x ≤ N, term v u f x

set_option maxHeartbeats 4000000 in
lemma full (v u : Tuple ι α p s K) (f : Scalar ι s K) :
    subst (v+u) f = ∑ x ∈ (series C v f).support, term v u f x := by
  let L := eval (fun j : Slot ι s => (u j.1).coeff j.2)
  have hc : L.comp C = RingHom.id _ := RingHom.ext fun a => eval_C a
  have hi (i : ι) : change p (s+1) L (indets p s (Scalar α s K) i) = u i := by
    apply TruncatedWittVector.ext
    exact fun j => eval_X (f := fun j : Slot ι s => (u j.1).coeff j.2) (i,j)
  have he : L (series C v f) = subst (v+u) f := by
    rw [series,run_nat]
    simp only [← RingHom.comp_assoc,hc,change_comp,map_add,hi,RingHom.id_comp]
    change run C (u+v) f = run C (v+u) f
    rw [add_comm]
  rw [← he]
  conv_lhs => rw [← support_sum_monomial_coeff (series C v f),map_sum]
  apply sum_congr rfl
  intro x _
  rw [term,show subst v (jet p x f) = _ from run_jet C v x f]
  exact eval_monomial

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma prod_bound {m r : ℤ} (h : ∀ i, Gr w m r (u i)) (x : Expn ι s) :
    Bound w (weight (place (fun _ => m) r p) x) (prodSlots u x) := by
  rw [prodSlots,Finsupp.prod,Finsupp.weight_apply,Finsupp.sum]
  simp only [nsmul_eq_mul]
  exact Bound.prod fun i _ => (h i.1 i.2).pow (x i)

set_option maxHeartbeats 4000000 in
lemma discarded {z : Points α p s K}
    (h : ∀ i, Gr (low p) (-1) 0 (change p (s+1) (shift z) (u i))) (N : ℕ)
    (v : Tuple ι α p s K) (f : Scalar ι s K) :
    High z ((N:ℤ)+1) (subst (v+u) f - cutAt N v u f) := by
  rw [full,cutAt,← sum_filter_add_sum_filter_not _ (fun x => weight (SlotCounts.wt p) x ≤ N)
    (term v u f),add_sub_cancel_left,High,map_sum]
  apply Bound.sum
  intro x hx
  have he : High z (weight (deg p) x) (prodSlots u x) := by
    rw [High,← low_eq]
    have hm : shift z (prodSlots u x) = prodSlots (fun i => change p (s+1) (shift z) (u i)) x := by
      simp only [prodSlots,Finsupp.prod,map_prod,map_pow,change_apply]
    rw [hm]
    exact prod_bound h x
  have hd := (mem_filter.mp hx).2
  apply ((High.nonneg z (subst v (jet p x f))).mul he).mono
  rw [w_deg]
  omega

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma rescale {a d : ℤ} (hf : Bound (deg p) d f) (ha : 0 ≤ a)
    (hv : ∀ i, Gr w a 0 (v i)) : Bound w (a*d) (subst v f) := by
  have he : (fun i : Slot ι s => a * deg p i) = place (fun _ => a) 0 p := by
    funext i
    simp [deg,place]
  have hh := hf.scale ha
  rw [he] at hh
  exact substitute hh hv

set_option maxHeartbeats 4000000 in
lemma cut_divisor [Fintype Q] [CharP K p] (hf : Uniform c p b f)
    (v : Tuple ι α p s K) (t : Tuple Q α p s K) (g : Expr α p s K) (y : Tuple H α p s K)
    (hn : (s+1)*N + n ≤ b) (u : Tuple ι α p s K) :
    g.coeff 0 ^ n ∣ cutAt N (fill c v t g y) u f := by
  apply Finset.dvd_sum
  intro x hx
  have he := (mem_filter.mp hx).2
  apply dvd_mul_of_dvd_left
  exact uniform_jet hf x ((Nat.add_le_add_right (Nat.mul_le_mul_left _ he) n).trans hn)
    _ _ _ _ _

variable [CharP K p] [Infinite K]

set_option maxHeartbeats 4000000 in
lemma cut_degree {a d : ℤ} (hf : Bound (deg p) d f) (ha : 0 ≤ a)
    (hv : ∀ i, Gr w a 0 (v i)) (hu : ∀ i, Gr w a 0 (u i)) (N : ℕ) :
    Bound w (a*d) (cutAt N v u f) := by
  apply Bound.sum
  intro x _
  have he : place (fun _ => a) 0 p = (fun i : Slot ι s => a * deg p i) := by
    funext i
    simp [deg,place]
  have hx : Bound (deg p) (d - weight (deg p) x) (jet p x f) :=
    jet_bound (p := p) 1 hf x
  have ht := (rescale hx ha hv).mul (prod_bound hu x)
  rw [he,stat_mul,mul_sub,sub_add_cancel] at ht
  exact ht

set_option maxHeartbeats 4000000 in
lemma cut_energy {d : ℤ} (hf : Bound (en p) d f)
    (hv : ∀ i, Gr w 0 1 (v i)) (hu : ∀ i, Gr w 0 1 (u i)) (N : ℕ) :
    Bound w d (cutAt N v u f) := by
  apply Bound.sum
  intro x _
  have ht := (substitute (jet_energy hf x) hv).mul (prod_bound hu x)
  exact ht.mono (le_of_eq (sub_add_cancel _ _))

end
end JetCutoff
end

section
namespace IntegralExpressions
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues ResidueJets JetCutoff

variable {ι H Q K A α : Type} [Field K] [CommRing A]
variable {p s n a b : ℕ} [Fact p.Prime] {f : Scalar ι s K}
variable {c : Chart ι H Q} {x y : Expr α p s K} {z : Points α p s K}
variable {v : Tuple ι α p s K} {u : Tuple Q α p s K}

def atPoint (z : Points α p s K) :=
  change p (s+1) (run (RingHom.id K) z)

def around (z : Points α p s K) :=
  change p (s+1) (shift z)

def fixed (z : Points α p s K) :=
  (change p (s+1) (C : K →+* Scalar α s K)).comp (atPoint z)

structure Valid (a : ℕ) (x : Expr α p s K) : Prop where
  degB : Gr (deg p) a 0 x
  enB : Gr (en p) 0 1 x
  localB : ∀ z : Points α p s K, Gr (low p) (-1) 0 (around z x - fixed z x)

set_option maxHeartbeats 4000000 in
lemma Valid.mono (hx : Valid a x) (h : a ≤ b) : Valid b x :=
  { hx with degB := hx.degB.mono (by exact_mod_cast h) }

set_option maxHeartbeats 4000000 in
lemma Valid.off (hx : Valid a x) (hz : atPoint z x = 0) :
    Gr (low p) (-1) 0 (change p (s+1) (shift z) x) := by
  have he := hx.localB z
  rw [fixed,RingHom.comp_apply,hz,map_zero,sub_zero] at he
  exact he

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma flat (x : Expr α p s K) : Gr (low p) 0 0 x := by
  intro j
  simp only [zero_mul,add_zero]
  refine Bound.by_var _ ?_
  intro i
  simp [low,place]

set_option maxHeartbeats 4000000 in
lemma valid_var (i : α) : Valid 1 (vars p (s+1) K i) := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.cast_one]
    exact Gr.indet (u := fun _ => 1) i
  · exact Gr.indet (u := fun _ => 0) i
  intro z
  rw [around,shift,change_run,fixed,RingHom.comp_apply,atPoint,change_run,add_sub_cancel_right]
  exact Gr.indet (u := fun _ => -1) i

set_option maxHeartbeats 4000000 in
lemma valid_int (b : ℤ) : Valid 0 (b : Expr α p s K) := by
  refine ⟨?_,Gr.int _ zero_le_one b,?_⟩
  · rw [Nat.cast_zero]
    exact Gr.int _ le_rfl b
  intro z
  rw [map_intCast,map_intCast,sub_self]
  exact Gr.zero _ _ _ _ _

set_option maxHeartbeats 4000000 in
lemma valid_zero (a : ℕ) : Valid a (0 : Expr α p s K) := by
  simpa using (valid_int (α := α) (s := s) (K := K) (p := p) 0).mono (Nat.zero_le a)

set_option maxHeartbeats 4000000 in
lemma valid_one : Valid 0 (1 : Expr α p s K) := by
  simpa using valid_int (α := α) (s := s) (K := K) (p := p) 1

variable [CharP K p] [Infinite K]
set_option maxHeartbeats 4000000 in
lemma Valid.add (hx : Valid a x) (hy : Valid a y) : Valid a (x+y) := by
  refine ⟨hx.degB.add hy.degB le_rfl,hx.enB.add hy.enB zero_le_one,?_⟩
  intro z
  rw [map_add,map_add,add_sub_add_comm]
  exact (hx.localB z).add (hy.localB z) le_rfl

set_option maxHeartbeats 4000000 in
lemma Valid.sub (hx : Valid a x) (hy : Valid a y) : Valid a (x-y) := by
  refine ⟨hx.degB.sub hy.degB le_rfl,hx.enB.sub hy.enB zero_le_one,?_⟩
  intro z
  rw [map_sub,map_sub,sub_sub_sub_comm]
  exact (hx.localB z).sub (hy.localB z) le_rfl

set_option maxHeartbeats 4000000 in
lemma Valid.mul (hx : Valid a x) (hy : Valid b y) : Valid (a+b) (x*y) := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.cast_add]
    exact hx.degB.mul hy.degB le_rfl
  · simpa using hx.enB.mul hy.enB zero_le_one
  intro z
  rw [map_mul,map_mul,show around z x * around z y - fixed z x * fixed z y =
    (around z x-fixed z x)*around z y + fixed z x*(around z y-fixed z y) by ring]
  apply Gr.add _ _ le_rfl
  · simpa using (hx.localB z).mul (flat _) le_rfl
  simpa using (flat _).mul (hy.localB z) le_rfl

set_option maxHeartbeats 4000000 in
lemma Valid.pow (hx : Valid a x) (r : ℕ) : Valid (a*r) (x^r) := by
  induction r with
  | zero => rw [pow_zero,mul_zero]; exact valid_one
  | succ r ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul hx

set_option maxHeartbeats 4000000 in
lemma valid_sum {t : Finset ι} {P : ι → Expr α p s K} (h : ∀ i ∈ t, Valid a (P i)) :
    Valid a (∑ i ∈ t, P i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact valid_zero a
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxHeartbeats 4000000 in
lemma valid_prod {t : Finset ι} {P : ι → Expr α p s K} {d : ι → ℕ}
    (h : ∀ i ∈ t, Valid (d i) (P i)) : Valid (∑ i ∈ t,d i) (∏ i ∈ t,P i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact valid_one
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

abbrev ZPoly (α : Type) := MvPolynomial α ℤ

def evalZ (x : α → A) : ZPoly α →+* A := eval₂Hom (Int.castRingHom A) x

def readW (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] : ZPoly α →+* Expr α p s K :=
  evalZ (vars p (s+1) K)

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma map_evalZ {R : Type} [CommRing R] (φ : A →+* R) (x : α → A) (P : ZPoly α) :
    φ (evalZ x P) = evalZ (φ ∘ x) P := by
  rw [evalZ,map_eval₂Hom,evalZ]
  have h : φ.comp (Int.castRingHom A) = Int.castRingHom R := by ext; simp
  rw [h]
  rfl

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma evalZ_specialize (P : ZPoly α) (x : α → ℤ) :
    evalZ (fun i => (x i : A)) P = ↑(eval x P) := by
  have he := map_evalZ (Int.castRingHom A) x P
  have ht : (Int.castRingHom ℤ) = RingHom.id ℤ := by ext; simp
  rw [evalZ,ht] at he
  exact he.symm

def pointZ (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (x : α → ℤ) : Points α p s K :=
  fun i => x i

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma at_read (x : α → ℤ) (P : ZPoly α) :
    atPoint (pointZ p s K x) (readW p s K P) = ↑(eval x P) := by
  rw [readW,map_evalZ,← evalZ_specialize]
  have he : atPoint (pointZ p s K x) ∘ vars p (s+1) K = (fun i => (x i : W p (s+1) K)) :=
    funext fun i => change_run (RingHom.id K) (pointZ p s K x) i
  rw [he]

set_option maxHeartbeats 4000000 in
lemma valid_read {P : ZPoly α} (h : P.totalDegree ≤ a) :
    Valid a (readW p s K P) := by
  rw [← support_sum_monomial_coeff P,map_sum]
  apply valid_sum
  intro x hx
  rw [readW,evalZ,eval₂Hom_monomial,Int.coe_castRingHom,Finsupp.prod]
  have hh := valid_prod (t := x.support)
    (fun i _ => (valid_var i (p := p) (s := s) (K := K)).pow (x i))
  refine ((valid_int _).mul hh).mono ?_
  simp only [zero_add,one_mul]
  exact (Finset.le_sup (f := fun y => Finsupp.sum y (fun _ e => e)) hx).trans h

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma base_read (P : ZPoly α) :
    (readW p s K P).coeff 0 =
      evalZ (fun i => X (i,(0 : Fin (s+1))) : α → Scalar α s K) P := by
  rw [← base_apply,readW,map_evalZ]
  rfl

set_option maxHeartbeats 4000000 in
lemma valid_fill [Fintype Q] {g : Expr α p s K} {y : Tuple H α p s K}
    (hv : ∀ i, Valid a (v i)) (hu : ∀ j, Valid a (u j)) (hg : Valid a g)
    (hy : ∀ i, Valid a (y i)) (i : ι) : Valid (a+a) (fill c v u g y i) := by
  by_cases h : i ∈ Set.range c.row
  · obtain ⟨r,rfl⟩ := h
    rw [fill,inside]
    refine Valid.add (valid_sum ?_) (hg.mul (hy _))
    intro j _
    apply Valid.mul _ (hu j)
    unfold entry
    cases c.col r j
    · exact valid_zero _
    exact hv _
  rw [fill,untouched _ _ _ h]
  exact (hv i).mono (Nat.le_add_right ..)

def readTuple (p s : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (V : ι → ZPoly α) : Tuple ι α p s K := readW p s K ∘ V

def values (V : ι → ZPoly α) (x : α → ℤ) := eval x ∘ V

def Fits [Fintype Q] (c : Chart ι H Q) (V : ι → ZPoly α) (U : Q → ZPoly α)
    (G : ZPoly α) (Y : H → ZPoly α) (x : α → ℤ) :=
  fill c (values V x) (values U x) (eval x G) (values Y x) = values V x

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma read_tuple_at (V : ι → ZPoly α) (x : α → ℤ) :
    atPoint (pointZ p s K x) ∘ readTuple p s K V = pointZ p s K (values V x) :=
  funext fun i => at_read x (V i)

variable {V : ι → ZPoly α} {U : Q → ZPoly α} {G : ZPoly α} {Y : H → ZPoly α}
variable [Fintype Q]

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma at_fill {x : α → ℤ} (h : Fits c V U G Y x) :
    atPoint (pointZ p s K x) ∘
      fill c (readTuple p s K V) (readTuple p s K U) (readW p s K G) (readTuple p s K Y) =
    atPoint (pointZ p s K x) ∘ readTuple p s K V := by
  rw [map_fill,read_tuple_at,read_tuple_at,read_tuple_at,at_read]
  have he := map_fill c (Int.castRingHom (W p (s+1) K)) (values V x) (values U x)
    (eval x G) (values Y x)
  rw [show fill _ _ _ _ _ = _ from h] at he
  exact he.symm

omit [Fintype Q] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma specialize_subst (V : ι → ZPoly α) (x : α → ℤ) (f : Scalar ι s K) :
    run (RingHom.id K) (pointZ p s K x) (subst (readTuple p s K V) f) =
    run (RingHom.id K) (pointZ p s K (values V x)) f := by
  let L := run (RingHom.id K) (pointZ p s K x)
  have hC : L.comp C = RingHom.id K := RingHom.ext (run_C _ _)
  change L (run C (readTuple p s K V) f) = _
  rw [run_nat,hC]
  exact congrArg (fun v => run (RingHom.id K) v f) (read_tuple_at _ _)

set_option maxHeartbeats 4000000 in
theorem pattern {D : ℤ} {N r : ℕ}
    (hf : Bound (deg p) D f) (hu : Uniform c p b f)
    (hr : (s+1)*N + r ≤ b)
    (hv : ∀ i, (V i).totalDegree ≤ a) (ht : ∀ j, (U j).totalDegree ≤ a)
    (hg : G.totalDegree ≤ a) (hy : ∀ i, (Y i).totalDegree ≤ a) :
    ∃ Φ : Scalar α s K, Bound (deg p) (((a+a:ℕ):ℤ)*D) Φ ∧ Bound (en p) (s*D) Φ ∧
      (readW p s K G).coeff 0 ^ r ∣ Φ ∧
      ∀ x, Fits c V U G Y x → High (pointZ p s K x) ((N:ℤ)+1)
        (subst (readTuple p s K V) f - Φ) := by
  let v := readTuple p s K V
  let B := fill c v (readTuple p s K U) (readW p s K G) (readTuple p s K Y)
  have hv' (i) : Valid a (v i) := valid_read (hv i)
  have hb (i) : Valid (a+a) (B i) := valid_fill hv' (fun j => valid_read (ht j))
    (valid_read hg) (fun j => valid_read (hy j)) i
  have hd (i) : Valid (a+a) ((v-B) i) := ((hv' i).mono (Nat.le_add_right _ _)).sub (hb i)
  refine ⟨cutAt N B (v-B) f,cut_degree hf (by positivity) (fun i => (hb i).degB)
    (fun i => (hd i).degB) N,cut_energy (energy_of_degree hf) (fun i => (hb i).enB)
    (fun i => (hd i).enB) N,cut_divisor hu _ _ _ _ hr _,?_⟩
  intro x hx
  have he (i) : atPoint (pointZ p s K x) ((v-B) i) = 0 := by
    rw [Pi.sub_apply,map_sub,sub_eq_zero]
    exact (congrFun (at_fill (p := p) (s := s) (K := K) hx) i).symm
  have hj := discarded (fun i => (hd i).off (he i)) N B f
  rw [add_sub_cancel] at hj
  exact hj
end
end IntegralExpressions
end

section
namespace TwoTranslations
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open WittTools WittGrading PivotEnergy WittEvaluation JetBounds IntegralExpressions
open SlotCounts (Slot Expn)
open Finsupp (weight)

variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {p s n : ℕ} [Fact p.Prime]

abbrev Pair (α : Type) (s : ℕ) (K : Type) [Field K] := Nest α (Slot α s) K
def plain (x : α → ℤ) : MvPolynomial α R →+* MvPolynomial α R :=
  eval₂Hom C (fun i => X i + C (x i : R))

set_option maxHeartbeats 4000000 in
lemma plain_C (x : α → ℤ) (a : R) : plain x (C a) = C a := eval₂Hom_C _ _ _
set_option maxHeartbeats 4000000 in
lemma plain_X (x : α → ℤ) (i : α) : plain x (X i : MvPolynomial α R) = X i + C (x i : R) :=
  eval₂Hom_X' _ _ _

set_option maxHeartbeats 4000000 in
lemma plain_map (x : α → ℤ) (φ : R →+* S) (F : MvPolynomial α R) :
    plain x (MvPolynomial.map φ F) = MvPolynomial.map φ (plain x F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C,plain_C,plain_C,map_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,map_X,plain_X,hf,map_add,map_intCast]

set_option maxHeartbeats 4000000 in
lemma plain_undo (x : α → ℤ) (F : MvPolynomial α R) :
    plain x (plain (-x) F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [plain_C,plain_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,plain_X,map_add,plain_X,plain_C,Pi.neg_apply,Int.cast_neg,map_neg, add_neg_cancel_right]

set_option maxHeartbeats 4000000 in
lemma plain_degree [Nontrivial R] (x : α → ℤ) (F : MvPolynomial α R) :
    (plain x F).totalDegree ≤ F.totalDegree := by
  conv_lhs => rw [← support_sum_monomial_coeff F,map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [plain,eval₂Hom_monomial,Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  apply le_trans _ (le_totalDegree ha)
  refine (totalDegree_finsetProd ..).trans ?_
  apply sum_le_sum
  intro i _
  have h : ((X i : MvPolynomial α R) + C (x i : R)).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le ((totalDegree_X i).le) (by rw [totalDegree_C]; decide))
  exact (totalDegree_pow ..).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (a i) h)

def move (p s : ℕ) [Fact p.Prime] (x : α → ℤ) : Pair α s K →+* Pair α s K :=
  (MvPolynomial.map (shift (pointZ p s K x))).comp (plain x)

def Near (p : ℕ) [Fact p.Prime] (x : α → ℤ) (n : ℕ) (F : Pair α s K) :=
  Budget (fun _ => -(p:ℤ)^s) (low p) (-(n:ℤ)) (move p s x F)

def Zdeg (p : ℕ) (n : ℕ) (F : Pair α s K) :=
  Budget (fun _ => 0) (deg p) (n:ℤ) F

variable {x : α → ℤ} {F G : Pair α s K} {m : ℕ}

set_option maxHeartbeats 4000000 in
lemma move_C (p : ℕ) [Fact p.Prime] (x : α → ℤ) (a : Scalar α s K) :
    move p s x (C a) = C (shift (pointZ p s K x) a) := by
  rw [move,RingHom.comp_apply,plain_C,map_C]

set_option maxHeartbeats 4000000 in
lemma move_X (p s : ℕ) [Fact p.Prime] (x : α → ℤ) (i : α) :
    move p s x (X i : Pair α s K) = X i + C (x i : Scalar α s K) := by
  rw [move,RingHom.comp_apply,plain_X,map_add,map_X,map_C,map_intCast]

set_option maxHeartbeats 4000000 in
lemma Near.mono (h : Near p x n F) (he : m ≤ n) : Near p x m F :=
  Budget.mono h (by omega)

set_option maxHeartbeats 4000000 in
lemma Near.zero (p n : ℕ) [Fact p.Prime] (x : α → ℤ) : Near p x n (0 : Pair α s K) := by
  rw [Near,map_zero]
  exact Budget.zero _ _ _

set_option maxHeartbeats 4000000 in
lemma Near.all (p : ℕ) [Fact p.Prime] (x : α → ℤ) (F : Pair α s K) : Near p x 0 F := by
  intro i
  rw [const_weight,Nat.cast_zero,neg_zero,neg_mul,sub_neg_eq_add]
  exact (Bound.by_var _ (fun j => by simp [low,place])).mono (by positivity)

set_option maxHeartbeats 4000000 in
lemma Near.add (h : Near p x n F) (k : Near p x n G) : Near p x n (F+G) := by
  rw [Near,map_add]
  exact Budget.add h k

set_option maxHeartbeats 4000000 in
lemma Near.sub (h : Near p x n F) (k : Near p x n G) : Near p x n (F-G) := by
  rw [Near,map_sub]
  exact Budget.sub h k

set_option maxHeartbeats 4000000 in
lemma Near.mul (h : Near p x n F) (k : Near p x m G) : Near p x (n+m) (F*G) := by
  rw [Near,map_mul,Nat.cast_add,neg_add]
  exact Budget.mul h k

set_option maxHeartbeats 4000000 in
lemma Near.scalar {a : Scalar α s K} (h : High (pointZ p s K x) n a) : Near p x n (C a) := by
  rw [Near,move_C]
  exact Budget.coefficient _ h

set_option maxHeartbeats 4000000 in
lemma Near.take (h : Near p x n F) (i : α →₀ ℕ) :
    High (pointZ p s K x) (n - (p:ℤ)^s*i.degree) ((plain x F).coeff i) := by
  have k := h i
  rw [move,RingHom.comp_apply,coeff_map,const_weight,neg_mul] at k
  exact k.mono (by omega)

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.mono (h : Zdeg p n F) (hn : n ≤ m) : Zdeg p m F := Budget.mono h (by omega)
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.add (h : Zdeg p n F) (k : Zdeg p n G) : Zdeg p n (F+G) := Budget.add h k
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.sub (h : Zdeg p n F) (k : Zdeg p n G) : Zdeg p n (F-G) := Budget.sub h k
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.mul (h : Zdeg p n F) (k : Zdeg p m G) : Zdeg p (n+m) (F*G) := by
  rw [Zdeg,Nat.cast_add]
  exact Budget.mul h k
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.pow (h : Zdeg p n F) (r : ℕ) : Zdeg p (r*n) (F^r) := by
  rw [Zdeg,Nat.cast_mul]
  exact Budget.pow h _
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.zero : Zdeg p n (0 : Pair α s K) := Budget.zero _ _ _
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.one : Zdeg p 0 (1 : Pair α s K) := by
  rw [Zdeg,Nat.cast_zero]
  exact Budget.one _ _
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.scalar {a : Scalar α s K} (h : Bound (deg p) n a) : Zdeg p n (C a) :=
  Budget.coefficient _ h
omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Zdeg.coeff (h : Zdeg p n F) (i : α →₀ ℕ) : Bound (deg p) n (F.coeff i) :=
  Budget.coeff h i

def powerVar (p s : ℕ) (i : α) : Scalar α s K := X (i,(0:Fin (s+1))) ^ (p^s)
def gap (p s : ℕ) (i : α) : Pair α s K := C (powerVar p s i) - X i

set_option maxHeartbeats 4000000 in
lemma shift_base (x : α → ℤ) (i : α) :
    shift (pointZ p s K x) (X (i,0)) = X (i,0) + (x i : Scalar α s K) := by
  rw [shift,run_X,← base_apply,map_add,base_apply,base_apply,coeff_vars,change_apply,
    ← base_apply,pointZ,map_intCast,map_intCast]

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma gap_deg (i : α) : Zdeg p (p^s) (gap p s i : Pair α s K) := by
  apply Zdeg.sub
  · apply Zdeg.scalar
    simpa [deg,place,powerVar] using
      (Bound.var (R := K) (deg p) (i,(0:Fin (s+1)))).pow (p^s)
  exact Budget.mono (Budget.variable (fun _ => 0) _ _) (Nat.cast_nonneg _)

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma gap_t (i : α) : (gap p s i : Pair α s K).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp)

set_option maxHeartbeats 4000000 in
lemma move_gap (p : ℕ) [Fact p.Prime] [CharP K p] (x : α → ℤ) (i : α) :
    move p s x (gap p s i : Pair α s K) = gap p s i := by
  have he : (x i : Scalar α s K) ^ (p^s) = ↑(x i) := by
    rw [← iterateFrobenius_def,map_intCast]
  rw [gap,map_sub,move_C,move_X,powerVar,map_pow,shift_base,add_pow_char_pow,he,map_add]
  abel

set_option maxHeartbeats 4000000 in
lemma gap_near [CharP K p] (x : α → ℤ) (i : α) :
    Near p x (p^s) (gap p s i : Pair α s K) := by
  rw [Near,move_gap,gap,Nat.cast_pow]
  apply Budget.sub
  · apply Budget.coefficient
    simpa [low,place,powerVar] using
      (Bound.var (R := K) (low p) (i,(0:Fin (s+1)))).pow (p^s)
  exact Budget.variable _ _ _

end
end TwoTranslations
end

section
namespace OrdinaryPieces
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations

variable {α K : Type} [Field K] {p s n a b d e r t E J : ℕ} [Fact p.Prime]

inductive Pieces (p : ℕ) [Fact p.Prime] (H : Pair α s K)
    (a d r : ℕ) : Pair α s K → Prop
  | pure (j c : ℕ) (F : Pair α s K) (hr : r ≤ j+c)
      (hz : Zdeg p (a+j*p^s) F) (ht : F.totalDegree+c*H.totalDegree ≤ d)
      (hn : ∀ x, Near p x (j*p^s) F) : Pieces p H a d r (H^c * F)
  | add {F G : Pair α s K} : Pieces p H a d r F → Pieces p H a d r G → Pieces p H a d r (F+G)

variable {F G H : Pair α s K}

set_option maxHeartbeats 4000000 in
lemma Pieces.mono (h : Pieces p H a d r F) (ha : a ≤ b) (hd : d ≤ e) (hr : t ≤ r) :
    Pieces p H b e t F := by
  induction h with
  | pure j c F h h1 h2 h3 =>
    exact pure j c F (hr.trans h) (h1.mono (by omega)) (h2.trans hd) h3
  | add _ _ h k => exact h.add k

set_option maxHeartbeats 4000000 in
lemma Pieces.mul (h : Pieces p H a d r F) (k : Pieces p H b e t G) :
    Pieces p H (a+b) (d+e) (r+t) (F*G) := by
  induction h with
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | pure j c F hr hz ht hn =>
    induction k with
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
    | pure i m G hs hy hd hk =>
      rw [show H^c*F*(H^m*G) = H^(c+m)*(F*G) by rw [pow_add]; ring]
      refine Pieces.pure (j+i) (c+m) _ (by omega) ((hz.mul hy).mono ?_) ?_ ?_
      · rw [add_mul]; omega
      · rw [add_mul]
        have h0 := totalDegree_mul F G
        omega
      intro x
      rw [add_mul]
      exact (hn x).mul (hk x)

set_option maxHeartbeats 4000000 in
lemma direct (h : r ≤ n) (hz : Zdeg p (a+n*p^s) F) (hd : F.totalDegree ≤ d)
    (hn : ∀ x, Near p x (n*p^s) F) : Pieces p H a d r F := by
  simpa only [pow_zero,one_mul] using (Pieces.pure (p := p) (H := H) (a := a) (d := d)
    (r := r) n 0 F (by omega) hz (by simpa using hd) hn)

set_option maxHeartbeats 4000000 in
lemma static (hz : Zdeg p a F) (hd : F.totalDegree ≤ d) : Pieces p H a d 0 F := by
  apply direct (n := 0) le_rfl (by simpa using hz) hd
  simpa using fun x => Near.all p x F

set_option maxHeartbeats 4000000 in
lemma Pieces.zero : Pieces p H a d r 0 :=
  direct (n := r) le_rfl Zdeg.zero (by simp) fun x => Near.zero _ _ _

set_option maxHeartbeats 4000000 in
lemma Pieces.one : Pieces p H 0 0 0 1 := static Zdeg.one (by simp)

set_option maxHeartbeats 4000000 in
lemma Pieces.pow (h : Pieces p H a d r F) (m : ℕ) :
    Pieces p H (m*a) (m*d) (m*r) (F^m) := by
  induction m with
  | zero => simpa using (Pieces.one (p := p) (H := H))
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul h

set_option maxHeartbeats 4000000 in
lemma Pieces.sum {ι : Type} {u : Finset ι} {v : ι → Pair α s K}
    (h : ∀ i ∈ u, Pieces p H a d r (v i)) : Pieces p H a d r (∑ i ∈ u, v i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty]; exact Pieces.zero
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxHeartbeats 4000000 in
lemma Pieces.prod {ι : Type} {u : Finset ι} {v : ι → Pair α s K} {d : ι → ℕ}
    (h : ∀ i ∈ u, Pieces p H 0 (d i) 0 (v i)) :
    Pieces p H 0 (∑ i ∈ u, d i) 0 (∏ i ∈ u, v i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact Pieces.one
  | @insert i u hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxHeartbeats 4000000 in
lemma Pieces.extract (h : Pieces p H a d (E+J) F) (hH : Zdeg p 0 H) :
    ∃ B : Pair α s K, Zdeg p (a+J*p^s) B ∧ B.totalDegree ≤ d ∧
      ∀ x, Near p x (J*p^s+1) (F-H^E*B) := by
  induction h with
  | add _ _ h k =>
    obtain ⟨B,hB,hd,hb⟩ := h
    obtain ⟨A,hA,he,ha⟩ := k
    refine ⟨B+A,hB.add hA,(totalDegree_add ..).trans (max_le hd he),fun x => ?_⟩
    rw [mul_add,add_sub_add_comm]
    exact (hb x).add (ha x)
  | pure j c F hr hz ht hn =>
    by_cases hj : j ≤ J
    · refine ⟨H^(c-E)*F,((hH.pow _).mul hz).mono ?_,(totalDegree_mul ..).trans ?_,?_⟩
      · rw [mul_zero,zero_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
      · have := totalDegree_pow H (c-E)
        have := Nat.mul_le_mul_right H.totalDegree (Nat.sub_le c E)
        omega
      intro x
      rw [← mul_assoc,← pow_add,Nat.add_sub_cancel' (show E ≤ c by omega),sub_self]
      exact Near.zero _ _ _
    refine ⟨0,Zdeg.zero,by simp,?_⟩
    intro x
    rw [mul_zero,sub_zero]
    have hp := pow_pos (Fact.out : Nat.Prime p).pos s
    exact ((Near.all p x _).mul (hn x)).mono (by
      rw [zero_add]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp)

set_option maxHeartbeats 4000000 in
lemma Pieces.base (h : H.totalDegree ≤ d) : Pieces p H 0 d 1 H := by
  have hp : Pieces p H 0 d 1 (H^1 * 1) := by
    apply Pieces.pure 0 1 _
    · decide
    · simpa using (Zdeg.one (p := p) (α := α) (s := s) (K := K))
    · simpa using h
    · intro x
      rw [zero_mul]
      exact Near.all _ _ _
  simpa using hp

variable [CharP K p]
set_option maxHeartbeats 4000000 in
lemma gap_piece (i : α) : Pieces p H 0 1 1 (gap p s i) := by
  refine direct (n := 1) le_rfl ?_ (gap_t i) ?_
  · rw [one_mul,zero_add]
    exact gap_deg _
  intro x
  rw [one_mul]
  exact gap_near x i

set_option maxHeartbeats 4000000 in
lemma power_piece (i : α) : Pieces p H 0 1 0 (C (powerVar p s i)) := by
  have h : Pieces p H 0 1 0 (X i) := static (by
    rw [Zdeg,Nat.cast_zero]
    exact Budget.variable _ _ _) (totalDegree_X _).le
  simpa only [gap,sub_add_cancel] using
    ((gap_piece (H := H) (p := p) i).mono le_rfl le_rfl (Nat.zero_le _)).add h
end
end OrdinaryPieces
end

section
namespace BasePowers
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations OrdinaryPieces
open SlotCounts (Slot Expn)
open Finsupp (weight)

variable {α K : Type} [Field K] {p s n a b d e r t E J : ℕ} [Fact p.Prime]
variable {H : Pair α s K} {G : ZPoly α}

def ordinary (s : ℕ) (K : Type) [Field K] : ZPoly α →+* Pair α s K :=
  MvPolynomial.map (Int.castRingHom _)

def fromBase (p s : ℕ) (K : Type) [Field K] : ZPoly α →+* Scalar α s K :=
  evalZ (powerVar p s)

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma ordinary_coeff (G : ZPoly α) (i : α →₀ ℕ) :
    (ordinary s K G).coeff i = ↑(G.coeff i) := by rw [ordinary,coeff_map]; rfl

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma ordinary_z (G : ZPoly α) : Zdeg p 0 (ordinary s K G) := by
  intro i
  rw [ordinary_coeff,const_weight,zero_mul,sub_zero,Nat.cast_zero,
    ← map_intCast (C : K →+* Scalar α s K)]
  exact Bound.const _ _

set_option maxHeartbeats 4000000 in
lemma map_degree {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (F : MvPolynomial α R) :
    (MvPolynomial.map φ F).totalDegree ≤ F.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

set_option maxHeartbeats 4000000 in
lemma ordinary_t (G : ZPoly α) : (ordinary s K G).totalDegree ≤ G.totalDegree := map_degree _ _

set_option maxHeartbeats 4000000 in
lemma ordinary_X (i : α) : ordinary s K (X i) = X i := map_X _ _

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma fromBase_X (i : α) : fromBase p s K (X i) = powerVar p s i := eval₂Hom_X' _ _ _

set_option maxHeartbeats 4000000 in
lemma fromBase_power [CharP K p] (G : ZPoly α) :
    fromBase p s K G = (readW p s K G).coeff 0 ^ (p^s) := by
  rw [base_read,← iterateFrobenius_def,map_evalZ]
  rfl

set_option maxHeartbeats 4000000 in
theorem by_degree {p : ZPoly α} {P : MvPolynomial α ℤ → ℕ → Prop}
    (atoms : ∀ c d, P (C c) d)
    (add : ∀ f g d, P f d → P g d → P (f+g) d)
    (step : ∀ f i d, f.totalDegree ≤ d → P f d → P (f*X i) (d+1))
    (hp : p.totalDegree ≤ d) : P p d := by
  have mono : ∀ (u : α →₀ ℕ) (a : ℤ), ∀ d, (monomial u a).totalDegree ≤ d →
      P (monomial u a) d := by
    apply induction_on_monomial (motive := fun f => ∀ d, f.totalDegree ≤ d → P f d)
    · exact fun a d _ => atoms a d
    intro q i ih t hq
    by_cases hz : q = 0
    · rw [hz,zero_mul]
      simpa only [map_zero] using atoms 0 t
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hq
    cases t with
    | zero => omega
    | succ t => exact step _ _ _ (by omega) (ih _ (by omega))
  rw [← support_sum_monomial_coeff p]
  suffices h : ∀ s ⊆ p.support, P (∑ v ∈ s, monomial v (p.coeff v)) d from h _ Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using atoms 0 d
  | @insert a s ha ih =>
    intro hs
    rw [sum_insert ha]
    obtain ⟨ha',hs'⟩ := insert_subset_iff.mp hs
    exact add _ _ _ (mono _ _ _ (by
      rw [totalDegree_monomial _ (mem_support_iff.mp ha')]
      exact (le_totalDegree ha').trans hp)) (ih hs')

variable [CharP K p]

set_option maxHeartbeats 4000000 in
lemma remainder_piece (h : G.totalDegree ≤ d) :
    Pieces p H 0 d 1 (C (fromBase p s K G) - ordinary s K G) := by
  refine by_degree (P := fun g n => Pieces p H 0 n 1 (C (fromBase p s K g) - ordinary s K g))
    ?_ ?_ ?_ h
  · intro a n
    rw [fromBase,evalZ,eval₂Hom_C,ordinary,map_C,sub_self]
    exact Pieces.zero
  · intro f g n hf hg
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact hf.add hg
  intro f i n hf ih
  have hh : Pieces p H 0 n 0 (ordinary s K f) := static (ordinary_z _) ((ordinary_t _).trans hf)
  rw [map_mul,map_mul,map_mul,fromBase_X,ordinary_X]
  have h0 := (ih.mul (power_piece i)).add (hh.mul (gap_piece i))
  rw [show C (fromBase p s K f) * C (powerVar p s i) - ordinary s K f * X i =
    (C (fromBase p s K f)-ordinary s K f)*C (powerVar p s i)+ordinary s K f*gap p s i by
      rw [gap]; ring]
  exact h0

set_option maxHeartbeats 4000000 in
lemma modulus_piece (G : ZPoly α) :
    Pieces p (ordinary s K G) 0 G.totalDegree 1 (C (fromBase p s K G)) := by
  have h := (remainder_piece (G := G) (H := ordinary s K G) (p := p) le_rfl).add
    (Pieces.base (ordinary_t _))
  rwa [sub_add_cancel] at h

variable [Fintype α]

def quotient (p : ℕ) (x : Expn α s) (i : α) := x (i,0) / p^s
def leftover (p : ℕ) (x : Expn α s) : Expn α s :=
  MonomialGrid.fill x (fun i => x (i,0) % p^s)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma quotient_le (x : Expn α s) (h : weight (SlotCounts.wt p) x ≤ d*p^s) :
    ∑ i, quotient p x i ≤ d := by
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [sum_mul]
  apply le_trans _ h
  rw [MonomialGrid.weight_formula]
  exact sum_le_sum fun i _ => (Nat.div_mul_le_self _ _).trans (Nat.le_add_right _ _)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma leftover_le (x : Expn α s) (h : weight (SlotCounts.energy p) x ≤ e) :
    weight (SlotCounts.wt p) (leftover p x) ≤ e+Fintype.card α*p^s := by
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  rw [leftover,MonomialGrid.weight_formula]
  apply le_trans _ (Nat.add_le_add_right h _)
  rw [MonomialGrid.energy_formula,← card_univ,← smul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [MonomialGrid.fill_z,MonomialGrid.fill_apply,Fin.val_zero,ite_eq_left rfl,add_comm]
  apply Nat.add_le_add _ (Nat.mod_lt _ hp).le
  rw [SlotCounts.Z,EnergySample.stat]
  apply sum_le_sum
  intro j _
  simp only [SlotCounts.step,SlotCounts.energy,SlotCounts.wt,SlotCounts.idx,Fin.val_succ]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

omit [Fact p.Prime] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma decompose (x : Expn α s) (a : K) :
    monomial x a = monomial (leftover p x) a *
      ∏ i : α, powerVar p s i ^ quotient p x i := by
  rw [monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type,Fintype.prod_prod_type,
    mul_assoc,← prod_mul_distrib]
  apply congrArg (_ * ·)
  apply prod_congr rfl
  intro i _
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,mul_right_comm,powerVar,← pow_mul,← pow_add]
  simp [leftover,MonomialGrid.fill_apply,quotient,Nat.mod_add_div]

set_option maxHeartbeats 4000000 in
lemma of_small {Q : Scalar α s K}
    (h : Bound (deg p) ((d*p^s:ℕ):ℤ) Q) (h' : Bound (en p) e Q) :
    Pieces p H (e+Fintype.card α*p^s) d 0 (C Q) := by
  rw [← support_sum_monomial_coeff Q,map_sum]
  apply Pieces.sum
  intro x hx
  have hd := h _ hx
  have he := h' _ hx
  rw [w_deg] at hd
  rw [w_en] at he
  have hq := quotient_le (d := d) (p := p) x (by exact_mod_cast hd)
  have hl := leftover_le (e := e) (p := p) x (by exact_mod_cast he)
  rw [decompose (p := p),map_mul,map_prod]
  have hr : Pieces p H (e+Fintype.card α*p^s) 0 0 (C (monomial (leftover p x) (Q.coeff x))) := by
    refine static (Zdeg.scalar ((atom _ _ _).mono ?_)) (by rw [totalDegree_C])
    rw [w_deg]
    exact_mod_cast hl
  have ht : Pieces p H 0 (∑ i, quotient p x i) 0
      (∏ i, C (powerVar p s i ^ quotient p x i)) := by
    apply Pieces.prod
    intro i _
    rw [map_pow]
    simpa only [mul_zero,mul_one] using
      (power_piece (p := p) (H := H) i).pow (quotient p x i)
  exact (hr.mul ht).mono (by omega) (by omega) le_rfl

set_option maxHeartbeats 4000000 in
theorem separate {Φ : Scalar α s K} (h : Bound (deg p) ((d*p^s:ℕ):ℤ) Φ)
    (h' : Bound (en p) e Φ) (hg : G.totalDegree ≤ a)
    (hd : (readW p s K G).coeff 0 ^ ((E+J)*p^s) ∣ Φ) :
    ∃ B : Pair α s K, Zdeg p (e+Fintype.card α*p^s+J*p^s) B ∧
      B.totalDegree ≤ d+(E+J)*a ∧
      ∀ x, Near p x (J*p^s+1) (C Φ - ordinary s K G ^ E * B) := by
  rw [mul_comm, pow_mul,← fromBase_power] at hd
  obtain ⟨Q,hQ⟩ := hd
  by_cases hz : fromBase p s K G ^ (E+J) = 0
  · rw [hz,zero_mul] at hQ
    refine ⟨0,Zdeg.zero,by simp,fun x => ?_⟩
    rw [hQ,map_zero,mul_zero,sub_zero]
    exact Near.zero _ _ _
  rw [hQ] at h h'
  have ht := of_small (H := ordinary s K G)
    (WeightedFactors.factor (fun i => by simp [deg,WittGrading.place]) hz h)
    (WeightedFactors.factor (fun i => by simp [en,WittGrading.place]; positivity) hz h')
  have hb := ((modulus_piece (p := p) (s := s) (K := K) G).pow (E+J)).mul ht
  rw [mul_zero,zero_add,mul_one,add_zero,← map_pow,← map_mul,← hQ] at hb
  refine (hb.mono le_rfl ?_ le_rfl).extract (ordinary_z G)
  rw [add_comm d]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _
end
end BasePowers
end

section
namespace DegreeCalculus
noncomputable section
open Classical Finset MvPolynomial

variable {ι κ μ : Type} {B D : ℕ}
variable {K : Type} [Field K] {p q : MvPolynomial ι K}

set_option maxHeartbeats 4000000 in
theorem by_degree {P : MvPolynomial ι K → ℕ → Prop}
    (atoms : ∀ c d, P (C c) d)
    (add : ∀ f g d, P f d → P g d → P (f+g) d)
    (step : ∀ f i d, f.totalDegree ≤ d → P f d → P (f*X i) (d+1))
    (hp : p.totalDegree ≤ B) : P p B := by
  have mono : ∀ (u : ι →₀ ℕ) (a : K), ∀ d, (monomial u a).totalDegree ≤ d →
      P (monomial u a) d := by
    apply induction_on_monomial (motive := fun f => ∀ d, f.totalDegree ≤ d → P f d)
    · exact fun a d _ => atoms a d
    intro q i ih t hq
    by_cases hz : q = 0
    · rw [hz,zero_mul]
      simpa only [map_zero] using atoms 0 t
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hq
    cases t with
    | zero => omega
    | succ t => exact step _ _ _ (by omega) (ih _ (by omega))
  rw [← support_sum_monomial_coeff p]
  suffices h : ∀ s ⊆ p.support, P (∑ v ∈ s, monomial v (p.coeff v)) B from h _ Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using atoms 0 B
  | @insert a s ha ih =>
    intro hs
    rw [sum_insert ha]
    obtain ⟨ha',hs'⟩ := insert_subset_iff.mp hs
    exact add _ _ _ (mono _ _ _ (by
      rw [totalDegree_monomial _ (mem_support_iff.mp ha')]
      exact (le_totalDegree ha').trans hp)) (ih hs')

set_option maxHeartbeats 4000000 in
lemma subst_degree {f : ι → MvPolynomial κ K} (hf : ∀ i, (f i).totalDegree ≤ D)
    (hp : p.totalDegree ≤ B) : (aeval f p).totalDegree ≤ B * D := by
  refine by_degree (P := fun q d => (aeval f q).totalDegree ≤ d*D) ?_ ?_ ?_ hp
  · intro a d
    rw [aeval_C,algebraMap_eq,totalDegree_C]
    exact Nat.zero_le _
  · intro p q d h1 h2
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le h1 h2)
  intro q i d _ ih
  rw [map_mul,aeval_X,add_mul,one_mul]
  exact (totalDegree_mul ..).trans (Nat.add_le_add ih (hf i))

set_option maxHeartbeats 4000000 in
lemma evaluate {f : ι → MvPolynomial κ K} (u : κ → K) (p : MvPolynomial ι K) :
    eval u (aeval f p) = eval (fun i => eval u (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,aeval_X,eval_X]

set_option maxHeartbeats 4000000 in
lemma partial_degree (i : ι) (hp : p.totalDegree ≤ B) :
    (pderiv i p).totalDegree ≤ B-1 := by
  refine by_degree (P := fun q d => (pderiv i q).totalDegree ≤ d-1) ?_ ?_ ?_ hp
  · intro a d
    simp
  · intro p q d h1 h2
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le h1 h2)
  intro q j d hq ih
  rw [pderiv_mul,Nat.add_sub_cancel]
  apply (totalDegree_add ..).trans
  apply max_le
  · by_cases hd : d = 0
    · have hz := totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
      rw [hz]
      simp
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    omega
  · by_cases e : j = i
    · rw [e,pderiv_X_self,mul_one]
      exact hq
    rw [pderiv_X,Pi.single_eq_of_ne e,mul_zero,totalDegree_zero]
    exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
lemma constant [CharZero K] (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  ext u
  by_cases he : u = 0
  · simp [he]
  rw [coeff_C,ite_eq_right (Ne.symm he)]
  have hx : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact he (Finsupp.ext h)
  obtain ⟨i,hi⟩ := hx
  let a := u - Finsupp.single i 1
  have ht : a + Finsupp.single i 1 = u := Finsupp.sub_add_single_one_cancel hi
  have hd := coeff_pderiv (i := i) p a
  rw [h,ht] at hd
  have hz : ((0 : MvPolynomial ι K).coeff a) = 0 := by simp
  rw [hz] at hd
  have hn : (a i:K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (a i))
  exact (mul_eq_zero.mp hd.symm).resolve_right hn

set_option maxHeartbeats 4000000 in
lemma elementary (i j : ι) :
    pderiv i (X j : MvPolynomial ι K) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp
  rw [pderiv_X,Pi.single_eq_of_ne (Ne.symm h),ite_eq_right h]

variable [Fintype ι]
def Diff (p : MvPolynomial ι K) (d : ℕ) (x : ι → K) : Prop :=
  ∃ q : ι → MvPolynomial ι K, (∀ i, (q i).totalDegree ≤ d) ∧
    (∀ i, eval x (q i) = eval x (pderiv i p)) ∧
    ∀ y, eval y p - eval x p = ∑ i, eval y (q i) * (y i - x i)

set_option maxHeartbeats 4000000 in
lemma difference (x : ι → K) (hp : p.totalDegree ≤ B) : Diff p B x := by
  apply by_degree (P := fun q d => Diff q d x) _ _ _ hp
  · intro c d
    exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  · intro p q d h1 h2
    obtain ⟨f,hf,hf0,hf1⟩ := h1
    obtain ⟨g,hg,hg0,hg1⟩ := h2
    refine ⟨fun i => f i + g i,fun i => (totalDegree_add ..).trans
      (max_le (hf i) (hg i)),?_,?_⟩
    · intro i
      rw [map_add,hf0,hg0,map_add,map_add]
    intro y
    simp only [map_add,add_mul,sum_add_distrib,← hf1,← hg1]
    ring
  intro p j d hp hh
  obtain ⟨f,hf,hf0,hf1⟩ := hh
  refine ⟨fun i => f i * X j + C (eval x p) * (if i = j then 1 else 0),?_,?_,?_⟩
  · intro i
    apply (totalDegree_add ..).trans
    apply max_le
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (hf i) (totalDegree_X j).le)
    split <;> simp
  · intro i
    rw [pderiv_mul,elementary,map_add,map_add,map_mul,map_mul,map_mul,map_mul,eval_C,hf0]
  intro y
  simp only [map_mul,map_add,eval_X,eval_C,add_mul,sum_add_distrib]
  have he : (∑ i, eval y (f i) * y j * (y i-x i)) =
      (eval y p - eval x p) * y j := by
    rw [hf1 y,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he,sum_eq_single j]
  · simp
    ring
  · intro i _ hij
    simp [hij]
  · simp

def direction (p : MvPolynomial ι K) (x v : ι → K) :=
  ∑ i, v i * eval x (pderiv i p)

set_option maxHeartbeats 4000000 in
lemma direction_C (a : K) (x v : ι → K) : direction (C a) x v = 0 := by simp [direction]

set_option maxHeartbeats 4000000 in
lemma direction_X (i : ι) (x v : ι → K) : direction (X i) x v = v i := by
  unfold direction
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    rw [elementary,ite_eq_right hj,map_zero,mul_zero]
  · simp

set_option maxHeartbeats 4000000 in
lemma direction_add (p q : MvPolynomial ι K) (x v : ι → K) :
    direction (p+q) x v = direction p x v + direction q x v := by
  simp only [direction,map_add,mul_add,sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma direction_mul (p q : MvPolynomial ι K) (x v : ι → K) :
    direction (p*q) x v = direction p x v * eval x q + eval x p * direction q x v := by
  unfold direction
  rw [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

set_option maxHeartbeats 4000000 in
lemma direction_sum (z : κ → MvPolynomial ι K) (x v : ι → K) (s : Finset κ) :
    direction (∑ j ∈ s, z j) x v = ∑ j ∈ s, direction (z j) x v := by
  induction s using Finset.induction_on with
  | empty => simp [direction]
  | @insert a t ha ih => rw [sum_insert ha,sum_insert ha,direction_add,ih]

set_option maxHeartbeats 4000000 in
lemma unit_expansion (f : (ι → K) →ₗ[K] (κ → K)) (a : ι → K) (j : κ) :
    (∑ i, f (Pi.single i 1) j * a i) = f a j := by
  have he : ∑ i, a i • (Pi.single i 1 : ι → K) = a := by
    ext k
    rw [Finset.sum_apply,sum_eq_single k]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  conv_rhs => rw [← he,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

def affine (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (j : κ) : MvPolynomial ι K :=
  C (a j) + ∑ i, C (T (Pi.single i 1) j) * X i

set_option maxHeartbeats 4000000 in
lemma affine_eval (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (x : ι → K) :
    (fun i => eval x (affine T a i)) = a + T x := by
  ext i
  simp only [affine,map_add,map_sum,map_mul,eval_C,eval_X,unit_expansion,Pi.add_apply]

set_option maxHeartbeats 4000000 in
lemma affine_degree (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (j : κ) :
    (affine T a j).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans
  refine max_le (by simp) (totalDegree_finsetSum_le ?_)
  intro i _
  apply (totalDegree_mul ..).trans
  simp

set_option maxHeartbeats 4000000 in
lemma affine_diff (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (x v : ι → K) (j : κ) :
    direction (affine T a j) x v = T v j := by
  simp only [affine,direction_add,direction_C,direction_sum,direction_mul,
    direction_X,eval_C,zero_mul,zero_add,unit_expansion]

variable [Fintype κ]
set_option maxHeartbeats 4000000 in
lemma affine_rule (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (x v : ι → K)
    (p : MvPolynomial κ K) :
    direction (aeval (affine T a) p) x v = direction p (a+T x) (T v) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,algebraMap_eq,direction_C,direction_C]
  | add f g hf hg => rw [map_add,direction_add,direction_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,direction_mul,direction_mul,hf,aeval_X,direction_X,affine_diff,
      evaluate,affine_eval,eval_X]
    exact congrArg (fun z => direction f (a+T x) (T v)*z + eval (a+T x) f * T v j)
      (congrFun (affine_eval T a x) j)

end
end DegreeCalculus
end

section
namespace PolynomialSamples
noncomputable section
open Classical Finset MvPolynomial

variable {ι κ μ : Type} {B D : ℕ}
open DegreeCalculus Module
variable {V : Type} [AddCommGroup V] [Module ℚ V] {s t : Finset κ}
variable {L : κ → V →ₗ[ℚ] ℚ}

def zeros (s : Finset κ) (L : κ → V →ₗ[ℚ] ℚ) : Submodule ℚ V :=
  { add_mem' := by
      intro f g hf hg x hx
      rw [map_add,hf x hx,hg x hx,add_zero]
    carrier := {z | ∀ x ∈ s, L x z = 0}
    zero_mem' := fun _ _ => map_zero _
    smul_mem' := by
      intro a f hf x hx
      rw [map_smul,hf x hx,smul_zero] }

def Rich (s : Finset κ) (L : κ → V →ₗ[ℚ] ℚ) :=
  ∀ t ⊆ s, s.card ≤ 2*t.card → ∀ z : V,
    (∀ x ∈ t, L x z = 0) → ∀ x ∈ s, L x z = 0

variable [FiniteDimensional ℚ V]
def merit (L : κ → V →ₗ[ℚ] ℚ) (t : Finset κ) :=
  3 ^ finrank ℚ (zeros t L) * t.card

set_option maxHeartbeats 4000000 in
theorem thin (s : Finset κ) (L : κ → V →ₗ[ℚ] ℚ) {N : ℕ} (hn : 0 < N)
    (hs : 3^finrank ℚ V * N ≤ s.card) :
    ∃ t ⊆ s, N ≤ t.card ∧ Rich t L := by
  obtain ⟨t,ht,hm⟩ := s.powerset.exists_max_image (merit L)
    ⟨s,mem_powerset.mpr Subset.rfl⟩
  have ht' := mem_powerset.mp ht
  have hk : N ≤ t.card := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3^finrank ℚ V)
    apply hs.trans
    apply le_trans (show s.card ≤ merit L s from Nat.le_mul_of_pos_left _ (by positivity))
    exact (hm s (mem_powerset.mpr Subset.rfl)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Submodule.finrank_le _)))
  refine ⟨t,ht',hk,?_⟩
  intro u hu hs' z hz
  by_contra he
  have hl : zeros t L < zeros u L := by
    refine lt_of_le_not_ge (fun f hf x hx => hf x (hu hx)) ?_
    exact fun hh => he (hh (show z ∈ zeros u L from hz))
  have hd := Submodule.finrank_lt_finrank_of_lt hl
  have hu' := hm u (mem_powerset.mpr (hu.trans ht'))
  have h1 : 3^finrank ℚ (zeros t L) * 3 ≤ 3^finrank ℚ (zeros u L) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hd
  have h2 := (Nat.mul_le_mul_right u.card h1).trans hu'
  unfold merit at h2
  rw [mul_assoc] at h2
  have := le_of_mul_le_mul_left h2 (by positivity)
  omega

abbrev Vec (ι : Type) := ι → ℚ
abbrev Space (ι : Type) (B : ℕ) := ↥(restrictTotalDegree ι ℚ B) × Module.Dual ℚ (Vec ι)

def test (B : ℕ) (v x : Vec ι) : Space ι B →ₗ[ℚ] ℚ where
  toFun := fun z => eval x (z.1.val) + z.2 v
  map_add' := by
    intro a b
    simp
    ring
  map_smul' := by
    intro t a
    simp [smul_eq_mul,MvPolynomial.smul_eq_C_mul]
    ring

variable [Fintype ι]
variable {u : Vec ι → Vec ι} {X Y : Finset (Vec ι)} {p : MvPolynomial ι ℚ}

def Dense (X : Finset (Vec ι)) (u : Vec ι → Vec ι) (B : ℕ) :=
  Rich X (fun x => test B (u x) x)

def loss (ι : Type) [Fintype ι] (B : ℕ) : ℕ := 3 ^ finrank ℚ (Space ι B)

set_option maxHeartbeats 4000000 in
lemma choose_dense (X : Finset (Vec ι)) (u : Vec ι → Vec ι) {N : ℕ}
    (hn : 0 < N) (hs : loss ι B * N ≤ X.card) :
    ∃ Y ⊆ X, N ≤ Y.card ∧ Dense Y u B :=
  thin X _ hn hs

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma Dense.vanish (h : Dense X u B) (hp : p.totalDegree ≤ B) (hs : Y ⊆ X)
    (hc : X.card ≤ 2*Y.card) (hz : ∀ x ∈ Y, eval x p = 0) :
    ∀ x ∈ X, eval x p = 0 := by
  let P : Space ι B := (⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩,0)
  intro x hx
  have ha : ∀ x ∈ Y, test B (u x) x P = 0 := fun t ht => by simp [test,P,hz t ht]
  simpa [test,P] using h Y hs hc P ha x hx

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma Dense.linear (h : Dense X u B) (l : Module.Dual ℚ (Vec ι))
    (hs : Y ⊆ X) (hc : X.card ≤ 2*Y.card) (hz : ∀ x ∈ Y, l (u x) = 0) :
    ∀ x ∈ X, l (u x) = 0 := by
  let P : Space ι B := (0,l)
  intro x hx
  have ha : ∀ x ∈ Y, test B (u x) x P = 0 := fun t ht => by simp [test,P,hz t ht]
  simpa [test,P] using h Y hs hc P ha x hx

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma Dense.both (h : Dense X u B) (hp : p.totalDegree ≤ B)
    (l : Module.Dual ℚ (Vec ι)) {a b : Vec ι} (ha : a ∈ X) (hb : b ∈ X)
    (ha' : eval a p ≠ 0) (hb' : l (u b) ≠ 0) :
    ∃ x ∈ X, eval x p ≠ 0 ∧ l (u x) ≠ 0 := by
  by_contra! hno
  have ht : (X.filter fun x => eval x p = 0).card + (X.filter fun x => ¬eval x p = 0).card = X.card :=
    card_filter_add_card_filter_not (s := X) (fun x => eval x p = 0)
  by_cases hm : X.card ≤ 2*(X.filter fun x => eval x p = 0).card
  · exact ha' (h.vanish hp (filter_subset _ X) hm (fun _ hx => (mem_filter.mp hx).2) a ha)
  exact hb' (h.linear l (filter_subset (fun x => ¬eval x p = 0) X)
    (by omega) (fun x hx => hno x (mem_filter.mp hx).1 (mem_filter.mp hx).2) b hb)

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma Dense.not_isolated (h : Dense X u B) (hp : p.totalDegree ≤ B) (hX : 2 ≤ X.card)
    {a : Vec ι} (ha : a ∈ X) (hz : ∀ x ∈ X, x ≠ a → eval x p = 0) : eval a p = 0 :=
  h.vanish hp (erase_subset a X) (by rw [card_erase_of_mem ha]; omega)
    (fun x hx => hz x (mem_erase.mp hx).2 (mem_erase.mp hx).1) a ha
end
end PolynomialSamples
end

section
namespace SampleTangents
noncomputable section
open Classical Finset MvPolynomial

variable {ι κ μ : Type} {B D : ℕ}
open PolynomialSamples DegreeCalculus Module

variable {X : Finset (Vec ι)} {x : Vec ι} {p : MvPolynomial ι ℚ}
def grad (p : MvPolynomial ι ℚ) (x : Vec ι) : Vec ι := fun i => eval x (pderiv i p)

def gradients (B : ℕ) (X : Finset (Vec ι)) (x : Vec ι) : Submodule ℚ (Vec ι) :=
  { add_mem' := by
      rintro v w ⟨p,hp,hz,rfl⟩ ⟨q,hq,hy,rfl⟩
      exact ⟨p+q,(totalDegree_add ..).trans (max_le hp hq),
        fun y h => by rw [map_add,hz y h,hy y h,add_zero],by ext; simp [grad]⟩
    carrier := {v | ∃ p : MvPolynomial ι ℚ, p.totalDegree ≤ B ∧ (∀ y ∈ X, eval y p = 0) ∧
      grad p x = v}
    zero_mem' := ⟨0,by simp,by simp,by ext; simp [grad]⟩
    smul_mem' := by
      rintro a v ⟨p,hp,hz,rfl⟩
      refine ⟨C a*p,(totalDegree_mul ..).trans (by simpa using hp),
        fun y h => by rw [map_mul,hz y h,mul_zero],?_⟩
      ext i
      simp [grad] }

variable [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
lemma det_degree (A : Matrix ι ι (MvPolynomial κ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ B) : A.det.totalDegree ≤ Fintype.card ι * B := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  apply (totalDegree_mul ..).trans
  have he (k : ℤ) : (k : MvPolynomial κ ℚ).totalDegree = 0 := by
    rw [← map_intCast (C : ℚ →+* MvPolynomial κ ℚ) k,totalDegree_C]
  rw [he,zero_add]
  apply (totalDegree_finsetProd ..).trans
  exact (sum_le_sum (fun i _ => hA (σ i) i)).trans (by simp)

set_option maxHeartbeats 4000000 in
lemma kernel {A : Matrix ι ι ℚ} {v : Vec ι} (hd : A.det ≠ 0)
    (h : ∀ i, ∑ j, A i j * v j = 0) : v = 0 := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr
    (isUnit_iff_ne_zero.mpr hd))
  rw [Matrix.mulVec_zero]
  exact funext h

set_option maxHeartbeats 4000000 in
lemma small_gradients {u : Vec ι → Vec ι}
    (h : Dense X u (Fintype.card ι*B)) (hc : 2 ≤ X.card) (hx : x ∈ X) :
    gradients B X x < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro ht
  have ha (i : ι) : Pi.single i 1 ∈ gradients B X x := ht.symm ▸ Submodule.mem_top
  have hb (i : ι) : ∃ q : ι → MvPolynomial ι ℚ, (∀ j, (q j).totalDegree ≤ B) ∧
      (∀ j, eval x (q j) = if j = i then 1 else 0) ∧
      (∀ y ∈ X, ∑ j, eval y (q j) * (y j - x j) = 0) := by
    obtain ⟨p,hp,hz,hg⟩ := ha i
    obtain ⟨q,hq,hq0,hq1⟩ := difference x hp
    refine ⟨q,hq,fun j => ?_,fun y hy => ?_⟩
    · rw [hq0]
      exact (congrFun hg j).trans (Pi.single_apply ..)
    rw [← hq1,hz y hy,hz x hx,sub_self]
  choose q hq hq0 hq1 using hb
  let A : Matrix ι ι (MvPolynomial ι ℚ) := Matrix.of q
  have he : (eval x).mapMatrix A = 1 := by
    ext i j
    change eval x (q i j) = _
    rw [hq0,Matrix.one_apply]
    by_cases hi : i = j
    · simp [hi]
    simp [hi,Ne.symm hi]
  have hz : eval x A.det = 0 := by
    apply h.not_isolated (det_degree A hq) hc hx
    intro y hy hn
    rw [RingHom.map_det]
    by_contra hh
    apply hn
    apply sub_eq_zero.mp
    apply kernel hh
    exact fun i => hq1 i y hy
  rw [RingHom.map_det,he,Matrix.det_one] at hz
  exact one_ne_zero hz

omit [DecidableEq ι] in
def Tangent (X : Finset (Vec ι)) (B : ℕ) (x v : Vec ι) :=
  v ≠ 0 ∧ ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
    (∀ y ∈ X, eval y p = 0) → direction p x v = 0

set_option maxHeartbeats 4000000 in
lemma tangent {u : Vec ι → Vec ι}
    (h : Dense X u (Fintype.card ι*B)) (hc : 2 ≤ X.card) (hx : x ∈ X) :
    ∃ v, Tangent X B x v := by
  obtain ⟨l,hl,hg⟩ := Submodule.exists_le_ker_of_lt_top _ (small_gradients h hc hx)
  let v := fun i => l (Pi.single i 1)
  have he (a : Vec ι) : (∑ i, v i * a i) = l a := by
    have hh : ∑ i, a i • (Pi.single i 1 : Vec ι) = a := by
      ext k
      rw [Finset.sum_apply,sum_eq_single k]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    conv_rhs => rw [← hh,map_sum]
    exact sum_congr rfl fun i _ => by simp [v,mul_comm]
  refine ⟨v,?_,?_⟩
  · intro hz
    exact hl (LinearMap.ext fun a => by rw [← he,hz]; simp)
  intro p hp hz
  exact (he (grad p x)).trans (show l (grad p x) = 0 from hg
    (show grad p x ∈ gradients B X x from ⟨p,hp,hz,rfl⟩))
end
end SampleTangents
end

section
namespace TransformedGrid
noncomputable section
open Classical Finset MvPolynomial DegreeCalculus PolynomialSamples SampleTangents

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
abbrev Maps (ι : Type) := ι → Vec ι →ₗ[ℚ] Vec ι
variable {T : Maps ι} {p : MvPolynomial ι ℚ} {u : Vec ι → Vec ι}
variable {X Y Z : Finset (Vec ι)} {f g : ι → Vec ι}

def grid (T : Maps ι) (f : ι → Vec ι) := ∑ i, T i (f i)
def freeze (T : Maps ι) (f : ι → Vec ι) (i : ι) := ∑ j ∈ univ.erase i, T j (f j)
def cross (T : Maps ι) (u : Vec ι → Vec ι) (f : ι → Vec ι) : Matrix ι ι ℚ :=
  Matrix.of (fun i => T i (u (f i)))

def Good (T : Maps ι) := ∀ v ≠ 0, (Matrix.of (fun i => T i v)).det ≠ 0

set_option maxHeartbeats 4000000 in
lemma add_frozen (T : Maps ι) (f : ι → Vec ι) (i : ι) :
    freeze T f i + T i (f i) = grid T f :=
  univ.sum_erase_add (fun j => T j (f j)) (mem_univ i)

set_option maxHeartbeats 4000000 in
lemma update_grid (T : Maps ι) (f : ι → Vec ι) (i : ι) (x : Vec ι) :
    freeze T f i + T i x = grid T (Function.update f i x) := by
  rw [← add_frozen _ _ i,Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

set_option maxHeartbeats 4000000 in
lemma restrict_eval (T : Maps ι) (f : ι → Vec ι) (i : ι) (x : Vec ι) (p : MvPolynomial ι ℚ) :
    eval x (aeval (affine (T i) (freeze T f i)) p) =
    eval (grid T (Function.update f i x)) p := by
  rw [evaluate,affine_eval,update_grid]

set_option maxHeartbeats 4000000 in
lemma restrict_degree (T : Maps ι) (f : ι → Vec ι) (i : ι) (hp : p.totalDegree ≤ B) :
    (aeval (affine (T i) (freeze T f i)) p).totalDegree ≤ B := by
  simpa using subst_degree (affine_degree (T i) (freeze T f i)) hp

def rowForm (T : Maps ι) (u : Vec ι → Vec ι) (g : ι → Vec ι) (i : ι) :
    Module.Dual ℚ (Vec ι) :=
  (Matrix.detRowAlternating.toMultilinearMap.toLinearMap
    (fun j => T j (u (g j))) i).comp (T i)

set_option maxHeartbeats 4000000 in
lemma rowForm_apply (T : Maps ι) (u : Vec ι → Vec ι) (g : ι → Vec ι) (i : ι) (x : Vec ι) :
    rowForm T u g i (u x) = (cross T u (Function.update g i x)).det := by
  rw [rowForm,LinearMap.comp_apply,MultilinearMap.toLinearMap_apply]
  have he : Function.update (fun j => T j (u (g j))) i (T i (u x)) =
      fun j => T j (u (Function.update g i x j)) := by
    funext j
    by_cases h : j = i
    · simp [h]
    simp [Function.update_of_ne h]
  rw [he]
  rfl

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma update_mem {i : ι} {x : Vec ι} (hf : ∀ j, f j ∈ X) (hx : x ∈ X) :
    ∀ j, Function.update f i x j ∈ X := by
  intro j
  by_cases h : j = i
  · rwa [h,Function.update_self]
  rw [Function.update_of_ne h]
  exact hf j

set_option maxHeartbeats 4000000 in
lemma merge (h : PolynomialSamples.Dense Z u B) (hp : p.totalDegree ≤ B)
    (s : Finset ι) (hf : ∀ i, f i ∈ Z) (hg : ∀ i, g i ∈ Z)
    (hp' : eval (grid T f) p ≠ 0) (hg' : (cross T u g).det ≠ 0)
    (he : ∀ i ∉ s, f i = g i) :
    ∃ a : ι → Vec ι, (∀ i, a i ∈ Z) ∧ eval (grid T a) p ≠ 0 ∧ (cross T u a).det ≠ 0 := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    have hh : f = g := funext fun i => he i (notMem_empty _)
    exact ⟨f,hf,hp',hh.symm ▸ hg'⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hp1,hg1⟩ := h.both (restrict_degree T f i hp) (rowForm T u g i)
      (hf i) (hg i) (by rw [restrict_eval,Function.update_eq_self]; exact hp')
      (by rw [rowForm_apply,Function.update_eq_self]; exact hg')
    rw [restrict_eval] at hp1
    rw [rowForm_apply] at hg1
    apply ih (update_mem hf hx) (update_mem hg hx) hp1 hg1
    intro j hj
    by_cases hn : j = i
    · simp [hn]
    rw [Function.update_of_ne hn,Function.update_of_ne hn]
    exact he j (by simp [hn,hj])

set_option maxHeartbeats 4000000 in
lemma vanish_gradient (hp : p.totalDegree ≤ B)
    (ht : ∀ x ∈ Y, Tangent Y B x (u x))
    (hz : ∀ a, (∀ i, a i ∈ Y) → eval (grid T a) p = 0)
    (hf : ∀ i, f i ∈ Y) (hd : (cross T u f).det ≠ 0) :
    grad p (grid T f) = 0 := by
  apply kernel hd
  intro i
  have hh := (ht (f i) (hf i)).2 _ (restrict_degree T f i hp)
    (fun x hx => by rw [restrict_eval]; exact hz _ (update_mem hf hx))
  rw [affine_rule,add_frozen] at hh
  exact hh

def Tests (B : ℕ) (T : Maps ι) (X : Finset (Vec ι)) :=
  ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
  (∀ f, (∀ i, f i ∈ X) → eval (grid T f) p = 0) → p = 0

set_option maxHeartbeats 4000000 in
theorem large_tests (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ X : Finset (Vec ι), N ≤ X.card → ∀ T : Maps ι, Good T → Tests B T X := by
  induction B with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro X hX T _ p hp hz
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hX
    have h := hz (fun _ => x) (fun _ => hx)
    have he := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
    rw [he,eval_C] at h
    rw [he,h,map_zero]
  | succ B ih =>
    obtain ⟨N,hn,ih⟩ := ih
    let D := Fintype.card ι * (B+1)
    let M := 2 + loss ι B * N
    have hm : 0 < M := by unfold M; omega
    refine ⟨loss ι D * M,by unfold loss; positivity,?_⟩
    intro X hX T hT p hp hz
    obtain ⟨Y,hy,hc,h₀⟩ := choose_dense X (fun _ => 0) hm hX
    have ht (x : Vec ι) : ∃ v, x ∈ Y → Tangent Y (B+1) x v := by
      by_cases hx : x ∈ Y
      · obtain ⟨v,hv⟩ := tangent h₀ (by unfold M at hc; omega) hx
        exact ⟨v,fun _ => hv⟩
      exact ⟨0,fun h => False.elim (hx h)⟩
    choose u hu using ht
    obtain ⟨Z,hzy,hzN,h₁⟩ := choose_dense Y u hn
      (show loss ι B * N ≤ Y.card by unfold M at hc; omega)
    obtain ⟨z,hz'⟩ := card_pos.mp (hn.trans_le hzN)
    have hv := hz (fun _ => z) (fun _ => hy (hzy hz'))
    have hd (i : ι) : pderiv i p = 0 := by
      have he : (pderiv i p).totalDegree ≤ B := partial_degree i hp
      apply ih Z hzN T hT _ he
      intro f hf
      by_contra hno
      obtain ⟨a,ha,hnz,hd⟩ := merge h₁ he univ hf (g := fun _ => z) (fun _ => hz')
        hno (hT (u z) (hu z (hzy hz')).1) (by simp)
      have hh := vanish_gradient hp hu (fun a h => hz a (fun j => hy (h j)))
        (fun j => hzy (ha j)) hd
      exact hnz (congrFun hh i)
    have he := DegreeCalculus.constant hd
    rw [he,eval_C] at hv
    rw [he,hv,map_zero]
end
end TransformedGrid
end
