import Mathlib
import Conjectures.Erdos.P52.Part031
import Conjectures.Erdos.P52.Part032
import Conjectures.Erdos.P52.Part033

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ExponentOperators
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction
open Finsupp (weight)

variable {α β γ K : Type} [Field K] {w : α → ℕ} {v : β → ℕ} {d : ℕ}
  {f : MvPolynomial α K}

def op (b : (α →₀ ℕ) → MvPolynomial β K) :
    MvPolynomial α K →ₗ[K] MvPolynomial β K :=
  (Finsupp.linearCombination K b).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

set_option maxHeartbeats 4000000 in
lemma monomials (f : MvPolynomial α K) :
    f = ∑ x ∈ f.support, f.coeff x • mon K x := by
  conv_lhs => rw [as_sum f]
  exact sum_congr rfl (fun x _ => by rw [mon,smul_eq_C_mul,C_mul_monomial,mul_one])

set_option maxHeartbeats 4000000 in
lemma mon_zero (α K : Type) [Field K] : mon K (0 : α →₀ ℕ) = 1 := rfl

set_option maxHeartbeats 4000000 in
lemma mon_sum (K : Type) [Field K] (x y : α →₀ ℕ) :
    mon K (x+y) = mon K x * mon K y := by simp [mon]

set_option maxHeartbeats 4000000 in
lemma mon_step (K : Type) [Field K] (x : α →₀ ℕ) (i : α) :
    mon K (x + Finsupp.single i 1) = X i * mon K x := by
  rw [mon,monomial_add_single,pow_one,mul_comm]; rfl

set_option maxHeartbeats 4000000 in
lemma on_mon (b : (α →₀ ℕ) → MvPolynomial β K) (x : α →₀ ℕ) :
    op b (mon K x) = b x := by
  change Finsupp.linearCombination K b (Finsupp.single x 1) = b x
  simp

set_option maxHeartbeats 4000000 in
lemma grading {b : (α →₀ ℕ) → MvPolynomial β K}
    (h : ∀ x, Layer v (weight w x) (b x)) (hf : Layer w d f) :
    Layer v d (op b f) := by
  rw [monomials f,map_sum]
  apply sum_at
  intro x hx
  rw [map_smul,on_mon,← hf _ hx]
  exact smul_at (h x) _

set_option maxHeartbeats 4000000 in
lemma op_grade {L : MvPolynomial α K →ₗ[K] MvPolynomial β K}
    (hl : ∀ x, Layer v (weight w x) (L (mon K x))) (hf : Layer w d f) :
    Layer v d (L f) := by
  rw [monomials f,map_sum]
  apply sum_at
  intro x hx
  rw [map_smul,← hf _ hx]
  exact smul_at (hl x) _

set_option maxHeartbeats 4000000 in
lemma extend_layer {L : MvPolynomial α K →ₗ[K] MvPolynomial β K}
    {F : MvPolynomial α K} {G : MvPolynomial β K} (hf : Layer w d f)
    (h : ∀ x, weight w x = d → L (F * mon K x) = G * L (mon K x)) :
    L (F * f) = G * L f := by
  rw [monomials f,mul_sum,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun x hx => by rw [mul_smul_comm,map_smul,map_smul,
    h x (hf _ hx),mul_smul_comm]

set_option maxHeartbeats 4000000 in
lemma extend_all {L : MvPolynomial α K →ₗ[K] MvPolynomial β K}
    {F : MvPolynomial α K} {G : MvPolynomial β K}
    (h : ∀ x, L (F * mon K x) = G * L (mon K x)) (f : MvPolynomial α K) :
    L (F * f) = G * L f := by
  rw [monomials f,mul_sum,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_smul_comm,map_smul,map_smul,h,mul_smul_comm]

set_option maxHeartbeats 4000000 in
lemma expanded {t : ℕ} (h : Layer w d f) :
    Layer w (t*d) (expand t f) := by
  rw [monomials f,map_sum]
  apply sum_at
  intro x hx
  rw [map_smul,mon,expand_monomial]
  apply smul_at
  have he := basis w (t • x) (1:K)
  rw [map_nsmul,smul_eq_mul,h _ hx] at he
  exact he

end
end ExponentOperators
end

section
namespace ExponentDigits
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators
open Finsupp (weight)

variable {α β K : Type} [Field K] {t D : ℕ} {i : α}

def ones (α : Type) := fun _ : α => (1:ℕ)
def residue (t : ℕ) (x : α →₀ ℕ) := Finsupp.mapRange (fun n => n % t) (by simp) x
def quotient (t : ℕ) (x : α →₀ ℕ) := Finsupp.mapRange (fun n => n / t) (by simp) x

set_option maxHeartbeats 4000000 in
lemma digits (t : ℕ) (x : α →₀ ℕ) :
    residue t x + t • quotient t x = x := by
  ext i
  change x i % t + t • (x i / t) = x i
  exact Nat.mod_add_div _ _

set_option maxHeartbeats 4000000 in
lemma degree (t : ℕ) (x : α →₀ ℕ) :
    weight (ones α) (residue t x) + t * weight (ones α) (quotient t x) =
      weight (ones α) x := by
  simpa only [map_add,map_nsmul,smul_eq_mul] using
    congrArg (weight (ones α)) (digits t x)

set_option maxHeartbeats 4000000 in
lemma split (ht : 0 < t) (x y : α →₀ ℕ) (hx : ∀ i, x i < t) :
    residue t (x+t • y) = x ∧ quotient t (x+t • y) = y := by
  constructor
  · ext i
    change (x i + t * y i) % t = x i
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx i)]
  ext i
  simp [quotient,Nat.add_mul_div_left _ _ ht,Nat.div_eq_of_lt (hx i)]

set_option maxHeartbeats 4000000 in
lemma shift (ht : 0 < t) (x y : α →₀ ℕ) :
    residue t (x+t • y) = residue t x ∧ quotient t (x+t • y) = quotient t x + y := by
  have h := split ht (residue t x) (quotient t x + y)
    (fun i => Nat.mod_lt (x i) ht)
  rwa [smul_add,← add_assoc,digits] at h

set_option maxHeartbeats 4000000 in
lemma new_place (ht : 0 < t) (x : α →₀ ℕ) (i : α) :
    let e := Finsupp.single i (1:ℕ)
    (residue t (x+e) = residue t x + e ∧ quotient t (x+e) = quotient t x) ∨
    (residue t (x+e) + t • e = residue t x + e ∧ quotient t (x+e) = quotient t x + e) := by
  intro e
  have hlow (j : α) : residue t x j < t := Nat.mod_lt _ ht
  have he : x+e = residue t x + e + t • quotient t x := by
    rw [add_right_comm,digits]
  by_cases hi : residue t x i + 1 < t
  · left
    rw [he]
    apply split ht
    intro j
    by_cases hj : j = i
    · simpa [hj,e] using hi
    simpa [hj,e] using hlow j
  right
  let z := residue t x - Finsupp.single i (residue t x i)
  have hz (j : α) : z j < t := lt_of_le_of_lt (Nat.sub_le _ _) (hlow j)
  have ha : z + t • e = residue t x + e := by
    ext j
    by_cases hj : j = i
    · have h := hlow i
      simp [z,e,hj]
      omega
    simp [z,e,hj]
  have hh : x+e = z+t • (quotient t x+e) := by
    rw [smul_add,add_comm (t • quotient t x),← add_assoc,ha,← he]
  rw [hh,(split ht _ _ hz).1,(split ht _ _ hz).2]
  exact ⟨ha,rfl⟩

variable (u : α → MvPolynomial β K) (F : MvPolynomial α K →ₗ[K] MvPolynomial β K)

def rule (t : ℕ) (x : α →₀ ℕ) :=
  aeval u (mon K (residue t x)) * expand t (F (mon K (quotient t x)))

def join (t : ℕ) : MvPolynomial α K →ₗ[K] MvPolynomial β K :=
  op (rule u F t)

set_option maxHeartbeats 4000000 in
lemma value (t : ℕ) (x : α →₀ ℕ) :
    join u F t (mon K x) = rule u F t x := on_mon _ _

set_option maxHeartbeats 4000000 in
lemma unit (t : ℕ) (hF : F 1 = 1) : join u F t 1 = 1 := by
  rw [← mon_zero α K,value,rule]
  have hr : residue t (0 : α →₀ ℕ) = 0 := by ext i; exact Nat.zero_mod _
  simp [hr,quotient,mon_zero,hF]

set_option maxHeartbeats 4000000 in
lemma grade (t : ℕ) (hu : ∀ i, Layer (ones β) 1 (u i))
    (hF : ∀ {d f}, Layer (ones α) d f → Layer (ones β) d (F f))
    {d f} (h : Layer (ones α) d f) : Layer (ones β) d (join u F t f) := by
  refine grading ?_ h
  intro x
  rw [rule,← degree t x]
  exact mul_at (subst_at (basis_one K (ones α) _) hu)
    (expanded (hF (basis_one K (ones α) _)))

set_option maxHeartbeats 4000000 in
lemma mon_shift (ht : 0 < t) (x y : α →₀ ℕ) :
    join u F t (expand t (mon K y) * mon K x) =
      aeval u (mon K (residue t x)) * expand t (F (mon K y * mon K (quotient t x))) := by
  have h : expand t (mon K y) = mon K (t • y) := expand_monomial _ _ _
  rw [h,← mon_sum,add_comm,value,rule,(shift ht x y).1,(shift ht x y).2, add_comm (quotient t x),mon_sum]

set_option maxHeartbeats 4000000 in
lemma mult_shift (ht : 0 < t) (x : α →₀ ℕ) (P : MvPolynomial α K) :
    join u F t (expand t P * mon K x) =
      aeval u (mon K (residue t x)) * expand t (F (P * mon K (quotient t x))) := by
  rw [monomials P,map_sum,sum_mul,map_sum,sum_mul,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_smul,smul_mul_assoc,map_smul,mon_shift u F ht,smul_mul_assoc,
    map_smul,map_smul,mul_smul_comm]

set_option maxHeartbeats 4000000 in
lemma kill (ht : 0 < t) {P : MvPolynomial α K}
    (h : ∀ g, F (P*g) = 0) (g : MvPolynomial α K) :
    join u F t (expand t P * g) = 0 := by
  rw [monomials g,mul_sum,map_sum]
  apply sum_eq_zero
  intro x _
  rw [mul_smul_comm,map_smul,mult_shift u F ht,h,map_zero,mul_zero,smul_zero]

set_option maxHeartbeats 4000000 in
lemma carry (ht : 0 < t) (j : β) (hi : u i = X j)
    (h : ∀ {d g}, Layer (ones α) d g → d+1 ≤ D → F (X i*g) = X j * F g)
    (x : α →₀ ℕ) (hx : (weight (ones α) x + 1) / t ≤ D) :
    join u F t (X i * mon K x) = X j * join u F t (mon K x) := by
  rw [← mon_step,value,value,rule,rule]
  rcases new_place ht x i with ⟨hr,hq⟩|⟨hr,hq⟩
  · rw [hr,hq,mon_step,map_mul,aeval_X,hi,mul_assoc]
  have hh : weight (ones α) (quotient t x) + 1 ≤ D := by
    have ha := degree t (x + Finsupp.single i 1)
    rw [hq,map_add,map_add,Finsupp.weight_single,ones,one_smul] at ha
    apply le_trans _ hx
    rw [Nat.le_div_iff_mul_le ht,mul_comm]
    omega
  have he : mon K (residue t x) * X i =
      mon K (residue t (x + Finsupp.single i 1)) * X i ^ t := by
    rw [mul_comm,← mon_step,← hr,Finsupp.smul_single,smul_eq_mul,mul_one,
      mon,monomial_add_single]
    rfl
  rw [hq,mon_step,h (basis_one K (ones α) _) hh,map_mul,expand_X]
  have ht' := congrArg (aeval (R:=K) u) he
  rw [map_mul,map_mul,map_pow,aeval_X,hi] at ht'
  rw [← mul_assoc,← ht',mul_comm _ (X j),mul_assoc]

end
end ExponentDigits
end

section
namespace BooleanRecurrence
noncomputable section
open Classical Finset SignSwitch BooleanOperators BooleanLaplacian BooleanPotential
  MvPolynomial GradedRetraction EncodedTests ExponentDigits
open Finsupp (weight)

variable {I J K M : Type} [DecidableEq I] [Fintype I] [Fintype J] [Field K]
  [AddCommGroup M] {p d D : ℕ} {A : I → J → ℤ}

structure Table (A : I → J → ℤ) (K : Type) [Field K] (d : ℕ) where
  w : Finset I → MvPolynomial J K
  start : w ∅ = 1
  degree : ∀ s : Finset I, Layer (ones J) s.card (w s)
  rule : ∀ j (s : Finset I), s.card < d → down A j w s = X j * w s

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma neighbors (j : J) (s : Finset I) {v w : Finset I → M}
    (h : ∀ t : Finset I, t.card = s.card+1 → v t = w t) :
    down A j v s = down A j w s := by
  rw [down_at,down_at]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · simp only [take_apply,ite_eq_left hi]
  rw [take_apply,take_apply,ite_eq_right hi,ite_eq_right hi,h _ (card_insert_of_notMem hi)]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma disjoint (j : J) (s : Finset I) {v : Finset I → M}
    (h : ∀ t : Finset I, t.card = s.card+1 → v t = 0) :
    down A j v s = 0 :=
  (neighbors (A:=A) j s (w:=0) h).trans (congrFun (map_zero _) s)

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma degree_one (x : J →₀ ℕ) : weight (ones J) x = x.degree := by
  simp [Finsupp.weight_apply,Finsupp.sum,ones,Finsupp.degree_apply]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma graded {f : MvPolynomial J K} {n : ℕ} :
    f ∈ homogeneousSubmodule J K n ↔ Layer (ones J) n f := by
  rw [mem_homogeneousSubmodule]
  exact ⟨fun h x hx => h (mem_support_iff.mp hx),
    fun h _ hx => h _ (mem_support_iff.mpr hx)⟩

variable [CharP K p] [Nonempty I]

set_option maxHeartbeats 4000000 in
theorem next (h : Design A) (hd : 100*D ≤ Fintype.card I)
    (hp : threshold A D < p) (hl : d ≤ D) (T : Table A K d) :
    ∃ v : Finset I → MvPolynomial J K, (∀ s, Layer (ones J) (d+1) (v s)) ∧
      ∀ j (s : Finset I), s.card = d → down A j v s = X j * T.w s := by
  let H := homogeneousSubmodule J K (d+1)
  let _ : Module.Finite K H := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let a (j : J) (s : Finset I) := if s.card = d then X j * T.w s else 0
  have ha (j : J) (s : Finset I) : a j s ∈ H := by
    apply graded.mpr
    by_cases hs : s.card = d
    · change Layer (ones J) (d+1) (if s.card = d then X j * T.w s else 0)
      rw [ite_eq_left hs,add_comm]
      have h₁ := T.degree s
      rw [hs] at h₁
      exact mul_at (variable_at K (ones J) j) h₁
    rw [show a j s = 0 from ite_eq_right hs]
    exact GradedRetraction.empty _ _ _
  let b : Forms I J H := fun j s => ⟨a j s,ha j s⟩
  have hb (j : J) : Only d (b j) := fun s hs => Subtype.ext (ite_eq_right hs)
  have he (j k : J) (s : Finset I) (hs : s.card+1 = d) :
      H.subtype (down A j (b k) s) = X k * (X j * T.w s) := by
    rw [← T.rule j s (by omega)]
    refine (down_map A j (b k) s H.subtype.toAddMonoidHom).trans ?_
    refine Eq.trans ?_ (down_map A j T.w s (AddMonoidHom.mulLeft (X k))).symm
    exact neighbors j s fun t ht => ite_eq_left (ht.trans hs)
  have hc : Cycles A d b := by
    refine ⟨hb,?_⟩
    intro j k
    funext s
    by_cases hs : s.card+1 = d
    · apply H.subtype_injective
      rw [he j k s hs,he k j s hs,mul_left_comm]
    rw [disjoint j s (fun t ht => hb k t (ht ▸ hs)),
      disjoint k s (fun t ht => hb j t (ht ▸ hs))]
  obtain ⟨v,_,hv⟩ := potential K h hd hp hl hc
  refine ⟨fun s => H.subtype (v s),fun s => graded.mp (v s).property,?_⟩
  intro j s hs
  refine (down_map A j v s H.subtype.toAddMonoidHom).symm.trans ?_
  rw [hv]
  exact ite_eq_left hs

set_option maxHeartbeats 4000000 in
theorem build (h : Design A) (hd : 100*D ≤ Fintype.card I)
    (hp : threshold A D < p) (hl : d ≤ D) : Nonempty (Table A K d) := by
  induction d with
  | zero =>
    refine ⟨⟨fun s => if s = ∅ then 1 else 0,by simp,?_,?_⟩⟩
    · intro s
      split
      · rename_i he
        rw [he,card_empty,← map_one (C : K →+* MvPolynomial J K)]
        exact scalars _ _
      exact GradedRetraction.empty _ _ _
    intro j s hs
    omega
  | succ d ih =>
    obtain ⟨T⟩ := ih (by omega)
    obtain ⟨v,hv,he⟩ := next h hd hp (by omega) T
    let u (s : Finset I) := if s.card = d+1 then v s else T.w s
    refine ⟨⟨u,by simp [u,T.start],?_,?_⟩⟩
    · intro s
      unfold u
      split
      · rename_i hs; rw [hs]; exact hv _
      exact T.degree _
    intro j s hs
    have hu : u s = T.w s := ite_eq_right hs.ne
    rw [hu]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hs|hs
    · exact (neighbors (A:=A) j s (v:=u) (w:=T.w)
        (fun t ht => ite_eq_right (by omega))).trans (T.rule j s hs)
    exact (neighbors (A:=A) j s (v:=u) (w:=v)
      (fun t ht => ite_eq_left (by omega))).trans (he j s hs)

end
end BooleanRecurrence
end

section
namespace Dilation
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits
open Sum

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {p q d D : ℕ}

def form (A : I → J → K) (j : J) : MvPolynomial I K := ∑ i, A i j • X i

abbrev Line (A : I → J → K) (d q : ℕ) :=
  Retract (ones I) (ones J) (form A) d (fun _ => q)

def base (A : I → J → K) : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (form A))

def place (A B : I → J → K) (i : I) : MvPolynomial (I ⊕ J) K :=
  X (inl i) + ∑ j, B i j • (X (inr j) - rename inl (form A j))

def put (A B : I → J → K) : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (place A B)

def Split (A B : I → J → K) :=
  ∀ j k, ∑ i, A i j * B i k = if k = j then 1 else 0

def Fixed (A : I → J → K) (t : ℕ) := ∀ i j, A i j ^ t = A i j

variable {A B : I → J → K}

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma base_left (A : I → J → K) (f : MvPolynomial I K) :
    base A (rename inl f) = f := by
  have he : (base A).comp (rename inl) = AlgHom.id K _ := by ext i; simp [base]
  exact DFunLike.congr_fun he _

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma base_right (A : I → J → K) (j : J) :
    base A (X (inr j)) = form A j := by simp [base]

set_option maxHeartbeats 4000000 in
lemma undo (A B : I → J → K) (f : MvPolynomial I K) :
    base A (put A B f) = f := by
  have he : (base A).comp (put A B) = AlgHom.id K _ := by
    ext i
    rw [AlgHom.comp_apply,put,aeval_X,place,map_add,map_sum]
    simp only [map_smul,map_sub,base_right,base_left,sub_self,smul_zero,sum_const_zero,add_zero]
    simp [base]
  exact DFunLike.congr_fun he _

set_option maxHeartbeats 4000000 in
lemma puts (h : Split A B) (j : J) :
    put A B (form A j) = X (inr j) := by
  simp only [form,put,map_sum,map_smul,aeval_X,place,smul_add,sum_add_distrib,
    Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp [← Finset.sum_smul,h j,ite_smul]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma form_weight (A : I → J → K) (j : J) (w : ℕ) :
    Layer (fun _ => w) w (form A j) :=
  sum_at (fun i _ => smul_at (variable_at K (fun _ => w) i) _)

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma base_weight (A : I → J → K) {f : MvPolynomial (I ⊕ J) K}
    (hf : Layer (ones (I ⊕ J)) d f) :
    Layer (ones I) d (base A f) := by
  apply subst_at hf
  rintro (i|j)
  · exact variable_at K (ones I) i
  exact form_weight A j 1

set_option maxHeartbeats 4000000 in
lemma put_weight (A B : I → J → K) {f : MvPolynomial I K}
    (hf : Layer (ones I) d f) :
    Layer (ones (I ⊕ J)) d (put A B f) := by
  apply subst_at hf
  intro i
  apply add_at (variable_at K _ (inl i))
  apply sum_at
  intro j _
  apply smul_at
  apply sub_at (variable_at K _ (inr j))
  rw [form,map_sum]
  apply sum_at
  intro i _
  rw [map_smul,rename_X]
  exact smul_at (variable_at K _ _) _

set_option maxHeartbeats 4000000 in
lemma place_fixed [Fact p.Prime] [CharP K p] (k : ℕ)
    (ha : Fixed A (p^k)) (hb : Fixed B (p^k)) (i : I) :
    put A B (X i) ^ (p^k) = expand (p^k) (put A B (X i)) := by
  rw [put,aeval_X]
  unfold Fixed at ha hb
  have he : MvPolynomial.map (iterateFrobenius K p k) (place A B i) = place A B i := by
    simp only [place,form,map_add,map_sum,rename_X,rename_C,smul_eq_C_mul,map_mul,
      map_sub,map_X,map_C,iterateFrobenius_def,ha,hb]
  rw [← map_iterateFrobenius_expand,map_expand,he]

set_option maxHeartbeats 4000000 in
theorem dilate [Fact p.Prime] [CharP K p] (k : ℕ)
    (ha : Fixed A (p^k)) (hb : Fixed B (p^k)) (h : Split A B)
    (R : Line A d q) (hd : D/(p^k) ≤ d) :
    Nonempty (Line A D (q*p^k)) := by
  let u : I ⊕ J → MvPolynomial J K := Sum.elim (fun _ => 0) X
  let F := R.L.comp (base A).toLinearMap
  let T := ExponentDigits.join u F (p^k)
  have ht := pow_pos (Fact.out : Nat.Prime p).pos k
  refine ⟨⟨T.comp (put A B).toLinearMap,?_,?_,?_,?_⟩⟩
  · change T (put A B 1) = 1
    rw [map_one]
    apply ExponentDigits.unit
    change R.L (base A 1) = 1
    rw [map_one,R.unit]
  · intro n f hf
    apply ExponentDigits.grade u F _ _ _ (put_weight A B hf)
    · rintro (i|j)
      · exact GradedRetraction.empty K (ones J) 1
      exact variable_at K (ones J) j
    exact fun hg => R.grade (base_weight A hg)
  · intro j n f hf hn
    change T (put A B (form A j * f)) = X j * T (put A B f)
    rw [map_mul,puts h]
    apply extend_layer (put_weight A B hf)
    intro x hx
    apply ExponentDigits.carry (D:=d) (i:=inr j) u F ht j rfl
    · intro e g hg he
      change R.L (base A (X (inr j) * g)) = X j * R.L (base A g)
      rw [map_mul,base_right]
      exact R.act j (base_weight A hg) (by unfold ones; omega)
    rw [hx]
    refine (Nat.div_le_div_right ?_).trans hd
    unfold ones at hn
    omega
  intro i f
  change T (put A B (X i ^ (q*p^k) * f)) = 0
  rw [map_mul,map_pow,pow_mul',place_fixed k ha hb,← map_pow,← map_pow]
  apply ExponentDigits.kill u F ht
  intro g
  change R.L (base A (put A B (X i^q)*g)) = 0
  rw [map_mul,undo,R.delete]

end
end Dilation
end

section
namespace PairLayers
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
  GradedRetraction EncodedTests
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Field K] [Infinite K] {p s D d : ℕ} [Fact p.Prime]
  [CharP K p] {u f : Scalar I s K}

set_option maxHeartbeats 4000000 in
lemma mismatch (hu : Layer (wt p) d u) (hf : f ∈ through I s p D K) (hd : D < d) :
    pairing p K u f = 0 := by
  rw [raw u,map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro x hx
  rw [map_smul,LinearMap.smul_apply,too_heavy hf (hd.trans_eq (hu _ hx).symm),smul_zero]

omit [Infinite K] [CharP K p] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma inside (h : Layer (wt p) d u) (hd : d ≤ D) : u ∈ through I s p D K :=
  belongs.mpr fun x hx => (h x hx).le.trans hd

set_option maxHeartbeats 4000000 in
lemma action_small (u : Scalar I s K) (h : f ∈ through I s p D K) :
    action p K u f ∈ through I s p D K := by
  rw [raw u,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro x _
  rw [map_smul,LinearMap.smul_apply]
  apply Submodule.smul_mem
  have he : Bound (deg p) ((D:ℤ) - weight (deg p) x) (action p K (mon K x) f) :=
    act_degree (fun _ => 1) h x
  exact he.mono (by rw [w_deg]; omega)

variable [Fintype I] [Fintype J] [PerfectRing K p]
  {E : Slot J s → Scalar I s K} {limit : Slot I s → ℕ}

set_option maxHeartbeats 4000000 in
lemma simple_ext {g : Scalar I s K} (hd : D < p^(s+1))
    (hf : f ∈ through I s p D K) (hg : g ∈ through I s p D K)
    (h : ∀ x, weight (wt p) x ≤ D → pairing p K (mon K x) f = pairing p K (mon K x) g) :
    f = g := by
  apply ext_right hd hf hg
  intro v hv
  rw [raw v,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply sum_congr rfl
  intro x hx
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,h _ (belongs.mp hv _ hx)]

def transpose (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit) :
    Scalar J s K →ₗ[K] Scalar I s K :=
  (WittDual.convert hd).comp (((pairing p K).comp R.L).flip)

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma small (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit) (f : Scalar J s K) :
    transpose hd R f ∈ through I s p D K := convert_small hd _

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma by_pairs (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (h : u ∈ through I s p D K) (f : Scalar J s K) :
    pairing p K u (transpose hd R f) = pairing p K (R.L u) f :=
  represents hd _ h

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma keep_one (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit) :
    transpose hd R 1 = 1 := by
  have h : (1 : Scalar I s K) ∈ through I s p D K :=
    (Bound.one _).mono (Nat.cast_nonneg _)
  apply simple_ext hd (small hd R 1) h
  intro x hx
  rw [by_pairs hd R (basis_mem K hx)]
  by_cases he : weight (wt p) x = 0
  · rw [weight_zero he,show mon K (0 : Expn I s) = 1 from rfl,R.unit,pair_one,pair_one]
    simp
  have hh : (1 : Scalar J s K) ∈ through J s p 0 K :=
    (Bound.one _).mono (Nat.cast_nonneg _)
  have h' : (1 : Scalar I s K) ∈ through I s p 0 K :=
    (Bound.one _).mono (Nat.cast_nonneg _)
  rw [mismatch (R.grade (basis_one K (wt p) x)) hh (Nat.pos_of_ne_zero he),
    too_heavy h' (Nat.pos_of_ne_zero he)]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma by_degree (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hu : Layer (wt p) d u) {f : Scalar J s K} (hf : f ∈ through J s p D K) :
    pairing p K u (transpose hd R f) = pairing p K (R.L u) f := by
  rcases le_or_gt d D with h|h
  · exact by_pairs hd R (inside hu h) _
  rw [mismatch hu (small hd R _) h,mismatch (R.grade hu) hf h]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
theorem interchange (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K) (i : Slot J s) :
    action p K (E i) (transpose hd R f) = transpose hd R (jet p (key p i) f) := by
  apply simple_ext hd (action_small _ (small hd R f)) (small hd R _)
  intro x hx
  rw [← paired,mul_comm,by_pairs hd R (basis_mem K hx),← operate,← paired,
    mul_comm (R.L (mon K x))]
  have hh := basis_one K (wt p) x
  rcases le_or_gt (wt p i + weight (wt p) x) D with h|h
  · rw [by_pairs hd R (inside (mul_at (hE i) hh) h),R.act i hh h]
  rw [mismatch (mul_at (hE i) hh) (small hd R _) h,
    mismatch (mul_at (variable_at K (wt p) i) (R.grade hh)) hf h]

end
end PairLayers
end

section
namespace SubsetShift
noncomputable section
open Classical Finset

variable {ι R S : Type} [DecidableEq ι] [CommRing R] [CommRing S]

abbrev Coef (ι R : Type) := Finset ι → R

def push (u : ι → R) (z : Coef ι R) (I : Finset ι) : R :=
  ∑ J ∈ I.powerset, z J * ∏ i ∈ I \ J, u i

set_option maxHeartbeats 4000000 in
lemma push_plus (u : ι → R) (z w : Coef ι R) :
    push u (z+w) = push u z + push u w := by
  funext I
  simp [push, add_mul, sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma push_neg (u : ι → R) (z : Coef ι R) :
    push u (-z) = - push u z := by
  funext I
  simp [push, sum_neg_distrib]

@[simp] lemma push_zero (u : ι → R) :
    push u (0 : Coef ι R) = 0 := by
  funext I
  simp [push]

@[simp] lemma zero_push (z : Coef ι R) :
    push 0 z = z := by
  funext I
  rw [push,sum_eq_single I]
  · simp
  · intro J hJ h
    obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr
      (show ¬I ⊆ J from fun h' => h (Subset.antisymm (mem_powerset.mp hJ) h'))
    rw [prod_eq_zero hi (by simp),mul_zero]
  simp

set_option maxHeartbeats 4000000 in
lemma push_add (u v : ι → R) (z : Coef ι R) :
    push (u+v) z = push u (push v z) := by
  funext I
  rw [add_comm]
  simp only [push,Pi.add_apply,Finset.prod_add,mul_sum,sum_mul,Finset.sum_sigma']
  refine sum_bij' (fun a _ => ⟨a.1 ∪ a.2,a.1⟩) (fun a _ => ⟨a.2,a.1 \ a.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J,U⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at *
    exact ⟨union_subset h.1 (Subset.trans h.2 sdiff_subset), subset_union_left⟩
  · rintro ⟨I',J⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at *
    exact ⟨Subset.trans h.2 h.1, sdiff_subset_sdiff h.1 Subset.rfl⟩
  · rintro ⟨J,U⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at h
    have h' : (J ∪ U) \ J = U := by
      ext i
      simp only [mem_sdiff,mem_union]
      have := fun hU : i ∈ U => mem_sdiff.mp (h.2 hU)
      tauto
    simp [h']
  · rintro ⟨I',J⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at h
    simp [union_sdiff_of_subset h.2]
  · rintro ⟨J,U⟩ h
    simp only [Finset.mem_sigma,mem_powerset] at h
    have h' : (J ∪ U) \ J = U := by
      ext i
      simp only [mem_sdiff,mem_union]
      have := fun hU : i ∈ U => mem_sdiff.mp (h.2 hU)
      tauto
    have hi : I \ (J ∪ U) = (I \ J) \ U := by ext; simp; tauto
    simp only [h',hi,mul_assoc]

structure G (ι R : Type) where
  x : ι → R
  z : Coef ι R

set_option maxHeartbeats 4000000 in
lemma G.ext {ι R : Type} {a b : G ι R} (h0 : a.x = b.x) (h1 : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

instance : One (G ι R) := ⟨⟨0,0⟩⟩
instance : Mul (G ι R) := ⟨fun g h => ⟨g.x+h.x, g.z + push g.x h.z⟩⟩
instance : Inv (G ι R) := ⟨fun g => ⟨-g.x, -push (-g.x) g.z⟩⟩

omit [DecidableEq ι] in
@[simp] lemma one_x : (1 : G ι R).x = 0 := rfl
omit [DecidableEq ι] in
@[simp] lemma one_z : (1 : G ι R).z = 0 := rfl
@[simp] lemma mul_x (g h : G ι R) : (g*h).x = g.x + h.x := rfl
@[simp] lemma mul_z (g h : G ι R) : (g*h).z = g.z + push g.x h.z := rfl
@[simp] lemma inv_x (g : G ι R) : (g⁻¹).x = -g.x := rfl
@[simp] lemma inv_z (g : G ι R) : (g⁻¹).z = - push (-g.x) g.z := rfl

instance : Group (G ι R) where
  one_mul g := by apply G.ext <;> funext j <;> simp
  mul_one g := by apply G.ext <;> funext j <;> simp
  mul_assoc g h j := by
    apply G.ext
    · simp [add_assoc]
    · simp [push_add,push_plus,add_assoc]
  inv_mul_cancel g := by apply G.ext <;> funext j <;> simp

def map (f : R →+* S) : G ι R →* G ι S where
  toFun g := ⟨f ∘ g.x, f ∘ g.z⟩
  map_one' := by apply G.ext <;> funext j <;> simp
  map_mul' g h := by apply G.ext <;> funext j <;> simp [push,map_sum,map_prod]

def lin (u : ι → R) : G ι R := ⟨u,0⟩
def tr (z : Coef ι R) : G ι R := ⟨0,z⟩
def unit (I : Finset ι) (r : R) : Coef ι R := fun J => if J = I then r else 0
def unitX (i : ι) (r : R) : ι → R := fun j => if j = i then r else 0
def move : Option ι → R → G ι R
  | none, t => tr (unit ∅ t)
  | some i, t => lin (unitX i t)
def middle [Fintype ι] (r : R) : G ι R := tr (unit univ r)

@[simp] lemma tr_add (z w : Coef ι R) : tr z * tr w = tr (z+w) := by
  apply G.ext <;> simp [tr]

@[simp] lemma lin_add (u v : ι → R) : lin u * lin v = lin (u+v) := by
  apply G.ext <;> simp [lin]

set_option maxHeartbeats 4000000 in
lemma tr_lin (g : G ι R) : tr g.z * lin g.x = g := by
  apply G.ext <;> simp [tr,lin]

set_option maxHeartbeats 4000000 in
lemma lin_tr_lin (u : ι → R) (z : Coef ι R) :
    lin u * tr z * (lin u)⁻¹ = tr (push u z) := by
  apply G.ext <;> simp [lin,tr]

@[simp] lemma push_unit (u : ι → R) (I J : Finset ι) (r : R) :
    push u (unit I r) J = if I ⊆ J then r * ∏ i ∈ J \ I, u i else 0 := by
  simp [push,unit,ite_mul]

set_option maxHeartbeats 4000000 in
lemma raise_one (i : ι) (I : Finset ι) (hi : i ∉ I) (u t : R) :
    push (unitX i t) (unit I u) =
      unit I u + unit (insert i I) (u*t) := by
  funext J
  rw [push_unit,Pi.add_apply]
  by_cases e : J = I
  · subst J
    have h : I ≠ insert i I := fun e => hi (e.symm ▸ mem_insert_self i I)
    simp [unit,h]
  by_cases f : J = insert i I
  · subst J
    have h : insert i I \ I = {i} := by ext; simp; grind
    rw [ite_eq_left (subset_insert i I),h,prod_singleton]
    simp [unit,unitX,e]
  rw [show unit I u J = 0 by simp [unit,e],
    show unit (insert i I) (u*t) J = 0 by simp [unit,f],add_zero]
  split
  · rename_i h
    have : ∃ a ∈ J \ I, a ≠ i := by
      by_contra! bad
      have eq : J ⊆ insert i I := by
        intro a ha
        by_cases ha' : a ∈ I
        · exact mem_insert_of_mem ha'
        exact mem_insert.mpr (Or.inl (bad a (mem_sdiff.mpr ⟨ha,ha'⟩)))
      by_cases hi' : i ∈ J
      · exact f (Subset.antisymm eq (insert_subset hi' h))
      exact e (Subset.antisymm (fun a ha =>
        (mem_insert.mp (eq ha)).resolve_left (by rintro rfl; contradiction)) h)
    obtain ⟨a,ha,hai⟩ := this
    rw [prod_eq_zero ha (by simp [unitX,hai]),mul_zero]
  rfl

set_option maxHeartbeats 4000000 in
lemma bracket (i : ι) (I : Finset ι) (hi : i ∉ I) (u t : R) :
    move (some i) t * tr (unit I u) * (move (some i) t)⁻¹ * (tr (unit I u))⁻¹ =
      tr (unit (insert i I) (u*t)) := by
  rw [move,lin_tr_lin,raise_one i I hi,add_comm,← tr_add,mul_inv_cancel_right]

set_option maxHeartbeats 4000000 in
lemma move_add (i : Option ι) (t u : R) :
    move i t * move i u = move i (t+u) := by
  cases i with
  | none =>
    rw [move,move,move,tr_add]
    congr 1
    funext j
    simp [unit]; split <;> simp
  | some i =>
    rw [move,move,move,lin_add]
    congr 1
    funext j
    simp [unitX]; split <;> simp

@[simp] lemma move_zero (i : Option ι) : move i (0:R) = 1 := by
  cases i <;> apply G.ext <;> funext j <;> simp [move,tr,lin,unit,unitX]

set_option maxHeartbeats 4000000 in
lemma move_inv (i : Option ι) (t : R) : (move i t)⁻¹ = move i (-t) :=
  inv_eq_of_mul_eq_one_right (by rw [move_add,add_neg_cancel,move_zero])

set_option maxHeartbeats 4000000 in
lemma middle_add [Fintype ι] (t u : R) :
    middle (ι:=ι) t * middle u = middle (t+u) := by
  rw [middle,middle,middle,tr_add]
  congr 1
  funext i
  simp [unit]; split <;> simp

set_option maxHeartbeats 4000000 in
lemma middle_comm [Fintype ι] (t : R) (g : G ι R) :
    middle t * g = g * middle t := by
  have h : push g.x (unit univ t) = unit univ t := by
    funext J
    rw [push_unit]
    by_cases e : J = univ
    · subst J; simp [unit]
    have hn : ¬ (univ : Finset ι) ⊆ J := fun h => e (Subset.antisymm (subset_univ _) h)
    simp [unit,hn,e]
  apply G.ext
  · simp [middle,tr]
  · simp only [mul_z,middle,tr,zero_push,h,add_comm]

set_option maxHeartbeats 4000000 in
lemma map_move (f : R →+* S) (i : Option ι) (t : R) :
    map f (move i t) = move i (f t) := by
  cases i <;> apply G.ext <;> funext j <;> simp [map,move,tr,lin,unit,unitX,apply_ite f]

set_option maxHeartbeats 4000000 in
lemma map_middle [Fintype ι] (f : R →+* S) (t : R) :
    map (ι:=ι) f (middle t) = middle (f t) := by
  apply G.ext <;> funext j <;> simp [map,middle,tr,unit,apply_ite f]

end
end SubsetShift
end

section
namespace WittChart
noncomputable section
open Classical Finset SubsetShift WittTools

variable {ι A B : Type} [DecidableEq ι] [Fintype ι] [CommRing A] [CommRing B]
  {p n s k : ℕ} [Fact p.Prime]

abbrev Dim (ι : Type) [Fintype ι] := Fintype.card ι
abbrev RingAt (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  W p (Dim ι + 1) A
abbrev GroupAt (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  G ι (RingAt ι p A)
abbrev Slot (ι : Type) := ι ⊕ (Σ I : Finset ι, Fin (I.card+1))

def clear (h : GroupAt ι p A) :=
  (∀ i, base p (Dim ι) A (h.x i) = 0) ∧ ∀ I, Vanish (I.card+1) (h.z I)

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma prod_null {S : Finset ι} {x : ι → W p n A} [CharP A p] (h : ∀ i, Vanish 1 (x i)) :
    Vanish S.card (∏ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp [Vanish]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,prod_insert hi,mul_comm]
    exact ih.product (h i)

set_option maxHeartbeats 4000000 in
lemma single_null {x : W p (s+1) A} (h : base p s A x = 0) :
    Vanish 1 x := by
  intro i hi
  rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))]
  exact h

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma push_null [CharP A p] {z : Coef ι (W p (s+1) A)} {x : ι → W p (s+1) A}
    (hx : ∀ i, base p s A (x i) = 0)
    (hz : ∀ I, Vanish (I.card+1) (z I)) (I : Finset ι) :
    Vanish (I.card+1) (push x z I) := by
  apply sum_vanish
  intro J hJ
  have hv := (hz J).product (prod_null (S:=I \ J) (x:=x) (fun i => single_null (hx i)))
  have := card_sdiff_add_card_eq_card (mem_powerset.mp hJ)
  rwa [show J.card + 1 + (I \ J).card = I.card + 1 by omega] at hv

def shorten (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] (I : Finset ι) :
    RingAt ι p A →+* W p (I.card+1) A :=
  TruncatedWittVector.truncate (Nat.succ_le_succ (card_le_univ I))

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma zero_iff {x : RingAt ι p A} {I : Finset ι} :
    shorten p A I x = 0 ↔ Vanish (I.card+1) x := by
  constructor
  · intro he j hj
    have eq := congrArg (fun v : W p (I.card+1) A => v.coeff (⟨j,hj⟩ : Fin (I.card+1))) he
    rw [shorten,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_zero] at eq
    exact eq
  intro hx
  apply TruncatedWittVector.ext
  intro j
  rw [shorten,TruncatedWittVector.coeff_truncate,TruncatedWittVector.coeff_zero]
  exact hx _ j.isLt

def liftBase (p s : ℕ) [Fact p.Prime] (a : ι → A) := fun i => digit p (s+1) 0 (a i)

def head (g : GroupAt ι p A) := fun i => base p (Dim ι) A (g.x i)
def low (g : GroupAt ι p A) := liftBase p (Dim ι) (head g)
def core (g : GroupAt ι p A) := push (-low g) g.z
def value (g : GroupAt ι p A) (I : Finset ι) := shorten p A I (core g I)
def project (g : GroupAt ι p A) : Slot ι → A :=
  Sum.elim (head g) (fun i => (value g i.1).coeff i.2)

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma low_base (g : GroupAt ι p A) (i : ι) :
    base p (Dim ι) A (low g i) = head g i := by
  rw [low,liftBase,base_apply,coeff_digit]
  rfl

set_option maxHeartbeats 4000000 in
lemma invariant [CharP A p] (g : GroupAt ι p A) {h : GroupAt ι p A} (hh : clear h) :
    project (g*h) = project g := by
  have he : head (g*h) = head g := by
    funext i
    simp only [head,mul_x,Pi.add_apply,map_add,hh.1,add_zero]
  have hv : value (g*h) = value g := by
    funext I
    have ht : ∀ i, base p (Dim ι) A ((-low g + g.x) i) = 0 := by
      intro i
      simp only [Pi.add_apply,Pi.neg_apply,map_add,map_neg,low_base,head,neg_add_cancel]
    have hz := zero_iff.mpr (push_null ht hh.2 I)
    unfold value core
    rw [show low (g*h) = low g by rw [low,he]; rfl,mul_z,push_plus,← push_add,
      Pi.add_apply,map_add,hz,add_zero]
  funext i
  cases i <;> simp only [project,Sum.elim_inl,Sum.elim_inr,he,hv]

def fill (p : ℕ) [Fact p.Prime] (u : Slot ι → A) (I : Finset ι) : RingAt ι p A :=
  TruncatedWittVector.mk p (fun j => if hj : j.val < I.card+1 then
    u (.inr ⟨I,⟨j,hj⟩⟩) else 0)

def top (p : ℕ) [Fact p.Prime] (u : Slot ι → A) := liftBase p (Dim ι) (u ∘ Sum.inl)
def chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) : GroupAt ι p A :=
  ⟨top p u,push (top p u) (fill p u)⟩

set_option maxHeartbeats 4000000 in
lemma head_chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) :
    head (chart p u) = u ∘ Sum.inl := by
  funext i
  change base p (Dim ι) A (digit p (Dim ι + 1) 0 (u (.inl i))) = _
  rw [base_apply,coeff_digit]
  rfl

set_option maxHeartbeats 4000000 in
lemma core_chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) :
    core (chart p u) = fill p u := by
  rw [core,low,head_chart]
  change push (- top p u) (push (top p u) (fill p u)) = _
  rw [← push_add,neg_add_cancel,zero_push]

set_option maxHeartbeats 4000000 in
lemma project_chart (p : ℕ) [Fact p.Prime] (u : Slot ι → A) : project (chart p u) = u := by
  funext a
  rcases a with i|⟨I,j⟩
  · rw [project,Sum.elim_inl,head_chart]; rfl
  rw [project,Sum.elim_inr,value,core_chart,shorten,TruncatedWittVector.coeff_truncate,fill,
    TruncatedWittVector.coeff_mk]
  simp only [Fin.val_castLE,dite_eq_left j.isLt]

set_option maxHeartbeats 4000000 in
lemma fill_project (g : GroupAt ι p A) (I : Finset ι) :
    shorten p A I (fill p (project g) I) = value g I := by
  apply TruncatedWittVector.ext
  intro j
  rw [shorten,TruncatedWittVector.coeff_truncate,fill,TruncatedWittVector.coeff_mk]
  simp only [Fin.val_castLE,dite_eq_left j.isLt]
  rfl

set_option maxHeartbeats 4000000 in
lemma factor (g : GroupAt ι p A) :
    clear ((chart p (project g))⁻¹*g) := by
  have hx : (chart p (project g)).x = low g := rfl
  constructor
  · intro i
    simp only [mul_x,inv_x,hx,Pi.add_apply,Pi.neg_apply,map_add,map_neg,low_base,head,neg_add_cancel]
  intro I
  have hz : (chart p (project g)).z = push (low g) (fill p (project g)) := rfl
  apply zero_iff.mp
  rw [mul_z,inv_z,inv_x,hx,hz,← push_add,neg_add_cancel,zero_push,
    Pi.add_apply,Pi.neg_apply,map_add,map_neg,fill_project]
  exact neg_add_cancel _

set_option maxHeartbeats 4000000 in
lemma replace [CharP A p] (g h : GroupAt ι p A) :
    project (g*chart p (project h)) = project (g*h) := by
  have he := invariant (g * chart p (project h)) (factor h)
  rw [mul_assoc,mul_inv_cancel_left] at he
  exact he.symm

end
end WittChart
end

section
namespace ChartMaps
noncomputable section
open Classical Finset SubsetShift WittTools WittChart

variable {ι A B R : Type} [DecidableEq ι] [Fintype ι] [CommRing A] [CommRing B] [CommRing R]
  {p n : ℕ} [Fact p.Prime]

def act (φ : A →+* B) : GroupAt ι p A →* GroupAt ι p B :=
  SubsetShift.map (change p (Dim ι + 1) φ)

def integral (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    G ι ℤ →* GroupAt ι p A := SubsetShift.map (Int.castRingHom (RingAt ι p A))

set_option maxHeartbeats 4000000 in
lemma comp (φ : A →+* B) (ψ : B →+* R) (g : GroupAt ι p A) :
    act ψ (act φ g) = act (ψ.comp φ) g := by
  apply G.ext <;> funext i <;> apply TruncatedWittVector.ext <;> intro j <;> rfl

set_option maxHeartbeats 4000000 in
lemma integral_map (φ : A →+* B) (g : G ι ℤ) :
    act φ (integral p A g) = integral p B g := by
  apply G.ext <;> funext i <;> simp [act,integral,SubsetShift.map]

set_option maxHeartbeats 4000000 in
lemma act_move (φ : A →+* B) (i : Option ι) (t : RingAt ι p A) :
    act φ (move i t) = move i (change p (Dim ι+1) φ t) := map_move _ _ _

set_option maxHeartbeats 4000000 in
lemma integer_move (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] (i : Option ι) (t : ℤ) :
    integral p A (move i t) = move i (t:RingAt ι p A) :=
  map_move (Int.castRingHom (RingAt ι p A)) i t

set_option maxHeartbeats 4000000 in
lemma integer_middle (A : Type) [CommRing A] (p : ℕ) [Fact p.Prime] (ι : Type)
    [Fintype ι] [DecidableEq ι] (t : ℤ) :
    integral p A (middle (ι:=ι) t) = middle (t:RingAt ι p A) :=
  map_middle (Int.castRingHom (RingAt ι p A)) t

set_option maxHeartbeats 4000000 in
lemma act_chart (φ : A →+* B) (u : Slot ι → A) :
    act φ (chart p u) = chart p (φ ∘ u) := by
  have ht (i : ι) : change p (Dim ι+1) φ (top p u i) = top p (φ ∘ u) i :=
    change_digit _ _ _
  have hf (I : Finset ι) : change p (Dim ι+1) φ (fill p u I) = fill p (φ ∘ u) I := by
    apply TruncatedWittVector.ext
    intro j
    simp only [change_apply,fill,TruncatedWittVector.coeff_mk,Function.comp_apply]
    split <;> simp
  apply G.ext
  · exact funext ht
  funext I
  change change p (Dim ι+1) φ (push (top p u) (fill p u) I) = _
  simp only [push,map_sum,map_mul,map_prod,ht,hf]
  rfl

set_option maxHeartbeats 4000000 in
lemma act_core (φ : A →+* B) (g : GroupAt ι p A) (I : Finset ι) :
    core (act φ g) I = change p (Dim ι+1) φ (core g I) := by
  have ht (i : ι) : change p (Dim ι+1) φ (low g i) = low (act φ g) i :=
    change_digit _ _ _
  simp only [core,push,Pi.neg_apply,map_sum,map_mul,map_prod,map_neg,ht]
  rfl

set_option maxHeartbeats 4000000 in
lemma act_project (φ : A →+* B) (g : GroupAt ι p A) :
    project (act φ g) = φ ∘ project g := by
  funext j
  rcases j with i|⟨I,j⟩
  · rfl
  simp only [Function.comp_apply,project,Sum.elim_inr,value,shorten,
    TruncatedWittVector.coeff_truncate,act_core,change_apply]

def last (g : GroupAt ι p A) := core g univ

set_option maxHeartbeats 4000000 in
lemma act_last (φ : A →+* B) (g : GroupAt ι p A) :
    last (act φ g) = change p (Dim ι+1) φ (last g) := act_core .. 

set_option maxHeartbeats 4000000 in
lemma depend {g h : GroupAt ι p A} (he : project g = project h) : last g = last h := by
  apply TruncatedWittVector.ext
  intro j
  let x : Fin ((univ : Finset ι).card+1) := ⟨j,by rw [card_univ]; exact j.isLt⟩
  have hx := congrFun he (Sum.inr ⟨univ,x⟩)
  simp only [project,Sum.elim_inr,value,shorten,TruncatedWittVector.coeff_truncate] at hx
  exact hx

set_option maxHeartbeats 4000000 in
lemma center (g : GroupAt ι p A) (t : RingAt ι p A) :
    last (middle t * g) = t + last g := by
  have hl : low (middle t * g) = low g := by
    funext i
    simp only [low,liftBase,head,mul_x,middle,tr,zero_add]
  rw [last,core,hl,mul_z]
  change push (-low g) (unit univ t + push 0 g.z) univ = _
  rw [zero_push,push_plus,Pi.add_apply,push_unit,ite_eq_left (Subset.refl _),
    sdiff_self,show (⊥ : Finset ι) = ∅ from rfl,prod_empty,mul_one]
  rfl

set_option maxHeartbeats 4000000 in
lemma recover [CharP A p] (g h : GroupAt ι p A) (t : RingAt ι p A) :
    last (g⁻¹ * chart p (project (g * middle t * h))) = t + last h := by
  rw [depend (WittChart.replace _ _),mul_assoc,inv_mul_cancel_left,center]

set_option maxHeartbeats 4000000 in
lemma tiny (e : Option ι) {v : RingAt ι p A} (h : base p (Dim ι) A v = 0) :
    WittChart.clear (move e v) := by
  cases e with
  | none =>
    constructor
    · intro i; simp [move,tr]
    intro I
    by_cases he : I = ∅
    · subst I; simpa [move,tr,unit] using single_null h
    simp [move,tr,unit,he,Vanish]
  | some i =>
    constructor
    · intro j
      simp only [move,lin,unitX]
      split <;> simp [h]
    intro I; simp [move,lin,Vanish]

def root (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (x : A) : RingAt ι p A :=
  digit p (Dim ι+1) 0 x

set_option maxHeartbeats 4000000 in
lemma root_base (ι : Type) [Fintype ι] (p : ℕ) [Fact p.Prime] (x : A) :
    base p (Dim ι) A (root ι p x) = x := by
  rw [base_apply,root,coeff_digit]
  rfl

def bend (g : GroupAt ι p A) (e : Option ι) (t : ℤ) (a : A) : GroupAt ι p A :=
  let h := move e (root ι p ((t:A)+a) - ((t:RingAt ι p A) + root ι p a))
  move e (root ι p a) * (h*g*h⁻¹)

set_option maxHeartbeats 4000000 in
lemma perturb [CharP A p] (g u : GroupAt ι p A) (e : Option ι) (t : ℤ) (a : A) :
    project (g * move e (root ι p ((t:A)+a)) * u) =
      project (g * move e (t:RingAt ι p A) * bend u e t a) := by
  let v : RingAt ι p A := root ι p ((t:A)+a) - ((t:RingAt ι p A) + root ι p a)
  have hv : base p (Dim ι) A v = 0 := by
    unfold v
    rw [map_sub,map_add,map_intCast,root_base,root_base,sub_self]
  let h := move e v
  have he : move e (root ι p ((t:A)+a)) = move e (t:RingAt ι p A) * move e (root ι p a) * h := by
    unfold h v
    rw [move_add,move_add,add_sub_cancel]
  rw [he,← invariant (g * move e (t:RingAt ι p A) * bend u e t a) (tiny e hv)]
  change _ = project (g * move e (t:RingAt ι p A) * (move e (root ι p a) * (h*u*h⁻¹))*h)
  simp only [mul_assoc,inv_mul_cancel,mul_one]

end
end ChartMaps
end

section
namespace FiniteGrading
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools WittGrading

variable {p n : ℕ} [Fact p.Prime]
variable {α β K L : Type} [Field K] [Field L] [CharP K p]
variable {w : α → ℤ} {a c : ℤ} {x y : WP p n α K}

def Range (w : α → ℤ) (a : ℤ) (x : WP p n α K) := Gr w a 0 x

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma lift_iff (φ : K →+* L) :
    Range w a (change p n (MvPolynomial.map φ) x) ↔ Range w a x := by
  constructor
  · intro h i j hj
    refine h i j ?_
    rw [WittTools.change_apply,mem_support_iff,coeff_map]
    exact (map_ne_zero_iff _ φ.injective).mpr (mem_support_iff.mp hj)
  exact fun h i => (h i).transfer φ

set_option maxHeartbeats 4000000 in
lemma Range.combine (hx : Range w a x) (hy : Range w a y) (r : Bool) :
    Range w a (op r x y) := by
  let φ := algebraMap K (AlgebraicClosure K)
  rw [← lift_iff φ] at hx hy ⊢
  have hh := Gr.combine hx hy le_rfl r
  unfold op at *
  cases r <;> simpa [Range] using hh

set_option maxHeartbeats 4000000 in
lemma Range.mul (hx : Range w a x) (hy : Range w c y) :
    Range w (a+c) (x*y) := by
  let φ := algebraMap K (AlgebraicClosure K)
  rw [← lift_iff φ] at hx hy ⊢
  rw [map_mul]
  exact Gr.mul hx hy le_rfl

set_option maxHeartbeats 4000000 in
lemma Range.add (hx : Range w a x) (hy : Range w a y) : Range w a (x+y) := hx.combine hy false
set_option maxHeartbeats 4000000 in
lemma Range.sub (hx : Range w a x) (hy : Range w a y) : Range w a (x-y) := hx.combine hy true

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma Range.zero (p n : ℕ) [Fact p.Prime] (w : α → ℤ) (a : ℤ) :
    Range w a (0 : WP p n α K) := Gr.zero p n w a 0

set_option maxHeartbeats 4000000 in
lemma Range.neg (hx : Range w a x) : Range w a (-x) := by
  simpa only [zero_sub] using (Range.zero p n w a).sub hx

set_option maxHeartbeats 4000000 in
lemma Range.sum {s : Finset β} {f : β → WP p n α K}
    (hf : ∀ i ∈ s, Range w a (f i)) : Range w a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Range.zero p n w a
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf _ (mem_insert_of_mem hj))

set_option maxHeartbeats 4000000 in
lemma Range.prod {s : Finset β} {f : β → WP p n α K} {A : β → ℤ}
    (hf : ∀ i ∈ s, Range w (A i) (f i)) :
    Range w (∑ i ∈ s, A i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact Gr.one p n w 0
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf _ (mem_insert_of_mem hj))

omit [CharP K p] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma precise : Range w a x ↔ ∀ i : Fin n, Bound w (a*(p:ℤ)^i.val) (x.coeff i) := by
  simp [Range,Gr]

omit [CharP K p] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Range.slot (hx : Range w a x) (i : Fin n) :
    Bound w (a*(p:ℤ)^i.val) (x.coeff i) := precise.mp hx i

omit [CharP K p] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma Range.mono (hx : Range w a x) (h : a ≤ c) : Range w c x := Gr.mono hx h

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma Range.constant (x : W p n K) (w : α → ℤ) : Range w 0 (change p n C x) := by
  rw [precise]
  intro i
  rw [zero_mul,change_apply]
  exact Bound.const _ _ 

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma Range.base {f : MvPolynomial α K} (p n : ℕ) [Fact p.Prime] (h : Bound w a f) :
    Range w a (digit p n 0 f) := by
  rw [precise]
  intro i
  rw [coeff_digit]
  split
  · rename_i he
    rwa [he,pow_zero,mul_one]
  exact Bound.zero _ _

end
end FiniteGrading
end

section
namespace GroupGrading
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading

variable {ι α K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {w : α → ℤ} {a d : ℤ}
  {g h : GroupAt ι p (Poly α K)}

def measure (p : ℕ) (a d : ℤ) : Slot ι → ℤ :=
  Sum.elim (fun _ => a) (fun i => (a+i.1.card*d)*(p:ℤ)^i.2.val)
def deg (p : ℕ) : Slot ι → ℤ := measure p 1 1
def ord (p : ℕ) : Slot ι → ℤ := measure p 1 0

structure Wide (w : α → ℤ) (a d : ℤ) (g : GroupAt ι p (Poly α K)) : Prop where
  shift : ∀ i, FiniteGrading.Range w a (g.x i)
  coeff : ∀ I, FiniteGrading.Range w (a+I.card*d) (g.z I)

set_option maxHeartbeats 4000000 in
lemma on_push {x : ι → RingAt ι p (Poly α K)} {z : Coef ι (RingAt ι p (Poly α K))}
    (hx : ∀ i, Range w d (x i)) (hz : ∀ I : Finset ι, Range w (a+I.card*d) (z I))
    (I : Finset ι) : Range w (a+I.card*d) (push x z I) := by
  apply Range.sum
  intro J hJ
  have ht := Range.prod (s:=I \ J) (A:=fun _ => d) (f:=x) (fun i _ => hx i)
  rw [sum_const,nsmul_eq_mul] at ht
  have he : ((I \ J).card:ℤ) + J.card = I.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp hJ)
  rw [← he,show a + (((I \ J).card:ℤ) + J.card)*d = (a+J.card*d)+(I \ J).card*d by ring]
  exact (hz J).mul ht

set_option maxHeartbeats 4000000 in
lemma Wide.mul (hg : Wide w a d g) (hh : Wide w a d h) (ha : a ≤ d) :
    Wide w a d (g*h) :=
  ⟨fun i => (hg.shift i).add (hh.shift i),fun I =>
    (hg.coeff I).add (on_push (fun i => (hg.shift i).mono ha) hh.coeff I)⟩

set_option maxHeartbeats 4000000 in
lemma Wide.inv (hg : Wide w a d g) (ha : a ≤ d) : Wide w a d g⁻¹ :=
  ⟨fun i => (hg.shift i).neg,fun I =>
    (on_push (fun i => ((hg.shift i).neg).mono ha) hg.coeff I).neg⟩

omit [CharP K p] [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma Wide.low_bound (hg : Wide w a d g) (i : ι) : Range w a (low g i) := by
  apply Range.base
  simpa only [Fin.val_zero,pow_zero,mul_one,head,base_apply] using (hg.shift i).slot 0

set_option maxHeartbeats 4000000 in
lemma Wide.core_bound (hg : Wide w a d g) (ha : a ≤ d) (I : Finset ι) :
    Range w (a+I.card*d) (core g I) :=
  on_push (fun i => ((hg.low_bound i).neg).mono ha) hg.coeff I

set_option maxHeartbeats 4000000 in
lemma Wide.normal (hg : Wide w a d g) (ha : a ≤ d) (i : Slot ι) :
    Bound w (measure p a d i) (project g i) := by
  rcases i with j|⟨I,j⟩
  · simpa only [Fin.val_zero,pow_zero,mul_one,measure,project,Sum.elim_inl,head,base_apply]
      using (hg.shift j).slot 0
  rw [project,Sum.elim_inr,value,shorten,TruncatedWittVector.coeff_truncate]
  exact (hg.core_bound ha I).slot _

set_option maxHeartbeats 4000000 in
lemma chart_bound (ha : a ≤ d) {u : Slot ι → Poly α K}
    (hu : ∀ i, Bound w (measure p a d i) (u i)) : Wide w a d (chart p u) := by
  have ht (i : ι) : Range w a (top p u i) := Range.base _ _ (hu (.inl i))
  refine ⟨ht,on_push (fun i => (ht i).mono ha) ?_⟩
  intro I
  rw [precise]
  intro j
  rw [fill,TruncatedWittVector.coeff_mk]
  split
  · rename_i hj
    exact hu (.inr ⟨I,⟨j,hj⟩⟩)
  exact Bound.zero _ _

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma constant (w : α → ℤ) (g : GroupAt ι p K) :
    Wide w 0 0 (act (C : K →+* Poly α K) g) := by
  refine ⟨fun i => Range.constant (g.x i) w,?_⟩
  intro I
  rw [mul_zero,add_zero]
  exact Range.constant (g.z I) w

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma ones (w : α → ℤ) (g : GroupAt ι p K) :
    Wide w 1 1 (act (C : K →+* Poly α K) g) :=
  ⟨fun i => ((constant w g).shift i).mono (by decide),fun I =>
    ((constant w g).coeff I).mono (by simp; omega)⟩

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma step (e : Option ι) {t : RingAt ι p (Poly α K)} (ht : Range w a t) (d : ℤ) :
    Wide w a d (move e t) := by
  cases e with
  | none =>
    refine ⟨fun _ => Range.zero _ _ _ _,?_⟩
    intro I
    simp only [move,tr,unit]
    split
    · rename_i he
      subst I
      simpa using ht
    exact Range.zero _ _ _ _
  | some i =>
    refine ⟨?_,fun _ => Range.zero _ _ _ _⟩
    intro j
    simp only [move,lin,unitX]
    split
    · exact ht
    exact Range.zero _ _ _ _

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma at_integer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (w : α → ℤ) (g : G ι ℤ) :
    Wide w 1 1 (integral p (Poly α K) g) := by
  rw [← integral_map (C : K →+* Poly α K)]
  exact ones _ _

end
end GroupGrading
end

section
namespace ConjugateOrder
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading

variable {ι α K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {w : α → ℤ}
  {g h : GroupAt ι p (Poly α K)}

omit [CharP K p] [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma any_range (hw : ∀ i, w i ≤ 0) (x : RingAt ι p (Poly α K)) : Range w 0 x := by
  rw [precise]
  intro j
  rw [zero_mul]
  exact Bound.by_var _ hw

set_option maxHeartbeats 4000000 in
lemma difference {x : ι → RingAt ι p (Poly α K)} (hx : ∀ i, Range w (-1) (x i))
    (hw : ∀ i, w i ≤ 0) (z : Coef ι (RingAt ι p (Poly α K))) (I : Finset ι) :
    Range w (-1) (push x z I - z I) := by
  unfold push
  rw [← sum_erase_add _ _ (show I ∈ I.powerset from mem_powerset.mpr (Subset.refl _)),
    show I \ I = ∅ by simp,prod_empty,mul_one,add_sub_cancel_right]
  apply Range.sum
  intro J hJ
  have ht := Range.prod (s:=I \ J) (A:=fun _ => (-1:ℤ)) (f:=x) (fun i _ => hx i)
  rw [sum_const,nsmul_eq_mul] at ht
  have hv : 0 < (I \ J).card := by
    obtain ⟨he,hp⟩ := mem_erase.mp hJ
    exact Finset.card_pos.mpr (sdiff_nonempty.mpr fun h' => he (Subset.antisymm
      (mem_powerset.mp hp) h'))
  exact ((any_range hw (z J)).mul ht).mono (by rw [mul_neg_one]; omega)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma formula (g h : GroupAt ι p (Poly α K)) :
    (g*h*g⁻¹).z = push g.x h.z - (push h.x g.z - g.z) := by
  simp only [mul_z,mul_x,inv_z,push_neg,← push_add]
  rw [show g.x + h.x + -g.x = h.x by abel]
  abel

set_option maxHeartbeats 4000000 in
lemma conjugate (g : GroupAt ι p (Poly α K)) (hh : Wide w (-1) 0 h) (hw : ∀ i, w i ≤ 0) :
    Wide w (-1) 0 (g*h*g⁻¹) := by
  constructor
  · intro i
    rw [mul_x,mul_x,inv_x,show g.x + h.x + -g.x = h.x by abel]
    exact hh.shift i
  intro I
  rw [formula,Pi.sub_apply]
  apply (on_push (fun i => any_range hw (g.x i)) hh.coeff I).sub
  rw [mul_zero,add_zero]
  exact difference hh.shift hw g.z I

set_option maxHeartbeats 4000000 in
lemma bent {u : Poly α K} (hu : Bound w (-1) u) (hh : Wide w (-1) 0 h)
    (hw : ∀ i, w i ≤ 0) (e : Option ι) (t : ℤ) :
    Wide w (-1) 0 (bend h e t u) :=
  (step e (Range.base _ _ hu) 0).mul (conjugate _ hh hw) (by decide)

set_option maxHeartbeats 4000000 in
lemma order_estimate (hh : Wide w (-1) 0 h) (j : Slot ι) :
    Bound w (-ord p j) (project h j) := by
  have he := hh.normal (by decide) j
  cases j <;> simpa only [ord,GroupGrading.measure,Sum.elim_inl,Sum.elim_inr,mul_zero,add_zero,
    one_mul,neg_mul] using he

end
end ConjugateOrder
end

section
namespace AuxiliaryVariable
noncomputable section
open Classical Finset MvPolynomial SignedWeights PairedVariables
open Finsupp (weight)
open scoped Polynomial

variable {α K : Type} [Field K] {w : α → ℤ} {d a : ℤ}
  {P : MvPolynomial (α ⊕ Unit) K}

def plus (w : α → ℤ) (a : ℤ) : α ⊕ Unit → ℤ := Sum.elim w (fun _ => a)
def axis (α K : Type) [Field K] : MvPolynomial (α ⊕ Unit) K := X (Sum.inr ())
def side (K : Type) [Field K] (i : α) : MvPolynomial (α ⊕ Unit) K := X (Sum.inl i)

def splitVar (α K : Type) [Field K] :
    MvPolynomial (α ⊕ Unit) K →+* MvPolynomial α K[X] :=
  (MvPolynomial.map (uniqueAlgEquiv K Unit).toRingEquiv.toRingHom).comp
    (sumAlgEquiv K α Unit).toRingEquiv.toRingHom

def read (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) : K[X] := (splitVar α K P).coeff x

set_option maxHeartbeats 4000000 in
lemma coeff (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) (n : ℕ) :
    (read P x).coeff n = P.coeff (x.sumElim (Finsupp.single () n)) := by
  change ((MvPolynomial.map (uniqueAlgEquiv K Unit).toRingEquiv.toRingHom
    (sumAlgEquiv K α Unit P)).coeff x).coeff n = _
  rw [coeff_map]
  change ((uniqueAlgEquiv K Unit) _).coeff n = _
  rw [coeff_uniqueAlgEquiv,pair_coeff]

set_option maxHeartbeats 4000000 in
lemma read_bound (hP : Bound (plus w a) d P) (x : α →₀ ℕ) {n : ℕ}
    (hn : (read P x).coeff n ≠ 0) : weight w x + n*a ≤ d := by
  rw [coeff] at hn
  have he := hP _ (mem_support_iff.mpr hn)
  rw [Finsupp.weight_apply,Finsupp.sum_sumElim] at he
  change weight w x + weight (fun _ : Unit => a) (Finsupp.single () n) ≤ d at he
  rwa [Finsupp.weight_single,nsmul_eq_mul] at he

set_option maxHeartbeats 4000000 in
lemma degree {D : ℕ} (hP : Bound (plus (fun _ => 0) 1) D P) (x : α →₀ ℕ) :
    (read P x).natDegree ≤ D := by
  by_cases h : read P x = 0
  · simp [h]
  have he := read_bound hP x (show (read P x).coeff (read P x).natDegree ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr h)
  simpa [Finsupp.weight_apply] using he

set_option maxHeartbeats 4000000 in
lemma split_const (c : K) : splitVar α K (C c) = C (Polynomial.C c) := by
  simp [splitVar,uniqueAlgEquiv_apply]

set_option maxHeartbeats 4000000 in
lemma split_axis (α K : Type) [Field K] : splitVar α K (axis α K) = C Polynomial.X := by
  simp [axis,splitVar,uniqueAlgEquiv_apply]

set_option maxHeartbeats 4000000 in
lemma split_side (K : Type) [Field K] (i : α) : splitVar α K (side K i) = X i := by
  simp [side,splitVar]

def atConst (α : Type) (t : K) :=
  (MvPolynomial.map (Polynomial.evalRingHom t)).comp (splitVar α K)

set_option maxHeartbeats 4000000 in
lemma at_coeff (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) (t : K) :
    (atConst α t P).coeff x = (read P x).eval t := by
  rw [atConst,RingHom.comp_apply,coeff_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma at_C (α : Type) (t c : K) : atConst α t (C c) = C c := by
  rw [atConst,RingHom.comp_apply,split_const,map_C]
  simp

set_option maxHeartbeats 4000000 in
lemma at_side (t : K) (i : α) : atConst α t (side K i) = X i := by
  rw [atConst,RingHom.comp_apply,split_side,map_X]

set_option maxHeartbeats 4000000 in
lemma at_axis (α : Type) (t : K) : atConst α t (axis α K) = C t := by
  rw [atConst,RingHom.comp_apply,split_axis,map_C]
  simp

set_option maxHeartbeats 4000000 in
lemma highest (hP : Bound (plus w 1) d P) {x : α →₀ ℕ} (hx : d ≤ weight w x)
    (s t : K) : (atConst α s P).coeff x = (atConst α t P).coeff x := by
  rw [at_coeff,at_coeff]
  have hd : (read P x).natDegree = 0 := by
    by_cases h : read P x = 0
    · simp [h]
    have he := read_bound hP x (show (read P x).coeff (read P x).natDegree ≠ 0 from
      Polynomial.leadingCoeff_ne_zero.mpr h)
    rw [mul_one] at he
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd,Polynomial.eval_C,Polynomial.eval_C]

def shift (α : Type) (t : K) :=
  (aeval (R:=K) (Sum.elim (side K : α → _) (fun _ : Unit => C t + axis α K))).toRingHom

set_option maxHeartbeats 4000000 in
lemma shift_C (α : Type) (s t : K) : shift α t (C s) = C s := aeval_C _ _
set_option maxHeartbeats 4000000 in
lemma shift_side (t : K) (i : α) : shift α t (side K i) = side K i :=
  aeval_X (R:=K) (Sum.elim (side K) (fun _ : Unit => C t + axis α K)) (Sum.inl i)
set_option maxHeartbeats 4000000 in
lemma shift_axis (α : Type) (t : K) : shift α t (axis α K) = C t + axis α K :=
  aeval_X (R:=K) (Sum.elim (side K) (fun _ : Unit => C t + axis α K)) (Sum.inr ())

set_option maxHeartbeats 4000000 in
lemma shift_split (α : Type) (t : K) :
    (splitVar α K).comp (shift α t) =
      (MvPolynomial.map (Polynomial.taylorAlgHom t).toRingHom).comp (splitVar α K) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,RingHom.comp_apply,shift_C,split_const,map_C]
    exact congrArg C (Polynomial.taylor_C _ _).symm
  intro i
  rw [RingHom.comp_apply,RingHom.comp_apply]
  rcases i with j|⟨⟩
  · change splitVar α K (shift α t (side K j)) = MvPolynomial.map _ (splitVar α K (side K j))
    rw [shift_side,split_side,map_X]
  change splitVar α K (shift α t (axis α K)) = MvPolynomial.map _ (splitVar α K (axis α K))
  rw [shift_axis,map_add,split_const,split_axis,map_C,← map_add]
  exact congrArg C ((add_comm ..).trans (Polynomial.taylor_X _).symm)

set_option maxHeartbeats 4000000 in
lemma shift_read (t : K) (P : MvPolynomial (α ⊕ Unit) K) (x : α →₀ ℕ) :
    read (shift α t P) x = Polynomial.taylor t (read P x) := by
  rw [read,← RingHom.comp_apply,shift_split,RingHom.comp_apply,coeff_map]
  rfl

end
end AuxiliaryVariable
end
