import Mathlib
import Conjectures.Erdos.P52.Part034
import Conjectures.Erdos.P52.Part035
import Conjectures.Erdos.P52.Part045

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace LevelRetractions
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits PivotEnergy LevelSplitting
  LevelDiagonal ProbeConversion
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {p s d D q : ℕ} [Fact p.Prime]
  {A B : I → J → K} {E : Slot J s → Scalar I s K}

def hybrid (A : I → J → K) (E : Slot J s → Scalar I s K)
    (k : ℕ) (x : Slot J s) := if x.2.val < k then E x else line A x.1 x.2

structure Stage (p : ℕ) (A : I → J → K) (E : Slot J s → Scalar I s K)
    (D q k : ℕ) where
  L : Scalar I s K →ₗ[K] Scalar J s K
  unit : L 1 = 1
  grade : ∀ {n f}, Layer (wt p) n f → Layer (wt p) n (L f)
  step : ∀ x {n f}, Layer (wt p) n f → wt p x + n ≤ D →
    L (hybrid A E k x * f) = X x * L f
  kill : ∀ i : Slot I s, i.2.val < k → ∀ f, L (X i ^ cap p q i * f) = 0

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma initial (p s D q : ℕ) (hb : Dilation.Split A B) (E : Slot J s → Scalar I s K) :
    Nonempty (Stage p A E D q 0) := by
  let y (i : Slot I s) : Scalar J s K := ∑ j, B i.1 j • X (j,i.2)
  let φ : Scalar I s K →ₐ[K] Scalar J s K := aeval y
  have he (x : Slot J s) : φ (line A x.1 x.2) = X x := by
    simp only [line,φ,map_sum,map_smul,aeval_X,y,Finset.smul_sum,smul_smul]
    rw [sum_comm]
    simp [← Finset.sum_smul,hb x.1,ite_smul]
  refine ⟨⟨φ.toLinearMap,φ.map_one,?_,?_,?_⟩⟩
  · intro n f hf
    apply subst_at hf
    intro i
    exact sum_at fun j _ => smul_at (variable_at K (wt p) (j,i.2)) _
  · intro x n f _ _
    change φ (hybrid A E 0 x * f) = X x * φ f
    rw [hybrid,ite_eq_right (Nat.not_lt_zero _),map_mul,he]
  intro i hi
  exact (Nat.not_lt_zero _ hi).elim

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma next_action (hE : Tri p A E) (h : Fin (s+1)) (R : Dilation.Line A (D/p^h.val) d)
    (x : Slot J s) {n : ℕ} {f : Scalar I s K}
    (hf : Layer (wt p) n f) (hd : wt p x+n ≤ D) :
    process h (corrected A E h) R (hybrid A E (h.val+1) x * f) =
      hybrid A E h.val x * process h (corrected A E h) R f := by
  obtain ⟨j,t⟩ := x
  rcases lt_trichotomy t.val h.val with ht|ht|ht
  · simp only [hybrid,ite_eq_left ht,ite_eq_left (Nat.lt_succ_of_lt ht)]
    exact factor h _ R (before hE j ht) f
  · obtain rfl := Fin.ext ht
    simp only [hybrid,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (lt_irrefl _)]
    exact straighten hE t R j hf hd le_rfl
  simp only [hybrid,ite_eq_right (show ¬t.val < h.val + 1 from by omega),ite_eq_right ht.not_gt]
  exact factor h _ R (misses_form A (fun he => ht.ne (congrArg Fin.val he.symm)) j) f

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma advance (hE : Tri p A E) (h : Fin (s+1)) (S : Stage p A E D q h.val)
    (R : Dilation.Line A (D/p^h.val) (q*p^(s-h.val))) :
    Nonempty (Stage p A E D q (h.val+1)) := by
  let P := process h (corrected A E h) R
  refine ⟨⟨S.L.comp P,?_,?_,?_,?_⟩⟩
  · rw [LinearMap.comp_apply]
    exact (congrArg S.L (LevelSplitting.unit h _ R)).trans S.unit
  · exact fun hf => S.grade (grade _ _ R (correction hE h) hf)
  · intro x n f hf hd
    rw [LinearMap.comp_apply]
    unfold P
    rw [next_action hE h R x hf hd]
    exact S.step x (grade _ _ R (correction hE h) hf) hd
  intro i hi f
  rw [LinearMap.comp_apply]
  unfold P
  obtain ⟨i,t⟩ := i
  change t.val < h.val+1 at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|ht
  · rw [factor _ _ _ (misses_power (Fin.ne_of_val_ne ht.ne) i _)]
    exact S.kill (i,t) ht _
  have he := Fin.ext ht
  subst t
  rw [cap,deleted,map_zero]

set_option maxHeartbeats 4000000 in
theorem build [CharP K p] (hE : Tri p A E) (hb : Dilation.Split A B)
    (ha : ∀ k, Dilation.Fixed A (p^k)) (hb' : ∀ k, Dilation.Fixed B (p^k))
    (R : Dilation.Line A d q) (hd : D / p^s ≤ d) :
    Nonempty (Retract (wt p) (wt p) E D (cap p q)) := by
  have hi (k : ℕ) (hk : k ≤ s+1) : Nonempty (Stage p A E D q k) := by
    induction k with
    | zero => exact initial p s D q hb E
    | succ k ih =>
      obtain ⟨S⟩ := ih (by omega)
      let h : Fin (s+1) := ⟨k,hk⟩
      have hm : D / p^h.val / p^(s-h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)]
        exact hd
      obtain ⟨T⟩ := Dilation.dilate _ (ha _) (hb' _) hb R hm
      exact advance hE h S T
  obtain ⟨S⟩ := hi (s+1) le_rfl
  refine ⟨⟨S.L,S.unit,S.grade,?_,fun i => S.kill i i.2.isLt⟩⟩
  intro x n f hf hn
  simpa only [hybrid,ite_eq_left x.2.isLt] using S.step x hf hn

def reduce (K : Type) [Field K] (a : I → J → ℤ) := fun i j => (a i j : K)

set_option maxHeartbeats 4000000 in
theorem sufficient [CharP K p] {a : I → J → ℤ} (hb : Dilation.Split (reduce K a) B)
    (hb' : ∀ k, Dilation.Fixed B (p^k))
    (R : Dilation.Line (reduce K a) d q) (hd : D / p^s ≤ d) :
    Systems a K s p q D := by
  intro E hp hf
  refine build ⟨hp,hf⟩ hb ?_ hb' R hd
  intro k i j
  change (a i j:K) ^ (p^k) = (a i j:K)
  rw [← iterateFrobenius_def,map_intCast]

end
end LevelRetractions
end

section
namespace SquareLine
noncomputable section
open Classical Finset SignSwitch BooleanOperators BooleanPotential BooleanRecurrence
  MvPolynomial GradedRetraction EncodedTests ExponentDigits ExponentOperators
  LevelRetractions DistributionDegrees
open Finsupp (weight)

variable {I J K : Type} [DecidableEq I] [Fintype I] [Field K]
  {p d q : ℕ} {A : I → J → ℤ}

def thin (x : I →₀ ℕ) := ∀ i, x i ≤ 1
def read (T : Table A K d) (x : I →₀ ℕ) := if thin x then T.w x.support else 0

omit [DecidableEq I] [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma length_eq {x : I →₀ ℕ} (h : thin x) : weight (ones I) x = x.support.card := by
  rw [degree_one,Finsupp.degree_apply]
  have hh : ∑ i ∈ x.support, x i = ∑ _i ∈ x.support, (1:ℕ) := by
    apply sum_congr rfl
    intro i hi
    exact le_antisymm (h i) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  rw [hh]
  simp

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma increment (x : I →₀ ℕ) (i : I) :
    thin (x + Finsupp.single i 1) ↔ thin x ∧ i ∉ x.support := by
  constructor
  · intro h
    refine ⟨fun j => le_trans (Nat.le_add_right _ _) (h j),?_⟩
    specialize h i
    simpa [Finsupp.mem_support_iff] using h
  rintro ⟨hx,hi⟩ j
  by_cases h : j = i
  · subst j
    simp [Finsupp.notMem_support_iff.mp hi]
  simpa [Finsupp.single_eq_of_ne h] using hx j

set_option maxHeartbeats 4000000 in
lemma read_next (T : Table A K d) (x : I →₀ ℕ) (i : I) :
    read T (x + Finsupp.single i 1) =
      if thin x then takeAt i T.w x.support else 0 := by
  have hs : (x + Finsupp.single i 1).support = insert i x.support := by
    ext j
    by_cases he : j = i
    · subst j; simp [Finsupp.mem_support_iff]
    simp [Finsupp.mem_support_iff,Finsupp.single_eq_of_ne he,he]
  rw [read,increment,hs,take_apply]
  by_cases hx : thin x <;> by_cases hi : i ∈ x.support <;> simp [hx,hi]

set_option maxHeartbeats 4000000 in
lemma evaluate (T : Table A K d) (x : I →₀ ℕ) (j : J)
    (h : weight (ones I) x < d) :
    op (read T) (Dilation.form (reduce K A) j * mon K x) = X j * op (read T) (mon K x) := by
  rw [Dilation.form,sum_mul,map_sum,on_mon,read]
  simp_rw [smul_mul_assoc,map_smul,← mon_step,on_mon,read_next]
  by_cases hx : thin x
  · rw [length_eq hx] at h
    simp only [ite_eq_left hx,← T.rule j _ h,down_at]
    apply sum_congr rfl
    intro i _
    simp [reduce,smul_eq_C_mul,zsmul_eq_mul]
  simp [hx]

set_option maxHeartbeats 4000000 in
theorem truncate (T : Table A K d) :
    Nonempty (Dilation.Line (reduce K A) d 2) := by
  refine ⟨⟨op (read T),?_,?_,?_,?_⟩⟩
  · rw [← mon_zero I K,on_mon,read,ite_eq_left (by intro i; simp),Finsupp.support_zero,T.start]
  · intro n f hf
    refine grading ?_ hf
    intro x
    unfold read
    split
    · rename_i hx
      rw [length_eq hx]
      exact T.degree _
    exact GradedRetraction.empty K _ _
  · intro j n f hf hn
    apply extend_layer hf
    intro x hx
    exact evaluate T x j (by rw [hx]; unfold ones at hn; omega)
  intro i f
  rw [monomials f,mul_sum,map_sum]
  apply sum_eq_zero
  intro x _
  have hh : ¬thin (x+Finsupp.single i 2) := by
    intro he
    have hh := he i
    simp at hh
  have hx : X i ^ 2 * mon K x = mon K (x+Finsupp.single i 2) := by
    unfold mon
    rw [monomial_add_single,mul_comm]
  rw [mul_smul_comm,map_smul,hx,on_mon,read,ite_eq_right hh,smul_zero]

set_option maxHeartbeats 4000000 in
theorem square [Fintype J] [Nonempty I] [CharP K p]
    (h : Design A) (hd : 100*d ≤ Fintype.card I) (hp : threshold A d < p) :
    Nonempty (Dilation.Line (reduce K A) d 2) := by
  obtain ⟨T⟩ := BooleanRecurrence.build (K:=K) h hd hp le_rfl
  exact truncate T

end
end SquareLine
end

section
namespace RepeatedRows
noncomputable section
open Classical Finset SignSwitch BooleanPotential
  MvPolynomial GradedRetraction EncodedTests ExponentDigits ExponentOperators
  LevelRetractions DistributionDegrees
open Finsupp (weight)

variable {I J K U : Type} [Fintype I] [Fintype J] [Field K] [Fintype U]
  {p d q : ℕ} {A : I → J → ℤ}

def copies (A : I → J → ℤ) (U : Type) := fun x : I × U => A x.1
def combine (U K : Type) [Fintype U] [Field K] (i : I) : MvPolynomial (I × U) K :=
  ∑ u, X (i,u)
def count (i : I) := fun x : I × U => if x.1 = i then (1:ℕ) else 0

set_option maxHeartbeats 4000000 in
lemma amount (i : I) (x : I × U →₀ ℕ) :
    weight (count i) x = ∑ u, x (i,u) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [count]
  intro a _ ha
  simp [count,ha]

set_option maxHeartbeats 4000000 in
lemma repeats (i : I) {x : I × U →₀ ℕ} (h : Fintype.card U < q)
    (hx : x ∈ (combine U K i ^ q).support) : ∃ j, 2 ≤ x (i,j) := by
  have he : Layer (count i) 1 (combine U K i) := by
    apply sum_at
    intro u _
    simpa [count] using variable_at K (count (U:=U) i) (i,u)
  have hh := pow_at he q x hx
  rw [amount,mul_one] at hh
  by_contra! hn
  have hle := sum_le_sum (s:=univ) (fun j _ => Nat.le_of_lt_succ (hn j))
  rw [hh,sum_const,card_univ,smul_eq_mul,mul_one] at hle
  exact h.not_ge hle

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma kill (R : Dilation.Line (reduce K (copies A U)) d 2)
    (i : I) (h : Fintype.card U < q) (f : MvPolynomial (I × U) K) :
    R.L (combine U K i ^ q * f) = 0 := by
  rw [monomials (combine U K i ^ q),sum_mul,map_sum]
  apply sum_eq_zero
  intro x hx
  obtain ⟨j,hj⟩ := repeats i h hx
  have ha : x - Finsupp.single (i,j) 2 + Finsupp.single (i,j) 2 = x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)
  have he : mon K x = X (i,j)^2 * mon K (x - Finsupp.single (i,j) 2) := by
    conv_lhs => rw [← ha]
    unfold mon
    rw [monomial_add_single,mul_comm]
  rw [smul_mul_assoc,map_smul,he,mul_assoc,R.delete,smul_zero]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
theorem fold (R : Dilation.Line (reduce K (copies A U)) d 2)
    (h : Fintype.card U < q) : Nonempty (Dilation.Line (reduce K A) d q) := by
  let φ : MvPolynomial I K →ₐ[K] MvPolynomial (I × U) K := aeval (combine U K)
  have hp {f : MvPolynomial I K} {n : ℕ} (hf : Layer (ones I) n f) :
      Layer (ones (I × U)) n (φ f) :=
    subst_at hf fun i => sum_at fun j _ => variable_at K _ (i,j)
  have he (j : J) : φ (Dilation.form (reduce K A) j) =
      Dilation.form (reduce K (copies A U)) j := by
    simp only [φ,Dilation.form,map_sum,map_smul,aeval_X,combine,
      Finset.smul_sum,Fintype.sum_prod_type]
    rfl
  refine ⟨⟨R.L.comp φ.toLinearMap,?_,?_,?_,?_⟩⟩
  · change R.L (φ 1) = 1
    rw [map_one,R.unit]
  · exact fun hf => R.grade (hp hf)
  · intro j n f hf hn
    change R.L (φ (Dilation.form (reduce K A) j * f)) = X j * R.L (φ f)
    rw [map_mul,he]
    exact R.act j (hp hf) hn
  intro i f
  change R.L (φ (X i ^ q * f)) = 0
  unfold φ
  rw [map_mul,map_pow,aeval_X]
  exact kill R i h _

def hurdle (A : I → J → ℤ) (q d : ℕ) :=
  threshold (copies A (Fin (q-1))) d

set_option maxHeartbeats 4000000 in
theorem line [Nonempty I] [CharP K p] (h : Design A)
    (hq : 2 ≤ q) (hd : 200 * d ≤ Fintype.card I * q) (hp : hurdle A q d < p) :
    Nonempty (Dilation.Line (reduce K A) d q) := by
  have h' : Design (copies A (Fin (q-1))) := SignSwitch.copies h _
  let _ : NeZero (q-1) := ⟨by omega⟩
  have hr : 100*d ≤ Fintype.card (I × Fin (q-1)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    have ht := Nat.mul_le_mul_left (Fintype.card I) (show q ≤ (q-1)*2 from by omega)
    rw [← mul_assoc] at ht
    omega
  obtain ⟨R⟩ := SquareLine.square (K:=K) h' hr hp
  exact fold R (by rw [Fintype.card_fin]; omega)

end
end RepeatedRows
end

section
namespace SignPolarization
noncomputable section
open Classical Finset SignSwitch LevelRetractions ProbeConversion
  DecodingMatrices ChartTests ChartChannels TaylorProbes JetBounds
  MvPolynomial SignedWeights PivotEnergy WittEvaluation IntegralExpressions
open WittChart (Dim)

variable {I J K F U W X L : Type} [Fintype I] [Fintype J] [Field K] [Field F]
  {p s t q D N c : ℕ} [Fact p.Prime] {A : I → J → ℤ}

def reciprocal (K : Type) [Field K] (A : I → J → ℤ) :=
  fun i j => (A i j : K) / Fintype.card I

omit [Fintype J] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma split [Nonempty I] [CharP K p] (h : Design A) (hp : Fintype.card I < p) :
    Dilation.Split (reduce K A) (reciprocal K A) := by
  have hn : (Fintype.card I:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun hh => hp.not_ge (Nat.le_of_dvd Fintype.card_pos hh)
  intro j k
  have hg := congrArg (fun a : ℤ => (a:K)) (gram h j k)
  simp only [Int.cast_sum,Int.cast_mul,apply_ite Int.cast,Int.cast_natCast,Int.cast_zero] at hg
  simp only [reduce,reciprocal,← mul_div_assoc,← sum_div,hg]
  split
  · exact div_self hn
  exact zero_div _

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma fix [CharP K p] (A : I → J → ℤ) (k : ℕ) :
    Dilation.Fixed (reciprocal K A) (p^k) := by
  intro i j
  unfold reciprocal
  rw [← iterateFrobenius_def,map_div₀,map_intCast,map_natCast]

set_option maxHeartbeats 4000000 in
lemma systems [Nonempty I] [CharP K p] (h : Design A)
    (hq : 2 ≤ q) (ht : 200 * (c*t) ≤ Fintype.card I * q)
    (hp : Fintype.card I < p) (hr : RepeatedRows.hurdle A q (c*t) < p) :
    Systems A K s p q (c*(t*p^s)) := by
  obtain ⟨R⟩ := RepeatedRows.line (K:=K) h hq ht hr
  apply sufficient (split h hp) (fix A) R
  rw [← mul_assoc,Nat.mul_div_cancel _ (pow_pos (Fact.out : Nat.Prime p).pos _)]

variable [Fintype U]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma high_extend [Algebra K F] {f : Scalar J s K} {x : J → ℤ} {b : ℤ}
    (h : High (pointZ p s K x) b f) :
    High (pointZ p s F x) b (MvPolynomial.map (algebraMap K F) f) := by
  have he : shift (pointZ p s F x) (MvPolynomial.map (algebraMap K F) f) =
      MvPolynomial.map (algebraMap K F) (shift (pointZ p s K x) f) := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C a => rw [map_C,shift_C,shift_C,map_C]
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
    | mul_X f j ih =>
      rw [map_mul,map_X,map_mul,ih,map_mul,map_mul,PrimeProjection.shift_base]
  rw [High,he]
  exact Bound.transfer h _

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma cast_response [Algebra K F] (w : U → Scalar J s K) (M : Matrix U W ℤ) (a : W) :
    MvPolynomial.map (algebraMap K F) (response w M a) =
      response (fun u => MvPolynomial.map (algebraMap K F) (w u)) M a := by
  simp [response,map_sum,map_mul,map_intCast]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma ascend (F : Type) [Field F] [Algebra K F]
    {x : X → J → ℤ} {M : X → L → Matrix U W ℤ}
    (h : Certified x M s N D p K) : Certified x M s N D p F := by
  intro t a
  obtain ⟨w,hw,hz,hr⟩ := h t a
  refine ⟨fun u => MvPolynomial.map (algebraMap K F) (w u),fun u =>
    Bound.transfer (hw u) _,?_,?_⟩
  · intro i l k b
    simpa only [map_sub,cast_response] using high_extend (F:=F) (hz i l k b)
  intro l b
  simpa only [map_sub,cast_response,apply_ite (MvPolynomial.map (algebraMap K F)),
    map_one,map_zero] using high_extend (F:=F) (hr l b)

variable {ι : Type} [Fintype ι] [DecidableEq W]

omit [Fintype I] [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma descend [CharP K p] {x : X → I → ℤ} {M : X → L → Matrix U W ℤ}
    (h : CertifiedAt ι p q N K x M) :
    CertifiedAt ι p q N (ZMod p) x M := by
  let _ := ZMod.algebra K p
  have hi : Function.Injective (Algebra.linearMap (ZMod p) K) :=
    (algebraMap (ZMod p) K).injective
  obtain ⟨u,hu⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have ho : u 1 = 1 := by simpa using LinearMap.congr_fun hu 1
  have hone : PrimeProjection.pull u (1 : Scalars I ι K) = 1 := by
    simpa only [map_one,ho] using
      PrimeProjection.pull_C (α:=SlotCounts.Slot I (Dim ι)) u 1
  intro t a
  obtain ⟨w,hw,hz,hr⟩ := h t a
  refine ⟨fun i => PrimeProjection.pull u (w i),fun i j =>
    PrimeProjection.weight u (hw i j),?_,?_⟩
  · intro i l k b
    simpa only [map_sub,PrimeProjection.pull_response] using
      PrimeProjection.pull_high u (hz i l k b)
  intro l b
  simpa only [map_sub,PrimeProjection.pull_response,apply_ite (PrimeProjection.pull u),
    hone,map_zero] using PrimeProjection.pull_high u (hr l b)

set_option maxHeartbeats 4000000 in
theorem polarize [Nonempty I] [Infinite K] [CharP K p] (ι : Type) [Fintype ι]
    (h : Design A) (hq : 2 ≤ q) (ht : 200 * (c*t) ≤ Fintype.card I * q)
    (hp : Fintype.card I < p) (hr : RepeatedRows.hurdle A q (c*t) < p)
    (hD : c*t < p) {x : X → J → ℤ} {M : X → L → Matrix U W ℤ}
    (hw : Certified x M (Dim ι) (t*p^Dim ι) (c*(t*p^Dim ι)) p K) :
    CertifiedAt ι p ((Dim ι+1)*q) (t*p^Dim ι) (ZMod p) (code A ∘ x) M := by
  have hd : c*(t*p^Dim ι) < p^(Dim ι+1) := by
    rw [← mul_assoc,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hD (pow_pos (Fact.out : Nat.Prime p).pos _)
  exact descend (convert_certificate ι hd (systems h hq ht hp hr)
    (ascend (AlgebraicClosure K) hw))

end
end SignPolarization
end

section
namespace IntegralArrays
noncomputable section
open Classical Finset

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U]
  {a b : ℕ} {A C : Matrix I I ℤ}

def Height (a : ℕ) (A : Matrix I I ℤ) :=
  ∀ i, ∑ j, (A i j).natAbs ≤ 2^a

structure Good (a : ℕ) (A : Matrix I I ℤ) : Prop where
  height : Height a A
  det : A.det ≠ 0

set_option maxHeartbeats 4000000 in
lemma entry_bound (h : Good a A) (i j : I) : (A i j).natAbs ≤ 2^a :=
  (single_le_sum (f:=fun k => (A i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (h.height i)

set_option maxHeartbeats 4000000 in
lemma up (h : Good a A) (h' : a ≤ b) : Good b A :=
  ⟨fun i => (h.height i).trans (Nat.pow_le_pow_right (by decide) h'),h.det⟩

set_option maxHeartbeats 4000000 in
lemma join (ha : Good a A) (hc : Good b C) : Good (a+b) (A*C) := by
  refine ⟨?_,by rw [Matrix.det_mul]; exact mul_ne_zero ha.det hc.det⟩
  intro i
  calc
    _ ≤ ∑ j, ∑ k, (A i k).natAbs * (C k j).natAbs := by
      apply sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans_eq ?_
      simp only [Int.natAbs_mul]
    _ ≤ (∑ k, (A i k).natAbs) * 2^b := by
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun k _ => by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (hc.height k)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (ha.height i)

set_option maxHeartbeats 4000000 in
lemma labels (ha : Good a A) (e : J ≃ I) :
    Good a (A.submatrix e e) := by
  refine ⟨?_,by rw [Matrix.det_submatrix_equiv_self]; exact ha.det⟩
  intro i
  exact (e.sum_comp (fun j => (A (e i) j).natAbs)).le.trans (ha.height _)

set_option maxHeartbeats 4000000 in
lemma blocks (M : J → Matrix I I ℤ) (h : ∀ j, Good a (M j)) :
    Good a (Matrix.blockDiagonal M) := by
  constructor
  · rintro ⟨i,j⟩
    rw [Fintype.sum_prod_type]
    simpa [Matrix.blockDiagonal_apply,apply_ite Int.natAbs] using (h j).height i
  rw [Matrix.det_blockDiagonal]
  exact prod_ne_zero_iff.mpr fun j _ => (h j).det

def perm (σ : Equiv.Perm I) : Matrix I I ℤ := (1 : Matrix I I ℤ).submatrix σ id

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma perm_apply (σ : Equiv.Perm I) (i j : I) :
    perm σ i j = if σ i = j then 1 else 0 := Matrix.one_apply

set_option maxHeartbeats 4000000 in
lemma reorder (σ : Equiv.Perm I) : Good 0 (perm σ) := by
  constructor
  · intro i
    simp [perm_apply,apply_ite Int.natAbs]
  rw [perm,Matrix.det_permute,Matrix.det_one,mul_one]
  simp

end
end IntegralArrays
end

section
namespace ArrayCosts
noncomputable section
open Classical Finset Module ArrayActions IntegralArrays

variable {I J U V W B K : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup B] [Module K B]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
set_option maxHeartbeats 4000000 in
lemma components [FiniteDimensional K B] (f : B →ₗ[K] V) (p : I → V →ₗ[K] W)
    (hp : ∀ x y, (∀ i, p i x = p i y) → x = y) :
    finrank K (LinearMap.range f) ≤
      ∑ i, finrank K (LinearMap.range ((p i).comp f)) := by
  let T : LinearMap.range f →ₗ[K] (∀ i, LinearMap.range ((p i).comp f)) :=
    LinearMap.pi fun i => ((p i).comp (LinearMap.range f).subtype).codRestrict _ (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)
  have hi : Function.Injective T := by
    intro x y he
    apply Subtype.ext
    apply hp
    exact fun i => congrArg Subtype.val (congrFun he i)
  rw [← finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective hi

def column (j : J) : (I × J → V) →ₗ[K] (I → V) where
  toFun f i := f (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
set_option maxHeartbeats 4000000 in
lemma lift_column (A : J → Matrix I I ℤ) (x : I × J → V) (j : J) :
    column (K:=K) j (lift K V (Matrix.blockDiagonal A) x) =
      lift K V (A j) (column (K:=K) j x) := by
  funext i
  change lift K V (Matrix.blockDiagonal A) x (i,j) = _
  rw [lift_eval,Fintype.sum_prod_type,lift_eval]
  simp [Matrix.blockDiagonal_apply,column,ite_smul]

omit [DecidableEq I] in
set_option maxHeartbeats 4000000 in
lemma block_sum [FiniteDimensional K B] (A : J → Matrix I I ℤ)
    (s t : I × J → B →ₗ[K] V) :
    cost (Matrix.blockDiagonal A) s t ≤
      ∑ j, cost (A j) (fun i => s (i,j)) (fun i => t (i,j)) := by
  refine (components (error (Matrix.blockDiagonal A) s t) (fun j : J => column (I:=I) (V:=V) (K:=K) j) ?_).trans ?_
  · intro x y h
    funext z
    exact congrFun (h z.2) z.1
  apply sum_le_sum
  intro j _
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨column (K:=K) j x,?_⟩
  rw [LinearMap.comp_apply,error,error,LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
  simp only [LinearMap.comp_apply,lift_column]
  have hd : ∀ (y : I × J → B), column (K:=K) j (diag t y) =
      diag (fun i => t (i,j)) (column (K:=K) j y) := fun _ => rfl
  rw [hd,lift_column]
  rfl

set_option maxHeartbeats 4000000 in
lemma perm_action (σ : Equiv.Perm I) (x : I → V) (i : I) :
    lift K V (perm σ) x i = x (σ i) := by
  simp [lift_eval,perm_apply,ite_smul]

set_option maxHeartbeats 4000000 in
lemma perm_cost [FiniteDimensional K B] (σ : Equiv.Perm I) (s t : I → B →ₗ[K] V)
    (D : Finset I) (h : ∀ i, i ∉ D → s (σ i) = t i) :
    cost (perm σ) s t ≤ D.card * finrank K B := by
  refine (components (error (perm σ) s t)
    (fun i : I => LinearMap.proj i) (fun _ _ he => funext he)).trans ?_
  have hsum : (∑ i : I, if i ∈ D then finrank K B else 0) = D.card * finrank K B := by
    rw [← sum_filter]
    simp
  rw [← hsum]
  apply sum_le_sum
  intro i _
  have he : (LinearMap.proj i).comp (error (perm σ) s t) =
      (s (σ i)-t i).comp (LinearMap.proj (σ i)) := by
    ext x
    simp only [error,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.proj_apply,
      Pi.sub_apply,diag_eval,perm_action]
  rw [he]
  split
  · exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (LinearMap.finrank_range_le _)
  · rename_i hn
    simp [h i hn]

def changeIndex (K V : Type) [Field K] [AddCommGroup V] [Module K V] (e : J ≃ I) :
    (I → V) →ₗ[K] (J → V) where
  toFun f := f ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 4000000 in
lemma lift_relabel (e : J ≃ I) (A : Matrix I I ℤ) (x : J → V) :
    lift K V (A.submatrix e e) x =
      changeIndex K V e (lift K V A (changeIndex K V e.symm x)) := by
  funext j
  simpa [lift_eval,changeIndex] using
    (e.sum_comp (fun i => (A (e j) i:K) • x (e.symm i)))

omit [DecidableEq I] [DecidableEq J] in
set_option maxHeartbeats 4000000 in
lemma relabel_cost [FiniteDimensional K B] (e : J ≃ I) (A : Matrix I I ℤ)
    (s t : I → B →ₗ[K] V) :
    cost (A.submatrix e e) (s ∘ e) (t ∘ e) ≤ cost A s t := by
  have he : error (A.submatrix e e) (s ∘ e) (t ∘ e) =
      ((changeIndex K V e).comp (error A s t)).comp (changeIndex K B e.symm) := by
    apply LinearMap.ext
    intro x
    simp only [error,LinearMap.comp_apply,LinearMap.sub_apply,lift_relabel,map_sub]
    have h : changeIndex K V e.symm (diag (s ∘ e) x) =
        diag s (changeIndex K B e.symm x) := by
      funext i
      simp [changeIndex,ArrayActions.diag]
    rw [h]
    rfl
  unfold cost
  rw [he]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end
end ArrayCosts
end

section
namespace SectionRoutes
noncomputable section
open Classical Finset SubsetShift ArrayActions ArrayCosts SmoothSections IntegralArrays

structure Budget where
  q : ℕ
  c : ℕ
  C : ℕ
  qpos : 0 < q
  cpos : 0 < c

variable {ι I J K B V : Type} [DecidableEq ι] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Field K] [Fintype B]
  {P : Budget} {x y u : I → G ι ℤ} {a a' l l' : ℕ}

def pre (F : G ι ℤ → (B → K) →ₗ[K] (V → K)) (g : G ι ℤ) (x : I → G ι ℤ) :=
  fun i => F (g * x i)

def Serves (P : Budget) (x y : I → G ι ℤ) (l : ℕ) (A : Matrix I I ℤ) : Prop :=
  ∀ {K B V : Type} [Field K] [Fintype B] (F : G ι ℤ → (B → K) →ₗ[K] (V → K)),
    Smooth P.q P.c P.C F → ∀ g : G ι ℤ,
    cost A (pre F g x) (pre F g y) * P.q ≤ l * (Fintype.card I * Fintype.card B)

def Route (P : Budget) (x y : I → G ι ℤ) (a l : ℕ) : Prop :=
  ∃ A : Matrix I I ℤ, Good a A ∧ Serves P x y l A

def Both (P : Budget) (x y : I → G ι ℤ) (a l : ℕ) : Prop :=
  Route P x y a l ∧ Route P y x a l

set_option maxHeartbeats 4000000 in
lemma widen (h : Route P x y a l) (h1 : a ≤ a') (h2 : l ≤ l') : Route P x y a' l' := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,up hA h1, fun F hF g => (he F hF g).trans (Nat.mul_le_mul_right _ h2)⟩

set_option maxHeartbeats 4000000 in
lemma concatenate (h : Route P x y a l) (h' : Route P y u a' l') :
    Route P x u (a+a') (l+l') := by
  obtain ⟨A,hA,he⟩ := h
  obtain ⟨D,hD,hd⟩ := h'
  refine ⟨D*A,by rw [add_comm]; exact join hD hA,?_⟩
  intro K B V _ _ F hF g
  refine (Nat.mul_le_mul_right P.q (chain D A _ (pre F g y) _)).trans ?_
  rw [add_mul,add_mul]
  exact Nat.add_le_add (he F hF g) (hd F hF g)

set_option maxHeartbeats 4000000 in
lemma reindex (h : Route P x y a l) (e : J ≃ I) :
    Route P (x ∘ e) (y ∘ e) a l := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨A.submatrix e e,labels hA e,?_⟩
  intro K B V _ _ F hF g
  rw [Fintype.card_congr e]
  exact (Nat.mul_le_mul_right P.q (relabel_cost e A (pre F g x) (pre F g y))).trans (he F hF g)

set_option maxHeartbeats 4000000 in
lemma translate (h : Route P x y a l) (t : G ι ℤ) :
    Route P (fun i => t * x i) (fun i => t * y i) a l := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨A,hA,?_⟩
  intro K B V _ _ F hF g
  have ha (w : I → G ι ℤ) : pre F g (fun i => t * w i) = pre F (g*t) w := by
    funext i
    simp only [pre,mul_assoc]
  rw [ha,ha]
  exact he F hF (g*t)

set_option maxHeartbeats 4000000 in
lemma direct_sum {s t : I × J → G ι ℤ} (h : ∀ j,
    Route P (fun i => s (i,j)) (fun i => t (i,j)) a l) :
    Route P s t a l := by
  choose A hA he using h
  refine ⟨Matrix.blockDiagonal A,blocks A hA,?_⟩
  intro K B V _ _ F hF g
  refine (Nat.mul_le_mul_right P.q (block_sum A _ _)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun j _ => he j F hF g)).trans_eq ?_
  rw [sum_const,card_univ,smul_eq_mul,Fintype.card_prod]
  ring

set_option maxHeartbeats 4000000 in
lemma swap (σ : Equiv.Perm I) (D : Finset I) (h : D.card * P.q ≤ l * Fintype.card I)
    (he : ∀ i, i ∉ D → x (σ i) = y i) : Route P x y 0 l := by
  refine ⟨perm σ,reorder σ,?_⟩
  intro K B V _ _ F _ g
  refine (Nat.mul_le_mul_right P.q (perm_cost σ _ _ D ?_)).trans ?_
  · intro i hi
    simp only [pre,he i hi]
  rw [Module.finrank_fintype_fun_eq_card,mul_right_comm,← mul_assoc l]
  exact Nat.mul_le_mul_right _ h

set_option maxHeartbeats 4000000 in
lemma pairing (σ : Equiv.Perm I) (D : Finset I) (h : D.card * P.q ≤ l * Fintype.card I)
    (he : ∀ i, i ∉ D → x (σ i) = y i) : Both P x y 0 l := by
  refine ⟨swap σ D h he,swap σ.symm (D.map σ.toEmbedding) (by rw [card_map]; exact h) ?_⟩
  intro i hi
  simpa only [Equiv.apply_symm_apply] using (he _ (mt mem_map_equiv.mpr hi)).symm

set_option maxHeartbeats 4000000 in
lemma identity (P : Budget) (x : I → G ι ℤ) : Both P x x 0 0 :=
  pairing (Equiv.refl _) ∅ (by simp) (fun _ _ => rfl)

set_option maxHeartbeats 4000000 in
lemma glue (h : Both P x y a l) (h' : Both P y u a' l') :
    Both P x u (a+a') (l+l') :=
  ⟨concatenate h.1 h'.1,by rw [add_comm a,add_comm l]; exact concatenate h'.2 h.2⟩

set_option maxHeartbeats 4000000 in
lemma relabel (h : Both P x y a l) (e : J ≃ I) :
    Both P (x ∘ e) (y ∘ e) a l :=
  ⟨reindex h.1 e,reindex h.2 e⟩

set_option maxHeartbeats 4000000 in
lemma stack {s t : I × J → G ι ℤ} (h : ∀ j,
    Both P (fun i => s (i,j)) (fun i => t (i,j)) a l) :
    Both P s t a l :=
  ⟨direct_sum (fun j => (h j).1),direct_sum (fun j => (h j).2)⟩

set_option maxHeartbeats 4000000 in
lemma repeat_left (h : Both P x y a l) (J : Type) [Fintype J] [DecidableEq J] :
    Both P (fun i : I × J => x i.1) (fun i => y i.1) a l := stack (fun _ => h)

set_option maxHeartbeats 4000000 in
lemma iterate {n : ℕ} (s : ℕ → I → G ι ℤ) (h : ∀ j < n, Both P (s j) (s (j+1)) a l) :
    Both P (s 0) (s n) (n*a) (n*l) := by
  induction n with
  | zero => simpa using identity P (s 0)
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact glue (ih (fun j hj => h _ (Nat.lt_succ_of_lt hj))) (h n (Nat.lt_succ_self _))

end
end SectionRoutes
end

section
namespace SubsetWords
noncomputable section
open Classical Finset SubsetShift

variable {ι : Type} [DecidableEq ι] {L a b c n : ℕ} {g h : G ι ℤ}
abbrev Letter (ι : Type) := Option ι × ℤ

def act (x : Letter ι) : G ι ℤ := move x.1 x.2

def Word (L n : ℕ) (g : G ι ℤ) :=
  ∃ l : List (Letter ι), l.length ≤ n ∧ (∀ x ∈ l, x.2.natAbs ≤ L) ∧ (l.map act).prod = g

set_option maxHeartbeats 4000000 in
lemma empty : Word L n (1 : G ι ℤ) := ⟨[],by simp⟩
set_option maxHeartbeats 4000000 in
lemma single (i : Option ι) {r : ℤ} (hr : r.natAbs ≤ L) : Word L 1 (move i r) :=
  ⟨[(i,r)],by simp [act,hr]⟩

set_option maxHeartbeats 4000000 in
lemma enlarge (hw : Word L a g) (ha : a ≤ b) : Word L b g := by
  obtain ⟨l,hl,hb,hg⟩ := hw
  exact ⟨l,hl.trans ha,hb,hg⟩

set_option maxHeartbeats 4000000 in
lemma join (hw : Word L a g) (hv : Word L b h) : Word L (a+b) (g*h) := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  obtain ⟨m,hm,hc,rfl⟩ := hv
  refine ⟨l++m,by simp;omega,fun x hx => (List.mem_append.mp hx).elim (hb x) (hc x),?_⟩
  simp

def flipLetter (x : Letter ι) : Letter ι := (x.1,-x.2)

set_option maxHeartbeats 4000000 in
lemma reverse (hw : Word L a g) : Word L a g⁻¹ := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  refine ⟨l.reverse.map flipLetter,by simpa,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simpa [flipLetter] using hb y (List.mem_reverse.mp hy)
  clear hl hb
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.reverse_cons,List.map_append,List.map_append,List.prod_append,ih]
    simp [act,flipLetter,move_inv]

noncomputable def cost : ℕ → ℕ
  | 0 => 1
  | k+1 => 4*cost k+4

set_option maxHeartbeats 4000000 in
lemma cost_next (n : ℕ) : cost (n+1) = 4*cost n+4 := rfl

set_option maxHeartbeats 4000000 in
lemma cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cost_next]
  omega

set_option maxHeartbeats 4000000 in
lemma times (i : ι) (I : Finset ι) (hi : i ∉ I)
    {u t : ℤ} (hw : Word L n (tr (unit I u))) (ht : t.natAbs ≤ L) :
    Word L (2*n+2) (tr (unit (insert i I) (u*t))) := by
  have hm := single (some i) ht
  rw [← bracket i I hi]
  exact enlarge (join (join (join hm hw) (reverse hm)) (reverse hw)) (by omega)

set_option maxHeartbeats 4000000 in
lemma unit_sum (I : Finset ι) (u t : ℤ) :
    tr (unit I u) * tr (unit I t) = tr (unit I (u+t)) := by
  rw [tr_add]
  congr 1
  funext J
  by_cases h : J = I <;> simp [unit,h]

set_option maxHeartbeats 4000000 in
lemma digit (hL : 0 < L) (I : Finset ι) (x : ℕ) (hx : x < L^(I.card+1)) :
    Word L (cost I.card) (tr (unit I (x:ℤ))) := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    change Word L 1 (move (ι:=ι) none (x:ℤ))
    apply single
    simpa using (show x ≤ L from (by simpa using hx : x < L).le)
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hx ⊢
    have hr := Nat.mod_lt x hL
    have hq : x / L < L^(I.card+1) := by
      rw [Nat.div_lt_iff_lt_mul hL]
      simpa [pow_succ] using hx
    have hl : L ≤ L^(I.card+1) := Nat.le_self_pow (by omega) _
    have hw := times i I hi (ih (x % L) (hr.trans_le hl)) (t:=1) (by simp;omega)
    have hv := times i I hi (ih (x / L) hq) (t:=L) (by simp)
    have he := join hw hv
    rw [unit_sum,mul_one,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div'] at he
    exact enlarge he (by rw [cost_next];omega)

set_option maxHeartbeats 4000000 in
lemma sum_point {A B : Type} (s : Finset A) (f : A → B → ℤ) (j : B) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [sum_insert h,ih]

set_option maxHeartbeats 4000000 in
lemma all_tr (z : Coef ι ℤ) (S : Finset (Finset ι))
    (hw : ∀ I ∈ S, Word L n (tr (unit I (z I)))) :
    Word L (S.card*n) (tr (∑ I ∈ S, unit I (z I))) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : tr (ι:=ι) (0 : Coef ι ℤ) = 1 := rfl
    rw [sum_empty,h]
    exact empty
  | @insert I S h ih =>
    rw [sum_insert h,← tr_add,card_insert_of_notMem h,add_mul,one_mul,add_comm]
    exact join (hw _ (mem_insert_self ..)) (ih fun J hJ => hw J (mem_insert_of_mem hJ))

set_option maxHeartbeats 4000000 in
lemma all_lin (x : ι → ℤ) (S : Finset ι)
    (hw : ∀ i ∈ S, (x i).natAbs ≤ L) :
    Word L S.card (lin (∑ i ∈ S, unitX i (x i))) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : lin (ι:=ι) (0 : ι → ℤ) = 1 := rfl
    rw [sum_empty,h]
    exact empty
  | @insert i S h ih =>
    rw [sum_insert h,← lin_add,card_insert_of_notMem h,add_comm]
    exact join (single (some i) (hw _ (mem_insert_self ..)))
      (ih fun j hj => hw j (mem_insert_of_mem hj))

def length (ι : Type) [Fintype ι] :=
  Fintype.card (Finset ι) * cost (Fintype.card ι) + Fintype.card ι

set_option maxHeartbeats 4000000 in
theorem reach [Fintype ι] (hL : 0 < L) (g : G ι ℤ)
    (hx : ∀ i, (g.x i).natAbs ≤ L)
    (hz : ∀ I, 0 ≤ g.z I ∧ (g.z I).toNat < L^(I.card+1)) :
    Word L (length ι) g := by
  have tx := all_lin g.x univ (fun j _ => hx j)
  have tz := all_tr g.z univ (n:=cost (Fintype.card ι)) (L:=L) (by
    intro I _
    have hw := digit hL I (g.z I).toNat (hz I).2
    rw [Int.toNat_of_nonneg (hz I).1] at hw
    exact enlarge hw (cost_mono (card_le_univ _)))
  rw [show (∑ i, unitX i (g.x i)) = g.x by
    funext i
    simp [sum_point,unitX]] at tx
  rw [show (∑ I, unit I (g.z I)) = g.z by
    funext I
    simp [sum_point,unit]] at tz
  simpa [length,tr_lin] using join tz tx

set_option maxHeartbeats 4000000 in
theorem steps (hw : Word L n g) : ∃ F : ℕ → G ι ℤ, F 0 = 1 ∧ F n = g ∧
    ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ L ∧ F (k+1) = F k * move i t := by
  obtain ⟨l,hl,hb,rfl⟩ := hw
  refine ⟨fun k => ((l.map act).take k).prod,by simp,?_,?_⟩
  · dsimp only
    rw [List.take_of_length_le (by simpa)]
  intro k
  by_cases h : k < l.length
  · refine ⟨l[k].1,l[k].2,hb _ (List.getElem_mem _),?_⟩
    simp [List.prod_take_succ _ _ (by simpa : k < (l.map act).length), act]
  · refine ⟨none,0,by simp,?_⟩
    have he : (l.map act).length ≤ k := by simpa using le_of_not_gt h
    dsimp only
    rw [List.take_of_length_le he,List.take_of_length_le (he.trans (Nat.le_succ k))]
    simp

end
end SubsetWords
end

section
namespace SubsetBounds
noncomputable section
open Classical Finset SubsetShift SubsetWords

variable {ι : Type} [DecidableEq ι] {L M n : ℕ} {g h : G ι ℤ}

structure Near (M L : ℕ) (g : G ι ℤ) : Prop where
  x : ∀ i, (g.x i).natAbs ≤ M
  z : ∀ I, (g.z I).natAbs ≤ M * L^I.card

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma larger {M' L' : ℕ} (hg : Near M L g) (hm : M ≤ M') (hl : L ≤ L') :
    Near M' L' g :=
  ⟨fun i => (hg.x i).trans hm,
    fun I => (hg.z I).trans (Nat.mul_le_mul hm (Nat.pow_le_pow_left hl _))⟩

set_option maxHeartbeats 4000000 in
lemma letter (i : Option ι) {t : ℤ} (ht : t.natAbs ≤ M) : Near M L (move i t) := by
  cases i with
  | none =>
    constructor
    · simp [move,tr]
    · intro I
      by_cases h : I = ∅
      · simpa [move,tr,unit,h]
      simp [move,tr,unit,h]
  | some i =>
    constructor
    · intro j
      by_cases h : j = i
      · simpa [move,lin,unitX,h]
      simp [move,lin,unitX,h]
    · simp [move,lin]

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma factor {x : ι → ℤ} (hx : ∀ i, (x i).natAbs ≤ L) (I : Finset ι) :
    (∏ i ∈ I, x i).natAbs ≤ L^I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi,Int.natAbs_mul,card_insert_of_notMem hi,pow_succ']
    exact Nat.mul_le_mul (hx _) ih

set_option maxHeartbeats 4000000 in
lemma right (hg : Near L L g) (hh : Near M L h) (I : Finset ι) :
    (push g.x h.z I).natAbs ≤ 2^I.card * M * L^I.card := by
  unfold push
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [mul_assoc,← card_powerset]
  refine (sum_le_card_nsmul _ _ (M * L^I.card) ?_).trans (by simp)
  intro J hJ
  rw [Int.natAbs_mul]
  refine (Nat.mul_le_mul (hh.z J) (factor hg.x (I \ J))).trans ?_
  rw [mul_assoc,← pow_add,add_comm,card_sdiff_add_card_eq_card (mem_powerset.mp hJ)]

set_option maxHeartbeats 4000000 in
lemma left (hg : Near L L g) (hh : Near M L h) (hm : M ≤ L) (I : Finset ι) :
    (push h.x g.z I - g.z I).natAbs ≤ 2^I.card * M * L^I.card := by
  have he : push h.x g.z I - g.z I =
      ∑ J ∈ I.powerset.erase I, g.z J * ∏ i ∈ I \ J, h.x i := by
    rw [sum_erase_eq_sub (mem_powerset.mpr (Subset.refl I))]
    simp [push]
  rw [he]
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (M*L^I.card) ?_).trans ?_)
  · intro J hJ
    obtain ⟨hne,hJ⟩ := mem_erase.mp hJ
    have hj := mem_powerset.mp hJ
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr
      (show ¬ I ⊆ J from fun h => hne (Subset.antisymm hj h))
    have ec : ((I \ J).erase a).card + 1 + J.card = I.card := by
      rw [card_erase_add_one ha,card_sdiff_add_card_eq_card hj]
    rw [← mul_prod_erase _ _ ha,Int.natAbs_mul,Int.natAbs_mul]
    refine (Nat.mul_le_mul (hg.z J) (Nat.mul_le_mul (hh.x a)
      (factor (larger hh hm le_rfl).x _))).trans ?_
    rw [← ec,pow_add,pow_succ]
    exact le_of_eq (by ring)
  · have he' : #(I.powerset.erase I) ≤ 2^I.card := by simp
    rw [mul_assoc]
    simpa using Nat.mul_le_mul_right (M*L^I.card) he'

set_option maxHeartbeats 4000000 in
lemma next {k : ℕ} (hg : Near (k*L) (k*L) g)
    (i : Option ι) {t : ℤ} (ht : t.natAbs ≤ L) :
    Near ((k+1)*L) ((k+1)*L) (g * move i t) := by
  rw [add_mul,one_mul]
  have up : k*L ≤ k*L+L := Nat.le_add_right _ _
  constructor
  · intro j
    rw [mul_x,Pi.add_apply]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hg.x j) ((letter (L:=L) i ht).x j))
  intro I
  cases i with
  | some i =>
    simpa [mul_z,move,lin] using (larger hg up up).z I
  | none =>
    rw [mul_z,Pi.add_apply]
    have hp : push g.x (move (none : Option ι) t).z I = t * ∏ j ∈ I, g.x j := by
      simp [move,tr]
    rw [hp]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul]
    refine (Nat.add_le_add (hg.z I) (Nat.mul_le_mul ht (factor hg.x I))).trans ?_
    rw [← add_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)

set_option maxHeartbeats 4000000 in
lemma path_bound {F : ℕ → G ι ℤ} (h0 : F 0 = 1)
    (h : ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ L ∧ F (k+1) = F k * move i t) :
    ∀ k, Near (k*L) (k*L) (F k) := by
  intro k
  induction k with
  | zero => rw [h0]; constructor <;> simp
  | succ k ih =>
    obtain ⟨i,t,ht,e⟩ := h k
    rw [e]
    exact next ih i ht

def loss (ι : Type) [Fintype ι] := 2^(Fintype.card ι)+2^(Fintype.card ι)
variable [Fintype ι]
set_option maxHeartbeats 4000000 in
lemma one_le_loss (ι : Type) [Fintype ι] : 1 ≤ loss ι :=
    (Nat.one_le_pow _ _ (by decide)).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 4000000 in
lemma conjugate (hg : Near L L g) (hh : Near M L h) (hm : M ≤ L) :
    Near (loss ι * M) L (g*h*g⁻¹) := by
  let k := g*h*g⁻¹
  have he : k*g = g*h := by simp [k]
  have hx : k.x = h.x := by simp [k,add_comm g.x h.x]
  constructor
  · intro i
    change (k.x i).natAbs ≤ _
    rw [hx]
    exact (hh.x _).trans (Nat.le_mul_of_pos_left _ (one_le_loss ι))
  intro I
  have hz := congrArg (fun f : G ι ℤ => f.z I) he
  simp only [mul_z,Pi.add_apply,hx] at hz
  change (k.z I).natAbs ≤ _
  rw [show k.z I = push g.x h.z I - (push h.x g.z I - g.z I) by omega]
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (right hg hh I)
    (left hg hh hm I)).trans ?_)
  rw [← add_mul,← add_mul]
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_univ I)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add hc hc))

end
end SubsetBounds
end

section
namespace IntegerMasks
noncomputable section
open Classical Finset

variable {α : Type} [Fintype α] [DecidableEq α] {d e : α → ℕ}
def edge (n : ℕ) := Ico (0:ℤ) (n:ℤ)
def box (d : α → ℕ) := Fintype.piFinset fun i => edge (d i)

set_option maxHeartbeats 4000000 in
lemma mem {x : α → ℤ} : x ∈ box d ↔ ∀ i, 0 ≤ x i ∧ x i < (d i:ℤ) := by
  simp [box,Fintype.mem_piFinset,edge]

set_option maxHeartbeats 4000000 in
lemma size : #(box d) = ∏ i, d i := by
  simp [box,Fintype.card_piFinset,edge,Int.card_Ico]

def slab (d : α → ℕ) (i : α) (s : Finset ℤ) :=
  Fintype.piFinset (Function.update (fun j => edge (d j)) i s)

set_option maxHeartbeats 4000000 in
lemma slab_mem {x : α → ℤ} (hx : x ∈ box d) (i : α) {s : Finset ℤ} (h : x i ∈ s) :
    x ∈ slab d i s := by
  rw [slab,Fintype.mem_piFinset]
  rw [box,Fintype.mem_piFinset] at hx
  intro j
  by_cases e : j = i
  · subst j; simpa
  · rw [Function.update_of_ne e]; exact hx _

set_option maxHeartbeats 4000000 in
lemma slab_size (i : α) (s : Finset ℤ) :
    #(slab d i s) = #s * ∏ j ∈ univ.erase i, d j := by
  rw [slab,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp [edge,Int.card_Ico]

def strip (d e : α → ℕ) (i : α) :=
  slab d i (edge (e i)) ∪ slab d i (Ico ((d i:ℤ) - e i) (d i:ℤ))

def margin (d e : α → ℕ) := univ.biUnion (strip d e)

set_option maxHeartbeats 4000000 in
lemma interior {x y : α → ℤ} (hx : x ∈ box d) (ho : x ∉ margin d e)
    (hb : ∀ i, (y i-x i).natAbs ≤ e i) : y ∈ box d := by
  rw [mem]
  intro i
  have he : x ∉ strip d e i := fun h => ho (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have h1 : x i ∉ edge (e i) := fun h => he (mem_union.mpr (Or.inl (slab_mem hx i h)))
  have h2 : x i ∉ Ico ((d i:ℤ) - e i) (d i:ℤ) :=
    fun h => he (mem_union.mpr (Or.inr (slab_mem hx i h)))
  rw [edge,mem_Ico] at h1
  rw [mem_Ico] at h2
  have h3 := mem.mp hx i
  have h4 := hb i
  omega

set_option maxHeartbeats 4000000 in
lemma margin_size {a b : ℕ} (hb : ∀ i, e i * b ≤ a * d i) :
    #(margin d e) * b ≤ Fintype.card α * (2 * a * #(box d)) := by
  refine (Nat.mul_le_mul_right b card_biUnion_le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ (2*a * #(box d)) (fun i _ => ?_)).trans (by simp)
  refine (Nat.mul_le_mul_right b (card_union_le _ _)).trans ?_
  rw [slab_size,slab_size,size,edge,Int.card_Ico,Int.card_Ico]
  simp only [sub_zero,sub_sub_cancel,Int.toNat_natCast]
  rw [← mul_prod_erase _ d (mem_univ i)]
  generalize (∏ j ∈ univ.erase i, d j) = t
  nlinarith [Nat.mul_le_mul_right t (hb i)]

set_option maxHeartbeats 4000000 in
lemma extend {δ : Type} [Fintype δ] (ok : δ → Prop) (f : Subtype ok → δ)
    (hi : Function.Injective f) : ∃ σ : Equiv.Perm δ, ∀ a ha, σ a = f ⟨a,ha⟩ := by
  let eq : Subtype ok ≃ {x // x ∈ Set.range f} := Equiv.ofInjective f hi
  exact ⟨eq.extendSubtype, fun x h => eq.extendSubtype_apply_of_mem x h⟩

set_option maxHeartbeats 4000000 in
theorem translate {a b : ℕ} (hb : ∀ i, e i * b ≤ a * d i)
    (f : (α → ℤ) → α → ℤ) (hi : Function.Injective f)
    (h : ∀ x ∈ box d, ∀ i, (f x i-x i).natAbs ≤ e i) :
    ∃ σ : Equiv.Perm ↥(box d),
      #{x : ↥(box d) | (σ x).val ≠ f x.val} * b ≤
        Fintype.card α * (2 * a * #(box d)) := by
  let ok : ↥(box d) → Prop := fun x => x.val ∉ margin d e
  let t : Subtype ok → ↥(box d) := fun x =>
    ⟨f x.val.val, interior x.val.property x.property (h x.val.val x.val.property)⟩
  have ht : Function.Injective t := by
    intro x y he
    exact Subtype.ext (Subtype.ext (hi (congrArg Subtype.val he)))
  obtain ⟨σ,hσ⟩ := extend ok t ht
  refine ⟨σ,(Nat.mul_le_mul_right b ?_).trans (margin_size hb)⟩
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro x hx
  rw [mem_coe,mem_filter] at hx
  by_contra hn
  exact hx.2 (congrArg Subtype.val (hσ x hn))

end
end IntegerMasks
end

section
namespace SubsetBox
noncomputable section
open Classical Finset SubsetShift SubsetWords SubsetBounds IntegerMasks

variable {ι : Type} [DecidableEq ι] [Fintype ι] {L M a b : ℕ} {g h : G ι ℤ}
abbrev Axis (ι : Type) := ι ⊕ Finset ι

def order (i : Axis ι) := Sum.elim (fun _ => 0) Finset.card i
def sides (L : ℕ) (i : Axis ι) := L * L^order i
def scale (M L : ℕ) (i : Axis ι) := M * L^order i

def coords (ι : Type) : G ι ℤ ≃ (Axis ι → ℤ) where
  toFun v := Sum.elim v.x v.z
  invFun f := ⟨fun i => f (.inl i), fun I => f (.inr I)⟩
  left_inv _ := rfl
  right_inv f := by funext i; cases i <;> rfl

abbrev Mask (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℕ) :=
  ↥(box (α:=Axis ι) (sides L))

def point (x : Mask ι L) := (coords ι).symm x.val

set_option maxHeartbeats 4000000 in
lemma on_mask (x : Mask ι L) : Near L L (point x) := by
  constructor
  · intro i
    have h := IntegerMasks.mem.mp x.property (.inl i)
    simp [sides,order] at h
    change (x.val (.inl i)).natAbs ≤ L
    omega
  · intro I
    have h := IntegerMasks.mem.mp x.property (.inr I)
    change 0 ≤ x.val (.inr I) ∧ x.val (.inr I) < ((L*L^I.card:ℕ):ℤ) at h
    change (x.val (.inr I)).natAbs ≤ _
    omega

def exponent (ι : Type) [Fintype ι] := ∑ i : Axis ι, (order i + 1)

set_option maxHeartbeats 4000000 in
lemma size_mask (ι : Type) [DecidableEq ι] [Fintype ι] (L : ℕ) :
    Fintype.card (Mask ι L) = L^exponent ι := by
  unfold Mask
  rw [Fintype.card_coe,IntegerMasks.size,exponent,← Finset.prod_pow_eq_pow_sum]
  simp_rw [sides,pow_succ']

set_option maxHeartbeats 4000000 in
lemma path (hL : 0 < L) (x : Mask ι L) :
    ∃ F : ℕ → G ι ℤ, F 0 = 1 ∧ F (SubsetWords.length ι) = point x ∧
      ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ L ∧ F (k+1) = F k * move i t := by
  refine steps (reach hL _ (on_mask x).x ?_)
  intro I
  have h := IntegerMasks.mem.mp x.property (.inr I)
  change 0 ≤ x.val (.inr I) ∧ x.val (.inr I) < ((L*L^I.card:ℕ):ℤ) at h
  change 0 ≤ x.val (.inr I) ∧ (x.val (.inr I)).toNat < _
  rw [pow_succ']
  omega

def Fits (L a b : ℕ) (f : G ι ℤ → G ι ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Mask ι L),
    #{x | point (σ x) ≠ f (point x)} * b ≤
      Fintype.card (Axis ι) * (2*a*Fintype.card (Mask ι L))

set_option maxHeartbeats 4000000 in
lemma match_map (f : G ι ℤ → G ι ℤ) (hf : Function.Injective f)
    (hm : M*b ≤ a*L)
    (hx : ∀ g, Near L L g → ∀ i, ((f g).x i - g.x i).natAbs ≤ M)
    (hz : ∀ g, Near L L g → ∀ I, ((f g).z I - g.z I).natAbs ≤ M*L^I.card) :
    Fits L a b f := by
  let F := (coords ι) ∘ f ∘ (coords ι).symm
  have hi := (coords ι).injective.comp (hf.comp (coords ι).symm.injective)
  have hb : ∀ i : Axis ι, scale M L i * b ≤ a * sides L i := by
    intro i
    rw [scale,sides,mul_right_comm]
    exact (Nat.mul_le_mul_right _ hm).trans_eq (mul_assoc a L _)
  have h : ∀ x ∈ box (sides (ι:=ι) L), ∀ i, (F x i-x i).natAbs ≤ scale M L i := by
    intro x hx' i
    have hh := on_mask (L:=L) (ι:=ι) ⟨x,hx'⟩
    cases i with
    | inl j =>
      rw [show scale M L (.inl j : Axis ι) = M by simp [scale,order]]
      exact hx _ hh j
    | inr J => exact hz _ hh J
  obtain ⟨σ,hσ⟩ := translate hb F hi h
  refine ⟨σ,?_⟩
  have hs (x : Mask ι L) : point (σ x) ≠ f (point x) ↔ (σ x).val ≠ F x.val := by
    rw [← (coords ι).injective.ne_iff]
    simp [point,F]
  have he : ({x | point (σ x) ≠ f (point x)} : Finset (Mask ι L)) =
      ({x | (σ x).val ≠ F x.val} : Finset (Mask ι L)) := by
    ext x; simp only [mem_filter,hs]
  rw [he]
  simpa only [Mask,Fintype.card_coe] using hσ

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma scale_bound (I : Finset ι) :
    2^I.card * M * L^I.card ≤ loss ι * M * L^I.card := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_univ I)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h.trans (Nat.le_add_right _ _)))

set_option maxHeartbeats 4000000 in
lemma right_move (hh : Near M L h) (hm : loss ι*M*b ≤ a*L) :
    Fits L a b (fun g => g*h) := by
  apply match_map _ (mul_left_injective _) hm
  · intro g _ i
    simp only [mul_x,Pi.add_apply,add_sub_cancel_left]
    exact (hh.x i).trans (Nat.le_mul_of_pos_left M (one_le_loss ι))
  intro g hg I
  simp only [mul_z,Pi.add_apply,add_sub_cancel_left]
  exact (SubsetBounds.right hg hh I).trans (scale_bound I)

set_option maxHeartbeats 4000000 in
lemma left_move (hh : Near M L h) (hm : M ≤ L) (hr : loss ι*M*b ≤ a*L) :
    Fits L a b (fun g => h*g) := by
  apply match_map _ (mul_right_injective _) hr
  · intro g _ i
    simp only [mul_x,Pi.add_apply,add_sub_cancel_right]
    exact (hh.x i).trans (Nat.le_mul_of_pos_left M (one_le_loss ι))
  intro g hg I
  rw [mul_z,Pi.add_apply,add_sub_assoc]
  refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (hh.z I)
    (SubsetBounds.left hg hh hm I)).trans ?_)
  have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_univ I)
  rw [loss,add_mul,add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h'))

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma narrow {u : ℕ} (hu : 0 < u) (hg : Near M (u*L) g) :
    Near (M*u^Fintype.card ι) L g := by
  constructor
  · intro i
    exact (hg.x i).trans (Nat.le_mul_of_pos_right _ (pow_pos hu _))
  intro I
  refine (hg.z I).trans ?_
  rw [mul_pow,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu (card_le_univ _)))

def radius (ι : Type) [Fintype ι] (u m : ℕ) :=
  loss ι * (loss ι * m * ((SubsetWords.length ι + 1)*u)^Fintype.card ι)

set_option maxHeartbeats 4000000 in
theorem expanded_step {u m : ℕ} (hu : 0 < u) (hm : m ≤ u*L)
    (hr : radius ι u m * b ≤ a*L)
    {F : ℕ → G ι ℤ} (h0 : F 0 = 1)
    (h : ∀ k, ∃ (i : Option ι) (t : ℤ), t.natAbs ≤ u*L ∧ F (k+1) = F k * move i t)
    {k : ℕ} (hk : k ≤ SubsetWords.length ι)
    (i : Option ι) {j : ℤ} (hj : j.natAbs ≤ m) :
    Fits L a b (fun x => x * (F k * move i j * (F k)⁻¹)) := by
  have hk' := Nat.mul_le_mul_right (u*L) (hk.trans (Nat.le_succ _))
  have hg := larger (path_bound h0 h k) hk' hk'
  have hm' := hm.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (SubsetWords.length ι)))
  have hc := conjugate hg (letter i hj) hm'
  rw [← mul_assoc] at hc
  exact right_move (narrow (Nat.mul_pos (Nat.succ_pos _) hu) hc) hr

set_option maxHeartbeats 4000000 in
theorem from_small {T : ℕ} (hlt : L ≤ T)
    (hr : loss ι * L * b ≤ a*T) (x : Mask ι L) :
    Fits T a b (fun g => point x*g) :=
  left_move (larger (on_mask x) le_rfl hlt) hlt hr

set_option maxHeartbeats 4000000 in
theorem shift {j : ℤ} (hL : 0 < L) (hr : loss ι * j.natAbs * b ≤ a*L) :
    Fits L a b (fun g : G ι ℤ => g * middle j) := by
  apply right_move _ hr
  constructor
  · simp [middle,tr]
  intro I
  by_cases h : I = univ
  · subst I
    rw [show (middle (ι:=ι) j).z univ = j by simp [middle,tr,unit]]
    exact Nat.le_mul_of_pos_right _ (pow_pos hL _)
  simp [middle,tr,unit,h]

end
end SubsetBox
end

section
namespace DyadicPlan
noncomputable section
open Classical Finset SubsetShift SubsetWords SubsetBounds SubsetBox

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {r k h j c q : ℕ}
def unitSize (r k : ℕ) := r * 4^k
def window (k h : ℕ) := min k (h-1-k)
def divisor (r k h : ℕ) := 2^(r+window k h)
def width (ι : Type) [Fintype ι] := Fintype.card ι + 10
def turns (ι : Type) [Fintype ι] := 3 * width ι
def jump (r k : ℕ) := 2^(2 * unitSize r k)
def side (ι : Type) [Fintype ι] (r k j : ℕ) :=
  (jump r k)^(width ι + j)
def price (ι : Type) [Fintype ι] (c : ℕ) :=
  loss ι * (loss ι * c * (SubsetWords.length ι + 1)^Fintype.card ι)
def nodes (c r k h : ℕ) := c * divisor r k h ^ 2

set_option maxHeartbeats 4000000 in
lemma big (hr : 0 < r) (k : ℕ) : r+k ≤ unitSize r k := by
  induction k with
  | zero => simp [unitSize]
  | succ k ih =>
    rw [unitSize,pow_succ,← mul_assoc]
    unfold unitSize at ih
    omega

set_option maxHeartbeats 4000000 in
lemma gap (hr : 0 < r) (k h : ℕ) : divisor r k h ≤ 2^unitSize r k := by
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add_left (min_le_left ..) r).trans (big hr _))

set_option maxHeartbeats 4000000 in
lemma divides (r : ℕ) (hk : k < h) : divisor r k h ∣ 2^(r+h) :=
  pow_dvd_pow _ (Nat.add_le_add_left ((min_le_left ..).trans hk.le) _)

set_option maxHeartbeats 4000000 in
lemma positive (r k h : ℕ) : 0 < divisor r k h := pow_pos (by decide) _

set_option maxHeartbeats 4000000 in
lemma side_next (ι : Type) [Fintype ι] (r k j : ℕ) :
    side ι r k (j+1) = jump r k * side ι r k j := by
  simp only [side,← add_assoc,pow_succ']

set_option maxHeartbeats 4000000 in
lemma side_cycle (ι : Type) [Fintype ι] (r k : ℕ) :
    side ι r k (turns ι) = side ι r (k+1) 0 := by
  unfold side jump unitSize turns
  rw [← pow_mul,← pow_mul,pow_succ]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
lemma side_pos (ι : Type) [Fintype ι] (r k j : ℕ) : 0 < side ι r k j :=
  pow_pos (pow_pos (by decide) _) _

set_option maxHeartbeats 4000000 in
lemma doubling (h : ℕ) : (∑ i ∈ range h, 2^i) + 1 = 2^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,pow_succ]
    omega

set_option maxHeartbeats 4000000 in
lemma clearance (h : ℕ) :
    (∑ k ∈ range h, 2^(h - window k h)) ≤ 4 * 2^h := by
  have hr : (∑ i ∈ range h, 2^(h-1-i)) = ∑ i ∈ range h, 2^i :=
    by
      refine sum_bij' (fun i _ => h-1-i) (fun i _ => h-1-i) ?_ ?_ ?_ ?_ ?_
      all_goals simp only [mem_range]; intros; first | trivial | omega
  calc
    _ ≤ ∑ k ∈ range h, (2*2^k + 2*2^(h-1-k)) := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      unfold window
      rcases le_total k (h-1-k) with hl|hl
      · rw [min_eq_left hl,show h-k = h-1-k+1 by omega,pow_succ']
        exact Nat.le_add_left _ _
      · rw [min_eq_right hl,show h-(h-1-k) = k+1 by omega,pow_succ']
        exact Nat.le_add_right _ _
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,hr]
      have := doubling h
      omega

set_option maxHeartbeats 4000000 in
lemma total (r h : ℕ) :
    (∑ k ∈ range h, divisor r k h * unitSize r k) ≤ 2^r * unitSize r h := by
  calc
    _ ≤ ∑ k ∈ range h, (2^r*r*2^h) * 2^k := by
      apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      have he : 2^window k h * (4:ℕ)^k ≤ 2^h * 2^k := by
        rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold window; omega)
      rw [divisor,unitSize,pow_add]
      exact (le_of_eq (by ring : _ = 2^r*r*(2^window k h*4^k))).trans
        ((Nat.mul_le_mul_left _ he).trans_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      have hv : (∑ i ∈ range h, 2^i) ≤ 2^h := by have := doubling h; omega
      refine (Nat.mul_le_mul_left _ hv).trans_eq ?_
      rw [unitSize,show (4:ℕ)^h = 2^h*2^h by rw [←mul_pow]; rfl]
      ring

set_option maxHeartbeats 4000000 in
lemma room (hr : 0 < r) (k h : ℕ) : 2^r * divisor r k h ≤ jump r k := by
  have h1 : r ≤ unitSize r k := (Nat.le_add_right _ _).trans (big hr k)
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h1) (gap hr k h)).trans_eq ?_
  rw [jump,two_mul,pow_add]

set_option maxHeartbeats 4000000 in
lemma room' (hr : 0 < r) (k h : ℕ) : divisor r k h ^ 2 ≤ jump r k := by
  rw [jump,two_mul,pow_add,sq]
  exact Nat.mul_le_mul (gap hr k h) (gap hr k h)

set_option maxHeartbeats 4000000 in
lemma min_side (ι : Type) [Fintype ι] (r k j : ℕ) :
    jump r k ^ (Fintype.card ι+2) ≤ side ι r k j :=
  Nat.pow_le_pow_right (pow_pos (by decide) _) (by unfold width; omega)

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma step_room (hr : 0 < r) (hc : price ι c ≤ 2^r) (k j h : ℕ) :
    radius ι (jump r k) (nodes c r k h) * divisor r k h ≤ side ι r k j := by
  refine le_trans ?_ (min_side ι _ _ _)
  rw [pow_add]
  have hq := Nat.mul_le_mul hc (Nat.le_refl (divisor r k h))
  have hj := hq.trans (room hr k h)
  have hv := Nat.mul_le_mul hj (room' hr k h)
  rw [← sq] at hv
  refine le_trans ?_ (Nat.mul_le_mul_left (jump r k ^ Fintype.card ι) hv)
  unfold radius price nodes
  rw [mul_pow]
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma jump_pos (r k : ℕ) : 0 < jump r k := pow_pos (by decide) _

set_option maxHeartbeats 4000000 in
lemma nodes_le (ι : Type) [Fintype ι] (hr : 0 < r) (hc : c ≤ 2^r) (k j h : ℕ) :
    nodes c r k h ≤ side ι r k j := by
  have ha := (Nat.le_add_right _ _).trans (big hr k)
  have hc' := hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (ha.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
  refine (Nat.mul_le_mul hc' (room' hr k h)).trans ?_
  change jump r k * jump r k ≤ _
  rw [← sq]
  exact (Nat.pow_le_pow_right (jump_pos _ _) (Nat.le_add_left 2 (Fintype.card ι))).trans
    (min_side ι _ _ _)

set_option maxHeartbeats 4000000 in
lemma enter (hr : 0 < r) (hc : loss ι ≤ 2^r) (h : ℕ) (x : Mask ι (side ι r k j)) :
    Fits (side ι r k (j+1)) 1 (divisor r k h) (fun g => point x*g) := by
  rw [side_next]
  apply from_small (Nat.le_mul_of_pos_left _ (jump_pos _ _))
  rw [one_mul,mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hc).trans (room hr _ _))

set_option maxHeartbeats 4000000 in
theorem follow (hr : 0 < r) (hc : c ≤ 2^r) (ha : price ι c ≤ 2^r)
    (h : ℕ) (x : Mask ι (side ι r k (j+1))) :
    ∃ F : ℕ → G ι ℤ, F 0 = 1 ∧ F (SubsetWords.length ι) = point x ∧
    ∀ t < SubsetWords.length ι, ∃ (i : Option ι) (u : ℤ),
      u.natAbs ≤ side ι r k (j+1) ∧ F (t+1) = F t * move i u ∧
      ∀ p : ℕ, p < nodes c r k h →
        Fits (side ι r k j) 1 (divisor r k h) (fun g => g * (F t * move i (p:ℤ) * (F t)⁻¹)) := by
  obtain ⟨F,h0,h1,hs⟩ := path (side_pos ι _ _ _) x
  refine ⟨F,h0,h1,?_⟩
  intro t ht
  obtain ⟨i,u,hu,he⟩ := hs t
  refine ⟨i,u,hu,he,?_⟩
  intro p hp
  have hm := nodes_le ι hr hc k (j+1) h
  rw [side_next] at hm hs
  exact expanded_step (jump_pos _ _) hm (by rw [one_mul]; exact step_room hr ha _ _ _)
    h0 hs ht.le i (by simpa using hp.le)

end
end DyadicPlan
end
