import Mathlib
import Conjectures.Erdos.P52.Part032

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace JetBounds
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights
open SlotCounts (Slot Expn)
open Finsupp (weight)

variable {ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]
variable {f g : Scalar ι s K} {d e : ℤ}

abbrev Twin (ι : Type) (s : ℕ) := Slot ι s ⊕ Slot ι s

def branch (p s : ℕ) (K : Type) [Field K] (b : Slot ι s → Twin ι s) (i : ι) :
    WP p (s+1) (Twin ι s) K := TruncatedWittVector.mk p fun j => X (b (i,j))

def together (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :=
  run C (fun i => branch p s K Sum.inl i + branch p s K Sum.inr i) f

set_option maxHeartbeats 4000000 in
lemma together_series (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :
    sumAlgEquiv K (Slot ι s) (Slot ι s) (together p f) = series C (vars p (s+1) K) f := by
  let L := (sumAlgEquiv K (Slot ι s) (Slot ι s)).toAlgHom.toRingHom
  have hC : L.comp C = C.comp (C : K →+* Scalar ι s K) :=
    RingHom.ext fun a => PairedVariables.pair_C _
  have h₁ (i : ι) : change p (s+1) L (branch p s K Sum.inl i) = indets p s (Scalar ι s K) i := by
    apply TruncatedWittVector.ext
    exact fun j => sumAlgEquiv_X_inl K _ _ (i,j)
  have h₂ (i : ι) : change p (s+1) L (branch p s K Sum.inr i) =
      change p (s+1) C (vars p (s+1) K i) := by
    apply TruncatedWittVector.ext
    exact fun j => sumAlgEquiv_X_inr K _ _ (i,j)
  change L _ = _
  rw [together,run_nat,hC,series]
  simp only [map_add,h₁,h₂]

set_option maxHeartbeats 4000000 in
lemma together_swap (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :
    rename (Equiv.sumComm _ _) (together p f) = together p f := by
  let e := Equiv.sumComm (Slot ι s) (Slot ι s)
  let L := (rename (R := K) e).toRingHom
  have hC : L.comp C = C := RingHom.ext fun a => rename_C e a
  have h (b : Slot ι s → Twin ι s) (i : ι) :
      change p (s+1) L (branch p s K b i) = branch p s K (e ∘ b) i := by
    apply TruncatedWittVector.ext
    exact fun j => rename_X e (b (i,j))
  change L _ = _
  rw [together,run_nat,hC]
  simp only [map_add,h]
  apply congrArg (fun z : Points ι p s (MvPolynomial (Twin ι s) K) => run C z f)
  funext i
  exact add_comm (branch p s K Sum.inr i) (branch p s K Sum.inl i)

set_option maxHeartbeats 4000000 in
lemma jet_commute [Infinite K] (p : ℕ) [Fact p.Prime] (x y : Expn ι s) (f : Scalar ι s K) :
    jet p x (jet p y f) = jet p y (jet p x f) := by
  apply run_ext p
  intro z
  rw [at_jet,at_jet,shift_jet,shift_jet]
  have h := PairedVariables.pair_sym (together_swap p (shift z f)) y x
  rw [together_series] at h
  exact h

variable [CharP K p] [Infinite K]
set_option maxHeartbeats 4000000 in
lemma jet_bound (a : ℤ) {f : Scalar ι s K} (hf : Bound (place (fun _ => a) 0 p) d f)
    (x : Expn ι s) :
    Bound (place (fun _ => a) 0 p) (d - weight (place (fun _ => a) 0 p) x) (jet p x f) := by
  let w : Slot ι s → ℤ := place (fun _ => a) 0 p
  have h : Bound (Sum.elim w w) d (together p f) := by
    refine substitute hf (g := fun i => branch p s K Sum.inl i + branch p s K Sum.inr i) ?_
    intro i
    apply Gr.add _ _ le_rfl
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inl (i,j))
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inr (i,j))
  rw [jet,← together_series]
  exact PairedVariables.pair_bound h x

def low (p : ℕ) : Slot ι s → ℤ := place (fun _ => -1) 0 p

set_option maxHeartbeats 4000000 in
lemma low_eq (p : ℕ) (x : Expn ι s) : weight (low p) x = -weight (deg p) x := by
  have h : (low p : Slot ι s → ℤ) = fun i => (-1) * deg p i := by
    ext i
    simp [low,deg,place]
  rw [h,stat_mul,neg_one_mul]

def High (z : Points ι p s K) (d : ℤ) (f : Scalar ι s K) : Prop :=
  Bound (low p) (-d) (shift z f)

variable {z : Points ι p s K}

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma high_iff : High z d f ↔ ∀ x ∈ (shift z f).support, d ≤ weight (deg p) x := by
  simp only [High,Bound,low_eq,neg_le_neg_iff]

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma High.mono (h : High z d f) (he : e ≤ d) : High z e f :=
  Bound.mono h (neg_le_neg he)

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma High.nonneg (z : Points ι p s K) (f : Scalar ι s K) : High z 0 f :=
  high_iff.mpr fun x _ => by rw [w_deg]; positivity

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma High.sub (h : High z d f) (k : High z d g) : High z d (f-g) := by
  rw [High,map_sub]
  exact Bound.sub h k

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma High.mul (h : High z d f) (k : High z e g) : High z (d+e) (f*g) := by
  rw [High,map_mul,neg_add]
  exact Bound.mul h k

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma High.pow (h : High z d f) (n : ℕ) : High z (n*d) (f^n) := by
  rw [High,map_pow,← mul_neg]
  exact Bound.pow h n

set_option maxHeartbeats 4000000 in
lemma High.jet (h : High z d f) (x : Expn ι s) :
    High z (d - weight (deg p) x) (WittEvaluation.jet p x f) := by
  have ht := jet_bound (p := p) (-1) h x
  rw [High,shift_jet]
  change Bound (low p) (-d - weight (low p) x) _ at ht
  rw [low_eq] at ht
  exact ht.mono (by omega)

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma High.vanish (h : High z d f) (hd : 0 < d) : run (RingHom.id K) z f = 0 := by
  rw [← shift_null]
  by_contra hc
  exact hd.not_ge (by simpa using high_iff.mp h 0 (mem_support_iff.mpr hc))

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma witness (h : ¬ High z d f) :
    ∃ x, weight (deg p) x < d ∧ run (RingHom.id K) z (jet p x f) ≠ 0 := by
  rw [high_iff] at h
  push Not at h
  obtain ⟨x,hx,hd⟩ := h
  exact ⟨x,hd,by rw [at_jet]; exact mem_support_iff.mp hx⟩
end
end JetBounds
end

section
namespace ParameterDifference
noncomputable section
open Polynomial fwdDiff
variable {R : Type} [CommRing R] {p : ℕ}
variable {E : Polynomial R →+* Polynomial R} {D : R → R}

structure Lift (E : Polynomial R →+* Polynomial R) (D : R → R) : Prop where
  fix : E X = X
  nil : ∀ a, (E (C a)).coeff 0 = a
  lin : ∀ a, (E (C a)).coeff 1 = D a

def diff (E : Polynomial R →+* Polynomial R) (P : Polynomial R) := E P - P

set_option maxHeartbeats 4000000 in
lemma const_part (P : R[X]) : ∃ Q : R[X], P = C (P.coeff 0) + X * Q := by
  obtain ⟨Q,hQ⟩ := (X_dvd_iff.mpr (show (P - C (P.coeff 0)).coeff 0 = 0 by simp))
  exact ⟨Q,by rw [← hQ]; abel⟩

set_option maxHeartbeats 4000000 in
lemma Lift.fixed (h : Lift E D) (P : R[X]) : (E P).coeff 0 = P.coeff 0 := by
  obtain ⟨Q,hQ⟩ := const_part P
  conv_lhs => rw [hQ,map_add,map_mul,h.fix,coeff_add,h.nil,coeff_X_mul_zero,add_zero]

set_option maxHeartbeats 4000000 in
lemma Lift.next (h : Lift E D) (P : R[X]) :
    ∃ Q, diff E P = X * Q ∧ Q.coeff 0 = D (P.coeff 0) := by
  obtain ⟨Q,hQ⟩ := X_dvd_iff.mpr (show (diff E P).coeff 0 = 0 by simp [diff,h.fixed])
  refine ⟨Q,hQ,?_⟩
  rw [← coeff_X_mul,← hQ]
  obtain ⟨F,hF⟩ := const_part P
  conv_lhs => rw [hF,diff,map_add E,map_mul E,h.fix,coeff_sub,coeff_add,coeff_add,coeff_X_mul,coeff_X_mul]
  simp [h.lin,h.fixed]

set_option maxHeartbeats 4000000 in
lemma Lift.leading (h : Lift E D) (a : R) (n : ℕ) :
    ∃ Q, (diff E)^[n] (C a) = X^n * Q ∧ Q.coeff 0 = D^[n] a := by
  induction n with
  | zero => exact ⟨C a,by simp⟩
  | succ n ih =>
    obtain ⟨P,hP,h0⟩ := ih
    obtain ⟨Q,hQ,h1⟩ := h.next P
    refine ⟨Q,?_,by rw [h1,h0,Function.iterate_succ_apply']⟩
    rw [Function.iterate_succ_apply',hP,diff,map_mul,map_pow,h.fix,← mul_sub,pow_succ,mul_assoc]
    exact congrArg (X^n * ·) hQ

set_option maxHeartbeats 4000000 in
lemma diff_orbit (E : R[X] →+* R[X]) (P : R[X]) (k m : ℕ) :
    (fwdDiff (1:ℕ))^[k] (fun n => E^[n] P) m = E^[m] ((diff E)^[k] P) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,Function.iterate_succ_apply E m,
      Function.iterate_succ_apply' (diff E)]
    have e (a b : R[X]) : E^[m] (a-b) = E^[m] a - E^[m] b := by
      induction m with
      | zero => rfl
      | succ n hn => simp only [Function.iterate_succ_apply',hn,map_sub]
    exact (e _ _).symm

set_option maxHeartbeats 4000000 in
lemma diff_prime [Fact p.Prime] [CharP R p] (E : R[X] →+* R[X]) (P : R[X]) :
    E^[p] P = P + (diff E)^[p] P := by
  have hp : Nat.Prime p := Fact.out
  have eq := shift_eq_sum_fwdDiff_iter (1:ℕ) (fun n => E^[n] P) p 0
  simp only [diff_orbit,smul_eq_mul,mul_one,zero_add,Function.iterate_zero_apply] at eq
  rw [eq,Finset.sum_range_succ,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)]
  · simp
  intro i hi hne
  rw [nsmul_eq_mul,(CharP.cast_eq_zero_iff R[X] p _).mpr
    (hp.dvd_choose_self hne (Finset.mem_range.mp hi)),zero_mul]

set_option maxHeartbeats 4000000 in
lemma Lift.advance [Fact p.Prime] [CharP R p] {F : R[X] →+* R[X]} {L : R → R}
    (h : Lift E D) (k : Lift F L) (he : ∀ a, E^[p] (C a) = expand R p (F (C a))) : D^[p] = L := by
  funext a
  have hp := (Fact.out : Nat.Prime p).pos
  obtain ⟨Q,hQ,h0⟩ := h.leading a p
  have h1 := coeff_expand_mul hp (F (C a)) 1
  rw [one_mul,← he,diff_prime,hQ,coeff_add,coeff_X_pow_mul',ite_eq_left le_rfl,
    Nat.sub_self,h0,k.lin,coeff_C,ite_eq_right hp.ne',zero_add] at h1
  exact h1
end
end ParameterDifference
end

section
namespace WittTangents
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open scoped Polynomial

variable {α ι A K : Type} [CommRing A] [Field K] {p s : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e : ℤ}

def axis (i : α) : MvPolynomial α A →+* Polynomial A :=
  eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else 0)

set_option maxHeartbeats 4000000 in
lemma axis_coeff (i : α) (P : MvPolynomial α A) (m : ℕ) :
    (axis i P).coeff m = P.coeff (Finsupp.single i m) := by
  induction P using MvPolynomial.induction_on generalizing m with
  | C a =>
    by_cases hm : m = 0
    · simp [axis,hm,coeff_C,Polynomial.coeff_C]
    have he : 0 ≠ Finsupp.single i m := by
      intro h
      exact hm (by simpa using DFunLike.congr_fun h.symm i)
    simp [axis,coeff_C,Polynomial.coeff_C,he,hm]
  | add P Q hp hq => simp [map_add,hp,hq]
  | mul_X P j ih =>
    rw [map_mul,show axis i (X j : MvPolynomial α A) =
      if j = i then Polynomial.X else 0 from eval₂Hom_X' _ _ _]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,mul_comm]
      cases m with
      | zero => simp [coeff_mul_X']
      | succ m => rw [Polynomial.coeff_X_mul,ih,Finsupp.single_add,coeff_mul_X]
    rw [ite_eq_right h,mul_zero,coeff_mul_X']
    simp [Finsupp.single_eq_of_ne h]

def step (p : ℕ) [Fact p.Prime] (k : Slot ι s) (t : A) : Points ι p s A :=
  fun i => if i = k.1 then digit p (s+1) k.2.val t else 0

set_option maxHeartbeats 4000000 in
lemma step_slot (k : Slot ι s) (t : A) (i : ι) (j : Fin (s+1)) :
    (step p k t i).coeff j = if (i,j) = k then t else 0 := by
  obtain ⟨a,b⟩ := k
  by_cases hi : i = a <;> simp [step,hi,coeff_digit,Fin.ext_iff]

set_option maxHeartbeats 4000000 in
lemma step_change (k : Slot ι s) (t : A) {B : Type} [CommRing B] (φ : A →+* B) (i : ι) :
    change p (s+1) φ (step p k t i) = step p k (φ t) i := by
  simp [step,apply_ite (change p (s+1) φ),change_digit]

set_option maxHeartbeats 4000000 in
lemma digit_one_char [CharP A p] : digit p (s+1) 1 (1:A) = p := by
  have h : WittVector.verschiebung (1:WittVector p A) = p := by
    simpa using WittVector.verschiebung_frobenius (1:WittVector p A)
  simp [digit,h]

set_option maxHeartbeats 4000000 in
lemma step_p [CharP A p] (i : ι) {j k : Fin (s+1)} (he : k.val = j.val + 1) (t : A) (a : ι) :
    p • step p (i,j) t a = step p (i,k) (t^p) a := by
  by_cases ha : a = i
  · simp only [step,ha,ite_true,nsmul_eq_mul,← digit_one_char,digit_product,
      one_pow,one_mul,pow_one,he,add_comm 1]
  simp [step,ha]

def T (p : ℕ) [Fact p.Prime] (k : Slot ι s) (f : Scalar ι s K) :=
  jet p (Finsupp.single k 1) f

def walk (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (k : Slot ι s) (n : ℕ) :
    Scalar ι s K →+* Polynomial (Scalar ι s K) :=
  run (Polynomial.C.comp C) (fun i => change p (s+1) Polynomial.C (vars p (s+1) K i) +
    n • step p k Polynomial.X i)

def move (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (k : Slot ι s) :
    Polynomial (Scalar ι s K) →+* Polynomial (Scalar ι s K) :=
  Polynomial.eval₂RingHom (walk p K k 1) Polynomial.X

set_option maxHeartbeats 4000000 in
lemma move_C (k : Slot ι s) (f : Scalar ι s K) :
    move p K k (Polynomial.C f) = walk p K k 1 f := by
  simp [move]

set_option maxHeartbeats 4000000 in
lemma move_X (k : Slot ι s) : move p K k Polynomial.X = Polynomial.X := by simp [move]

set_option maxHeartbeats 4000000 in
lemma move_series (k : Slot ι s) (f : Scalar ι s K) :
    move p K k (Polynomial.C f) = axis k (series C (vars p (s+1) K) f) := by
  have hc : (axis k).comp C = (Polynomial.C : Scalar ι s K →+* Polynomial (Scalar ι s K)) :=
    RingHom.ext fun a => by simp [axis]
  have hx (i : ι) : change p (s+1) (axis k) (indets p s (Scalar ι s K) i) =
      step p k Polynomial.X i := by
    apply TruncatedWittVector.ext
    intro j
    rw [step_slot]
    change axis k (X (i,j)) = _
    simp [axis]
  rw [move_C,walk,series,run_nat]
  simp only [map_add,change_comp,← RingHom.comp_assoc,hc,hx,one_smul, add_comm (step p k Polynomial.X _)]

set_option maxHeartbeats 4000000 in
lemma lift [Infinite K] (k : Slot ι s) : ParameterDifference.Lift (move p K k) (T p k) := by
  refine ⟨move_X k,?_,?_⟩
  · intro a
    rw [move_series,axis_coeff,Finsupp.single_zero]
    exact jet_zero p a
  intro a
  rw [move_series,axis_coeff]
  rfl

set_option maxHeartbeats 4000000 in
lemma iterate_walk (k : Slot ι s) (n : ℕ) (f : Scalar ι s K) :
    (move p K k)^[n] (Polynomial.C f) = walk p K k n f := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,walk]
    conv_lhs => rw [← run_vars p f,run_nat]
    simp
  | succ n ih =>
    have hc : (move p K k).comp Polynomial.C = walk p K k 1 := RingHom.ext fun a => move_C k a
    have ho : (walk p K k 1).comp C = Polynomial.C.comp (C : K →+* Scalar ι s K) :=
      RingHom.ext fun a => by simp only [RingHom.comp_apply,walk,run_C]
    have ht (i : ι) : change p (s+1) (walk p K k 1) (vars p (s+1) K i) =
        change p (s+1) Polynomial.C (vars p (s+1) K i) + step p k Polynomial.X i := by
      rw [walk,change_run,one_smul]
    rw [Function.iterate_succ_apply',ih,walk,run_nat,walk]
    simp only [map_add,change_comp,← RingHom.comp_assoc,
      hc,ho,ht,map_nsmul,step_change,move_X, add_assoc,succ_nsmul']

variable [CharP K p] [Infinite K]

set_option maxHeartbeats 4000000 in
lemma advance (i : ι) {j k : Fin (s+1)} (he : k.val = j.val + 1) :
    (T p (i,j) (K := K))^[p] = T p (i,k) := by
  apply ParameterDifference.Lift.advance (lift _) (lift _)
  intro f
  let L := (Polynomial.expand (Scalar ι s K) p).toRingHom
  have hC : L.comp Polynomial.C = Polynomial.C := RingHom.ext fun a => Polynomial.expand_C _ a
  have hX : L Polynomial.X = Polynomial.X ^ p := Polynomial.expand_X p
  rw [iterate_walk,move_C]
  change _ = L _
  rw [walk,walk,run_nat]
  simp only [map_add,change_comp,← RingHom.comp_assoc,hC,step_p i he,one_smul,step_change,hX]

set_option maxHeartbeats 4000000 in
lemma power_base (i : ι) (j : Fin (s+1)) :
    (T p (i,0) (K := K) (s := s))^[p^j.val] = T p (i,j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ,pow_succ,Function.iterate_mul,ih]
    exact advance i rfl
end
end WittTangents
end

section
namespace RootJets
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open WittTangents
open SlotCounts (Slot Expn)
open Finsupp (weight)
variable {ι K : Type} [Field K] {p s : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e : ℤ}

variable [CharP K p]

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma p_factor (h : ∀ i, pderiv i f = 0) {x : Expn ι s} (hx : x ∈ f.support) (i : Slot ι s) :
    p ∣ x i := by
  by_cases he : x i = 0
  · simp [he]
  let y := x - Finsupp.single i 1
  have heq : y + Finsupp.single i 1 = x := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero he))
  have ht : f.coeff x * (x i : K) = 0 := by
    have hz := coeff_pderiv (i := i) f y
    rw [h,heq] at hz
    have hy : x i = y i + 1 := by simpa using (DFunLike.congr_fun heq i).symm
    rw [hy,Nat.cast_add,Nat.cast_one]
    exact hz.symm
  exact (CharP.cast_eq_zero_iff K p _).mp ((mul_eq_zero.mp ht).resolve_left
    (mem_support_iff.mp hx))

set_option maxHeartbeats 4000000 in
lemma extract_root [Fintype ι] [PerfectRing K p] (h : ∀ i, pderiv i f = 0) :
    ∃ g : Scalar ι s K, g ^ p = f := by
  let d (x : Expn ι s) := Finsupp.equivFunOnFinite.symm (fun i => x i / p)
  let a (x : Expn ι s) := (frobeniusEquiv K p).symm (f.coeff x)
  refine ⟨∑ x ∈ f.support, monomial (d x) (a x),?_⟩
  rw [← map_frobenius_expand,map_sum,map_sum]
  conv_rhs => rw [← support_sum_monomial_coeff f]
  apply sum_congr rfl
  intro x hx
  have he : p • d x = x := by
    ext i
    simp [d,Nat.mul_div_cancel' (p_factor (p := p) h hx i)]
  rw [expand_monomial,he,map_monomial]
  exact congrArg (monomial x) ((frobeniusEquiv K p).apply_symm_apply _)

set_option maxHeartbeats 4000000 in
lemma unpower {v : Slot ι s → ℤ} (hf : Bound v (p*d) (f^p)) : Bound v d f := by
  intro x hx
  have hp := (Fact.out : Nat.Prime p).pos
  have he : p • x ∈ (f^p).support := by
    rw [mem_support_iff,← map_frobenius_expand,coeff_map,coeff_expand_smul p hp.ne']
    exact pow_ne_zero _ (mem_support_iff.mp hx)
  have hh := hf _ he
  rw [map_nsmul,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

set_option maxHeartbeats 4000000 in
lemma unpower_high {z : Points ι p s K} (h : High z (p*d) (f^p)) : High z d f := by
  rw [High,map_pow,← mul_neg] at h
  exact unpower h

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma T_zero (k : Slot ι s) : T p k (0 : Scalar ι s K) = 0 := jet_nil _ _

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma T_add (k : Slot ι s) (f g : Scalar ι s K) :
    T p k (f+g) = T p k f + T p k g := jet_add _ _ _ _

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma T_sub (k : Slot ι s) (f g : Scalar ι s K) :
    T p k (f-g) = T p k f - T p k g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← T_add,sub_add_cancel]

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma T_C (k : Slot ι s) (a : K) : T p k (C a) = 0 := by
  have h : 0 ≠ Finsupp.single k (1:ℕ) := by
    intro he
    simpa using DFunLike.congr_fun he k
  simp [T,jet,series,run_C,coeff_C,h]

variable [Infinite K]

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma T_mul (k : Slot ι s) (f g : Scalar ι s K) :
    T p k (f*g) = f*T p k g + T p k f*g := jet_mul _ _ _ _

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma T_comm (i j : Slot ι s) (f : Scalar ι s K) : T p i (T p j f) = T p j (T p i f) :=
  jet_commute _ _ _ _

set_option maxHeartbeats 4000000 in
lemma T_high {z : Points ι p s K} (h : High z d f) (i : ι) (j : Fin (s+1)) :
    High z (d - (p:ℤ)^j.val) (T p (i,j) f) := by
  simpa only [T,Finsupp.weight_single,one_smul,deg,place,zero_mul,add_zero,one_mul]
    using h.jet (Finsupp.single (i,j) 1)

set_option maxHeartbeats 4000000 in
lemma T_bound (h : Bound (deg p) d f) (i : ι) (j : Fin (s+1)) :
    Bound (deg p) (d - (p:ℤ)^j.val) (T p (i,j) f) := by
  simpa only [T,Finsupp.weight_single,one_smul,deg,place,zero_mul,add_zero,one_mul]
    using jet_bound (p := p) 1 h (Finsupp.single (i,j) 1)

variable [Fintype ι]
omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma chain (k : Slot ι s) (f : Scalar ι s K) :
    T p k f = ∑ i, T p k (X i) * pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [T_C]
  | add f g hf hg => simp only [T_add,hf,hg,map_add,mul_add,sum_add_distrib]
  | mul_X f j hf =>
    rw [T_mul,hf]
    simp only [pderiv_mul,pderiv_X,Pi.single_apply,mul_add,sum_add_distrib,
      ← mul_assoc,← sum_mul]
    simp [mul_comm,add_comm]

omit [CharP K p] [Infinite K] [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma T_at_zero (i j : Slot ι s) : run (RingHom.id K) (0 : Points ι p s K) (T p i (X j)) =
    if i = j then 1 else 0 := by
  rw [T,at_jet]
  have h : shift (0 : Points ι p s K) (X j) = X j := by
    simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]
  rw [h,coeff_X]
  simp [Finsupp.single_eq_single_iff,eq_comm]

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma ordinary (h : ∀ i, T p i f = 0) : ∀ i, pderiv i f = 0 := by
  let M : Matrix (Slot ι s) (Slot ι s) (Scalar ι s K) := Matrix.of fun i j => T p i (X j)
  let L := run (RingHom.id K) (0 : Points ι p s K)
  have hM : L.mapMatrix M = 1 := by
    ext i j : 1
    rw [Matrix.one_apply]
    exact T_at_zero _ _
  have hn : M.det ≠ 0 := by
    intro he
    have hf := L.map_det M
    rw [he,hM,Matrix.det_one,map_zero] at hf
    exact zero_ne_one hf
  have he : M.mulVec (fun i => pderiv i f) = 0 := by
    funext i
    exact (chain i f (p := p)).symm.trans (h i)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn he)

set_option maxHeartbeats 4000000 in
lemma root [PerfectRing K p] (h : ∀ i, T p (i,0) f = 0) : ∃ g, g ^ p = f := by
  apply extract_root
  apply ordinary (p := p)
  rintro ⟨i,j⟩
  rw [← power_base]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (pow_ne_zero j.val (Fact.out : Nat.Prime p).ne_zero)
  rw [hn,Function.iterate_succ_apply,h]
  exact Function.iterate_fixed (T_zero _) n
end
end RootJets
end

section
namespace DistributionBasis
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools
  PivotEnergy WittEvaluation JetBounds WittTangents RootJets
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p n : ℕ} [Fact p.Prime]
  {f : Scalar I s K} {x : Expn I s}

def key (p : ℕ) (i : Slot I s) : Expn I s := Finsupp.single (i.1,0) (p^i.2.val)

set_option maxHeartbeats 4000000 in
lemma key_weight (p : ℕ) (i : Slot I s) :
    weight (wt p) (key p i) = wt p i := by
  simp [key,wt,Finsupp.weight_single]

set_option maxHeartbeats 4000000 in
lemma coeff_step (p : ℕ) [Fact p.Prime] [CharP K p] (f : Scalar I s K) (x : Expn I s) :
    jet p (p • x) (f^p) = (jet p x f)^p := by
  rw [jet,series,map_pow,← map_frobenius_expand,coeff_map,
    coeff_expand_smul p (Fact.out : Nat.Prime p).ne_zero]
  rfl

def Blind (p : ℕ) [Fact p.Prime] (n : ℕ) (f : Scalar I s K) :=
  ∀ i : I, ∀ h : ℕ, h < n → jet p (Finsupp.single (i,0) (p^h)) f = 0

variable [CharP K p]

set_option maxHeartbeats 4000000 in
lemma fall (h : Blind p (n+1) (f^p)) : Blind p n f := by
  intro i j hj
  have he := h i (j+1) (by omega)
  rw [pow_succ',← smul_eq_mul,← Finsupp.smul_single,coeff_step] at he
  exact eq_zero_of_pow_eq_zero he

set_option maxHeartbeats 4000000 in
lemma narrow (h : ∀ x ∈ (f^p).support, weight (wt p) x < p^(n+1)) :
    ∀ x ∈ f.support, weight (wt p) x < p^n := by
  intro x hx
  have hp := (Fact.out : Nat.Prime p).pos
  have ha : p • x ∈ (f^p).support := by
    rw [mem_support_iff,← map_frobenius_expand,coeff_map,coeff_expand_smul p hp.ne']
    exact pow_ne_zero _ (mem_support_iff.mp hx)
  specialize h _ ha
  rw [map_nsmul,smul_eq_mul,pow_succ'] at h
  exact lt_of_mul_lt_mul_left h hp.le

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma weight_zero (h : weight (wt p) x = 0) : x = 0 := by
  ext i
  by_contra he
  have h' : 0 < weight (wt p) x := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    have hp := (Fact.out : Nat.Prime p).pos
    have hi : i ∈ x.support := Finsupp.mem_support_iff.mpr he
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,by
      rw [smul_eq_mul]; exact Nat.mul_pos (Nat.pos_of_ne_zero he) (pow_pos hp _)⟩
  omega

variable [Infinite K] [PerfectRing K p] [Fintype I]

set_option maxHeartbeats 4000000 in
theorem constants (h : Blind p n f)
    (hd : ∀ x ∈ f.support, weight (wt p) x < p^n) : ∃ a : K, f = C a := by
  induction n generalizing f with
  | zero =>
    refine ⟨f.coeff 0,?_⟩
    ext x
    rw [coeff_C]
    split
    · rename_i hx; rw [hx]
    apply notMem_support_iff.mp
    intro hx
    have he := hd _ hx
    rw [pow_zero] at he
    exact absurd (weight_zero (by omega : weight (wt p) x = 0)).symm (by assumption)
  | succ n ih =>
    obtain ⟨g,rfl⟩ := root (p:=p) (f:=f)
      (fun i => by simpa [T] using h i 0 (Nat.succ_pos n))
    obtain ⟨a,rfl⟩ := ih (fall h) (narrow hd)
    exact ⟨a^p,(map_pow _ _ _).symm⟩

def lower (p : ℕ) [Fact p.Prime] (x : Expn I s) : Module.End K (Scalar I s K) where
  toFun := jet p x
  map_add' _ _ := jet_add _ _ _ _
  map_smul' c f := by
    rw [smul_eq_C_mul]
    simp only [jet,series,map_mul,run_C,RingHom.comp_apply,coeff_C_mul,RingHom.id_apply,
      smul_eq_C_mul]

omit [Fintype I] [CharP K p] [PerfectRing K p] in
open scoped IsMulCommutative in
set_option maxHeartbeats 4000000 in
lemma realizable (p : ℕ) [Fact p.Prime] (K I : Type) [Field K] [Infinite K] (s : ℕ) :
    ∃ ψ : Scalar I s K →ₐ[K] Module.End K (Scalar I s K),
      ∀ i : Slot I s, ψ (X i) = lower p (key p i) := by
  let φ := fun i : Slot I s => lower (K:=K) p (key p i)
  have hp : (Set.range φ).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    apply LinearMap.ext
    exact jet_commute p _ _
  let R := Algebra.adjoin K (Set.range φ)
  let _ : IsMulCommutative R := Algebra.isMulCommutative_adjoin K hp
  let u : Slot I s → R := fun i => ⟨φ i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨R.val.comp (aeval u),fun i => ?_⟩
  rw [AlgHom.comp_apply,aeval_X]
  rfl

def action (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] :
    Scalar I s K →ₐ[K] Module.End K (Scalar I s K) :=
  (realizable p K I s).choose

omit [Fintype I] [CharP K p] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma operate (p : ℕ) [Fact p.Prime] (i : Slot I s) (f : Scalar I s K) :
    action p K (X i) f = jet p (key p i) f := by
  rw [action,(realizable p K I s).choose_spec i]
  rfl

omit [Fintype I] [CharP K p] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma constant (p : ℕ) [Fact p.Prime] (a : K) (f : Scalar I s K) :
    action p K (C a) f = a • f := by
  rw [show action p K (C a) = algebraMap K (Module.End K (Scalar I s K)) a from
    (action p K).commutes a]
  rfl

def value (p : ℕ) [Fact p.Prime] (u f : Scalar I s K) : K := (action p K u f).coeff 0

set_option maxHeartbeats 4000000 in
lemma on_exponents {α : Type} {P : (α →₀ ℕ) → Prop} (x : α →₀ ℕ) (zero : P 0)
    (next : ∀ (x : α →₀ ℕ) i, P x → P (x + Finsupp.single i 1)) : P x := by
  induction x using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i b x _ _ ih =>
    clear * - next x i b ih
    induction b with
    | zero => simpa
    | succ b hb =>
      rw [Finsupp.single_add,← add_assoc]
      exact next _ _ hb

omit [Fintype I] [CharP K p] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma moves (p : ℕ) [Fact p.Prime] (x : Expn I s) (u f : Scalar I s K) :
    jet p x (action p K u f) = action p K u (jet p x f) := by
  induction u using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [constant,constant]
    exact (lower p x).map_smul c f
  | add u v hu hv => rw [map_add,LinearMap.add_apply,jet_add,hu,hv,LinearMap.add_apply]
  | mul_X u i ih =>
    rw [map_mul,Module.End.mul_apply,Module.End.mul_apply,operate,operate,ih,jet_commute]

omit [Fintype I] [CharP K p] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma displace (p : ℕ) [Fact p.Prime] (z : Points I p s K) (u f : Scalar I s K) :
    shift z (action p K u f) = action p K u (shift z f) := by
  induction u using MvPolynomial.induction_on generalizing f with
  | C c => rw [constant,constant,smul_eq_C_mul,map_mul,shift_C,smul_eq_C_mul]
  | add u v hu hv => rw [map_add,LinearMap.add_apply,map_add,hu,hv,LinearMap.add_apply]
  | mul_X u i ih =>
    rw [map_mul,Module.End.mul_apply,Module.End.mul_apply,operate,operate,ih,shift_jet]

end
end DistributionBasis
end

section
namespace DistributionDegrees
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools PivotEnergy
  WittEvaluation JetBounds DistributionBasis
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
  {f : Scalar I s K} {x : Expn I s} {d : ℤ}

def mon {α : Type} (K : Type) [Field K] (x : α →₀ ℕ) := monomial x (1:K)

def score (p : ℕ) (a : I → ℤ) : Slot I s → ℤ := WittGrading.place a 0 p

set_option maxHeartbeats 4000000 in
lemma single_score (p : ℕ) (a : I → ℤ) (i : Slot I s) :
    weight (score p a) (key p i) = score p a i := by
  simp [score,WittGrading.place,key,Finsupp.weight_single,mul_comm]

variable [CharP K p] [Infinite K]

set_option maxHeartbeats 4000000 in
lemma lower_degree (a : I → ℤ) (hf : Bound (score p a) d f)
    (x : Expn I s) :
    Bound (score p a) (d - weight (score p a) x) (jet p x f) := by
  let w : Slot I s → ℤ := score p a
  have h : Bound (Sum.elim w w) d (JetBounds.together p f) := by
    refine WittGrading.substitute hf (g := fun i =>
      branch p s K Sum.inl i + branch p s K Sum.inr i) ?_
    intro i
    apply WittGrading.Gr.add _ _ le_rfl
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inl (i,j))
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inr (i,j))
  rw [jet,← together_series]
  exact PairedVariables.pair_bound h x

set_option maxHeartbeats 4000000 in
lemma act_degree (a : I → ℤ) (hf : Bound (score p a) d f)
    (x : Expn I s) :
    Bound (score p a) (d - weight (score p a) x) (action p K (mon K x) f) := by
  induction x using on_exponents generalizing f d with
  | zero =>
    have h : mon K (0 : Expn I s) = 1 := rfl
    rw [h,map_one,Module.End.one_apply,map_zero,sub_zero]
    exact hf
  | next x i ih =>
    rw [mon,monomial_add_single,pow_one,map_mul,Module.End.mul_apply,operate,
      map_add,Finsupp.weight_single,one_smul,add_comm (weight _ x),← sub_sub]
    apply ih
    simpa only [single_score] using lower_degree a hf (key p i)

set_option maxHeartbeats 4000000 in
lemma score_le (a : I → ℤ) (hf : Bound (score p a) d f)
    (h : value p (mon K x) f ≠ 0) : weight (score p a) x ≤ d := by
  have he := act_degree a hf x 0 (mem_support_iff.mpr h)
  rw [map_zero] at he
  omega

set_option maxHeartbeats 4000000 in
lemma equal_score (a : I → ℤ) {y : Expn I s}
    (h : value p (mon K x) (mon K y) ≠ 0) :
    weight (score p a) x = weight (score p a) y := by
  refine le_antisymm (score_le a (atom _ _ 1) h) ?_
  have he : (score p (fun i => -a i) : Slot I s → ℤ) =
      fun i => (-1) * (score p a i) := by
    funext i
    simp [score,WittGrading.place]
  have hh := score_le (fun i => -a i) (atom _ _ 1) h
  rw [he,stat_mul,stat_mul] at hh
  omega

set_option maxHeartbeats 4000000 in
lemma equal_weight {y : Expn I s}
    (h : value p (mon K x) (mon K y) ≠ 0) : weight (wt p) x = weight (wt p) y := by
  have he : weight (deg p) x = weight (deg p) y :=
    equal_score (fun _ => 1) h
  rwa [w_deg,w_deg,Nat.cast_inj] at he

def pairing (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] :
    Scalar I s K →ₗ[K] Scalar I s K →ₗ[K] K where
  toFun u := (lcoeff K 0).comp (action p K u)
  map_add' u v := by rw [map_add,LinearMap.comp_add]
  map_smul' c u := by rw [map_smul,LinearMap.comp_smul]; rfl

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma pair_one (p : ℕ) [Fact p.Prime] (f : Scalar I s K) :
    pairing p K 1 f = f.coeff 0 := by
  change (action p K 1 f).coeff _ = _
  rw [map_one,Module.End.one_apply]

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma paired (p : ℕ) [Fact p.Prime] (u v f : Scalar I s K) :
    pairing p K (u*v) f = pairing p K u (action p K v f) := by
  change (action p K (u*v) f).coeff 0 = _
  rw [map_mul,Module.End.mul_apply]
  rfl

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma pair_X (p : ℕ) [Fact p.Prime] (i : Slot I s) (f : Scalar I s K) :
    pairing p K (X i) f = f.coeff (key p i) := by
  change (action p K (X i) f).coeff 0 = _
  rw [operate]
  have hu (g : Scalar I s K) :
      run (RingHom.id K) (0 : Points I p s K) g = g.coeff 0 := by
    rw [← shift_null]
    simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]
  rw [← hu,at_jet]
  simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma raw (f : Scalar I s K) :
    f = ∑ x ∈ f.support, f.coeff x • mon K x := by
  conv_lhs => rw [as_sum f]
  exact sum_congr rfl (fun x _ => by rw [mon,smul_eq_C_mul,C_mul_monomial,mul_one])

variable [Fintype I] [PerfectRing K p]

set_option maxHeartbeats 4000000 in
theorem unique {n : ℕ} (hn : n ≤ p^(s+1)) (hd : Bound (deg p) ((n:ℤ)-1) f)
    (h : ∀ x : Expn I s, pairing p K (mon K x) f = 0) : f = 0 := by
  induction n generalizing f with
  | zero =>
    ext x
    change f.coeff x = 0
    apply notMem_support_iff.mp
    intro hx
    have he := hd _ hx
    rw [w_deg] at he
    omega
  | succ n ih =>
    have hh : Blind p (s+1) f := by
      intro i j hj
      let a : Slot I s := (i,⟨j,hj⟩)
      apply ih (Nat.le_of_succ_le hn)
      · have hu : Bound (deg p) (((↑(n+1:ℕ):ℤ)-1)-weight (deg p) (key p a))
            (jet p (key p a) f) := jet_bound 1 hd _
        apply hu.mono
        rw [w_deg,key_weight]
        have hp : 0 < wt p a := pow_pos (Fact.out : Nat.Prime p).pos _
        omega
      intro x
      have he := h (x+Finsupp.single a 1)
      rw [mon,monomial_add_single,pow_one,paired,operate] at he
      exact he
    obtain ⟨a,rfl⟩ := constants hh (fun x hx => by
      have he := hd _ hx
      rw [w_deg] at he
      omega)
    have he := h 0
    rw [show mon K (0 : Expn I s) = 1 from rfl,pair_one,coeff_C,ite_eq_left rfl] at he
    rw [he,map_zero]

end
end DistributionDegrees
end

section
namespace WittDual

set_option maxHeartbeats 4000000 in
private lemma bijectiveToDual {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (f : V →ₗ[F] Module.Dual F V) (h : Function.Injective f) :
    Function.Bijective f :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := F) (V := V) (V₂ := Module.Dual F V) (f := f)
    (Subspace.dual_finrank_eq (K := F) (V := V)).symm).mp h⟩
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p D : ℕ} [Fact p.Prime]
  {u f : Scalar I s K} {x : Expn I s}

def through (I : Type) (s p D : ℕ) (K : Type) [Field K] : Submodule K (Scalar I s K) :=
  { add_mem' h h' := Bound.add h h'
    carrier := {f | Bound (deg p) D f}
    zero_mem' := Bound.zero _ _
    smul_mem' c f h := by
      rw [smul_eq_C_mul]
      exact ((Bound.const _ c).mul h).mono (by omega) }

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma belongs : f ∈ through I s p D K ↔ ∀ x ∈ f.support, weight (wt p) x ≤ D := by
  change Bound _ _ _ ↔ _
  simp only [Bound,w_deg,Nat.cast_le]

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma basis_mem (K : Type) [Field K] (h : weight (wt p) x ≤ D) :
    mon K x ∈ through I s p D K :=
  (atom _ x 1).mono (by rw [w_deg,Nat.cast_le]; exact h)

set_option maxHeartbeats 4000000 in
lemma each (h : weight (wt p) x ≤ D) (i : Slot I s) : x i ≤ D := by
  by_cases hi : x i = 0
  · rw [hi]; exact Nat.zero_le _
  have hp := (Fact.out : Nat.Prime p).pos
  apply le_trans _ h
  rw [Finsupp.weight_apply,Finsupp.sum]
  refine le_trans ?_ (single_le_sum (f:=fun i => x i • wt p i) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hi))
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (pow_pos hp _)

variable [Fintype I]

instance through_finite : Module.Finite K (through I s p D K) := by
  let F := through I s p D K
  let E := Slot I s → Fin (D+1)
  let fromE : E → Expn I s := fun a => Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  let L : F →ₗ[K] (E → K) := LinearMap.pi (fun a => (lcoeff K (fromE a)).comp F.subtype)
  apply Module.Finite.of_injective L
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  ext x
  change f.val.coeff x = 0
  by_cases hx : x ∈ f.val.support
  · let a : E := fun i => ⟨x i,Nat.lt_succ_of_le (each (belongs.mp f.property x hx) i)⟩
    have he : x = fromE a := by ext i; rfl
    rw [he]
    exact congrFun hf a
  exact notMem_support_iff.mp hx

variable [Infinite K] [CharP K p] [PerfectRing K p]

omit [Fintype I] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma too_heavy (h : f ∈ through I s p D K) (hx : D < weight (wt p) x) :
    pairing p K (mon K x) f = 0 := by
  by_contra hn
  have hh := score_le (d:=(D:ℤ)) (fun _ => 1) h hn
  change weight (deg p) x ≤ _ at hh
  rw [w_deg,Nat.cast_le] at hh
  exact hx.not_ge hh

omit [Fintype I] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma too_large (h : u ∈ through I s p D K) (hx : D < weight (wt p) x) :
    pairing p K u (mon K x) = 0 := by
  conv_lhs => arg 1; rw [raw u]
  rw [map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro y hy
  rw [map_smul,LinearMap.smul_apply]
  have he : pairing p K (mon K y) (mon K x) = 0 := by
    by_contra hn
    exact hx.not_ge ((equal_weight hn) ▸ (belongs.mp h _ hy))
  rw [he,smul_zero]

abbrev Domain (I : Type) (s p D : ℕ) (K : Type) [Field K] := ↥(through I s p D K)

def restricted (I : Type) (s p D : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] :
    Domain I s p D K →ₗ[K] Domain I s p D K →ₗ[K] K :=
  (pairing p K).compl₁₂ (through I s p D K).subtype (through I s p D K).subtype

set_option maxHeartbeats 4000000 in
lemma full (hd : D < p^(s+1)) :
    Function.Bijective (restricted I s p D K).flip := by
  have hi : Function.Injective (restricted I s p D K).flip := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    apply DistributionDegrees.unique (n:=D+1) hd
    · simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact f.property
    intro x
    rcases le_or_gt (weight (wt p) x) D with hx|hx
    · exact DFunLike.congr_fun hf ⟨mon K x,basis_mem K hx⟩
    exact too_heavy f.property hx
  exact bijectiveToDual _ hi

set_option maxHeartbeats 4000000 in
lemma dual_full (hd : D < p^(s+1)) :
    Function.Bijective (restricted I s p D K) := by
  have hi : Function.Injective (restricted I s p D K) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext
    ext x
    obtain ⟨f,hf⟩ := (full (I:=I) (K:=K) hd).2
      ((lcoeff K x).comp (through I s p D K).subtype)
    exact (DFunLike.congr_fun hf u).symm.trans (DFunLike.congr_fun hu f)
  exact bijectiveToDual _ hi

def convert (hd : D < p^(s+1)) :
    (Scalar I s K →ₗ[K] K) →ₗ[K] Scalar I s K :=
  let V := through I s p D K
  let E := LinearEquiv.ofBijective _ (full (I:=I) (K:=K) hd)
  V.subtype.comp (E.symm.toLinearMap.comp (LinearMap.lcomp K K V.subtype))

set_option maxHeartbeats 4000000 in
lemma convert_small (hd : D < p^(s+1)) (F : Scalar I s K →ₗ[K] K) :
    convert hd F ∈ through I s p D K :=
  (LinearEquiv.ofBijective _ (full (I:=I) (K:=K) hd) |>.symm
    (F.comp (through I s p D K).subtype)).property

set_option maxHeartbeats 4000000 in
lemma represents (hd : D < p^(s+1)) (F : Scalar I s K →ₗ[K] K)
    (h : u ∈ through I s p D K) : pairing p K u (convert hd F) = F u :=
  DFunLike.congr_fun ((LinearEquiv.ofBijective _ (full (I:=I) (K:=K) hd)).apply_symm_apply
    (F.comp (through I s p D K).subtype)) ⟨u,h⟩

set_option maxHeartbeats 4000000 in
lemma expression (hd : D < p^(s+1)) (F : Scalar I s K →ₗ[K] K) :
    ∃ u ∈ through I s p D K, ∀ f ∈ through I s p D K, pairing p K u f = F f := by
  obtain ⟨u,hu⟩ := (dual_full hd).2 (F.comp (through I s p D K).subtype)
  exact ⟨u,u.property,fun f hf => DFunLike.congr_fun hu ⟨f,hf⟩⟩

set_option maxHeartbeats 4000000 in
lemma ext_right {g : Scalar I s K} (hd : D < p^(s+1))
    (hf : f ∈ through I s p D K) (hg : g ∈ through I s p D K)
    (h : ∀ u ∈ through I s p D K, pairing p K u f = pairing p K u g) : f = g := by
  have he : (restricted I s p D K).flip ⟨f,hf⟩ = (restricted I s p D K).flip ⟨g,hg⟩ :=
    LinearMap.ext fun u => h u.val u.property
  exact congrArg Subtype.val ((full hd).1 he)

set_option maxHeartbeats 4000000 in
lemma ext_left {v : Scalar I s K} (hd : D < p^(s+1))
    (hu : u ∈ through I s p D K) (hv : v ∈ through I s p D K)
    (h : ∀ f ∈ through I s p D K, pairing p K u f = pairing p K v f) : u = v := by
  have he : restricted I s p D K ⟨u,hu⟩ = restricted I s p D K ⟨v,hv⟩ :=
    LinearMap.ext fun f => h f.val f.property
  exact congrArg Subtype.val ((dual_full hd).1 he)

end
end WittDual
end

section
namespace DualSupport
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p D : ℕ} [Fact p.Prime]
  {u f : Scalar I s K} {x : Expn I s}

abbrev Form (I : Type) (s : ℕ) (K : Type) [Field K] :=
  Scalar I s K →ₗ[K] Scalar I s K →ₗ[K] K

def extract (v : Slot I s → ℤ) (b : ℤ) (f : Scalar I s K) :=
  ∑ x ∈ f.support, if weight v x = b then f.coeff x • mon K x else 0

set_option maxHeartbeats 4000000 in
lemma keep (v : Slot I s → ℤ) (f : Scalar I s K) (hx : x ∈ f.support) :
    extract v (weight v x) f ≠ 0 := by
  intro he
  have hh := congrArg (fun g : Scalar I s K => g.coeff x) he
  change (extract v (weight v x) f).coeff x = 0 at hh
  rw [extract,coeff_sum,sum_eq_single_of_mem x hx] at hh
  · rw [ite_eq_left rfl,mon,coeff_smul,coeff_monomial,ite_eq_left rfl,smul_eq_mul,mul_one] at hh
    exact mem_support_iff.mp hx hh
  intro y _ hy
  split
  · rw [mon,coeff_smul,coeff_monomial,ite_eq_right hy,smul_zero]
  rfl

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma cut (v : Slot I s → ℤ) (b : ℤ) (h : f ∈ through I s p D K) :
    extract v b f ∈ through I s p D K := by
  apply Submodule.sum_mem
  intro x hx
  split
  · exact Submodule.smul_mem _ _ (basis_mem K (belongs.mp h _ hx))
  exact Submodule.zero_mem _

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma find (G : Form I s K) (v : Slot I s → ℤ)
    (hG : ∀ y z, G (mon K y) (mon K z) ≠ 0 → weight v y = weight v z)
    (hT : Function.Injective (G.compl₁₂ (through I s p D K).subtype
      (through I s p D K).subtype).flip)
    (hf : f ∈ through I s p D K) (hx : x ∈ f.support) :
    ∃ y, weight v y = weight v x ∧ G (mon K y) f ≠ 0 := by
  by_contra! he
  have hb (y : Expn I s) : G (mon K y) (extract v (weight v x) f) = 0 := by
    rw [extract,map_sum]
    by_cases hy : weight v y = weight v x
    · refine Eq.trans ?_ (he y hy)
      conv_rhs => rw [raw f,map_sum]
      apply sum_congr rfl
      intro z _
      split
      · rfl
      rename_i hn
      have hz : G (mon K y) (mon K z) = 0 :=
        Classical.byContradiction fun hh => hn ((hG y z hh).symm.trans hy)
      rw [map_zero,map_smul,hz,smul_zero]
    apply sum_eq_zero
    intro z _
    split
    · rename_i hz
      have hn : G (mon K y) (mon K z) = 0 := Classical.byContradiction fun hh => hy ((hG y z hh).trans hz)
      rw [map_smul,hn,smul_zero]
    rw [map_zero]
  apply keep v f hx
  let H := G.compl₁₂ (through I s p D K).subtype (through I s p D K).subtype
  let z : Domain I s p D K := ⟨_,cut v (weight v x) hf⟩
  have hz : H.flip z = H.flip 0 := by
    rw [map_zero]
    apply LinearMap.ext
    intro u
    change G u.val (extract v (weight v x) f) = 0
    rw [raw u.val,map_sum,LinearMap.sum_apply]
    apply sum_eq_zero
    intro y _
    rw [map_smul,LinearMap.smul_apply,hb,smul_zero]
  exact congrArg Subtype.val (hT hz)

variable [Fintype I] [Infinite K] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 4000000 in
lemma left (hd : D < p^(s+1)) (h : u ∈ through I s p D K) (hx : x ∈ u.support)
    (a : I → ℤ) :
    ∃ y, weight (score p a) y = weight (score p a) x ∧ pairing p K u (mon K y) ≠ 0 :=
  find (pairing p K).flip (score p a) (fun _ _ he => (equal_score a he).symm)
    (dual_full hd).1 h hx

set_option maxHeartbeats 4000000 in
lemma right (hd : D < p^(s+1)) (h : f ∈ through I s p D K) (hx : x ∈ f.support)
    (a : I → ℤ) :
    ∃ y, weight (score p a) y = weight (score p a) x ∧ pairing p K (mon K y) f ≠ 0 :=
  find (pairing p K) (score p a) (fun _ _ he => equal_score a he)
    (full hd).1 h hx

set_option maxHeartbeats 4000000 in
lemma on_left (hd : D < p^(s+1)) (h : u ∈ through I s p D K) (hx : x ∈ u.support) :
    ∃ y, weight (wt p) y = weight (wt p) x ∧ pairing p K u (mon K y) ≠ 0 := by
  obtain ⟨y,he,hn⟩ := left hd h hx (fun _ => 1)
  change weight (deg p) y = weight (deg p) x at he
  rw [w_deg,w_deg,Nat.cast_inj] at he
  exact ⟨y,he,hn⟩

set_option maxHeartbeats 4000000 in
lemma on_right (hd : D < p^(s+1)) (h : f ∈ through I s p D K) (hx : x ∈ f.support) :
    ∃ y, weight (wt p) y = weight (wt p) x ∧ pairing p K (mon K y) f ≠ 0 := by
  obtain ⟨y,he,hn⟩ := right hd h hx (fun _ => 1)
  change weight (deg p) y = weight (deg p) x at he
  rw [w_deg,w_deg,Nat.cast_inj] at he
  exact ⟨y,he,hn⟩

end
end DualSupport
end

section
namespace LocalInverse
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools WittGrading PivotEnergy
open WittEvaluation JetBounds
open Finsupp (weight)
open SlotCounts (Slot Expn)
variable {α K : Type} [Field K] {p s N : ℕ} [Fact p.Prime]
variable {z : Points α p s K} {f g : Scalar α s K} {d : ℤ}

set_option maxHeartbeats 4000000 in
lemma positive (h : run (RingHom.id K) z f = 0) : High z 1 f := by
  apply high_iff.mpr
  intro x hx
  have he : x ≠ 0 := by
    intro he
    rw [he,mem_support_iff,shift_null,h] at hx
    exact hx rfl
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr he
  have hp := (Fact.out : Nat.Prime p).pos
  have hh := Finsupp.le_weight_of_ne_zero' (SlotCounts.wt p) (Finsupp.mem_support_iff.mp hi)
  rw [w_deg]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i.2.val hp.ne')).trans hh

set_option maxHeartbeats 4000000 in
lemma undo (z : Points α p s K) (f : Scalar α s K) : shift z (shift (-z) f) = f := by
  change run C (fun i => vars p (s+1) K i + change p (s+1) C (z i)) (shift (-z) f) = f
  rw [shift_run]
  simp only [Pi.neg_apply,map_neg,add_neg_cancel_right,run_vars]

variable [CharP K p] [Infinite K]

set_option maxHeartbeats 4000000 in
lemma shift_bound (z : Points α p s K) (h : Bound (deg p) d f) :
    Bound (deg p) d (shift z f) := by
  refine substitute h (g := fun i => vars p (s+1) K i + change p (s+1) C (z i)) ?_
  intro i
  apply Gr.add (Gr.indet (u := fun _ => 1) i) _ le_rfl
  intro j
  rw [change_apply]
  exact (Bound.const _ _).mono (by positivity)

set_option maxHeartbeats 4000000 in
lemma representative (N : ℕ) (z : Points α p s K) (f : Scalar α s K) :
    ∃ g, Bound (deg p) N g ∧ High z ((N:ℤ)+1) (f-g) := by
  let P := shift z f
  let B (x : Expn α s) := weight (deg p) x ≤ N
  let q := fun x => monomial x (P.coeff x)
  let A := ∑ x ∈ P.support with B x, q x
  have ha : Bound (deg p) N A := Bound.sum fun x hx => (atom _ _ _).mono (mem_filter.mp hx).2
  refine ⟨shift (-z) A,shift_bound _ ha,?_⟩
  rw [High,map_sub,undo]
  have he : A + ∑ x ∈ P.support with ¬ B x, q x = P :=
    (sum_filter_add_sum_filter_not ..).trans (support_sum_monomial_coeff P)
  rw [sub_eq_iff_eq_add'.mpr he.symm]
  apply Bound.sum
  intro x hx
  have h : ¬ weight (deg p) x ≤ N := (mem_filter.mp hx).2
  exact (atom _ _ _).mono (by rw [low_eq]; omega)

set_option maxHeartbeats 4000000 in
theorem inverse (N : ℕ) (h : run (RingHom.id K) z f ≠ 0) :
    ∃ g, Bound (deg p) N g ∧ High z ((N:ℤ)+1) (g*f-1) := by
  let c := (run (RingHom.id K) z f)⁻¹
  let t := 1 - C c * f
  have ht : High z 1 t := by
    apply positive
    rw [show t = 1 - C c * f from rfl,map_sub,map_one,map_mul,run_C,RingHom.id_apply]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ h).symm
  let g := (∑ i ∈ range (N+1), t^i) * C c
  have he : g*f-1 = -(t^(N+1)) := by
    have hh : C c*f = 1-t := (sub_sub_cancel ..).symm
    rw [show g = (∑ i ∈ range (N+1), t^i) * C c from rfl,
      mul_assoc,hh,geom_sum_mul_neg]
    abel
  have hg : High z ((N:ℤ)+1) (g*f-1) := by
    rw [he,High,map_neg]
    apply Bound.neg
    simpa only [High,Nat.cast_add,Nat.cast_one,mul_one] using ht.pow (N+1)
  obtain ⟨a,ha,hb⟩ := representative N z g
  refine ⟨a,ha,?_⟩
  rw [show a*f-1 = (g*f-1)-(g-a)*f by ring]
  exact hg.sub ((hb.mul (High.nonneg z f)).mono (by omega))

end
end LocalInverse
end

section
namespace WittEncoding
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittTools
open WittGrading (Gr vars place)
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K R : Type} [Fintype J] [Field K] [CommRing R]
  {s p D : ℕ} [Fact p.Prime] {A : I → J → ℤ}

def encode (A : I → J → ℤ) (z : Points J p s R) : Points I p s R :=
  fun i => ∑ j, (A i j : W p (s+1) R) * z j

def pull (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (A : I → J → ℤ) :
    Scalar I s K →ₐ[K] Scalar J s K :=
  WittGrading.subst (encode A (vars p (s+1) K))

set_option maxHeartbeats 4000000 in
lemma pull_at (A : I → J → ℤ) (z : Points J p s K) (f : Scalar I s K) :
    run (RingHom.id K) z (pull p s K A f) = run (RingHom.id K) (encode A z) f := by
  change run _ z (run C (encode A (vars p (s+1) K)) f) = _
  rw [run_nat]
  have hc : (run (RingHom.id K) z).comp C = RingHom.id K :=
    RingHom.ext (run_C _ z)
  simp only [encode,map_sum,map_mul,map_intCast,change_run,hc]
  rfl

set_option maxHeartbeats 4000000 in
lemma at_zero (p : ℕ) [Fact p.Prime] (f : Scalar I s K) :
    run (RingHom.id K) (0 : Points I p s K) f = f.coeff 0 := by
  rw [← shift_null]
  simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]

set_option maxHeartbeats 4000000 in
lemma pull_null (p : ℕ) [Fact p.Prime] (A : I → J → ℤ) (f : Scalar I s K) :
    (pull p s K A f).coeff 0 = f.coeff 0 := by
  rw [← at_zero p,pull_at,← at_zero p f]
  have he : encode A (0 : Points J p s K) = 0 := by ext i; simp [encode]
  rw [he]

set_option maxHeartbeats 4000000 in
lemma translate [Infinite K] (A : I → J → ℤ) (z : Points J p s K) (f : Scalar I s K) :
    shift z (pull p s K A f) = pull p s K A (shift (encode A z) f) := by
  apply run_ext p
  intro x
  rw [shift_run,pull_at,pull_at,shift_run]
  unfold encode
  simp only [map_sum,map_mul,map_intCast,mul_add,sum_add_distrib]

set_option maxHeartbeats 4000000 in
lemma base_pull (p : ℕ) [Fact p.Prime] (A : I → J → ℤ) (i : I) :
    pull p s K A (X (i,0)) = ∑ j, (A i j : Scalar J s K) * X (j,0) := by
  rw [pull,WittGrading.subst_X,← base_apply]
  simp only [encode,map_sum,map_mul,map_intCast,base_apply,WittGrading.coeff_vars]

variable [CharP K p] [Infinite K]

set_option maxHeartbeats 4000000 in
lemma preserve (p : ℕ) [Fact p.Prime] [CharP K p] (A : I → J → ℤ) (a : ℤ)
    {d : ℤ} {f : Scalar I s K} (h : Bound (place (fun _ => a) 0 p) d f) :
    Bound (place (fun _ => a) 0 p) d (pull p s K A f) := by
  apply WittGrading.substitute h
  intro i
  apply Gr.sum _ le_rfl
  intro j _
  exact ((Gr.int _ le_rfl _).mul (Gr.indet (u:=fun _ => a) j) le_rfl).mono (by simp)

set_option maxHeartbeats 4000000 in
lemma pull_grade (p : ℕ) [Fact p.Prime] [CharP K p] (A : I → J → ℤ)
    {x : Expn J s} {y : Expn I s}
    (h : x ∈ (pull p s K A (mon K y)).support) :
    weight (wt p) x = weight (wt p) y := by
  have h₁ : weight (deg p) x ≤ weight (deg p) y := preserve p A 1 (atom _ y 1) _ h
  have h₂ : weight (low p) x ≤ weight (low p) y := preserve p A (-1) (atom _ y 1) _ h
  rw [low_eq,low_eq] at h₂
  have he := le_antisymm h₁ (neg_le_neg_iff.mp h₂)
  rwa [w_deg,w_deg,Nat.cast_inj] at he

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma nonzero_key (p : ℕ) [Fact p.Prime] (i : Slot I s) : 0 ≠ key p i := by
  intro he
  have h := key_weight p i
  rw [← he,map_zero] at h
  exact (pow_ne_zero i.2.val (Fact.out : Nat.Prime p).ne_zero) h.symm

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma act_constant (p : ℕ) [Fact p.Prime] (u : Scalar I s K) (a : K) :
    action p K u (C a) = C (u.coeff 0 * a) := by
  induction u using MvPolynomial.induction_on with
  | C c => rw [constant,coeff_C,ite_eq_left rfl,smul_eq_C_mul,map_mul]
  | add u v hu hv =>
    rw [map_add,LinearMap.add_apply,hu,hv,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,add_mul,map_add]
  | mul_X u i ih =>
    have hz : jet p (key p i) (C a) = (0 : Scalar I s K) := by
      simp only [jet,series,run_C,RingHom.comp_apply,coeff_C,ite_eq_right (nonzero_key p i)]
    rw [map_mul,Module.End.mul_apply,operate,hz,map_zero,← constantCoeff_eq,
      map_mul constantCoeff,constantCoeff_X,mul_zero,zero_mul,map_zero]

def basic (p : ℕ) (K : Type) [Field K] (i : Slot I s) : Scalar I s K :=
  X (i.1,0) ^ (p^i.2.val)

omit [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma single (i j : Slot I s) :
    jet p (key p i) (basic p K j) = if j = i then 1 else 0 := by
  have he : series C (WittGrading.vars p (s+1) K) (X (j.1,0)) =
      (X (j.1,0) + C (X (j.1,0)) : MvPolynomial (Slot I s) (Scalar I s K)) := by
    rw [series,run_X,← base_apply,map_add,base_apply,base_apply,change_apply]
    rfl
  rw [jet,basic,show series C (vars p (s+1) K) (X (j.1,0) ^ p ^ j.2.val) =
      (series C (vars p (s+1) K) (X (j.1,0))) ^ p ^ j.2.val from map_pow _ _ _,he, add_pow_char_pow,← map_pow,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C,ite_eq_right (nonzero_key p i),add_zero,
    coeff_X_pow]
  have hp := (Fact.out : Nat.Prime p)
  have h : (Finsupp.single (j.1, (0:Fin (s+1))) (p^j.2.val) = key p i) ↔ j = i := by
    constructor
    · intro hx
      rw [key,Finsupp.single_eq_single_iff] at hx
      rcases hx with h|h
      · exact Prod.ext (Prod.mk.inj h.1).1 (Fin.ext (Nat.pow_right_injective hp.two_le h.2))
      exact absurd h.1 (pow_ne_zero _ hp.ne_zero)
    rintro rfl
    rfl
  simp only [h]

set_option maxHeartbeats 4000000 in
lemma first_part (p : ℕ) [Fact p.Prime] [CharP K p] (u : Scalar I s K) (j : Slot I s) :
    pairing p K u (basic p K j) = u.coeff (Finsupp.single j 1) := by
  induction u using MvPolynomial.induction_on with
  | C c =>
    change (action p K (C c) (basic p K j)).coeff 0 = _
    rw [constant,coeff_smul,basic,coeff_X_pow]
    have hn : 0 ≠ Finsupp.single j (1:ℕ) := by
      intro he
      simpa using DFunLike.congr_fun he j
    simp [coeff_C,(Fact.out : Nat.Prime p).ne_zero,hn]
  | add u v hu hv => rw [map_add,LinearMap.add_apply,hu,hv,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | mul_X u i ih =>
    rw [paired,operate,single,coeff_mul_X']
    by_cases hi : j = i
    · subst i
      rw [ite_eq_left rfl,ite_eq_left (by simp),tsub_self]
      change (action p K u 1).coeff 0 = _
      rw [← map_one (C : K →+* Scalar I s K),act_constant,mul_one,coeff_C,ite_eq_left rfl]
    simp [hi,Ne.symm hi]

omit [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma first_image (p : ℕ) [Fact p.Prime] [CharP K p] (A : I → J → ℤ) (i : I) (j : J)
    (t : Fin (s+1)) :
    (pull p s K A (basic p K (i,t))).coeff (key p (j,t)) = (A i j : K) := by
  rw [basic,map_pow,base_pull,sum_pow_char_pow,coeff_sum]
  have ha (a : J) : ((A i a : Scalar J s K) * X (a,0)) ^ p ^ t.val =
      C (A i a : K) * X (a,0) ^ p ^ t.val := by
    rw [mul_pow,← iterateFrobenius_def,map_intCast,map_intCast]
  simp_rw [ha,coeff_C_mul]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [coeff_X_pow,key]
  intro a _ ha'
  rw [coeff_X_pow,ite_eq_right,mul_zero]
  have hp := (Fact.out : Nat.Prime p)
  simp [key,Finsupp.single_eq_single_iff,ha',hp.ne_zero]

end
end WittEncoding
end

section
namespace EncodedTests
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [Infinite K]
  {s p D : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p] {A : I → J → ℤ}

def Layer {α : Type} (w : α → ℕ) (d : ℕ) (f : MvPolynomial α K) :=
  ∀ x ∈ f.support, weight w x = d

set_option maxHeartbeats 4000000 in
lemma pure_test (u : Scalar I s K) (j : Slot J s) (A : I → J → ℤ)
    (hu : u ∈ through I s p (wt p j) K)
    (he : ∀ f ∈ through I s p (wt p j) K,
      pairing p K u f = (pull p s K A f).coeff (key p j)) :
    Layer (wt p) (wt p j) u := by
  intro x hx
  have hd : wt p j < p^(s+1) :=
    Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j.2.isLt
  obtain ⟨y,hy,hn⟩ := DualSupport.on_left hd hu hx
  rw [he _ (basis_mem K (hy.le.trans (belongs.mp hu x hx)))] at hn
  exact hy.symm.trans ((pull_grade p A (mem_support_iff.mpr hn)).symm.trans (key_weight p j))

omit [Fintype I] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma extend (u : Scalar I s K) (j : Slot J s) (A : I → J → ℤ)
    (hu : u ∈ through I s p (wt p j) K)
    (he : ∀ f ∈ through I s p (wt p j) K,
      pairing p K u f = (pull p s K A f).coeff (key p j)) (f : Scalar I s K) :
    pairing p K u f = (pull p s K A f).coeff (key p j) := by
  have hm (x : Expn I s) (c : K) :
      pairing p K u (c • mon K x) = (pull p s K A (c • mon K x)).coeff (key p j) := by
    rw [map_smul,map_smul,coeff_smul]
    rcases le_or_gt (weight (wt p) x) (wt p j) with hx|hx
    · rw [he _ (basis_mem K hx)]
    have hn : key p j ∉ (pull p s K A (mon K x)).support :=
      fun ha => hx.ne ((key_weight p j).symm.trans (pull_grade p A ha))
    rw [too_large hu hx,notMem_support_iff.mp hn]
  rw [raw f,map_sum,map_sum,coeff_sum]
  exact sum_congr rfl fun x _ => hm _ _

set_option maxHeartbeats 4000000 in
theorem symbols (p s : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (A : I → J → ℤ) :
    ∃ E : Slot J s → Scalar I s K,
      (∀ i, Layer (wt p) (wt p i) (E i)) ∧
      (∀ i j t, (E (j,t)).coeff (Finsupp.single (i,t) 1) = (A i j : K)) ∧
      ∀ j f, pairing p K (E j) f = (pull p s K A f).coeff (key p j) := by
  have ht (j : Slot J s) : ∃ u ∈ through I s p (wt p j) K,
      ∀ f ∈ through I s p (wt p j) K,
        pairing p K u f = (pull p s K A f).coeff (key p j) := by
    have hd : wt p j < p^(s+1) :=
      Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt j.2.isLt
    exact expression hd ((lcoeff K (key p j)).comp (pull p s K A).toLinearMap)
  choose E hE he using ht
  have hh := fun j => extend (E j) j A (hE j) (he j)
  refine ⟨E,fun j => pure_test _ j A (hE j) (he j),?_,hh⟩
  intro i j t
  rw [← first_part p,hh,first_image]

omit [Fintype I] [PerfectRing K p] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma derivative (A : I → J → ℤ) (j : Slot J s) (u : Scalar I s K)
    (he : ∀ f, pairing p K u f = (pull p s K A f).coeff (key p j)) (f : Scalar I s K) :
    jet p (key p j) (pull p s K A f) = pull p s K A (action p K u f) := by
  apply run_ext p
  intro z
  rw [at_jet,WittEncoding.translate,← he,pull_at,← shift_null,displace]
  rfl

end
end EncodedTests
end

section
namespace GradedRetraction
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
open Finsupp (weight)

variable {α β γ K : Type} [Field K] {w : α → ℕ} {v : β → ℕ} {d e : ℕ}
  {f g : MvPolynomial α K}

def signed (a : ℤ) (w : α → ℕ) := fun i => a * (w i:ℤ)

set_option maxHeartbeats 4000000 in
lemma stat (a : ℤ) (w : α → ℕ) (x : α →₀ ℕ) :
    weight (signed a w) x = a * weight w x := by
  unfold signed
  rw [stat_mul,stat_nat]

set_option maxHeartbeats 4000000 in
lemma estimate (h : Layer w d f) (a : ℤ) :
    Bound (signed a w) (a*d) f := by
  intro x hx
  rw [stat,h _ hx]

set_option maxHeartbeats 4000000 in
lemma certify (h : ∀ a : ℤ, Bound (signed a w) (a*d) f) :
    Layer w d f := by
  intro x hx
  have h₁ := h 1 x hx
  have h₂ := h (-1) x hx
  rw [stat] at h₁ h₂
  omega

set_option maxHeartbeats 4000000 in
lemma basis (w : α → ℕ) (x : α →₀ ℕ) (c : K) :
    Layer w (weight w x) (monomial x c) := by
  intro y hy
  rw [mem_support_iff,coeff_monomial] at hy
  have h : x = y := Classical.byContradiction fun hn => hy (ite_eq_right hn)
  rw [h]

set_option maxHeartbeats 4000000 in
lemma basis_one (K : Type) [Field K] (w : α → ℕ) (x : α →₀ ℕ) :
    Layer w (weight w x) (mon K x) := basis _ _ _

set_option maxHeartbeats 4000000 in
lemma variable_at (K : Type) [Field K] (w : α → ℕ) (x : α) :
    Layer w (w x) (X x : MvPolynomial α K) :=
  certify fun _ => Bound.var _ _

set_option maxHeartbeats 4000000 in
lemma scalars (w : α → ℕ) (c : K) : Layer w 0 (C c) :=
  certify fun a => by simpa using Bound.const (signed a w) c

set_option maxHeartbeats 4000000 in
lemma empty (K : Type) [Field K] (w : α → ℕ) (d : ℕ) :
    Layer w d (0 : MvPolynomial α K) := certify fun _ => Bound.zero _ _

set_option maxHeartbeats 4000000 in
lemma add_at (hf : Layer w d f) (hg : Layer w d g) :
    Layer w d (f+g) := certify fun a => (estimate hf a).add (estimate hg a)

set_option maxHeartbeats 4000000 in
lemma sub_at (hf : Layer w d f) (hg : Layer w d g) :
    Layer w d (f-g) := certify fun a => (estimate hf a).sub (estimate hg a)

set_option maxHeartbeats 4000000 in
lemma sum_at {s : Finset β} {F : β → MvPolynomial α K}
    (h : ∀ i ∈ s, Layer w d (F i)) : Layer w d (∑ i ∈ s, F i) :=
  certify fun a => Bound.sum fun i hi => estimate (h i hi) a

set_option maxHeartbeats 4000000 in
lemma mul_at (hf : Layer w d f) (hg : Layer w e g) :
    Layer w (d+e) (f*g) := by
  apply certify
  intro a
  rw [Nat.cast_add,mul_add]
  exact (estimate hf a).mul (estimate hg a)

set_option maxHeartbeats 4000000 in
lemma pow_at (hf : Layer w d f) (m : ℕ) : Layer w (m*d) (f^m) := by
  apply certify
  intro a
  rw [Nat.cast_mul,mul_left_comm]
  exact (estimate hf a).pow _

set_option maxHeartbeats 4000000 in
lemma smul_at (hf : Layer w d f) (c : K) : Layer w d (c • f) := by
  rw [smul_eq_C_mul]
  simpa only [zero_add] using mul_at (scalars w c) hf

set_option maxHeartbeats 4000000 in
lemma subst_at {y : α → MvPolynomial β K} (hf : Layer w d f)
    (hy : ∀ i, Layer v (w i) (y i)) : Layer v d (aeval y f) :=
  certify fun a => (estimate hf a).substitute (fun i => estimate (hy i) a)

structure Retract (w : α → ℕ) (v : β → ℕ) (E : β → MvPolynomial α K)
    (D : ℕ) (limit : α → ℕ) where
  L : MvPolynomial α K →ₗ[K] MvPolynomial β K
  unit : L 1 = 1
  grade : ∀ {d f}, Layer w d f → Layer v d (L f)
  act : ∀ i {d f}, Layer w d f → v i + d ≤ D → L (E i * f) = X i * L f
  delete : ∀ i f, L (X i ^ limit i * f) = 0

variable {E : β → MvPolynomial α K} {D : ℕ} {limit : α → ℕ}

set_option maxHeartbeats 4000000 in
lemma lost (R : Retract w v E D limit) {x : α →₀ ℕ}
    (hx : R.L (mon K x) ≠ 0) (i : α) : x i < limit i := by
  by_contra! h
  apply hx
  have he : x - Finsupp.single i (limit i) + Finsupp.single i (limit i) = x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  rw [mon,← he,monomial_add_single,mul_comm,R.delete]

end
end GradedRetraction
end
