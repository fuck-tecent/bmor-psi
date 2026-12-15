import Conjectures.Goldbach.Anon16Fermat5p31.Part10Tools
import Conjectures.Goldbach.Anon16Fermat5p31.Part10DHigherNorm

namespace Fermat531.D31.Higher
open Fermat511.NormCert NumberField Ideal Fermat531.Certificate
open scoped nonZeroDivisors

/-- Clear the denominators of the integral basis by multiplying by 5^18. -/
def scale : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: u => (c * 5^(18 - 18*i/31)) :: scale (i+1) u

theorem scale_dvd (u : List ℤ) (i : ℕ) :
    (5:𝓞 K)^18 ∣ lambda^i * valAt lambda (scale i u) := by
  induction u generalizing i with
  | nil => simp [scale,valAt]
  | cons c u ih =>
    rw [scale,valAt,mul_add]
    apply dvd_add
    · rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_left_comm,mul_comm (lambda ^ _)]
      exact dvd_mul_of_dvd_right (scale_term _ _ (by omega)) _
    · rw [←mul_assoc,←pow_succ]
      exact ih _

theorem scaled_integral (u : List ℤ) :
    (5:𝓞 K)^18 ∣ valAt lambda (scale 0 u) := by
  simpa only [pow_zero,one_mul] using scale_dvd u 0

def valid (q : ℕ) (u : List ℤ) : Bool :=
  let v := scale 0 u
  2 * mass v ^ 31 < modulus && size v == (5^18)^31 * q

def fold31 (v : List ℤ) :=
  plus (v.take 31) ((v.drop 31).map (radicand 18 * ·))

/-- Include the linear factor to cover the entire defining polynomial. -/
def prod31 (r : ℕ) : List (List ℤ) → List ℤ
  | [] => [-(r:ℤ),1]
  | u :: us => fold31 (times (scale 0 u) (prod31 r us))

def Checked (p q r : ℕ) : Prop :=
  ∃ us : List (List ℤ), (us.all (valid q) &&
    (prod31 r us).all fun c => c % (p:ℤ) == 0) = true

theorem pure_eq : lambda^31 = (radicand 18:𝓞 K) := by
  simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using lambda_pow

theorem fold_eval (v : List ℤ) :
    valAt lambda (fold31 v) = valAt lambda v := by
  rw [fold31,valAt_plus,valAt_scale]
  have h := valAt_append lambda (v.take 31) (v.drop 31)
  rw [List.take_append_drop] at h
  by_cases hc : 31 ≤ v.length
  · rw [List.length_take_of_le hc,pure_eq] at h
    exact h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

variable {P : (Ideal (𝓞 K))⁰} {p q r d : ℕ}

theorem five_not_mem (hc : Candidate 18 P) : (5:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
  intro h
  apply hc.2.2.1
  rw [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ h 18 (by decide))

theorem prime_mem (hc : Candidate 18 P) (hq : absNorm (P:Ideal (𝓞 K)) = p^d) :
    (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) := by
  have h := Ideal.absNorm_mem (P:Ideal (𝓞 K))
  rw [hq,Nat.cast_pow] at h
  exact (Ideal.isPrime_of_prime hc.1).mem_of_pow_mem d h

theorem eval_mem (hp : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) {v : List ℤ}
    (h : v.all (fun c => c % (p:ℤ) == 0) = true) :
    valAt lambda v ∈ (P:Ideal (𝓞 K)) := by
  induction v with
  | nil => exact Ideal.zero_mem _
  | cons c v ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [valAt]
    apply Ideal.add_mem _ _ (Ideal.mul_mem_left _ _ (ih h.2))
    obtain ⟨a,ha⟩ := Int.dvd_of_emod_eq_zero h.1
    rw [ha,Int.cast_mul,Int.cast_natCast]
    exact Ideal.mul_mem_right _ _ hp

theorem row_relation (hc : Candidate 18 P) (hq : absNorm (P:Ideal (𝓞 K)) = q)
    (hl : 1 < q) {u : List ℤ} (hv : valid q u = true)
    (hm : valAt lambda (scale 0 u) ∈ (P:Ideal (𝓞 K))) : Relation P := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨a,ha⟩ := scaled_integral u
  have hP := Ideal.isPrime_of_prime hc.1
  have hmem : a ∈ (P:Ideal (𝓞 K)) := by
    rw [ha] at hm
    exact (hP.mem_or_mem hm).resolve_left (fun h => five_not_mem hc (hP.mem_of_pow_mem 18 h))
  have he := (size_eq _ hv.1).symm.trans hv.2
  rw [ha,map_mul,Int.natAbs_mul,←absNorm_span_singleton,
    show (5:𝓞 K)^18 = ((5^18:ℕ):𝓞 K) by rw [Nat.cast_pow,Nat.cast_ofNat],
    absNorm_span_natCast,RingOfIntegers.rank,field_degree] at he
  have hn := Nat.eq_of_mul_eq_mul_left (by decide : 0 < (5^18)^31) he
  apply relation_of_small hmem
  · rw [hn]
    omega
  · rw [hn,hq]
    exact lt_self_pow₀ hl (by decide)

theorem Checked.relation (hc : Candidate 18 P) (hh : highNorm (absNorm (P:Ideal (𝓞 K))))
    (hq : absNorm (P:Ideal (𝓞 K)) = p^d) (hl : 1 < p^d) (ht : Checked p (p^d) r) :
    Relation P := by
  obtain ⟨us,ht⟩ := ht
  obtain ⟨hv,hz⟩ := Bool.and_eq_true _ _ |>.mp ht
  have hm := eval_mem (prime_mem hc hq) hz
  clear hz ht
  induction us with
  | nil =>
    apply (high_not_linear field_degree pure_eq hc hh r _).elim
    simpa [prod31,valAt,sub_eq_add_neg,add_comm] using hm
  | cons u us ih =>
    rw [prod31,fold_eval,valAt_times] at hm
    rw [List.all_cons,Bool.and_eq_true] at hv
    rcases (Ideal.isPrime_of_prime hc.1).mem_or_mem hm with h|h
    · exact row_relation hc hq hl hv.1 h
    · exact ih hv.2 h

end Fermat531.D31.Higher
