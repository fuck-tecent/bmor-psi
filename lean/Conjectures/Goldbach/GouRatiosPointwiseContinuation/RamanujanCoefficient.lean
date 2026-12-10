import Mathlib
open scoped Topology
open Complex Set Filter ArithmeticFunction
namespace GouRamanujanCoefficient
noncomputable section

def ramanujan (q h:ℕ) : ℂ := ∑d∈(q.gcd h).divisors,(d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ)

theorem divisor_coefficient {q:ℕ} (hq:0<q) (h:ℕ) :
    (∑d∈q.divisors,if q/d∣h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0)=
      ramanujan q h/(q:ℂ) := by
  have he: (∑d∈q.divisors,if q/d∣h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0)=
      ∑d∈q.divisors,if d∣h then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ)/(q:ℂ) else 0:=by
    rw [← Nat.sum_div_divisors (f:=fun d:ℕ=>if q/d∣h then (ArithmeticFunction.moebius d:ℂ)/(d:ℂ) else 0)]
    apply Finset.sum_congr rfl
    intro d hd
    have hdq:d∣q:=Nat.dvd_of_mem_divisors hd
    have hd0:0<d:=Nat.pos_of_mem_divisors hd
    have hqd:0<q/d:=Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have hmul:d*(q/d)=q:=Nat.mul_div_cancel' hdq
    have hback:q/(q/d)=d:=Nat.div_div_self hdq hq.ne'
    rw [hback]
    split_ifs
    · have hmulC:(d:ℂ)*((q/d:ℕ):ℂ)=(q:ℂ):=by exact_mod_cast hmul
      apply (div_eq_div_iff (by exact_mod_cast hqd.ne') (by exact_mod_cast hq.ne')).mpr
      rw [← hmulC]
      ring
    · rfl
  rw [he]
  have hf:q.divisors.filter (fun d=>d∣h)=(q.gcd h).divisors:=by
    ext d
    simp only [Finset.mem_filter,Nat.mem_divisors]
    have hg:q.gcd h≠0:=by exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left h hq)
    simp only [Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdq,_⟩,hdh⟩; exact ⟨⟨hdq,hdh⟩,hg⟩
    · rintro ⟨⟨hdq,hdh⟩,_⟩; exact ⟨⟨hdq,hq.ne'⟩,hdh⟩
  rw [← Finset.sum_filter,hf,← Finset.sum_div]
  rfl

end
end GouRamanujanCoefficient
