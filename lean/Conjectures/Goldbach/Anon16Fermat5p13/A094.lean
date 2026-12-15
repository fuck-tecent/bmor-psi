import Conjectures.Goldbach.Anon16Fermat5p13.A088

/- Adapted from Anon16Fermat5p11.Part094 by bangbangcow. -/
namespace F513Half.COverlap
open Polynomial GoodTwo CLocalTwo
open LocalTwo (B)
noncomputable section

/-- Stop at the first ideal which cannot be halved, or at the requested depth. -/
theorem maximal (k : ℕ) (I : Ideal Rational) (hi : Good I) :
    ∃ (n : ℕ) (L : Ideal Rational) (u : Integral),
      n ≤ k ∧ (n=k ∨ ¬ HasHalf L) ∧ Good L ∧ CLocalTwo.red u ≠ 0 ∧
      (∃ p : B[X], p.Monic ∧ u ∣ affine p) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) := by
  let _ := ASDomain chartThirteen
  induction k generalizing I with
  | zero =>
    refine ⟨0,I,1,le_rfl,Or.inl rfl,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
    rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]
  | succ k ih =>
    by_cases h : HasHalf I
    · obtain ⟨J,v,hJ,hv,⟨p,hp,hvp⟩,hstep⟩ := integralHalf I hi h
      obtain ⟨n,L,u,hn,hstop,hL,hu,⟨q,hq,huq⟩,hit⟩ := ih J hJ
      refine ⟨n+1,L,u^2*v,Nat.succ_le_succ hn,hstop.imp_left (fun e => by omega),
        hL,?_,⟨q^2*p,(hq.pow _).mul hp,?_⟩,?_⟩
      · rw [map_mul,map_pow];exact mul_ne_zero (pow_ne_zero 2 hu) hv
      · rw [map_mul,map_pow];exact mul_dvd_mul (pow_dvd_pow_of_dvd huq _) hvp
      · rw [pow_succ (2:ℕ) n,pow_mul,hit,mul_pow,hstep,
          ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow]
        ring
    · refine ⟨0,I,1,Nat.zero_le _,Or.inr h,hi,by simp,⟨1,monic_one,one_dvd _⟩,?_⟩
      rw [pow_zero,pow_one,Ideal.span_singleton_eq_top.mpr isUnit_one,Ideal.top_mul]

end
end F513Half.COverlap
