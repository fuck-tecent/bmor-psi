import Conjectures.Goldbach.FctQuartic.Part7Disks
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field Elliptic
noncomputable section
variable {p q : ℚ} {x y w : K}

theorem oddInt {m : ℤ} (ho : ¬2 ∣ m) : OddUnit (m:K) := by
  have h8 : 8 ∣ m^2-1 := by
    have h := ((Int.mod_modEq m 8).pow 2).symm.eq
    rcases (show m % 8=1 ∨ m % 8=3 ∨ m % 8=5 ∨ m % 8=7 by omega) with h'|h'|h'|h' <;>
      rw [h'] at h <;> norm_num at h <;> omega
  obtain ⟨i,hi⟩ := (show 2 ∣ m-1 by omega)
  obtain ⟨j,hj⟩ := h8
  refine ⟨(vtwo.right (vz i)).eq ?_,((vfour.mul vtwo).right (vz j)).eq ?_⟩
  · exact_mod_cast hi.symm
  · rw [show (4:K)*2=8 by norm_num]
    exact_mod_cast hj.symm

theorem OddUnit.div (hx : OddUnit x) (hy : OddUnit y) : OddUnit (x/y) := by
  constructor
  · apply ((hx.1.sub hy.1).div hy.1).eq
    have := hy.ne; field_simp; ring
  · apply ((hx.2.sub hy.2).div hy.2).eq
    have := hy.ne; field_simp; ring

theorem intRep {m : ℤ} (hm : m ≠ 0) :
    ∃ (n : ℕ) (u : ℤ), ¬2 ∣ u ∧ m=2^n*u := by
  obtain ⟨n,u,h,h'⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hm)
  have hh : (m.natAbs:ℤ)=2^n*(u:ℤ) := by exact_mod_cast h'
  have hu := Nat.odd_iff.mp h
  rcases le_total 0 m with he|he
  · exact ⟨n,u,by omega,by omega⟩
  · exact ⟨n,-(u:ℤ),by omega,by rw [mul_neg]; omega⟩

theorem normal (hq : q ≠ 0) :
    (∃ (n : ℕ) (p : ℚ), OddUnit (p:K) ∧ (q:K)=a^(5*(n+1))*(p:K)) ∨
    (∃ (n : ℕ) (p : ℚ), OddUnit (p:K) ∧ (q:K)⁻¹=a^(5*n)*(p:K)) := by
  obtain ⟨i,u,hu,hi⟩ := intRep (show q.num ≠ 0 by simpa using hq)
  obtain ⟨j,v,hv,hj⟩ := intRep (show (q.den:ℤ) ≠ 0 by exact_mod_cast q.den_nz)
  have hq' : (q:K)=(2^i*(u:K))/(2^j*(v:K)) := by
    have h0 : q=(q.num:ℚ)/(q.den:ℚ) := (Rat.num_div_den q).symm
    have h1 : (q:K)=(q.num:K)/(q.den:K) := by
      simpa using congrArg (fun z : ℚ => (z:K)) h0
    rw [h1,hi,show (q.den:K)=2^j*(v:K) by exact_mod_cast hj]
    push_cast; rfl
  rcases lt_or_ge j i with h|h
  · obtain ⟨n,hn⟩ : ∃ n, i=j+(n+1) := ⟨i-j-1,by omega⟩
    left; refine ⟨n,(u:ℚ)/v,by push_cast; exact (oddInt hu).div (oddInt hv),?_⟩
    rw [hq',hn,pow_add,pow_mul,a_relation]
    push_cast; field_simp
  · obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le h
    right; refine ⟨n,(v:ℚ)/u,by push_cast; exact (oddInt hv).div (oddInt hu),?_⟩
    rw [hq',hn,pow_add,pow_mul,a_relation,inv_div]
    push_cast; field_simp

theorem next (hp : OddUnit (p:K)) (hne : p ≠ -1) :
    ∃ (n : ℕ) (u : ℚ), OddUnit (u:K) ∧ (p:K)+1=a^(5*(n+1))*(u:K) := by
  have ht : p+1 ≠ 0 := by intro h; apply hne; linarith
  rcases normal ht with ⟨n,u,hu,he⟩|⟨n,u,hu,he⟩
  · exact ⟨n,u,hu,by simpa using he⟩
  · have h : V 1 ((p+1:ℚ):K) := ((hp.1.add vtwo).down (by decide : 1 ≤ 5)).eq
      (by push_cast; ring)
    have h0 : ((p+1:ℚ):K) ≠ 0 := by exact_mod_cast ht
    have hv : V 0 (((p+1:ℚ):K)⁻¹) := by rw [he]; exact (vpow _).int.right hu.int
    exact (notV ((h.right hv).eq (mul_inv_cancel₀ h0))).elim

theorem casesChart (hq : q ≠ 0) :
    (∃ (n : ℕ) (p : ℚ), OddUnit (p:K) ∧ (q:K)/a^3=a^(2+5*n)*(p:K)) ∨
    (∃ (n : ℕ) (p : ℚ), OddUnit (p:K) ∧ ((q:K)/a^3)⁻¹=a^(3+5*n)*(p:K)) := by
  rcases normal hq with ⟨n,p,hp,he⟩|⟨n,p,hp,he⟩
  · left; refine ⟨n,p,hp,?_⟩
    rw [div_eq_iff (pow_ne_zero _ an),he,show 5*(n+1)=2+5*n+3 by omega,pow_add _ _ 3]
    ring
  · right; refine ⟨n,p,hp,?_⟩
    rw [inv_div,div_eq_mul_inv,he,pow_add]; ring


theorem minusTwoBase : (1-a-a^2)^2=emb 1*Q (-a^2) := by
  rw [map_one]
  unfold Q
  linear_combination (a-a^3)*a_relation

theorem firstAway (hq : q ≠ 0) (h2 : q ≠ -2)
    (hw : w^2=emb 1*Q ((q:K)/a^3)) : False := by
  rcases casesChart hq with ⟨n,p,hp,he⟩|⟨n,p,hp,he⟩
  · rw [he] at hw
    cases n with
    | zero =>
      have hn : p ≠ -1 := by
        intro h
        apply h2
        have hh : (q:K) = -2 := by
          rw [div_eq_iff (pow_ne_zero _ an)] at he
          rw [he,h]; push_cast
          norm_num
          linear_combination a_relation
        exact_mod_cast hh
      obtain ⟨n,u,hu,hn'⟩ := next hp hn
      rw [show a^(2+5*0)*(p:K)= -a^2+a^(7+5*n)*(u:K) by
        rw [show 7+5*n=2+5*(n+1) by omega,pow_add a 2 (5*(n+1)), mul_assoc,← hn']
        norm_num; ring] at hw
      cases n with
      | zero => exact short dOne (vpow 2).neg minusTwoBase hw hu (.inr (.inl rfl))
      | succ n =>
        rw [show 7+5*(n+1)=12+5*n by omega] at hw
        exact firstDisk (vpow 2).neg minusTwoBase (.inr rfl) hw hu
    | succ n =>
      rw [show 2+5*(n+1)=7+5*n by omega,←zero_add (a^(7+5*n)*(p:K))] at hw
      cases n with
      | zero => exact short dOne zeroTwo (v:=1) (by simp [Q]) hw hp (.inr (.inl rfl))
      | succ n =>
        rw [show 7+5*(n+1)=12+5*n by omega] at hw
        exact firstDisk zeroTwo (v:=1) (by simp [Q]) (.inl rfl) hw hp
  · have h0 := div_ne_zero (show (q:K) ≠ 0 by exact_mod_cast hq) (pow_ne_zero 3 an)
    have hw' := recQ h0 hw
    rw [he,←zero_add (a^(3+5*n)*(p:K))] at hw'
    rcases n with _|(_|n)
    · exact short dOne zeroTwo (v:=1) (by simp [Q]) hw' hp (.inl rfl)
    · exact short dOne zeroTwo (v:=1) (by simp [Q]) hw' hp (.inr (.inr rfl))
    · rw [show 3+5*(n+2)=13+5*n by omega] at hw'
      exact reciprocalDisk hw' hp

theorem secondAway (hq1 : q ≠ -1) (hw : w^2=emb f*Q ((q:K)/a^3)) : False := by
  by_cases hq : q = 0
  · exact noTwistFar hw (by simp [hq,vzero])
  rcases casesChart hq with ⟨n,p,hp,he⟩|⟨n,p,hp,he⟩
  · rw [he] at hw
    cases n with
    | zero => exact noTwistNear hw hp
    | succ n => exact noTwistFar hw (((vpow _).right hp.int).down (by omega))
  · have h0 := div_ne_zero (show (q:K) ≠ 0 by exact_mod_cast hq) (pow_ne_zero 3 an)
    have hw' := recQ h0 hw
    rw [he] at hw'
    cases n with
    | succ n => exact noTwistFar hw' (((vpow _).right hp.int).down (by omega))
    | zero =>
      have hn : p ≠ -1 := by
        intro h
        apply hq1
        have hh : (q:K) = -1 := by
          rw [inv_div,h] at he
          rw [div_eq_iff (by exact_mod_cast hq : (q:K) ≠ 0)] at he
          apply mul_left_cancel₀ (pow_ne_zero 3 an)
          push_cast at he
          norm_num at he
          linear_combination he
        exact_mod_cast hh
      obtain ⟨n,u,hu,hn'⟩ := next hp hn
      rw [show a^(3+5*0)*(p:K)= -a^3+a^(8+5*n)*(u:K) by
        rw [show 8+5*n=3+5*(n+1) by omega,pow_add a 3 (5*(n+1)), mul_assoc,← hn']
        norm_num; ring] at hw'
      cases n with
      | zero =>
        obtain ⟨v,hv⟩ := twistBase
        exact short dTwo ((vpow 3).neg.down (by decide)) hv hw' hu (.inr (.inr rfl))
      | succ n =>
        rw [show 8+5*(n+1)=13+5*n by omega] at hw'
        exact oddTwist hw' hu

end
end FctQuarticProof.DyadicFive.Halving
