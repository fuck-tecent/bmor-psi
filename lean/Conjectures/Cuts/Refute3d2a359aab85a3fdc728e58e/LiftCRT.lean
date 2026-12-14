import Conjectures.Cuts.Refute3d2a359aab85a3fdc728e58e.LiftBase

namespace LiftTail
open Finset

private theorem rootLocal {p : ℕ} (hp : p.Prime) (hm : Nat.mod p 4 = 1) :
    ∃ a : ℕ, p^2 ∣ a^2 + 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨z,e⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (fun h => (by decide : (1:ℕ) ≠ 3) (hm.symm.trans h))
  have h : p ∣ z.val^2 + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      ZMod.natCast_zmod_val,sq,← e,neg_add_cancel]
  refine ⟨z.val*(z.val^2+3),?_⟩
  rw [show (z.val*(z.val^2+3))^2+4=(z.val^2+1)^2*(z.val^2+4) by ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _

theorem root {t Q : ℕ} {P : Finset ℕ} (hp : Params t Q P) : ∃ A : ℕ, Root P A := by
  have f := hp.2.2.2
  choose! a h using fun p (e : p ∈ P) => rootLocal (f p e).1 (f p e).2.1
  obtain ⟨A,u⟩ := Nat.chineseRemainderOfFinset a (fun p => p^2) P
    (fun p e => pow_ne_zero 2 (f p e).1.ne_zero)
    (fun p ep q eq ne => ((Nat.coprime_primes (f p ep).1 (f q eq).1).mpr ne).pow 2 2)
  refine ⟨A,fun p e => Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact (((u p e).pow 2).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr (h p e))

private theorem liftDiv {x y p A : ℕ} (pp : p.Prime) (po : Nat.mod p 4 = 1)
    (ha : p^2 ∣ A^2+4) (s : x+y ≡ A [MOD p^2]) (e : 2*x ≡ A [MOD p]) :
    p^2 ∣ x*y+1 := by
  have r : p^2 ∣ (x+y)^2+4 :=
    Nat.modEq_zero_iff_dvd.mp (((s.pow 2).add_right 4).trans (Nat.modEq_zero_iff_dvd.mpr ha))
  have v : x ≡ y [MOD p] := by
    have b := e.trans (s.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))).symm
    rw [two_mul] at b
    exact Nat.ModEq.add_left_cancel' _ b
  have q : Nat.Coprime (p^2) 4 := ((Nat.coprime_primes pp Nat.prime_two).mpr (by rintro rfl; exact (by decide : Nat.mod 2 4 ≠ 1) po)).pow 2 2
  apply q.dvd_of_dvd_mul_left
  rw [← Int.ofNat_dvd] at r ⊢
  push_cast at r ⊢
  have w := pow_dvd_pow_of_dvd (Nat.modEq_iff_dvd.mp v) 2
  rw [show (4:ℤ)*(x*y+1)=(x+y)^2+4-((y:ℤ)-x)^2 by ring]
  exact dvd_sub r w

private theorem liftRatio {p n : ℕ} (hn : 0 < n) (d : p^2 ∣ n) :
    (p:ℝ) ≤ (n:ℝ)/(R n:ℝ) := by
  have rp : 0 < R n := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  apply (le_div_iff₀ (by exact_mod_cast rp : 0 < (R n:ℝ))).mpr
  suffices p*R n ≤ n by exact_mod_cast this
  obtain ⟨k,h⟩ := d
  have nz : p*k ≠ 0 := by
    intro a
    rw [h,sq,mul_assoc,a,mul_zero] at hn
    omega
  have c : R n ∣ p*k := by
    apply (Nat.prod_primeFactors_dvd_iff nz).mpr
    intro l hl
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hl
    rw [h] at dv
    apply Nat.mem_primeFactors.mpr
    refine ⟨pr,?_,nz⟩
    rcases pr.dvd_mul.mp dv with e|e
    · exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow e) _
    exact dvd_mul_of_dvd_right e _
  apply Nat.le_of_dvd hn
  exact (Nat.mul_dvd_mul_left p c).trans (by rw [← mul_assoc,← sq,← h])

theorem hit {t X Q A x y r : ℕ} {P : Finset ℕ} (hp : Params t Q P) (ha : Root P A)
    (hx : X=2^(t^4)) (xb : x ∈ Finset.Icc X (2*X)) (yb : y ∈ Finset.Icc X (2*X))
    (xr : Nat.mod x Q = Nat.mod r Q) (yr : Nat.mod y Q = Nat.mod (A+Q-r) Q) (rl : r<Q)
    (bad : ∃ p∈P, 2*r ≡ A [MOD p]) : Loss (x+y) x := by
  obtain ⟨p,e,b⟩ := bad
  obtain ⟨pp,po,pl,_⟩ := hp.2.2.2 p e
  have dv : p^2 ∣ Q := by rw [hp.2.2.1];exact dvd_prod_of_mem _ e
  have sx : x+y ≡ A [MOD Q] := by
    have w := (show x ≡ r [MOD Q] from xr).add (show y ≡ A+Q-r [MOD Q] from yr)
    rw [show r+(A+Q-r)=A+Q by omega] at w
    exact w.trans (by simp [Nat.ModEq])
  have ex := ((show x ≡ r [MOD Q] from xr).of_dvd
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans dv)).mul_left 2
  have h := liftDiv pp po (ha p e) (sx.of_dvd dv) (ex.trans b)
  have Xp : 0 < X := by rw [hx];positivity
  obtain ⟨xl,xu⟩ := mem_Icc.mp xb
  obtain ⟨yl,yu⟩ := mem_Icc.mp yb
  unfold Loss D
  rw [Nat.add_sub_cancel_left]
  apply Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < x+y by omega)))
  apply le_trans _ (liftRatio (Nat.succ_pos _) h)
  have h1 : ((x+y:ℕ):ℝ) ≤ (2:ℝ)^(t^4+2) := by
    exact_mod_cast (show x+y ≤ 2^(t^4+2) by rw [pow_add,← hx]; norm_num;omega)
  refine (Real.log_le_log (by exact_mod_cast (show 0 < x+y by omega)) h1).trans ?_
  rw [Real.log_pow]
  have tw : 1 ≤ t^4 := Nat.one_le_pow _ _ (by have := hp.1;omega)
  have hi : ((t^4+2:ℕ):ℝ) ≤ p := by exact_mod_cast (show t^4+2 ≤ p by omega)
  exact (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1)).trans hi

end LiftTail
