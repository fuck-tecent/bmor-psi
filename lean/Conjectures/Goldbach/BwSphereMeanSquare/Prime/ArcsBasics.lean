import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Base

namespace SpBWA.Farey
open Finset SpBW
noncomputable section

-- Harmonic estimates adapted from Conjectures.Goldbach.ReflectedMajorSharpFloor.
/- The finite harmonic-product and reciprocal-totient estimates are adapted from
DeepThreeQuartersExceptionalZeroCriterion, based on Goldbach Research PR #1810. -/
private theorem harm_prod (s : Finset ℕ) :
    (∀ p ∈ s, 2 ≤ p) → ∏ p ∈ s, (p:ℝ) / ((p:ℝ) - 1) ≤ (s.card : ℝ) + 1 := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro h2
    have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have ha2 : 2 ≤ a := h2 a (Finset.mem_insert_self _ _)
    have ih' := ih (fun p hp => h2 p (Finset.mem_insert_of_mem hp))
    have hsub : s ⊆ Finset.Ico 2 a := by
      intro x hx
      rw [Finset.mem_Ico]
      exact ⟨h2 x (Finset.mem_insert_of_mem hx), hlt x hx⟩
    have hk : s.card ≤ a - 2 := by
      have := Finset.card_le_card hsub
      simpa using this
    have hk' : (s.card : ℝ) + 2 ≤ a := by
      have : s.card + 2 ≤ a := by omega
      exact_mod_cast this
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha2
    have hpos : (0:ℝ) < (a:ℝ) - 1 := by linarith
    have hP : 0 ≤ ∏ p ∈ s, (p:ℝ) / ((p:ℝ) - 1) := by
      apply Finset.prod_nonneg
      intro p hp
      have : (2:ℝ) ≤ p := by exact_mod_cast h2 p (Finset.mem_insert_of_mem hp)
      apply div_nonneg <;> linarith
    have hfrac : (a:ℝ) / ((a:ℝ) - 1) * ((s.card : ℝ) + 1) ≤ (s.card : ℝ) + 1 + 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
    calc (a:ℝ) / ((a:ℝ) - 1) * ∏ p ∈ s, (p:ℝ) / ((p:ℝ) - 1)
        ≤ (a:ℝ) / ((a:ℝ) - 1) * ((s.card : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left ih' (by positivity)
      _ ≤ _ := hfrac

theorem totient_ratio_le_four_log (q : ℕ) (hq : 0 < q) :
    (q:ℝ) / (q.totient : ℝ) ≤ 4 * Real.log ((q + 2 : ℕ) : ℝ) := by
  have hprime : ∀ p ∈ q.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hh := harm_prod q.primeFactors hprime
  have hid := Nat.totient_mul_prod_primeFactors q
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hP : (0:ℝ) < ∏ p ∈ q.primeFactors, (p:ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hprime p hp
    linarith
  have hP1 : (0:ℝ) < ∏ p ∈ q.primeFactors, ((p:ℝ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have : (2:ℝ) ≤ p := by exact_mod_cast hprime p hp
    linarith
  have hid' : (q.totient : ℝ) * ∏ p ∈ q.primeFactors, (p:ℝ)
      = (q:ℝ) * ∏ p ∈ q.primeFactors, ((p:ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hid
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
    simp
  have heq : (q:ℝ) / (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) / ((p:ℝ) - 1) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hφ.ne' hP1.ne']
    linarith
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ hprime
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog2 : (1:ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have hk : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log ((q + 2 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have : ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ q.primeFactors.card ≤ q + 2)
    simpa using this
  have hL : (1:ℝ) / 2 ≤ Real.log ((q + 2 : ℕ) : ℝ) := by
    refine hlog2.trans (Real.log_le_log (by norm_num) ?_)
    exact_mod_cast (by omega : 2 ≤ q + 2)
  have hc : (0:ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  rw [heq]
  have : (q.primeFactors.card : ℝ) * (1 / 2) ≤ q.primeFactors.card * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 hc
  linarith


theorem c_bound {q : ℕ} {H C X : ℝ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ H)
    (hh : H ≤ C * X) (hc : C + 3 ≤ X) (hx : 16 ≤ X) :
    |c q| * q ≤ 8 * Real.log X := by
  have hm : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hp' : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have hx' : 0 < X := by linarith
  rw [c, abs_div, abs_of_pos hp']
  calc
    _ ≤ 1 / (q.totient:ℝ) * q := by gcongr
    _ = (q:ℝ) / q.totient := by ring
    _ ≤ 4 * Real.log ((q + 2 : ℕ) : ℝ) := totient_ratio_le_four_log q hp
    _ ≤ 4 * Real.log (X^2) := by
      apply mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by norm_num)
      push_cast
      nlinarith
    _ = 8 * Real.log X := by rw [Real.log_pow]; norm_num; ring

theorem v_le {I : Finset ℕ} {C X H : ℝ} (hi : OK C X H I) (x : ℝ) :
    ‖V I x‖ ≤ C * H := by
  obtain ⟨_,_,_,_,_,_,h⟩ := hi
  refine le_trans (norm_sum_le _ _) ?_
  simpa only [e_norm, sum_const, nsmul_eq_mul, mul_one] using h

theorem v_geom {I : Finset ℕ} {C X H : ℝ} (hi : OK C X H I) {x : ℝ} (hx : |x| ≤ 1/2) :
    |x| * ‖V I x‖ ≤ 1 := by
  obtain ⟨a,b,rfl,_,hab,_,_⟩ := hi
  have hd : 4 * |x| ≤ ‖e x - 1‖ := by
    have harg : |Real.pi*x| ≤ Real.pi/2 := by
      rw [abs_mul,abs_of_pos Real.pi_pos,show Real.pi/2=Real.pi*(1/2) by ring]
      exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le
    have hsin : 2*|x| ≤ |Real.sin (Real.pi*x)| := calc
      _ = 2/Real.pi * |Real.pi*x| := by
        rw [abs_mul,abs_of_pos Real.pi_pos]
        field_simp [Real.pi_pos.ne']
      _ ≤ _ := Real.mul_abs_le_abs_sin harg
    rw [e, mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
      show (2*Real.pi*x)/2=Real.pi*x by ring, Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hsin]
  have hp (n : ℕ) : e ((n:ℝ) * x) = e x ^ n := by
    induction n with
    | zero => simp [e]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,e_add,ih,pow_succ]
  have hi' : V (Icc a b) x = ∑ n ∈ Ico a (b+1), e x ^ n := by
    simp only [V, hp, show Ico a (b+1) = Icc a b by ext; simp [Nat.lt_succ_iff]]
  have hb : ‖V (Icc a b) x‖ * ‖e x - 1‖ ≤ 2 := by
    rw [← norm_mul, hi', geom_sum_Ico_mul _ (by omega)]
    apply (norm_sub_le ..).trans
    norm_num [norm_pow,e_norm]
  nlinarith only [hb,mul_le_mul_of_nonneg_left hd (norm_nonneg (V (Icc a b) x))]

theorem exp_shift (x : ℝ) (k : ℤ) (n : ℕ) : e (n * (x + k)) = e (n*x) := by
  rw [mul_add,e_add,show (n:ℝ) * k = (((n:ℤ) * k : ℤ):ℝ) by push_cast; rfl,e_int,mul_one]

theorem p_shift (I : Finset ℕ) (x : ℝ) (k : ℤ) : P I (x + k) = P I x := by
  simp only [P,exp_shift]

theorem v_shift (I : Finset ℕ) (x : ℝ) (k : ℤ) : V I (x + k) = V I x := by
  simp only [V,exp_shift]

-- Adapted from GoldbachDensityCircle.exists_rational_arc_approximation.
theorem approximate (x U : ℝ) (hu : 1 ≤ U) :
    ∃ (q a : ℕ), 1 ≤ q ∧ (q:ℝ) ≤ U ∧ a ∈ R q ∧ ∃ (β : ℝ) (k : ℤ),
      x = (a:ℝ)/q + β + k ∧ |β| ≤ 1/2 ∧ |β| * q * U ≤ 1 := by
  let N := ⌊U⌋₊
  have hn : 1 ≤ N := Nat.le_floor (by simpa using hu)
  obtain ⟨r,hr,hrM⟩ := Real.exists_rat_abs_sub_le_and_den_le (-x) hn
  let f : ℚ := Int.fract r
  have hf₀ : 0 ≤ f := Int.fract_nonneg r
  have hf₁ : f < 1 := Int.fract_lt_one _
  have fd : f.den = r.den := Rat.den_intFract _
  have hp := f.pos
  have hn' : 0 ≤ f.num := Rat.num_nonneg.mpr hf₀
  have hden : 0 < (f.den:ℚ) := by exact_mod_cast f.pos
  have hcast : (f.num.natAbs : ℤ)=f.num := Int.natAbs_of_nonneg hn'
  have he : (f.num.natAbs:ℚ)/f.den=f := by
    have hc : (f.num.natAbs : ℚ) = f.num := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hcast
    rw [hc,Rat.num_div_den]
  have hnumlt : f.num.natAbs < f.den := by
    have hh : (f.num.natAbs:ℚ) < f.den := (div_lt_one hden).1 (he.trans_lt hf₁)
    exact_mod_cast hh
  have hp' : (1:ℝ) ≤ f.den := by exact_mod_cast hp
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hm : (f.den:ℝ) ≤ U := by
    rw [fd]
    exact (Nat.cast_le.mpr hrM).trans (Nat.floor_le (by linarith))
  refine ⟨f.den, f.den - f.num.natAbs, hp, hm, ?_, x + r, -⌊r⌋-1, ?_, ?_, ?_⟩
  · rw [R, mem_filter, mem_Icc]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    exact (Nat.coprime_self_sub_left hnumlt.le).mpr f.reduced
  · have he' : (f.num.natAbs:ℝ)/f.den=(f:ℝ) := by
      simpa using congrArg (fun z : ℚ => (z:ℝ)) he
    have hf : (f:ℝ) = (r:ℝ) - (⌊r⌋ : ℤ) := by
      change (((r - ⌊r⌋ : ℚ) : ℝ)) = _
      rw [Rat.cast_sub,Rat.cast_intCast]
    rw [Nat.cast_sub hnumlt.le,sub_div,div_self (by positivity),he',hf]
    push_cast
    ring
  · rw [show -x - (r:ℝ) = -(x+r) by ring, abs_neg] at hr
    rw [← fd] at hr
    exact hr.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  · rw [show -x - (r:ℝ) = -(x+r) by ring,abs_neg,← fd] at hr
    have h := (le_div_iff₀ (by positivity : 0 < ((N:ℝ)+1)*f.den)).mp hr
    nlinarith only [h,mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one U).le
      (show 0 ≤ |x + (r:ℝ)| * f.den by positivity)]

-- Adapted from GoldbachDensityCircle.unique_arc_of_equal_lifts.
theorem separate {q r a b : ℕ} (ha : a ∈ R q) (hb : b ∈ R r) {s t : ℝ} {k l : ℤ}
    (he : (a:ℝ)/q + s + k = (b:ℝ)/r + t + l)
    (hs : |s| * q * r + |t| * r * q < 1) : q = r ∧ a = b := by
  obtain ⟨⟨ha₁,haq⟩,hqa⟩ := (show (1 ≤ a ∧ a ≤ q) ∧ a.Coprime q by simpa only [R,mem_filter,mem_Icc] using ha)
  obtain ⟨⟨hb₁,hbr⟩,hrb⟩ := (show (1 ≤ b ∧ b ≤ r) ∧ b.Coprime r by simpa only [R,mem_filter,mem_Icc] using hb)
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let u := (a:ℝ)/q
  let v := (b:ℝ)/r
  let j := l - k
  have hk : (j:ℝ) = (s + u) - (t + v) := by
    dsimp [j,u,v]
    push_cast
    linarith
  let Z : ℤ := a*r - b*q - j*q*r
  have hZ : (Z:ℝ) = (t-s)*q*r := by
    have heq : (u-v-(j:ℝ))=(t-s) := by linarith
    rw [← heq]
    dsimp [Z,u,v]
    push_cast
    field_simp
  have hZsm : |(Z:ℝ)| < 1 := by
    rw [hZ, abs_mul,abs_mul,abs_of_pos hq',abs_of_pos hr']
    calc
      _ ≤ (|t|+|s|)*q*r := by gcongr; exact abs_sub _ _
      _ = |s| * q * r + |t| * r * q := by ring
      _ < 1 := hs
  have hiD : |Z| < (1:ℤ) := by exact_mod_cast hZsm
  have hD0 : Z=0 := Int.abs_lt_one_iff.mp hiD
  rw [hD0,Int.cast_zero] at hZ
  have hs' : t=s := by
    have hm := (mul_eq_zero.mp hZ.symm).resolve_right hr'.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hq'.ne')
  have hu : 0<u ∧ u≤1 := ⟨by dsimp [u]; positivity,(div_le_one hq').2 (by exact_mod_cast haq)⟩
  have hv : 0<v ∧ v≤1 := ⟨by dsimp [v]; positivity,(div_le_one hr').2 (by exact_mod_cast hbr)⟩
  have hk0 : j=0 := by
    have hm : (-1:ℝ)<j := by linarith
    have hp : (j:ℝ)<1 := by linarith
    have hm' : (-1:ℤ)<j := by exact_mod_cast hm
    have hp' : j<(1:ℤ) := by exact_mod_cast hp
    omega
  rw [hk0, Int.cast_zero] at hk
  have huv : (a:ℝ)/q=(b:ℝ)/r := (show u=v by linarith)
  have hrat : (a:ℚ)/q=(b:ℚ)/r := by
    apply Rat.cast_injective (α:=ℝ)
    simpa only [Rat.cast_div,Rat.cast_natCast] using huv
  obtain ⟨h₁,h₂⟩ := Rat.div_int_inj (a:=(a:ℤ)) (b:=(q:ℤ)) (c:=(b:ℤ)) (d:=(r:ℤ))
    (by exact_mod_cast hq) (by exact_mod_cast hr) (by simpa using hqa) (by simpa using hrb)
    (by simpa using hrat)
  exact ⟨by exact_mod_cast h₂,by exact_mod_cast h₁⟩

end
end SpBWA.Farey

namespace SpBWA.Farey
open Finset SpBW Real
noncomputable section

structure Frame (C X H : ℝ) : Prop where
  hc : 4 ≤ C
  hx : 16 ≤ X
  hcX : C + 3 ≤ X
  hs : √X ≤ H
  hh : H ≤ C * X

namespace Frame
variable {C X H : ℝ} (f : Frame C X H)
include f

theorem cp : 0 < C := by linarith only [f.hc]
theorem xp : 0 < X := by linarith only [f.hx]
theorem so : 1 ≤ √X := by
  simpa using Real.sqrt_le_sqrt (show 1 ≤ X by linarith only [f.hx])
theorem ho : 1 ≤ H := f.so.trans f.hs
theorem hp : 0 < H := by linarith only [f.ho]
theorem lo : 1 ≤ log X := by
  have h2 : 1/2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at this
    linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith only [f.hx] : (2:ℝ)^2 ≤ X)
  rw [Real.log_pow] at h
  norm_num at h
  linarith

theorem uo : 1 ≤ H / √X := (one_le_div (sqrt_pos.mpr f.xp)).mpr f.hs
theorem uh : H / √X ≤ H := div_le_self f.hp.le f.so

theorem dh : √H ≤ H := Real.sqrt_le_iff.mpr ⟨f.hp.le, by nlinarith only [f.ho]⟩
theorem ds : √H ≤ C * √X := by
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg f.cp.le (sqrt_nonneg _),?_⟩
  rw [mul_pow, sq_sqrt f.xp.le]
  exact f.hh.trans (mul_le_mul_of_nonneg_right (by nlinarith only [f.hc]) f.xp.le)

theorem ud : H / √X ≤ C * √H := by
  apply (div_le_iff₀ (sqrt_pos.mpr f.xp)).mpr
  calc
    H = √H * √H := (mul_self_sqrt f.hp.le).symm
    _ ≤ √H * (C * √X) := mul_le_mul_of_nonneg_left f.ds (sqrt_nonneg _)
    _ = _ := by ring

theorem powD : (H ^ ((1:ℝ)/4))^2 = √H := by
  rw [← Real.rpow_mul_natCast f.hp.le, Real.sqrt_eq_rpow]
  norm_num
theorem Qd : (Q H : ℝ)^2 ≤ √H := by
  rw [← f.powD]
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.rpow_nonneg f.hp.le ((1:ℝ)/4))) 2
theorem QD : (Q H : ℝ) ≤ √H := by
  have ht : (Q H : ℝ) ≤ (Q H : ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by norm_num : 2 ≠ 0) (Q H)
  exact ht.trans f.Qd

theorem c_bound' {q : ℕ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ H) :
    |c q| * q ≤ 8 * Real.log X := c_bound hp hq f.hh f.hcX f.hx

end Frame
end
end SpBWA.Farey
