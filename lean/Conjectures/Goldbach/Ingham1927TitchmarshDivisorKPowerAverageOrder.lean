import Mathlib
open Finset ArithmeticFunction
open scoped Moebius zeta
namespace WangSquarefree
lemma hyperbola (F : ℕ → ℕ → ℝ) (R : ℕ) :
    (∑ q ∈ Icc 1 R,∑ d ∈ q.divisors,F d (q/d)) = ∑ d ∈ Icc 1 R,∑ m ∈ Icc 1 (R/d), F d m := by
  classical
  let J := Icc 1 R
  have row (q) (hq:q∈J) : q.divisors = J.filter (· ∣ q) := by
    have ⟨lo,hi⟩ := mem_Icc.mp hq
    ext d
    exact ⟨fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,(Nat.le_of_dvd lo (Nat.dvd_of_mem_divisors h)).trans hi⟩,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,Nat.ne_of_gt lo⟩⟩
  change (∑ q ∈ J,_) = ∑ d ∈ J,_
  rw [sum_congr rfl (fun q hq => by rw [row q hq,sum_filter]),sum_comm]
  apply sum_congr rfl; intro d hd
  rw [←sum_filter]
  have dp := (mem_Icc.mp hd).1
  symm
  refine sum_nbij (fun m => d*m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos dp lo,by simpa [mul_comm] using (Nat.le_div_iff_mul_le dp).mp hi⟩,dvd_mul_right ..⟩
  · intro m _ l _ h; exact Nat.eq_of_mul_eq_mul_left dp h
  · intro q h
    obtain ⟨hI,dv⟩ := mem_filter.mp (mem_coe.mp h)
    have lo := (mem_Icc.mp hI).1
    exact ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo dv) dp,Nat.div_le_div_right (mem_Icc.mp hI).2⟩,Nat.mul_div_cancel' dv⟩
  · intro m _; simp [Nat.mul_div_cancel_left _ dp]
end WangSquarefree
open Finset MeasureTheory
namespace WilsonLogIntegral
lemma compareSum (x : ℝ) (hx : 1≤x) (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc 1 x))
    (ha : AntitoneOn f (Set.Icc 1 x)) (hf : ∀ y ∈ Set.Icc 1 x,0≤f y) :
    |(∑ d ∈ Icc 1 ⌊x⌋₊,f d) - ∫ y in 1..x,f y| ≤ f 1 := by
  let M := ⌊x⌋₊
  have hM : 1≤M := Nat.le_floor hx
  have hMx : (M:ℝ)≤x := Nat.floor_le (by linarith)
  have hnx : x≤(M:ℝ)+1 := (Nat.lt_floor_add_one x).le
  let S := fun k : ℕ => ∑ d ∈ Icc 1 k,f d
  let I := fun t : ℝ => ∫ y in (1:ℝ)..t,f y
  have int {a b : ℝ} (h1 : 1≤a) (hab : a≤b) (hb : b≤x) : IntervalIntegrable f volume a b :=
    (hc.mono (Set.Icc_subset_Icc h1 hb)).intervalIntegrable_of_Icc hab
  have segment {a b : ℝ} (h1 : 1≤a) (hab : a≤b) (hb : b≤x) :
      (b-a)*f b ≤ I b-I a ∧ I b-I a ≤ (b-a)*f a := by
    have he := intervalIntegral.integral_add_adjacent_intervals (int le_rfl h1 (hab.trans hb)) (int h1 hab hb)
    have lower := intervalIntegral.integral_mono_on hab (f:=fun _ => f b) intervalIntegrable_const (int h1 hab hb)
      (fun y hy => ha ⟨h1.trans hy.1,hy.2.trans hb⟩ ⟨h1.trans hab,hb⟩ hy.2)
    have upper := intervalIntegral.integral_mono_on hab (g:=fun _ => f a) (int h1 hab hb) intervalIntegrable_const
      (fun y hy => ha ⟨h1,hab.trans hb⟩ ⟨h1.trans hy.1,hy.2.trans hb⟩ hy.1)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at lower upper
    dsimp only [I]; constructor <;> linarith
  have step (k : ℕ) (h1 : 1≤k) : (k:ℝ)≤x → S k-f 1 ≤ I k ∧ I k ≤ S k-f k := by
    induction k,h1 using Nat.le_induction with
    | base => intro; simp [S,I]
    | succ k hk ih =>
      intro hlast
      have hle : (k:ℝ)≤(k+1:ℕ) := by exact_mod_cast k.le_succ
      have hs := segment (show (1:ℝ)≤k by exact_mod_cast hk) hle hlast
      obtain ⟨lo,hi⟩ := ih (hle.trans hlast)
      have seq : S (k+1)=S k+f (k+1:ℕ) := sum_Icc_succ_top (by omega) _
      rw [seq]
      simp only [Nat.cast_add_one,add_sub_cancel_left,one_mul] at hs ⊢
      constructor <;> linarith
  have hM' : 1≤(M:ℝ) := by exact_mod_cast hM
  have hi := step M hM hMx
  have seg := segment hM' hMx le_rfl
  have lo := mul_nonneg (sub_nonneg.mpr hMx) (hf x ⟨hx,le_rfl⟩)
  have up := mul_le_mul_of_nonneg_right (show x-(M:ℝ)≤1 by linarith) (hf M ⟨hM',hMx⟩)
  have fpos := hf 1 ⟨le_rfl,hx⟩
  change |S M-I x| ≤ f 1
  exact abs_le.mpr ⟨by linarith [hi.1,hi.2,seg.1,seg.2],by linarith [hi.1,seg.1]⟩
lemma logSum (k : ℕ) (x : ℝ) (hx : 1≤x) :
    |(∑ d ∈ Icc 1 ⌊x⌋₊,(Real.log (x/(d:ℝ)))^k/(d:ℝ)) -
      (Real.log x)^(k+1)/(k+1:ℕ)| ≤ (Real.log x)^k := by
  let f := fun t : ℝ => (Real.log x-Real.log t)^k/t
  have xpos : 0<x := zero_lt_one.trans_le hx
  have pos {t : ℝ} (ht : t ∈ Set.Icc 1 x) := zero_lt_one.trans_le ht.1
  have logle {t : ℝ} (ht : t ∈ Set.Icc 1 x) := Real.log_le_log (pos ht) ht.2
  have hc : ContinuousOn f (Set.Icc 1 x) := ((continuousOn_const.sub
    (Real.continuousOn_log.mono (fun t ht => (pos ht).ne'))).pow k).div continuousOn_id (fun t ht => (pos ht).ne')
  have ha : AntitoneOn f (Set.Icc 1 x) := by
    intro a ha b hb hab
    exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr (logle ha)) k)
      (pow_le_pow_left₀ (sub_nonneg.mpr (logle hb)) (sub_le_sub_left (Real.log_le_log (pos ha) hab) _) k) (pos ha) hab
  have hm := compareSum x hx f hc ha (fun t ht => div_nonneg (pow_nonneg (sub_nonneg.mpr (logle ht)) _) (pos ht).le)
  have eq : (∫ t in 1..x,f t) = (Real.log x)^(k+1)/(k+1:ℕ) := by
    let F := fun t : ℝ => -((Real.log x-Real.log t)^(k+1))/(k+1:ℕ)
    have deriv (t : ℝ) (ht : t ∈ Set.uIcc 1 x) : HasDerivAt F (f t) t := by
      rw [Set.uIcc_of_le hx] at ht
      have h := (((((Real.hasDerivAt_log (pos ht).ne').const_sub (Real.log x)).pow (k+1)).neg).div_const (((k+1:ℕ):ℝ)))
      convert! h using 1
      dsimp only [f]
      simp only [Nat.add_sub_cancel,Nat.cast_add_one]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv (hc.intervalIntegrable_of_Icc hx)]
    simp [F,neg_div]
  rw [eq] at hm
  have changeSum : (∑ d ∈ Icc 1 ⌊x⌋₊,Real.log (x/d)^k/d) = ∑ d ∈ Icc 1 ⌊x⌋₊,f d := by
    apply sum_congr rfl; intro d hd
    have dp : 0<(d:ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    rw [Real.log_div xpos.ne' dp.ne']
  rw [changeSum]
  simpa only [f,Real.log_one,sub_zero,div_one] using hm
end WilsonLogIntegral
namespace WangLabelCount

open Finset
theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*(n:ℝ)^δ := by
  classical
  let r := (2:ℝ)^δ
  let c := 1+1/(r-1)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hd
  have hden : 0 < r-1 := sub_pos.mpr hr
  have hc : 1 ≤ c := by dsimp only [c]; linarith [one_div_pos.mpr hden]
  have hg : 1 ≤ c*(r-1) := by dsimp only [c]; rw [add_mul,one_div_mul_cancel hden.ne',one_mul]; linarith
  have exponent (e : ℕ) : (e:ℝ)+1 ≤ c*r^e := by
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      have hinc := mul_le_mul hg (one_le_pow₀ hr.le : (1:ℝ)≤r^e) zero_le_one (zero_le_one.trans hg)
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [ih,hinc]
  obtain ⟨L,hL⟩ := exists_nat_ge ((2:ℝ)^(1/δ))
  let fac := fun p : ℕ => if p < L then c else 1
  refine ⟨c^L,one_le_pow₀ hc,?_⟩
  intro n hn
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p:ℕ):ℝ)+1 ≤ fac p * (((p:ℝ)^δ)^(n.factorization p)) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hl : p<L
    · rw [show fac p=c from if_pos hl]
      exact (exponent _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hp2 hd.le) _) (zero_le_one.trans hc))
    · have hpL : (L:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
      have h2 : (2:ℝ) ≤ (p:ℝ)^δ := calc
        _ = ((2:ℝ)^(1/δ))^δ := by rw [←Real.rpow_mul (by norm_num),one_div_mul_cancel hd.ne',Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (hL.trans hpL) hd.le
      rw [show fac p=1 from if_neg hl,one_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 _)
      exact_mod_cast (Nat.lt_two_pow_self : n.factorization p < 2^(n.factorization p))
  have prodC : (∏ p ∈ n.primeFactors,fac p) ≤ c^L := by
    dsimp only [fac]
    rw [←Finset.prod_filter]
    simp only [prod_const]
    apply pow_le_pow_right₀ hc
    exact (card_le_card (show (n.primeFactors.filter (· < L)) ⊆ range L from fun p hp =>
      mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  have prodP : (∏ p ∈ n.primeFactors,((p:ℝ)^δ)^(n.factorization p)) = (n:ℝ)^δ := by
    have each (p : ℕ) : ((p:ℝ)^δ)^(n.factorization p) = (((p:ℝ)^(n.factorization p))^δ) := by
      rw [←Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
    simp_rw [each]
    rw [Real.finsetProd_rpow n.primeFactors (fun p => (p:ℝ)^n.factorization p) (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) δ]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne']
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors,(fac p*((p:ℝ)^δ)^(n.factorization p)) :=
      prod_le_prod₀ (fun _ _ => by positivity) localBound
    _ = _ := prod_mul_distrib
    _ ≤ _ := by rw [prodP]; exact mul_le_mul_of_nonneg_right prodC (by positivity)
end WangLabelCount
namespace DivisorSquare1916
noncomputable def Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
noncomputable def liftF (f : ArithmeticFunction ℝ) := Z*f
noncomputable def total (f : ArithmeticFunction ℝ) (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊,f n

open WilsonLogIntegral Finset ArithmeticFunction
lemma lift_total (f : ArithmeticFunction ℝ) (x : ℝ) :
    total (liftF f) x = ∑ d ∈ Icc 1 ⌊x⌋₊,total f (x/d) := by
  dsimp only [total,liftF,Z]
  simp only [coe_zeta_mul_apply,Nat.floor_div_natCast]
  rw [←WangSquarefree.hyperbola (fun _ m => f m)]
  exact sum_congr rfl (fun q _ => (Nat.sum_div_divisors q f).symm)
lemma unitRatio {x : ℝ} (hx : 1≤x) {d : ℕ} (hd : d∈Icc 1 ⌊x⌋₊) :
    1≤x/d ∧ x/d≤x := by
  have hp : (1:ℝ)≤d := by exact_mod_cast (mem_Icc.mp hd).1
  have bd := (Nat.cast_le.mpr (mem_Icc.mp hd).2 : (d:ℝ)≤⌊x⌋₊).trans (Nat.floor_le (by linarith))
  exact ⟨(one_le_div (by linarith)).mpr bd,div_le_self (by linarith) hp⟩
lemma transfer (f : ArithmeticFunction ℝ) (k : ℕ) {a B : ℝ} (ha : 0≤a)
    (h : ∀ x : ℝ,1≤x → (∑ d ∈ Icc 1 ⌊x⌋₊,|total f (x/d)-a*(x/d)*Real.log (x/d)^k|) ≤ B*x*(1+Real.log x)^k) (x : ℝ) (hx : 1≤x) :
    |total (liftF f) x-(a/((k+1:ℕ):ℝ))*x*Real.log x^(k+1)| ≤ (B+a)*x*(1+Real.log x)^k := by
  let J := Icc 1 ⌊x⌋₊
  let V := ∑ d ∈ J,Real.log (x/d)^k/d
  have lx := Real.log_nonneg hx
  have ax : 0≤a*x := mul_nonneg ha (by linarith)
  have first : |total (liftF f) x-(a*x)*V| ≤ B*x*(1+Real.log x)^k := by
    rw [lift_total]
    dsimp only [V]
    rw [mul_sum,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    convert! h x hx using 1
    apply sum_congr rfl; intro d _
    congr 1
    ring
  have second := mul_le_mul_of_nonneg_left (logSum k x hx) ax
  have low : (Real.log x)^k ≤ (1+Real.log x)^k := pow_le_pow_left₀ lx (by linarith) k
  have bd : |(a*x)*(V-Real.log x^(k+1)/(k+1:ℕ))| ≤ (a*x)*(1+Real.log x)^k := by
    rw [abs_mul,abs_of_nonneg ax]
    exact second.trans (mul_le_mul_of_nonneg_left low ax)
  have eq : total (liftF f) x-(a/((k+1:ℕ):ℝ))*x*Real.log x^(k+1) =
      (total (liftF f) x-(a*x)*V)+(a*x)*(V-Real.log x^(k+1)/(k+1:ℕ)) := by ring
  rw [eq]
  exact (abs_add_le ..).trans ((add_le_add first bd).trans_eq (by ring))
lemma next (f : ArithmeticFunction ℝ) (k : ℕ) {a B : ℝ} (ha : 0≤a) (hB : 0≤B)
    (h : ∀ x : ℝ,1≤x → |total f x-a*x*Real.log x^(k+1)| ≤ B*x*(1+Real.log x)^k) (x : ℝ) (hx : 1≤x) :
    |total (liftF f) x-(a/((k+1+1:ℕ):ℝ))*x*Real.log x^(k+1+1)| ≤ (B+a)*x*(1+Real.log x)^(k+1) := by
  apply transfer _ _ ha _ x hx
  intro y hy
  have l0 := Real.log_nonneg hy
  let c := B*y*(1+Real.log y)^k
  have cp : 0≤c := by dsimp only [c]; positivity
  calc
    _ ≤ ∑ d ∈ Icc 1 ⌊y⌋₊,c*(d:ℝ)⁻¹ := by
      apply sum_le_sum; intro d hd
      have ⟨hl,hu⟩ := unitRatio hy hd
      have hd0 : 0≤ B*(y/d) := mul_nonneg hB (zero_le_one.trans hl)
      have bound := pow_le_pow_left₀ (show 0≤1+Real.log (y/d) by linarith [Real.log_nonneg hl])
        (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hl) hu)) k
      exact (h _ hl).trans ((mul_le_mul_of_nonneg_left bound hd0).trans_eq (by dsimp only [c]; ring))
    _ ≤ c*(1+Real.log y) := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ cp
      have hy1 : (1:ℝ)≤⌊y⌋₊ := by exact_mod_cast Nat.le_floor hy
      exact (by simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log ⌊y⌋₊ :
        ∑ d ∈ Icc 1 ⌊y⌋₊,(d:ℝ)⁻¹ ≤ 1+Real.log ⌊y⌋₊).trans (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le hy1) (Nat.floor_le (zero_le_one.trans hy))))
    _ = _ := by dsimp only [c]; ring
end DivisorSquare1916
open Finset ArithmeticFunction
open scoped Moebius zeta
namespace Ingham1927
noncomputable def Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
noncomputable def M : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℝ)
noncomputable def T : ArithmeticFunction ℝ := ((sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
noncomputable def F (k : ℕ) := T.ppow k
noncomputable def H (k j : ℕ) := M^j*F k
noncomputable def D (r : ℕ) := Z^r
theorem hmZ : IsMultiplicative Z := isMultiplicative_zeta.natCast
theorem hmM : IsMultiplicative M := isMultiplicative_moebius.intCast
theorem hmF (k) : IsMultiplicative (F k) := (isMultiplicative_sigma.natCast : IsMultiplicative T).ppow
theorem hmH (k j) : IsMultiplicative (H k j) := (hmM.pow (k:=j)).mul (hmF k)
theorem hmD (r) : IsMultiplicative (D r) := hmZ.pow (k:=r)
theorem Fval (k : ℕ) (hk : 0<k) (n : ℕ) : F k n=(n.divisors.card:ℝ)^k := by
  rw [F,ppow_apply hk]; simp [T,sigma_zero_apply]
theorem conv_id (k j : ℕ) : H k j * D j = F k := by
  unfold H D
  rw [mul_right_comm,←mul_pow,show M*Z=1 from coe_moebius_mul_coe_zeta,one_pow,one_mul]
theorem conv_div (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f*g) n=∑ d ∈ n.divisors,f d*g (n/d) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d m => f d*g m)]
theorem at_prime (f g : ArithmeticFunction ℝ) {p : ℕ} (hp:p.Prime) :
    (f*g) p=f 1*g p+f p*g 1 := by
  rw [conv_div,hp.divisors]; simp [hp.ne_one,Ne.symm hp.ne_one,Nat.div_self hp.pos]
theorem Hstep (k j) : H k (j+1)=M*H k j := by simp only [H,pow_succ']; ring
theorem Dstep (j) : D (j+1)=Z*D j := pow_succ' .. 
theorem Hprime (k : ℕ) (hk : 0<k) (j p : ℕ) (hp : p.Prime) : H k j p=(2:ℝ)^k-j := by
  induction j with
  | zero => simp [H,Fval k hk,hp.divisors,hp.ne_one,Ne.symm hp.ne_one]
  | succ j ih =>
    rw [Hstep,at_prime _ _ hp,hmM.1,(hmH k j).1,ih,show M p = -1 by simp [M,moebius_apply_prime hp]]
    push_cast; ring
theorem Dprime (j p : ℕ) (hp:p.Prime) : D j p=j := by
  induction j with
  | zero => simp [D,one_apply_ne hp.ne_one]
  | succ j ih =>
    rw [Dstep,at_prime _ _ hp,hmZ.1,(hmD j).1,ih,show Z p=1 by simp [Z,hp.ne_zero]]
    push_cast; ring
theorem Dnonneg (j n : ℕ) : 0 ≤ D j n := by
  induction j generalizing n with
  | zero => simp [D,ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [Dstep,conv_div]
    exact sum_nonneg (fun d hd => mul_nonneg (by simp [Z,(Nat.pos_of_mem_divisors hd).ne']) (ih _))
theorem Hbound (k : ℕ) (hk : 0<k) (j n : ℕ) (hn : 0<n) :
    |H k j n| ≤ (n.divisors.card:ℝ)^(k+j) := by
  induction j generalizing n with
  | zero => simp [H,Fval k hk,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n.divisors.card : (0:ℝ)≤_) k)]
  | succ j ih =>
    rw [Hstep,conv_div]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _d ∈ n.divisors,(n.divisors.card:ℝ)^(k+j) := by
        apply sum_le_sum; intro d hd
        have hd' := Nat.dvd_of_mem_divisors hd
        have nn : 0<n/d := Nat.div_pos (Nat.le_of_dvd hn hd') (Nat.pos_of_mem_divisors hd)
        have dc : ((n/d).divisors.card:ℝ)≤n.divisors.card := by
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hd'))
        have mu : |M d|≤1 := by change |((moebius d:ℤ):ℝ)| ≤ 1; exact_mod_cast (abs_moebius_le_one (n:=d))
        rw [abs_mul]
        exact (mul_le_mul mu (ih _ nn) (abs_nonneg _) zero_le_one).trans (by
          rw [one_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) dc _)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.add_succ,pow_succ]; ring
theorem Dbound (j n : ℕ) (hn : 0<n) : D j n ≤ (n.divisors.card:ℝ)^j := by
  induction j generalizing n with
  | zero => simp [D,ArithmeticFunction.one_apply]; split_ifs <;> norm_num
  | succ j ih =>
    rw [Dstep,conv_div]
    calc
      _ ≤ ∑ _d ∈ n.divisors,(n.divisors.card:ℝ)^j := by
        apply sum_le_sum; intro d hd
        have hd' := Nat.dvd_of_mem_divisors hd
        have dc : ((n/d).divisors.card:ℝ)≤n.divisors.card := by
          exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hd'))
        rw [show Z d=1 by simp [Z,(Nat.pos_of_mem_divisors hd).ne'],one_mul]
        exact (ih _ (Nat.div_pos (Nat.le_of_dvd hn hd') (Nat.pos_of_mem_divisors hd))).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) dc _)
      _ = _ := by simp only [sum_const,nsmul_eq_mul,pow_succ]; ring
def Powerful (n : ℕ) := ∃ a b : ℕ,n=a^2*b^3
theorem powForm (p e : ℕ) (h:e≠1) : Powerful (p^e) := by
  by_cases even : e % 2=0
  · exact ⟨p^(e/2),1,by rw [one_pow,mul_one,←pow_mul,show e/2*2=e by omega]⟩
  · exact ⟨p^((e-3)/2),p,by rw [←pow_mul,←pow_add,show (e-3)/2*2+3=e by omega]⟩
theorem mulForm {a b : ℕ} (ha:Powerful a) (hb:Powerful b) : Powerful (a*b) := by
  obtain ⟨u,v,rfl⟩ := ha; obtain ⟨w,z,rfl⟩ := hb
  exact ⟨u*w,v*z,by ring⟩
theorem Hsupport (k : ℕ) (hk : 0<k) (n : ℕ) (h : H k (2^k) n ≠ 0) : Powerful n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp at h
  | prime_pow p e hp =>
    apply powForm; rintro rfl
    simp [Hprime k hk _ p hp] at h
  | coprime a b _ _ hab ia ib =>
    rw [(hmH ..).map_mul_of_coprime hab,mul_ne_zero_iff] at h
    exact mulForm (ia h.1) (ib h.2)
end Ingham1927
open Finset ArithmeticFunction
namespace Ingham1927
open Classical in
noncomputable def W (r : ℕ) : ArithmeticFunction ℝ where
  toFun n := if Powerful n then D r n else 0
  map_zero' := by split_ifs <;> simp
theorem Wval (r n) [Decidable (Powerful n)] : W r n=if Powerful n then D r n else 0 := by
  by_cases h : Powerful n <;> simp [W,h]
theorem Wnonneg (r n) : 0 ≤ W r n := by
  classical
  rw [Wval]; split_ifs; exact Dnonneg ..; rfl
theorem power_sum {g : ArithmeticFunction ℝ} (j : ℕ)
    (bd : ∀ n : ℕ,0 < n → |g n| ≤ (n.divisors.card:ℝ)^j)
    (supp : ∀ n : ℕ,g n≠0 → Powerful n) : Summable (fun n : ℕ => |g n|/(n:ℝ)) := by
  classical
  let δ : ℝ := 1/(4*((j:ℝ)+1))
  obtain ⟨B,hB,bound⟩ := WangLabelCount.subpower δ (by dsimp [δ]; positivity)
  let C := B^j
  have C0 : 0 ≤ C := pow_nonneg (zero_le_one.trans hB) _
  have exponent : δ*(j:ℝ) ≤ 1/4 := by
    dsimp only [δ]; have h : 0 < (j:ℝ)+1 := by positivity
    field_simp; linarith
  have coeff (n : ℕ) (hn : 0 < n) : |g n|/(n:ℝ) ≤ C*(n:ℝ)^(-(3/4:ℝ)) := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have np := zero_lt_one.trans_le hn1
    have b := (bd n hn).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (bound _ hn) j)
    rw [mul_pow,←Real.rpow_mul_natCast np.le] at b
    apply (div_le_div_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 exponent) C0)) np.le).trans_eq
    rw [show -(3/4:ℝ)=1/4-1 by norm_num,Real.rpow_sub np,Real.rpow_one]
    ring
  let S := {n : ℕ | Powerful n}
  have repr (n:S) : ∃ p : ℕ×ℕ,n.val=p.1^2*p.2^3 := by
    obtain ⟨a,b,h⟩ := n.property; exact ⟨(a,b),h⟩
  let pair := fun n:S => (repr n).choose
  have rep (n:S) : (n:ℕ)=(pair n).1^2*(pair n).2^3 := (repr n).choose_spec
  have inj : Function.Injective pair := fun n m he => Subtype.ext (by rw [rep n,he,←rep m])
  let a := fun u:ℕ => (u:ℝ)^(-(3/2:ℝ))
  let b := fun u:ℕ => (u:ℝ)^(-(9/4:ℝ))
  have sa : Summable a := Real.summable_nat_rpow.mpr (by norm_num)
  have sb : Summable b := Real.summable_nat_rpow.mpr (by norm_num)
  have joint := (sa.mul_of_nonneg sb (fun u => Real.rpow_nonneg (Nat.cast_nonneg u) _)
    (fun u => Real.rpow_nonneg (Nat.cast_nonneg u) _)).comp_injective inj
  let weight := fun n:ℕ => |g n|/(n:ℝ)
  have onS : Summable (weight ∘ Subtype.val : S → ℝ) := by
    apply (joint.mul_left C).of_norm_bounded
    intro n
    change ‖|g (n:ℕ)|/(n:ℝ)‖ ≤ C*(a (pair n).1*b (pair n).2)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))]
    rcases (n:ℕ).eq_zero_or_pos with hz|hn
    · rw [hz]; simp only [Nat.cast_zero,div_zero]; exact mul_nonneg C0 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    apply (coeff _ hn).trans_eq
    congr 1
    rw [rep n,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity)]
    dsimp only [a,b]
    rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _),←Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    norm_num
  apply (summable_subtype_iff_indicator.mp onS).congr
  intro n
  by_cases h : n∈S
  · exact Set.indicator_of_mem h _
  · have hz : g n=0 := by_contra (fun hn => h (supp n hn))
    simp [h,hz,weight]
theorem twoSeries (k : ℕ) (hk : 0 < k) :
    Summable (fun n:ℕ => |H k (2^k) n|/(n:ℝ)) ∧ Summable (fun n:ℕ => |W (2^k) n|/(n:ℝ)) := by
  classical
  refine ⟨power_sum _ (Hbound k hk _) (Hsupport k hk),power_sum (2^k) ?_ ?_⟩
  · intro n hn; rw [abs_of_nonneg (Wnonneg ..),Wval]; split_ifs
    · exact Dbound _ _ hn
    · positivity
  · intro n hn; by_contra h; simpa [Wval,h] using hn
theorem splitFactors (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : 0 < n) :
    ∃ d m : ℕ,d*m=n ∧ Powerful d ∧ D (2^k) n=D (2^k) d*F k m := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases h : e=1
    · subst e; rw [pow_one]
      refine ⟨1,p,one_mul _,⟨1,1,by norm_num⟩,?_⟩
      rw [(hmD _).1,one_mul,Dprime _ _ hp,Fval k hk,hp.divisors]
      simp [Ne.symm hp.ne_one]
    · exact ⟨p^e,1,mul_one _,powForm p e h,by rw [(hmF k).1,mul_one]⟩
  | coprime a b ha hb hc ia ib =>
    obtain ⟨d,m,dm,fd,va⟩ := ia (by omega)
    obtain ⟨e,t,et,fe,vb⟩ := ib (by omega)
    have hde := Nat.Coprime.of_dvd (dm ▸ dvd_mul_right d m) (et ▸ dvd_mul_right e t) hc
    have hmt := Nat.Coprime.of_dvd (dm ▸ dvd_mul_left m d) (et ▸ dvd_mul_left t e) hc
    refine ⟨d*e,m*t,by rw [←dm,←et]; ring,mulForm fd fe,?_⟩
    rw [(hmD _).map_mul_of_coprime hc,va,vb,(hmD _).map_mul_of_coprime hde,(hmF _).map_mul_of_coprime hmt]
    ring
theorem majorant (k : ℕ) (hk : 0 < k) (n : ℕ) : D (2^k) n ≤ (W (2^k)*F k) n := by
  classical
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  obtain ⟨d,m,dm,fd,val⟩ := splitFactors k hk n hn
  have hd : d∈n.divisors := Nat.mem_divisors.mpr ⟨dm ▸ dvd_mul_right d m,hn.ne'⟩
  have dp := Nat.pos_of_mem_divisors hd
  rw [conv_div,val]
  apply le_trans ?_ (single_le_sum (s:=n.divisors) (f:=fun e => W (2^k) e*F k (n/e))
    (fun e _ => mul_nonneg (Wnonneg ..) (by rw [Fval _ hk]; positivity)) hd)
  rw [Wval,if_pos fd,←dm,Nat.mul_div_cancel_left _ dp]
end Ingham1927
open Finset Filter ArithmeticFunction
open scoped Topology
namespace InghamMean
open DivisorSquare1916 (total)
noncomputable def L (x : ℝ) := 1+Real.log x
noncomputable def scale (j : ℕ) (x : ℝ) := x*(L x)^j
noncomputable def mean (f : ArithmeticFunction ℝ) (j : ℕ) (x : ℝ) := total f x / scale j x
theorem oneL {x : ℝ} (hx : 1≤x) : 1≤L x := by dsimp only [L]; linarith [Real.log_nonneg hx]
theorem oneScale (j) {x : ℝ} (hx : 1≤x) : 1 ≤ scale j x := by
  dsimp only [scale]; exact one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ (oneL hx))
theorem Ltop : Tendsto L atTop atTop := tendsto_atTop_add_const_left _ _ Real.tendsto_log_atTop
theorem ratio (d : ℝ) (hd:0<d) : Tendsto (fun x : ℝ => L (x/d) / L x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (Ltop.const_div_atTop (Real.log d))
  apply (show Tendsto (fun x : ℝ => 1-Real.log d/L x) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hp := zero_lt_one.trans_le (oneL hx)
  dsimp only [L] at hp ⊢
  rw [Real.log_div (zero_lt_one.trans_le hx).ne' hd.ne']
  field_simp; ring
theorem mean_bound (f : ArithmeticFunction ℝ) (j : ℕ) (a : ℝ) (lim : Tendsto (mean f j) atTop (𝓝 a)) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ,1≤x → |total f x| ≤ C*scale j x := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp lim.abs).2 (|a|+1) (by linarith))
  let S := ∑ n ∈ Icc 1 ⌊K⌋₊, |f n|
  have hS : 0≤S := sum_nonneg (fun _ _ => abs_nonneg _)
  let C := S+(|a|+1)
  have hp : 0≤C := by dsimp only [C]; linarith [abs_nonneg a]
  refine ⟨C,hp,?_⟩
  intro x hx
  have hs := oneScale j hx
  by_cases h : K≤x
  · have bound := (hK x h).le
    rw [mean,abs_div,abs_of_pos (zero_lt_one.trans_le hs)] at bound
    exact ((div_le_iff₀ (zero_lt_one.trans_le hs)).mp bound).trans (mul_le_mul_of_nonneg_right
      (show |a|+1≤C by dsimp only [C]; linarith) (zero_le_one.trans hs))
  · have ht : |total f x| ≤ S := (abs_sum_le_sum_abs ..).trans (sum_le_sum_of_subset_of_nonneg
      (Icc_subset_Icc_right (Nat.floor_mono (le_of_not_ge h))) (fun n _ _ => abs_nonneg _))
    exact ht.trans ((show S≤C by dsimp only [C]; linarith [abs_nonneg a]).trans (le_mul_of_one_le_right hp hs))
noncomputable def kernel (g f : ArithmeticFunction ℝ) (j : ℕ) (x : ℝ) (d : ℕ) :=
  g d * total f (x/(d:ℝ)) / scale j x
theorem kernel_eq (g f : ArithmeticFunction ℝ) (j : ℕ) {x : ℝ} (hx : 1≤x) {d : ℕ} (hd : 0<d) (hxd : 1≤x/(d:ℝ)) :
    kernel g f j x d = (g d/(d:ℝ)) * mean f j (x/(d:ℝ)) * (L (x/(d:ℝ))/L x)^j := by
  have hx' := zero_lt_one.trans_le hx
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hl := zero_lt_one.trans_le (oneL hx)
  have hl' := zero_lt_one.trans_le (oneL hxd)
  dsimp only [kernel,mean,scale]
  rw [div_pow]
  field_simp
theorem conv_mean (g f : ArithmeticFunction ℝ) (j : ℕ) (a : ℝ)
    (hg : Summable (fun d : ℕ => |g d|/(d:ℝ)))
    (hf : Tendsto (mean f j) atTop (𝓝 a)) :
    Tendsto (mean (g*f) j) atTop (𝓝 ((∑' d : ℕ,g d/(d:ℝ))*a)) := by
  obtain ⟨C,hC,bd⟩ := mean_bound f j a hf
  have pts (d : ℕ) : Tendsto (fun x : ℝ => kernel g f j x d) atTop (𝓝 ((g d/(d:ℝ))*a)) := by
    rcases d.eq_zero_or_pos with rfl|hd
    · simp [kernel]
    have hp : (0:ℝ)<d := by exact_mod_cast hd
    have ht : Tendsto (fun x : ℝ => x/(d:ℝ)) atTop atTop := tendsto_id.atTop_div_const hp
    have h := ((hf.comp ht).const_mul (g d/(d:ℝ))).mul ((ratio _ hp).pow j)
    apply (show Tendsto (fun x : ℝ => (g d/(d:ℝ))*mean f j (x/(d:ℝ))*(L (x/(d:ℝ))/L x)^j)
      atTop (𝓝 ((g d/(d:ℝ))*a)) by simpa using h).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually_ge_atTop 1] with x hx hx'
    exact (kernel_eq g f j hx hd hx').symm
  have est : ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, ‖kernel g f j x d‖ ≤ (|g d|/(d:ℝ))*C := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx d
    rcases d.eq_zero_or_pos with rfl|hd
    · simp [kernel]
    have hp : (0:ℝ)<d := by exact_mod_cast hd
    have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
    by_cases hxd : 1≤x/(d:ℝ)
    · rw [kernel_eq g f j hx hd hxd,Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_of_pos hp]
      have hd0 := zero_lt_one.trans_le (oneL hxd)
      have hx0 := zero_lt_one.trans_le (oneL hx)
      have hmean : |mean f j (x/d)|≤C := by
        rw [mean,abs_div,abs_of_pos (zero_lt_one.trans_le (oneScale _ hxd))]
        exact (div_le_iff₀ (zero_lt_one.trans_le (oneScale _ hxd))).mpr (bd _ hxd)
      have ratio0 : 0 ≤ L (x/d)/L x := div_nonneg hd0.le hx0.le
      have ratio1 : L (x/d)/L x ≤ 1 := (div_le_one hx0).mpr (add_le_add_right (Real.log_le_log
        (zero_lt_one.trans_le hxd) (div_le_self (zero_le_one.trans hx) hd1)) _)
      rw [abs_of_nonneg (pow_nonneg ratio0 _)]
      exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (abs_nonneg _)) (pow_le_one₀ ratio0 ratio1)).trans
        (mul_le_mul_of_nonneg_left hmean (by positivity))
    · simp only [kernel,total,Nat.floor_eq_zero.mpr (lt_of_not_ge hxd),Icc_eq_empty_of_lt (by decide : 0<1),sum_empty,mul_zero,zero_div,norm_zero]
      positivity
  have limit := tendsto_tsum_of_dominated_convergence (hg.mul_right C) pts est
  rw [tsum_mul_right] at limit
  apply limit.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have coeff (n : ℕ) : (g*f) n=∑ d ∈ n.divisors,g d*f (n/d) := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d m => g d*f m)]
  rw [tsum_eq_sum (s:=Icc 1 ⌊x⌋₊) (fun d hd => by
    rcases d.eq_zero_or_pos with rfl|hp
    · simp [kernel]
    · have h : ⌊x⌋₊<d := lt_of_not_ge (fun h => hd (mem_Icc.mpr ⟨hp,h⟩))
      have lt : x/(d:ℝ)<1 := (div_lt_one (by exact_mod_cast hp)).mpr ((Nat.floor_lt (zero_le_one.trans hx)).mp h)
      simp [kernel,total,Nat.floor_eq_zero.mpr lt])]
  dsimp only [mean,total,kernel]
  rw [←sum_div]
  simp_rw [coeff,Nat.floor_div_natCast]
  rw [WangSquarefree.hyperbola (fun d m => g d*f m)]
  simp_rw [mul_sum]
end InghamMean
open Finset Filter ArithmeticFunction
open scoped Topology
namespace Ingham1927
open DivisorSquare1916 (total liftF)
open InghamMean
theorem totalZ (x : ℝ) : total Z x=(⌊x⌋₊:ℝ) := by
  unfold total
  calc
    _ = ∑ _n∈Icc 1 ⌊x⌋₊,(1:ℝ) := sum_congr rfl fun n hn => by simp [Z,(show n≠0 by have := (mem_Icc.mp hn).1; omega)]
    _ = _ := by simp [Nat.card_Icc]
theorem divisorOrder (j : ℕ) : ∃ a B : ℝ,0 < a ∧ 0 ≤ B ∧ ∀ x:ℝ,1 ≤ x →
    |total (D (j+2)) x-a*x*(Real.log x)^(j+1)| ≤ B*x*(1+Real.log x)^j := by
  induction j with
  | zero =>
    refine ⟨1,2,by norm_num,by norm_num,?_⟩
    intro x hx
    have h := DivisorSquare1916.transfer Z 0 (a:=1) (B:=1) (by norm_num) (fun y hy => by
      simp only [one_mul,pow_zero,mul_one,totalZ]
      calc
        _ ≤ ∑ _d∈Icc 1 ⌊y⌋₊,(1:ℝ) := by
          apply sum_le_sum; intro d hd
          have hr := DivisorSquare1916.unitRatio hy hd
          have lo := Nat.floor_le (show 0 ≤ y/d by linarith [hr.1])
          have hi := Nat.lt_floor_add_one (y/(d:ℝ))
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        _ ≤ _ := by simpa [Nat.card_Icc] using Nat.floor_le (zero_le_one.trans hy)) x hx
    have hh : liftF Z=D 2 := by change Z*Z=Z^2; ring
    rw [hh] at h
    norm_num at h ⊢
    exact h
  | succ j ih =>
    obtain ⟨a,B,ha,hB,h⟩ := ih
    refine ⟨a/((j+1+1:ℕ):ℝ),B+a,by positivity,add_nonneg hB ha.le,?_⟩
    intro x hx
    have h' := DivisorSquare1916.next (D (j+2)) j ha.le hB h x hx
    change |total (Z*D (j+2)) x - _| ≤ _ at h'
    rw [←Dstep] at h'
    exact h'
theorem logRatio : Tendsto (fun x:ℝ => Real.log x/L x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (Ltop.const_div_atTop 1)
  apply (show Tendsto (fun x:ℝ => 1-1/L x) atTop (𝓝 1) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h0 := zero_lt_one.trans_le (oneL hx)
  dsimp only [L] at h0 ⊢; field_simp; ring
theorem divisorLimit (j : ℕ) : ∃ a:ℝ,0 < a ∧ Tendsto (mean (D (j+2)) (j+1)) atTop (𝓝 a) := by
  obtain ⟨a,B,ha,hB,bd⟩ := divisorOrder j
  let u := fun x:ℝ => a*(Real.log x/L x)^(j+1)
  have hu : Tendsto u atTop (𝓝 a) := by simpa [u] using (logRatio.pow (j+1)).const_mul a
  refine ⟨a,ha,?_⟩
  have hd : Tendsto (fun x:ℝ => mean (D (j+2)) (j+1) x-u x) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (Ltop.const_div_atTop B)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have h0 := zero_lt_one.trans_le (oneL hx)
    have xp := zero_lt_one.trans_le hx
    have sp := zero_lt_one.trans_le (oneScale (j+1) hx)
    have eq : mean (D (j+2)) (j+1) x-u x =
        (total (D (j+2)) x-a*x*(Real.log x)^(j+1))/scale (j+1) x := by
      dsimp only [mean,scale,u]; rw [div_pow]; field_simp
    rw [Real.norm_eq_abs,eq,abs_div,abs_of_pos sp]
    apply (div_le_div_of_nonneg_right (bd x hx) sp.le).trans_eq
    change (B*x*L x^j)/(x*L x^(j+1))=B/L x
    rw [pow_succ]; field_simp
  simpa only [sub_add_cancel,zero_add] using hd.add hu
end Ingham1927
open Ingham1927 InghamMean Finset Filter
open scoped Topology
set_option maxHeartbeats 750000 in
theorem Conjectures.Goldbach.Ingham1927TitchmarshDivisorKPowerAverageOrder : (letI := Classical.propDecidable;
∀ k : ℕ, 1 ≤ k →
  ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (Finset.sum (Finset.Icc 1 N) (fun n : ℕ => (((Nat.divisors n).card : ℝ) ^ k))) /
          ((N : ℝ) * ((Real.log (N : ℝ)) ^ ((2 ^ k) - 1))))
      Filter.atTop (nhds c)) := by
  classical
  intro k hk
  have r2 : 2≤2^k := by simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk)
  let j := 2^k-2
  have r : j+2=2^k := by dsimp only [j]; omega
  have l : j+1=2^k-1 := by omega
  obtain ⟨a,ha,hd⟩ := divisorLimit j
  rw [r] at hd
  obtain ⟨hH,hW⟩ := twoSeries k hk
  let c := (∑' n:ℕ,H k (2^k) n/(n:ℝ))*a
  have hf : Tendsto (mean (F k) (j+1)) atTop (𝓝 c) := by
    have z := conv_mean (H k (2^k)) (D (2^k)) (j+1) a hH hd
    rwa [conv_id] at z
  have c0 : 0≤c := by
    apply ge_of_tendsto hf
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    change 0 ≤ DivisorSquare1916.total (F k) x / scale (j+1) x
    exact div_nonneg (sum_nonneg (s:=Icc 1 ⌊x⌋₊) (f:=fun n => F k n) (fun n _ => by rw [Fval k hk]; positivity)) (zero_le_one.trans (oneScale _ hx))
  have cp : 0<c := by
    apply lt_of_le_of_ne c0
    intro eq
    have hw := conv_mean (W (2^k)) (F k) (j+1) c hW hf
    rw [←eq,mul_zero] at hw
    have le : a≤0 := by
      apply le_of_tendsto_of_tendsto hd hw
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      change DivisorSquare1916.total (D (2^k)) x/scale (j+1) x ≤ DivisorSquare1916.total (W (2^k)*F k) x/scale (j+1) x
      exact div_le_div_of_nonneg_right (sum_le_sum (s:=Icc 1 ⌊x⌋₊) (fun n _ => majorant k hk n)) (zero_le_one.trans (oneScale _ hx))
    linarith
  refine ⟨c,cp,?_⟩
  have hratio : Tendsto (fun x:ℝ => L x/Real.log x) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using logRatio.inv₀ (by norm_num : (1:ℝ)≠0)
  have prod := hf.mul (hratio.pow (j+1))
  simp only [one_pow,mul_one] at prod
  apply (prod.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
  filter_upwards [eventually_ge_atTop 2] with N hN
  have h2 : (2:ℝ)≤N := by exact_mod_cast hN
  have np : (0:ℝ)<N := by linarith
  have lp : 0<L (N:ℝ) := zero_lt_one.trans_le (oneL (by linarith))
  have logp := Real.log_pos (by linarith : (1:ℝ)<N)
  dsimp only [Function.comp_apply,mean,scale,DivisorSquare1916.total]
  rw [Nat.floor_natCast,←l,div_pow]
  simp_rw [Fval k hk]
  field_simp