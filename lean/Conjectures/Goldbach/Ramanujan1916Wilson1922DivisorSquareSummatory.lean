import Mathlib
open Finset ArithmeticFunction
open scoped zeta Moebius sigma
namespace DivisorSquare1916
private noncomputable def Z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
private noncomputable def B : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℝ).ppow 2
private noncomputable def liftF (f : ArithmeticFunction ℝ) := Z*f
private lemma lift_one (f : ArithmeticFunction ℝ) : liftF f 1 = f 1 := by simp [liftF,Z,coe_zeta_mul_apply]
private lemma lift_step (f : ArithmeticFunction ℝ) (p i : ℕ) (hp : p.Prime) :
    liftF f (p^(i+1))=liftF f (p^i)+f (p^(i+1)) := by
  simp only [liftF,Z,coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hp,sum_range_succ (n:=i+1)]
private lemma bval (n : ℕ) : B n = if Squarefree n then 1 else 0 := by
  rw [B,ppow_apply (by decide : 0<2),ArithmeticFunction.intCoe_apply,←Int.cast_pow,moebius_sq]
  split_ifs <;> simp
private lemma firstPow (p i : ℕ) (hp:p.Prime) : liftF B (p^i) = if i=0 then 1 else 2 := by
  induction i with
  | zero => simp [lift_one,bval]
  | succ i ih =>
    rw [lift_step _ _ _ hp,ih,bval]
    cases i with
    | zero => norm_num [hp.squarefree]
    | succ i =>
      have hn : ¬Squarefree (p^(i+1+1)) := by
        intro h
        exact hp.not_isUnit (h p (by rw [←sq]; exact pow_dvd_pow _ (by omega)))
      simp [hn]
private lemma secondPow (p i : ℕ) (hp:p.Prime) : liftF (liftF B) (p^i) = 2*(i:ℝ)+1 := by
  induction i with
  | zero => simp [lift_one,bval]
  | succ i ih => rw [lift_step _ _ _ hp,ih,firstPow _ _ hp,if_neg (Nat.succ_ne_zero i)]; push_cast; ring
private lemma thirdPow (p i : ℕ) (hp:p.Prime) : liftF (liftF (liftF B)) (p^i) = ((i:ℝ)+1)^2 := by
  induction i with
  | zero => simp [lift_one,bval]
  | succ i ih => rw [lift_step _ _ _ hp,ih,secondPow _ _ hp]; push_cast; ring
private lemma arithmetic (q : ℕ) : liftF (liftF (liftF B)) q = (q.divisors.card:ℝ)^2 := by
  let tau : ArithmeticFunction ℝ := ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ)
  have hZ : IsMultiplicative Z := isMultiplicative_zeta.natCast
  have hB : IsMultiplicative B := isMultiplicative_moebius.intCast.ppow
  have ht : IsMultiplicative tau := isMultiplicative_sigma.natCast
  have H : liftF (liftF (liftF B)) = tau.ppow 2 := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hZ.mul (hZ.mul (hZ.mul hB))) _ ht.ppow).mpr
    intro p i hp
    change liftF (liftF (liftF B)) (p^i) = _
    rw [thirdPow _ _ hp,ppow_apply (by decide : 0<2),show tau (p^i)=((i:ℝ)+1) from by simp [tau,sigma_zero_apply_prime_pow hp]]
  rw [H,ppow_apply (by decide : 0<2)]
  simp [tau,sigma_zero_apply]
private noncomputable def total (f : ArithmeticFunction ℝ) (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊,f n
end DivisorSquare1916
open Finset MeasureTheory
namespace WilsonLogIntegral
private lemma compareSum (x : ℝ) (hx : 1≤x) (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc 1 x))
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
private lemma logSum (k : ℕ) (x : ℝ) (hx : 1≤x) :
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
private lemma sqrtSum (N : ℕ) : (∑ d ∈ Icc 1 N,1/Real.sqrt (d:ℝ)) ≤ 2*Real.sqrt N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ k.zero_le)]
    have pos : (0:ℝ)<k+1 := by positivity
    have r := Real.sqrt_pos.mpr pos
    have inc := Real.sqrt_le_sqrt (show (k:ℝ)≤k+1 by linarith)
    have sq1 := Real.sq_sqrt (Nat.cast_nonneg k : 0≤(k:ℝ))
    have sq2 := Real.sq_sqrt pos.le
    push_cast
    have diff : 1/Real.sqrt ((k:ℝ)+1) ≤ 2*(Real.sqrt ((k:ℝ)+1)-Real.sqrt k) := by
      apply (div_le_iff₀ r).mpr
      nlinarith only [sq1,sq2,sq_nonneg (Real.sqrt ((k:ℝ)+1)-Real.sqrt k)]
    linarith
end WilsonLogIntegral
open Finset
namespace WangSquarefree
private lemma hyperbola (F : ℕ → ℕ → ℝ) (R : ℕ) :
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
namespace DivisorSquare1916
open WilsonLogIntegral Finset ArithmeticFunction
private lemma lift_total (f : ArithmeticFunction ℝ) (x : ℝ) :
    total (liftF f) x = ∑ d ∈ Icc 1 ⌊x⌋₊,total f (x/d) := by
  dsimp only [total,liftF,Z]
  simp only [coe_zeta_mul_apply,Nat.floor_div_natCast]
  rw [←WangSquarefree.hyperbola (fun _ m => f m)]
  exact sum_congr rfl (fun q _ => (Nat.sum_div_divisors q f).symm)
private lemma unitRatio {x : ℝ} (hx : 1≤x) {d : ℕ} (hd : d∈Icc 1 ⌊x⌋₊) :
    1≤x/d ∧ x/d≤x := by
  have hp : (1:ℝ)≤d := by exact_mod_cast (mem_Icc.mp hd).1
  have bd := (Nat.cast_le.mpr (mem_Icc.mp hd).2 : (d:ℝ)≤⌊x⌋₊).trans (Nat.floor_le (by linarith))
  exact ⟨(one_le_div (by linarith)).mpr bd,div_le_self (by linarith) hp⟩
private lemma transfer (f : ArithmeticFunction ℝ) (k : ℕ) {a B : ℝ} (ha : 0≤a)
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
private lemma next (f : ArithmeticFunction ℝ) (k : ℕ) {a B : ℝ} (ha : 0≤a) (hB : 0≤B)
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
private lemma sqCard (N : ℕ) [DecidablePred (Squarefree : ℕ → Prop)] :
    (∑ d ∈ Icc 1 N,B d) = (((Icc 1 N).filter (Squarefree : ℕ → Prop)).card:ℝ) := by
  classical
  calc
    _ = ∑ d ∈ Icc 1 N,if Squarefree d then (1:ℝ) else 0 :=
      sum_congr rfl (fun d _ => by by_cases h : Squarefree d <;> simp [bval,h])
    _ = _ := by rw [←sum_filter]; simp
private lemma beginBound {a c : ℝ} (ha : 0≤a) (hc : 0≤c)
    (H : ∀ y : ℝ,1≤y → |total B y-a*y|≤c*Real.sqrt y)
    (x : ℝ) (hx : 1≤x) :
    |total (liftF B) x-a*x*Real.log x| ≤ (2*c+a)*x := by
  have h := transfer B 0 (B:=2*c) ha (fun y hy => by
    simp only [pow_zero,mul_one]
    have hY : 0≤y := zero_le_one.trans hy
    calc
      _ ≤ ∑ d ∈ Icc 1 ⌊y⌋₊,(c*Real.sqrt y)*(1/Real.sqrt (d:ℝ)) := by
        apply sum_le_sum; intro d hd
        exact (H _ (unitRatio hy hd).1).trans_eq (by rw [Real.sqrt_div hY]; ring)
      _ ≤ (c*Real.sqrt y)*(2*Real.sqrt y) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left ((sqrtSum _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hY)) (by norm_num))) (by positivity)
      _ = _ := by rw [show (c*Real.sqrt y)*(2*Real.sqrt y) = 2*c*(Real.sqrt y)^2 by ring,Real.sq_sqrt hY]) x hx
  simpa using h
end DivisorSquare1916


open Finset Filter ArithmeticFunction
open scoped Topology Moebius zeta
namespace CoprimeSquare1849
private noncomputable def m (n : ℕ) : ℝ := (μ n : ℤ)
private noncomputable def u (n : ℕ) : ℝ := m n / (n:ℝ)^2
private lemma mBound (n) : |m n| ≤ 1 := by
  unfold m
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
private lemma series : HasSum u (6/Real.pi^2) := by
  have h : 1 < (2:ℂ).re := by norm_num
  have hm := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h).LSeriesHasSum
  have he := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h,riemannZeta_two] at he
  have hc : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have val : LSeries (fun n => (μ n:ℂ)) 2 = 6/(Real.pi:ℂ)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hc)).mpr
    linear_combination (6:ℂ)*he
  rw [val] at hm
  apply Complex.hasSum_ofReal.mp
  push_cast
  refine HasSum.congr_fun hm (fun n => ?_)
  rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ)≠0)]
  simp [u,m,Complex.cpow_two]
private noncomputable def S (N : ℕ) := ∑ d ∈ range (N+1),u d
private lemma tailBound (N : ℕ) (hN : 0<N) : |6/Real.pi^2-S N| ≤ 1/(N:ℝ) := by
  have step (k : ℕ) (hk : 0<k) : |u (k+1)| ≤ 1/(k:ℝ)-1/((k:ℝ)+1) := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [u,abs_div,abs_of_nonneg (sq_nonneg ((↑(k+1:ℕ)):ℝ))]
    push_cast
    calc
      _ ≤ 1/((k:ℝ)+1)^2 := div_le_div_of_nonneg_right (mBound _) (sq_nonneg _)
      _ ≤ _ := by field_simp; nlinarith
  have finite (K : ℕ) (hK : N ≤ K) : |S K-S N| ≤ 1/(N:ℝ)-1/(K:ℝ) := by
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have eq : S (k+1)-S N = (S k-S N)+u (k+1) := by simp [S,sum_range_succ (n:=k+1)]; ring
      rw [eq]
      push_cast
      exact (abs_add_le ..).trans ((add_le_add ih (step k (hN.trans_le hk))).trans_eq (by ring))
  have lim : Tendsto S atTop (𝓝 (6/Real.pi^2)) := series.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (lim.sub_const (S N)).abs
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (finite k hk).trans (sub_le_self _ (by positivity))
end CoprimeSquare1849
open CoprimeSquare1849

open Finset ArithmeticFunction
open scoped Moebius
namespace SquarefreeCount1885
private lemma countSF (N : ℕ) [DecidablePred (Squarefree : ℕ → Prop)] :
    ((((Icc 1 N).filter (Squarefree : ℕ → Prop)).card : ℝ)) =
      ∑ d ∈ Icc 1 N.sqrt,m d*((N/d^2:ℕ):ℝ) := by
  classical
  let J := Icc 1 N.sqrt
  have indicator (n : ℕ) (hn : n ∈ Icc 1 N) :
      (if Squarefree n then (1:ℝ) else 0) = ∑ d ∈ J,if d^2 ∣ n then m d else 0 := by
    have hpos := (mem_Icc.mp hn).1
    let g := Nat.floorRoot 2 n
    have hg : g ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide,Nat.ne_of_gt hpos⟩
    have sq : Squarefree n ↔ g=1 := by
      constructor
      · intro h
        exact Nat.isUnit_iff.mp (h g (by simpa only [←sq] using (Nat.floorRoot_pow_dvd (n:=2) (a:=n))))
      · intro h d hd
        have hdiv : d ∣ g := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa only [sq] using hd)
        rw [h] at hdiv
        simpa only [Nat.isUnit_iff] using Nat.eq_one_of_dvd_one hdiv
    have eq : J.filter (fun d => d^2 ∣ n) = g.divisors := by
      ext d
      constructor
      · intro h
        exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (mem_filter.mp h).2,hg⟩
      · intro h
        have hdiv := Nat.pow_dvd_iff_dvd_floorRoot.mpr (Nat.mem_divisors.mp h).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
          Nat.le_sqrt'.mpr ((Nat.le_of_dvd hpos hdiv).trans (mem_Icc.mp hn).2)⟩,hdiv⟩
    have id := congrArg (fun f : ArithmeticFunction ℤ => f g) ArithmeticFunction.moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply,ArithmeticFunction.one_apply] at id
    rw [←sum_filter,eq]
    dsimp only [m]
    by_cases hg1 : g=1
    · have hs := sq.mpr hg1
      simp only [hs,hg1,ite_true] at id ⊢
      exact_mod_cast id.symm
    · have hs := mt sq.mp hg1
      simp only [hs,hg1,ite_false] at id ⊢
      exact_mod_cast id.symm
  calc
    _ = ∑ n ∈ Icc 1 N,if Squarefree n then (1:ℝ) else 0 := by rw [←sum_filter]; simp
    _ = _ := sum_congr rfl indicator
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      have eq : Icc 1 N = Ioc 0 N := by ext; simp [Nat.lt_iff_add_one_le]
      rw [←sum_filter,sum_const,nsmul_eq_mul,eq,Nat.Ioc_filter_dvd_card_eq_div,mul_comm]
private lemma nearSF (N : ℕ) :
    |(∑ d ∈ Icc 1 N.sqrt,m d*((N/d^2:ℕ):ℝ))-(N:ℝ)*S N.sqrt| ≤ (N.sqrt:ℝ) := by
  have se : S N.sqrt = ∑ d ∈ Icc 1 N.sqrt,u d := by
    symm
    apply sum_subset (show Icc 1 N.sqrt ⊆ range (N.sqrt+1) from fun d hd => mem_range.mpr (by have := (mem_Icc.mp hd).2; omega))
    intro d hd h
    have : d=0 := by simp only [mem_Icc,mem_range] at hd h; omega
    simp [this,u]
  rw [se,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _d ∈ Icc 1 N.sqrt,(1:ℝ) := by
      apply sum_le_sum; intro d _
      let t := (N:ℝ)/(d:ℝ)^2
      have eq : ⌊t⌋₊=N/d^2 := by
        change ⌊(N:ℝ)/(d:ℝ)^2⌋₊=_
        rw [←Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast]
      have h1 := Nat.floor_le (show 0≤t by dsimp [t]; positivity)
      have h2 := Nat.lt_floor_add_one t
      rw [eq] at h1 h2
      have he : m d*((N/d^2:ℕ):ℝ)-(N:ℝ)*u d = m d * (((N/d^2:ℕ):ℝ)-t) := by dsimp only [t,u]; ring
      rw [he,abs_mul]
      exact (mul_le_mul (mBound d) (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = _ := by simp [Nat.card_Icc]
end SquarefreeCount1885
open SquarefreeCount1885
private theorem localSquarefreeDensity : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N →
    |(((Finset.Icc 1 N).filter (fun n : ℕ => Squarefree n)).card : ℝ) -
      (6 / ((Real.pi) ^ 2)) * (N : ℝ)| ≤
      C * Real.sqrt (N : ℝ)) := by
  refine ⟨3,by norm_num,?_⟩
  intro N hN
  have hr : 1 ≤ N.sqrt := Nat.le_sqrt'.mpr (by simpa)
  have hr' : 1 ≤ (N.sqrt:ℝ) := by exact_mod_cast hr
  have hn0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have root := Real.nat_sqrt_le_real_sqrt (a:=N)
  have hlt : (N:ℝ) < ((N.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' N
  have hs := Real.sq_sqrt hn0
  have upper : Real.sqrt N ≤ 2*(N.sqrt:ℝ) := by nlinarith [Real.sqrt_nonneg (N:ℝ),sq_nonneg ((N.sqrt:ℝ)-1)]
  have budget : (N:ℝ)*(1/(N.sqrt:ℝ)) ≤ 2*Real.sqrt N := by
    rw [mul_one_div,div_le_iff₀ (by linarith)]
    nlinarith only [hs,mul_le_mul_of_nonneg_left upper (Real.sqrt_nonneg (N:ℝ))]
  rw [countSF]
  let F := ∑ d ∈ Icc 1 N.sqrt,m d*((N/d^2:ℕ):ℝ)
  have eq : F - (6/Real.pi^2)*(N:ℝ) = (F-(N:ℝ)*S N.sqrt)+(N:ℝ)*(S N.sqrt-6/Real.pi^2) := by ring
  change |F-_|≤_
  rw [eq]
  calc
    _ ≤ _ := abs_add_le ..
    _ ≤ (N.sqrt:ℝ)+(N:ℝ)*(1/(N.sqrt:ℝ)) := by
      rw [abs_mul,abs_of_nonneg hn0,abs_sub_comm (S N.sqrt)]
      exact add_le_add (nearSF N) (mul_le_mul_of_nonneg_left (tailBound N.sqrt hr) hn0)
    _ ≤ _ := by linarith

open DivisorSquare1916 Finset
theorem Conjectures.Goldbach.Ramanujan1916Wilson1922DivisorSquareSummatory : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 2 ≤ N →
    |(Finset.sum (Finset.Icc 1 N) (fun n : ℕ => (((Nat.divisors n).card : ℝ) ^ 2))) -
      ((1 / ((Real.pi) ^ 2)) * (N : ℝ) * ((Real.log (N : ℝ)) ^ 3))| ≤
      C * (N : ℝ) * ((Real.log (N : ℝ)) ^ 2)) := by
  obtain ⟨c,hc,Hsf⟩ := localSquarefreeDensity
  let a := 6/Real.pi^2
  have ha : 0<a := by dsimp [a]; positivity
  let b := c+a
  have hb : 0<b := add_pos hc ha
  have realSF (x : ℝ) (hx : 1≤x) : |total B x-a*x| ≤ b*Real.sqrt x := by
    let N := ⌊x⌋₊
    have hN : 1≤N := Nat.le_floor hx
    have nle : (N:ℝ)≤x := Nat.floor_le (zero_le_one.trans hx)
    have xle : x≤(N:ℝ)+1 := (Nat.lt_floor_add_one x).le
    have h := Hsf N hN
    rw [←sqCard] at h
    change |total B x-a*(N:ℝ)| ≤ c*Real.sqrt (N:ℝ) at h
    have hgap : |a*((N:ℝ)-x)| ≤ a := by
      rw [abs_mul,abs_of_nonneg ha.le,abs_of_nonpos (sub_nonpos.mpr nle)]
      nlinarith only [mul_le_mul_of_nonneg_left (show -((N:ℝ)-x)≤1 by linarith) ha.le]
    rw [show total B x-a*x = (total B x-a*(N:ℝ))+a*((N:ℝ)-x) by ring]
    apply (abs_add_le ..).trans
    have hroot := Real.sqrt_le_sqrt nle
    have one := Real.one_le_sqrt.mpr hx
    dsimp only [b]
    nlinarith only [add_le_add h hgap,mul_le_mul_of_nonneg_left hroot hc.le,mul_le_mul_of_nonneg_left one ha.le]
  let c1 := 2*b+a
  have hc1 : 0<c1 := by dsimp only [c1]; positivity
  have h1 (x : ℝ) (hx : 1≤x) : |total (liftF B) x-a*x*Real.log x^(0+1)| ≤ c1*x*(1+Real.log x)^0 := by
    simpa [c1] using beginBound ha.le hb.le realSF x hx
  have h2 := next (liftF B) 0 ha.le hc1.le h1
  let c2 := c1+a
  have hc2 : 0≤c2 := (add_pos hc1 ha).le
  have h3 := next (liftF (liftF B)) 1 (a:=a/2) (B:=c2) (by positivity) hc2 (by
    intro x hx
    simpa [c2] using h2 x hx)
  let c3 := c2+a/2
  have hc3 : 0<c3 := by dsimp only [c3]; positivity
  let L := 1+1/Real.log 2
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0<L := by dsimp only [L]; positivity
  refine ⟨c3*L^2,by positivity,?_⟩
  intro N hN
  have hn : 2≤(N:ℝ) := by exact_mod_cast hN
  have loglo := Real.log_le_log (by norm_num : 0<(2:ℝ)) hn
  have hunit : 1≤(1/Real.log 2)*Real.log N := (one_div_mul_cancel hp.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left loglo (by positivity))
  have hlogs : 1+Real.log N ≤ L*Real.log N := by dsimp only [L]; linarith
  have cmp := pow_le_pow_left₀ (show 0≤1+Real.log N by linarith) hlogs 2
  have bound := h3 (N:ℝ) (by linarith)
  have id : a/2/3=1/Real.pi^2 := by dsimp only [a]; ring
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at bound
  rw [id] at bound
  simp only [total,Nat.floor_natCast,arithmetic] at bound
  apply bound.trans
  dsimp only [c3] at *
  rw [mul_pow] at cmp
  nlinarith only [mul_le_mul_of_nonneg_left cmp (mul_nonneg hc3.le (Nat.cast_nonneg N))]

