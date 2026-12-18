import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
open Finset MeasureTheory Filter Topology
noncomputable section

private lemma lfTel (K x y : ℝ) (hk : 1 ≤ K) (hx : 0 ≤ x)
    (h₁ : y ≤ 1) (h₂ : y*x^2 ≤ K^2) :
    y ≤ 6*K^2/(K+x) - 6*K^2/(K+(x+1)) := by
  have hk' : 0 < K := by linarith
  rw [show 6*K^2/(K+x) - 6*K^2/(K+(x+1)) = 6*K^2/((K+x)*(K+(x+1))) by field_simp;ring]
  by_cases h : x ≤ K
  · refine h₁.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith [mul_le_mul (show K+x ≤ 2*K by linarith)
      (show K+(x+1) ≤ 3*K by linarith) (by linarith) (by linarith)]
  have hx' : 0 < x := by linarith
  by_cases hy : y ≤ 0
  · exact hy.trans (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ y*((2*x)*(3*x)) := by gcongr <;> linarith
    _ = 6*(y*x^2) := by ring
    _ ≤ _ := by gcongr


private lemma lfSum (f : ℕ → ℝ) {K : ℝ} (hk : 1 ≤ K) (hf : ∀ k, f k ≤ 1)
    (hf' : ∀ k, f k*(k:ℝ)^2 ≤ K^2) (N : ℕ) : ∑ k ∈ range N, f k ≤ 6*K := by
  have hp : 0 < K := by linarith
  let w (n : ℕ) := 6*K^2/(K+n)
  calc
    _ ≤ ∑ k ∈ range N, (w k-w (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      simpa only [w,Nat.cast_add,Nat.cast_one] using lfTel K k (f k) hk (by positivity) (hf k) (hf' k)
    _ = w 0 - w N := sum_range_sub' w N
    _ ≤ _ := by
      unfold w
      rw [Nat.cast_zero,add_zero]
      exact (sub_le_self _ (by positivity)).trans_eq (by field_simp)

private def lfSin (z : ℝ) (n : ℕ) := 2*Real.sin (Real.pi*(n:ℝ)*z)^2/(n:ℝ)^2
private lemma lfSeries {z : ℝ} (hz : 0 < z) :
    (∑' n, lfSin z n) ≤ 12*Real.pi^2*z := by
  let t := min 1 z
  have ht : 0 < t := lt_min zero_lt_one hz
  have ht' : t ≤ 1 := min_le_left _ _
  let c := 2*Real.pi^2*t^2
  have hc : 0 < c := by unfold c;positivity
  have hs (n : ℕ) : lfSin z n * (n:ℝ)^2 ≤ 2 := by
    by_cases h : n = 0
    · simp [h]
    rw [lfSin,div_mul_cancel₀ _ (by positivity)]
    nlinarith [Real.sin_sq_le_one (Real.pi*(n:ℝ)*z)]
  have hb (n : ℕ) : lfSin z n ≤ c := by
    by_cases hn : n = 0
    · simpa [hn,lfSin] using hc.le
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold c t
    rcases le_total z 1 with h|h
    · rw [min_eq_right h,lfSin,div_le_iff₀ (by positivity)]
      have h2 := Real.abs_sin_le_abs (x:=Real.pi*(n:ℝ)*z)
      rw [abs_of_pos (by positivity : 0 < Real.pi*(n:ℝ)*z)] at h2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3
      nlinarith
    rw [min_eq_left h,one_pow,mul_one]
    nlinarith [hs n,Real.pi_gt_three,mul_le_mul_of_nonneg_left
      (one_le_pow₀ h1 (n:=2)) (show 0 ≤ lfSin z n by unfold lfSin;positivity)]
  have hN (N : ℕ) : ∑ k ∈ range N, lfSin z k ≤ 12*Real.pi^2*z := by
    have h := lfSum (fun n => lfSin z n/c) (K:=1/t) ((one_le_div ht).mpr ht')
      (fun n => (div_le_one hc).mpr (hb n)) (fun n => by
        rw [div_mul_eq_mul_div,div_le_iff₀ hc]
        refine (hs n).trans ?_
        unfold c
        field_simp
        nlinarith [Real.pi_gt_three]) N
    rw [← sum_div,div_le_iff₀ hc] at h
    refine h.trans ?_
    unfold c
    calc
      _ = 12*Real.pi^2*t := by field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  exact le_of_tendsto (summable_of_sum_range_le (fun n => by unfold lfSin;positivity) hN).tendsto_sum_tsum_nat
    (Eventually.of_forall hN)

private def lfM (u : ℝ) (r s : ℕ) :=
  let g := (r.gcd s:ℝ)^2
  (g/((r:ℝ)*(s:ℝ)*Real.pi))^2 *
    (∑' k : ℕ, 2*(Real.sin (Real.pi*(k:ℝ)*u/g))^2/(k:ℝ)^2)
private lemma lfMb {u : ℝ} (hu : 1 ≤ u) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    lfM u r s ≤ 12*u*((r.gcd s:ℝ)/((r:ℝ)*s))^2 := by
  have hp : 0 < r.gcd s := Nat.gcd_pos_of_pos_left s hr
  have hu' : 0 < u := by linarith
  let g := (r.gcd s:ℝ)^2
  have hg : 0 < g := by unfold g;positivity
  have he (k : ℕ) : 2*(Real.sin (Real.pi*(k:ℝ)*u/g))^2/(k:ℝ)^2 = lfSin (u/g) k := by
    rw [lfSin,mul_div_assoc (Real.pi*(k:ℝ)) u g]
  unfold lfM
  dsimp only
  change (g/((r:ℝ)*s*Real.pi))^2 * (∑' k : ℕ, 2*(Real.sin (Real.pi*(k:ℝ)*u/g))^2/(k:ℝ)^2) ≤ _
  simp_rw [he]
  refine (mul_le_mul_of_nonneg_left (lfSeries (div_pos hu' hg)) (sq_nonneg _)).trans_eq ?_
  unfold g;field_simp

private def lfQ (d n : ℕ) : ℝ := if d ∣ n then ((d:ℝ)/n)^2 else 0
private lemma lfQ0 (d n : ℕ) : 0 ≤ lfQ d n := by unfold lfQ;split <;> positivity
private lemma lfTail (A B d : ℕ) (hd : 0 < d) (hB : A ≤ B) :
    (∑ n ∈ Ioc A B, lfQ d n) ≤ 2/((↑(A/d:ℕ):ℝ)+1) := by
  let g (k : ℕ) := 2/(k:ℝ) - 2/((k:ℝ)+1)
  have h1 (k : ℕ) (hk : 1 ≤ k) : (1/(k:ℝ))^2 ≤ g k := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold g
    field_simp
    nlinarith
  unfold lfQ
  rw [← sum_filter]
  have he : (∑ k ∈ Ico (A/d+1) (B/d+1), g k) ≤ 2/((↑(A/d:ℕ):ℝ)+1) := by
    have hi := sum_Ico_sub (fun n : ℕ => -(2/(n:ℝ))) (show A/d+1 ≤ B/d+1 by
      exact Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
    simp only [Nat.cast_add,Nat.cast_one,neg_sub_neg] at hi
    unfold g
    rw [hi]; exact sub_le_self _ (by positivity)
  refine le_trans (sum_le_sum_of_injOn (fun n => n/d) ?_ ?_ ?_ ?_) he
  · intro n hn m hm h
    exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have h₃ : A/d < n/d := by rw [Nat.div_lt_iff_lt_mul hd,Nat.div_mul_cancel hj];exact h₁
    exact mem_Ico.mpr ⟨h₃,Nat.lt_succ_of_le (Nat.div_le_div_right h₂)⟩
  · intro n hn
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
    have hk : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul];exact Nat.le_of_dvd (by omega) hj)
    have he' : (↑(n/d:ℕ):ℝ) * d = n := by exact_mod_cast Nat.div_mul_cancel hj
    rw [show (d:ℝ)/n = 1/(↑(n/d:ℕ):ℝ) by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr;rw [mul_comm,he',one_mul]]
    exact h1 _ hk
  · intro k hk _
    exact (sq_nonneg _).trans (h1 k ((Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Ico.mp hk).1))

private lemma lfDom (A : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (F : ℕ → ℕ → ℝ) (hf : ∀ i ∈ Icc 1 A, ∀ j ∈ s,
      F i j ≤ w (i.gcd j)*lfQ (i.gcd j) i*lfQ (i.gcd j) j) :
    ∑ i ∈ Icc 1 A, ∑ j ∈ s, F i j ≤
      ∑ d ∈ Icc 1 A, w d*(∑ i ∈ Icc 1 A, lfQ d i)*(∑ j ∈ s, lfQ d j) := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s:=Icc 1 A) (t:=s)]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
  have hd : i.gcd j ∈ Icc 1 A := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left j hi',(Nat.le_of_dvd hi' (Nat.gcd_dvd_left i j)).trans hi''⟩
  refine (hf i hi j hj).trans ?_
  exact single_le_sum (f:=fun d => w d*lfQ d i*lfQ d j)
    (fun d _ => mul_nonneg (mul_nonneg (hw d) (lfQ0 _ _)) (lfQ0 _ _)) hd

private lemma lfAll (A d : ℕ) (hd : 0 < d) : (∑ i ∈ Icc 1 A, lfQ d i) ≤ 2 := by
  have he : Icc 1 A = Ioc 0 A := by ext n;simp only [mem_Icc,mem_Ioc];omega
  rw [he]
  simpa using lfTail 0 A d hd (Nat.zero_le _)

private lemma lfCross {R B u : ℝ} (hR : 1 ≤ R) (hB : R ≤ B) (hu : 1 ≤ u) :
    (∑ r ∈ Icc 1 ⌊Real.sqrt R⌋₊, ∑ s ∈ Ioc ⌊Real.sqrt R⌋₊ ⌊Real.sqrt B⌋₊, lfM u r s)
      ≤ 144*u*Real.log (2*R)/Real.sqrt R := by
  let A := ⌊Real.sqrt R⌋₊
  let N := ⌊Real.sqrt B⌋₊
  have ha : 1 ≤ A := (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hR)
  have hn : A ≤ N := Nat.floor_mono (Real.sqrt_le_sqrt hB)
  have hr : 0 < R := by linarith
  have hu' : 0 < u := by linarith
  have hw : ∀ d : ℕ, 0 ≤ 12*u/(d:ℝ)^2 := fun _ => by positivity
  refine (lfDom A (Ioc A N) _ hw (lfM u) ?_).trans ?_
  · intro r h1 s h2
    have h3 := (mem_Icc.mp h1).1
    have h4 := ha.trans ((mem_Ioc.mp h2).1.le)
    have hd := Nat.gcd_pos_of_pos_left s h3
    refine (lfMb hu h3 h4).trans_eq ?_
    rw [lfQ,lfQ,ite_eq_left (Nat.gcd_dvd_left _ _),ite_eq_left (Nat.gcd_dvd_right _ _)]
    field_simp
  calc
    _ ≤ ∑ d ∈ Icc 1 A, (48*u/Real.sqrt R)*(1/(d:ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      have h := (mem_Icc.mp hd).1
      have hl : Real.sqrt R ≤ (↑(A/d:ℕ)+1:ℝ)*d := by
        refine (Nat.lt_floor_add_one _).le.trans ?_
        rw [add_mul,one_mul]
        exact_mod_cast (show A+1 ≤ A/d*d + d from Nat.lt_div_mul_add h)
      have ht : (∑ s ∈ Ioc A N, lfQ d s) ≤ 2*d/Real.sqrt R := by
        refine (lfTail A N d h hn).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (lfAll A d h) (hw d)) ht
        (sum_nonneg fun _ _ => lfQ0 _ _) (by positivity)).trans_eq (by field_simp;norm_num)
    _ = 48*u/Real.sqrt R * (harmonic A:ℝ) := by
      rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum];simp only [one_div,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := by
      have he : (A:ℝ) ≤ R := (Nat.floor_le (Real.sqrt_nonneg R)).trans
        (by nlinarith [Real.sq_sqrt hr.le,sq_nonneg (Real.sqrt R-1)])
      have hl : (harmonic A:ℝ) ≤ 3*Real.log (2*R) := by
        rw [Real.log_mul (by norm_num) hr.ne']
        linarith [harmonic_le_one_add_log A,Real.log_le_log (by positivity : (0:ℝ) < A) he,
          Real.log_nonneg hR,Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 48*u/Real.sqrt R)).trans_eq (by ring)

private def lfF (p : ℕ) (x : ℝ) := Int.fract (x/(p:ℝ))
private def lfD (u : ℝ) (p : ℕ) (x : ℝ) := lfF p x - lfF p (x+u)
private lemma lfDP (u : ℝ) {p : ℕ} (hp : 0 < p) (x : ℝ) :
    lfD u p x = (⌊(x+u)/(p:ℝ)⌋:ℝ) - (⌊x/(p:ℝ)⌋:ℝ) - u/(p:ℝ) := by
  unfold lfD lfF Int.fract
  ring
private lemma lfFP {p : ℕ} (hp : 0 < p) : Function.Periodic (lfF p) (p:ℝ) := by
  intro x
  rw [lfF,lfF,add_div,div_self (by positivity),Int.fract_add_one]
private lemma lfPer (u : ℝ) {p : ℕ} (hp : 0 < p) : Function.Periodic (lfD u p) (p:ℝ) := by
  intro x
  rw [lfD,lfD,lfFP hp x,add_right_comm,lfFP hp (x+u)]
private lemma lfAbs (u : ℝ) (p : ℕ) (x : ℝ) : |lfD u p x| ≤ 1 := by
  unfold lfD lfF
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (x/(p:ℝ)),Int.fract_lt_one ((x+u)/(p:ℝ))],
    by linarith [Int.fract_lt_one (x/(p:ℝ)),Int.fract_nonneg ((x+u)/(p:ℝ))]⟩

private lemma lfBoundInt {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ x, |f x| ≤ 1) (l r : ℝ) :
    IntervalIntegrable f volume l r := by
  apply IntegrableOn.intervalIntegrable
  refine (integrableOn_const (C:=(1:ℝ)) measure_Icc_lt_top.ne).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using h x

private lemma lfFM (p : ℕ) : Measurable (lfF p) := by
  unfold lfF Int.fract
  fun_prop
private lemma lfDM (u : ℝ) (p : ℕ) : Measurable (lfD u p) :=
  (lfFM p).sub ((lfFM p).comp (measurable_id.add measurable_const))
private lemma lfIP (u : ℝ) (p q : ℕ) (l r : ℝ) :
    IntervalIntegrable (fun x => lfD u p x * lfD u q x) volume l r :=
  lfBoundInt ((lfDM u p).mul (lfDM u q)) (fun x => by
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul (lfAbs u p x) (lfAbs u q x) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)) l r

private lemma lfHerm (u x : ℝ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    ∑ i ∈ range m, lfD u (d*m) (x+(i:ℝ)*d) = lfD u d x := by
  have hh (y : ℝ) :
      ∑ i ∈ range m, (⌊(y+(i:ℝ)*d)/(↑(d*m:ℕ):ℝ)⌋:ℝ) = (⌊y/(d:ℝ)⌋:ℝ) := by
    rw [← Int.cast_sum]
    have he (i : ℕ) : (y+(i:ℝ)*d)/(↑(d*m:ℕ):ℝ) = y/((d:ℝ)*m)+i/(m:ℝ) := by
      rw [Nat.cast_mul];field_simp
    simp_rw [he]
    rw [Int.sum_floor_add_div,show (m:ℝ)*(y/((d:ℝ)*m)) = y/d by field_simp]
  simp_rw [lfDP u (Nat.mul_pos hd hm),show ∀ i : ℕ, x+(i:ℝ)*d+u = x+u+i*d from fun _ => by ring]
  rw [sum_sub_distrib,sum_sub_distrib,hh,hh,sum_const,card_range,nsmul_eq_mul,lfDP u hd,
      Nat.cast_mul, show (m:ℝ)*(u/((d:ℝ)*m)) = u/d by field_simp]

private lemma lfLift {E : Type} {f : ℝ → E} {p T : ℕ}
    (h : Function.Periodic f (p:ℝ)) (hd : p ∣ T) : Function.Periodic f (T:ℝ) := by
  obtain ⟨n,rfl⟩ := hd
  simpa [nsmul_eq_mul,mul_comm] using h.nsmul n

private lemma lfShift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (h : Function.Periodic f T) (x a : ℝ) :
    (∫ y in x..x+T, f (y+a)) = ∫ y in x..x+T, f y := by
  rw [intervalIntegral.integral_comp_add_right,add_right_comm x T a]
  exact h.intervalIntegral_add_eq _ _

private lemma lfMove (u x : ℝ) {p q T : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : p ∣ T) (hs : q ∣ T) (i : ℕ) :
    (∫ y in x..x+T, lfD u p (y+(i:ℝ)*(p.gcd q)) * lfD u q y) =
    ∫ y in x..x+T, lfD u p y * lfD u q y := by
  have h := (lfLift (lfPer u hp) ht).mul (lfLift (lfPer u hq) hs)
  let a := ((i:ℤ)*p.gcdB q) • (q:ℝ)
  have e (y : ℝ) : y+(i:ℝ)*(p.gcd q) = y+a + ((i:ℤ)*p.gcdA q) • (p:ℝ) := by
    have h' := congrArg (Int.cast : ℤ → ℝ) (Nat.gcd_eq_gcd_ab p q)
    unfold a
    simp only [zsmul_eq_mul]
    push_cast at h' ⊢
    rw [h'];ring
  simpa only [Pi.mul_apply,e, (lfPer u hp).zsmul ((i:ℤ)*p.gcdA q) _,
    show ∀ y, lfD u q (y+a) = lfD u q y from (lfPer u hq).zsmul _] using
      lfShift h x a


private def lfJ (x u : ℝ) (T p q : ℕ) :=
  ∫ y in x..x+T, lfD u p y * lfD u q y
private lemma lfRed (x u : ℝ) {T p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : p ∣ T) (hs : q ∣ T) :
    lfJ x u T p q = ((p.gcd q:ℝ)/p)*lfJ x u T (p.gcd q) q := by
  let d := p.gcd q
  let m := p/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left q hp
  have he : d*m = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at he;omega
  have h (y : ℝ) : lfD u d y * lfD u q y =
      ∑ i ∈ range m, lfD u p (y+i*d) * lfD u q y := by
    rw [← sum_mul,← lfHerm u y hd hm,he]
  have hi : lfJ x u T d q = (m:ℝ)*lfJ x u T p q := by
    unfold lfJ
    simp_rw [h]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [show ∀ i : ℕ, (∫ y in x..x+T, lfD u p (y+i*d)*lfD u q y) =
        (∫ y in x..x+T, lfD u p y*lfD u q y) from lfMove u x hp hq ht hs]
      rw [sum_const,card_range,nsmul_eq_mul]
    · intro i _
      refine lfBoundInt (f:=fun y => lfD u p (y+i*d) * lfD u q y)
        (((lfDM u p).comp (measurable_id.add measurable_const)).mul (lfDM u q)) ?_ _ _
      intro y
      rw [abs_mul]
      exact (mul_le_mul (lfAbs u p _) (lfAbs u q _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  change _ = ((d:ℝ)/p)*lfJ x u T d q
  rw [hi,← mul_assoc,div_mul_eq_mul_div,← Nat.cast_mul,he,div_self (by positivity),one_mul]
private lemma lfPair (x u : ℝ) {T p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (ht : p ∣ T) (hs : q ∣ T) :
    lfJ x u T p q = ((p.gcd q:ℝ)/p)*(((p.gcd q:ℝ)/q)*lfJ x u T (p.gcd q) (p.gcd q)) := by
  have hd := Nat.gcd_pos_of_pos_left q hp
  have he : lfJ x u T (p.gcd q) q = lfJ x u T q (p.gcd q) := by
    unfold lfJ; simp_rw [mul_comm (lfD u (p.gcd q) _) (lfD u q _)]
  rw [lfRed x u hp hq ht hs, he, lfRed x u hq hd hs ((Nat.gcd_dvd_left _ _).trans ht),
    Nat.gcd_eq_right (Nat.gcd_dvd_right _ _)]


private lemma lfDiag (x : ℝ) {u : ℝ} (hu : 0 ≤ u) {T p : ℕ} (hp : 0 < p) (ht : p ∣ T) :
    |lfJ x u T p p| ≤ (T:ℝ) * min 1 (2*u/p) := by
  have hxt : x ≤ x+(T:ℝ) := by simp
  have hi := lfIP u p p x (x+T)
  have hf (a b : ℝ) : IntervalIntegrable (lfF p) volume a b := by
    refine lfBoundInt (lfFM p) (fun y => ?_) _ _
    rw [lfF,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have hf' : IntervalIntegrable (fun y => lfF p (y+u)) volume x (x+T) := by
    refine lfBoundInt (f:=fun y => lfF p (y+u))
      ((lfFM p).comp (measurable_id.add measurable_const)) (fun y => ?_) _ _
    rw [lfF,abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have h0 : (∫ y in x..x+T, lfD u p y) = 0 := by
    unfold lfD
    rw [intervalIntegral.integral_sub (hf _ _) hf',lfShift (lfLift (lfFP hp) ht),sub_self]
  have hd := lfBoundInt (lfDM u p) (lfAbs u p) x (x+T)
  have hh (y : ℝ) : lfD u p y * lfD u p y ≤ |lfD u p y| := by
    nlinarith [sq_abs (lfD u p y),mul_le_mul_of_nonneg_left (lfAbs u p y) (abs_nonneg (lfD u p y))]
  unfold lfJ
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hxt (fun y _ => mul_self_nonneg _)),
      mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
  refine le_min ?_ ?_
  · refine (intervalIntegral.integral_mono hxt hi (intervalIntegrable_const (c:=(1:ℝ)))
      (fun y => (hh y).trans (lfAbs u p y))).trans_eq ?_
    simp [intervalIntegral.integral_const]
  · refine (intervalIntegral.integral_mono hxt hi (hd.add (intervalIntegrable_const (c:=2*u/p)))
      (fun y => (hh y).trans ?_)).trans_eq ?_
    · change |lfD u p y| ≤ lfD u p y + 2*u/p
      have h : (⌊y/(p:ℝ)⌋:ℝ) ≤ (⌊(y+u)/(p:ℝ)⌋:ℝ) := by
        exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (le_add_of_nonneg_right hu) (Nat.cast_nonneg p))
      rw [lfDP u hp,mul_div_assoc 2 u]
      exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ u/p by positivity]⟩
    · rw [intervalIntegral.integral_add hd intervalIntegrable_const,h0,intervalIntegral.integral_const]
      simp [smul_eq_mul]


private lemma lfGcd {r s : ℕ} (hr : 0 < r) :
    (r^2).gcd (s^2) = (r.gcd s)^2 := by
  have hc := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s hr)).pow 2 2
  calc
    _ = ((r.gcd s * (r/r.gcd s))^2).gcd ((r.gcd s*(s/r.gcd s))^2) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = _ := by rw [mul_pow,mul_pow,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
private def lfMu (r : ℕ) : ℝ := (ArithmeticFunction.moebius r:ℝ)
private lemma lfMuB (r : ℕ) : |lfMu r| ≤ 1 := by
  by_cases h : ArithmeticFunction.moebius r = 0
  · simp [lfMu,h]
  rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp h with h|h <;> simp [lfMu,h]

private lemma lfEntry (x : ℝ) {u : ℝ} (hu : 0 ≤ u) {T r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (ht : r^2 ∣ T) (hv : s^2 ∣ T) :
    lfMu r * lfMu s * lfJ x u T (r^2) (s^2) ≤
      (T:ℝ)*min 1 (2*u/(r.gcd s:ℝ)^2)*lfQ (r.gcd s) r*lfQ (r.gcd s) s := by
  have h := Nat.gcd_pos_of_pos_left s hr
  have hd : (r.gcd s)^2 ∣ T := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2).trans ht
  have hb := lfDiag x hu (pow_pos h 2) hd
  have h1 := mul_le_mul (lfMuB r) (lfMuB s) (abs_nonneg _) zero_le_one
  rw [one_mul] at h1
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
  rw [one_mul,lfPair x u (pow_pos hr 2) (pow_pos hs 2) ht hv,lfGcd hr, abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (↑((r.gcd s)^2:ℕ):ℝ)/↑(r^2:ℕ)),
    abs_of_nonneg (by positivity : 0 ≤ (↑((r.gcd s)^2:ℕ):ℝ)/↑(s^2:ℕ)),
    lfQ,lfQ,ite_eq_left (Nat.gcd_dvd_left _ _),ite_eq_left (Nat.gcd_dvd_right _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)).trans_eq ?_
  push_cast
  ring


private def lfW0 (u : ℝ) (d : ℕ) := min 1 (2*u/(d:ℝ)^2)
private lemma lfMain (x : ℝ) {u : ℝ} (hu : 1 ≤ u) (A T : ℕ)
    (ht : ∀ r ∈ Icc 1 A, r^2 ∣ T) :
    (∑ r ∈ Icc 1 A, ∑ s ∈ Icc 1 A, lfMu r * lfMu s * lfJ x u T (r^2) (s^2)) ≤
      48*T*Real.sqrt u := by
  have h : 0 < u := by linarith
  have hw (d : ℕ) : 0 ≤ lfW0 u d := by unfold lfW0;positivity
  have he (d : ℕ) : lfW0 u d * (d:ℝ)^2 ≤ (Real.sqrt (2*u))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    by_cases hd : d = 0
    · simpa [hd] using h.le
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg (d:ℝ))).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hsum := lfSum (lfW0 u) (Real.one_le_sqrt.mpr (by linarith : 1 ≤ 2*u))
    (fun d => min_le_left _ _) he (A+1)
  have h' : (∑ d ∈ Icc 1 A, lfW0 u d) ≤ 12*Real.sqrt u := by
    refine (sum_le_sum_of_subset_of_nonneg (s:=Icc 1 A) (t:=range (A+1))
      (fun d hd => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)) (fun d _ _ => hw d)).trans
        (hsum.trans ?_)
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*u by positivity),Real.sq_sqrt h.le,Real.sqrt_nonneg u]
  have hw' (d : ℕ) := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (hw d)
  refine (lfDom A (Icc 1 A) _ hw' _ (fun r hr s hs =>
    lfEntry x h.le (mem_Icc.mp hr).1 (mem_Icc.mp hs).1 (ht r hr) (ht s hs))).trans ?_
  calc
    _ ≤ ∑ d ∈ Icc 1 A, 4*T*lfW0 u d := by
      refine sum_le_sum fun d hd => ?_
      have hb := lfAll A d (mem_Icc.mp hd).1
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hb (hw' d)) hb
        (sum_nonneg fun _ _ => lfQ0 _ _) (mul_nonneg (hw' d) (by norm_num))).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (by ring)


private def lfE (t : ℝ) : ℂ := Complex.exp (t*(2*Real.pi*Complex.I))
private lemma lfE0 : lfE 0 = 1 := by simp [lfE]
private lemma lfEAdd (t s : ℝ) : lfE (t+s) = lfE t * lfE s := by
  simp [lfE,add_mul,Complex.exp_add]
private lemma lfEZ (n : ℤ) : lfE n = 1 := by
  rw [lfE,Complex.exp_eq_one_iff]
  exact ⟨n,by push_cast;rfl⟩
private lemma lfEN {t : ℝ} (h : |t| < 1) (ht : t ≠ 0) : lfE t ≠ 1 := by
  intro hh
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hh
  have hp : (2*Real.pi*Complex.I:ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have he : t = (n:ℝ) := by exact_mod_cast mul_right_cancel₀ hp hn
  rw [he] at h ht
  have h' : |n| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  exact ht (by simp [show n = 0 by omega])
private lemma lfEC : Continuous lfE := by
  exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private def lfZ (x T : ℝ) (m : ℕ) (y : ℝ) := ∑ i ∈ range m, lfE (i*(y-x)/T)
private def lfW (x T : ℝ) (m : ℕ) (y : ℝ) := ‖lfZ x T m y‖^2
private lemma lfWC (x T : ℝ) (m : ℕ) : Continuous (lfW x T m) := by
  refine Continuous.pow (Continuous.norm (continuous_finsetSum _ (fun i _ => ?_))) _
  exact lfEC.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)
private lemma lfWexp (x T : ℝ) (m : ℕ) (y : ℝ) :
    (lfW x T m y:ℂ) =
    ∑ i ∈ range m, ∑ j ∈ range m, lfE (((i:ℝ)-j)*(y-x)/T) := by
  have he (a b : ℝ) : lfE a * starRingEnd ℂ (lfE b) = lfE (a-b) := by
    unfold lfE
    rw [← Complex.exp_conj,← Complex.exp_add]
    simp [map_ofNat];ring_nf
  rw [lfW,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,lfZ,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [he,sub_mul,sub_div]

private lemma lfWL {x T Δ : ℝ} {m : ℕ} (ht : 0 < T) (hd : 8*m*Δ ≤ T)
    (y : ℝ) (hy : y ∈ Set.Icc x (x+Δ)) : (m:ℝ)^2/4 ≤ lfW x T m y := by
  have h (i : ℕ) (hi : i ∈ range m) : 1/2 ≤ (lfE (i*(y-x)/T)).re := by
    have h0 : 0 ≤ y-x := sub_nonneg.mpr hy.1
    have h1 : y-x ≤ Δ := by linarith [hy.2]
    let z := (i:ℝ)*(y-x)/T*(2*Real.pi)
    have hz : 0 ≤ z := by unfold z;positivity
    have hz' : z ≤ 1 := by
      unfold z
      rw [div_mul_eq_mul_div,div_le_iff₀ ht,one_mul]
      calc
        _ ≤ (m:ℝ)*Δ*8 := by
          have h2 : (i:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
          have h3 : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
          have h4 := h0.trans h1
          gcongr
        _ ≤ _ := by linarith
    have e : lfE (i*(y-x)/T) = Complex.exp (z*Complex.I) := by
      unfold lfE z;push_cast;ring_nf
    rw [e,Complex.exp_ofReal_mul_I_re]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z)]
  have he : (m:ℝ)/2 ≤ ‖lfZ x T m y‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [lfZ,Complex.re_sum]
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one_div] using sum_le_sum h
  rw [lfW]
  nlinarith [pow_le_pow_left₀ (by positivity) he 2]


private lemma lfZero (x : ℝ) {P T : ℕ} (hp : 0 < P) (ht : 0 < T) (hd : P ∣ T)
    {f : ℝ → ℝ} (hf : Function.Periodic f (P:ℝ))
    (i j : ℕ) (hne : i ≠ j) (hsmall : |(i:ℝ)-j| * P < T) :
    (∫ y in x..x+T, lfE (((i:ℝ)-j)*(y-x)/T)*(f y:ℂ)) = 0 := by
  let k := (i:ℝ)-j
  let g (y : ℝ) := lfE (k*(y-x)/T)*(f y:ℂ)
  have hper : Function.Periodic g (T:ℝ) := by
    intro y
    unfold g
    rw [lfLift hf hd y,show k*(y+T-x)/T = k*(y-x)/T + k by field_simp;ring,lfEAdd,
      show lfE k = 1 by simpa [k] using lfEZ ((i:ℤ)-j),mul_one]
  have he (y : ℝ) : g (y+P) = lfE (k*P/T)*g y := by
    unfold g
    rw [hf y,show k*(y+P-x)/T = k*P/T + k*(y-x)/T by ring,lfEAdd,mul_assoc]
  have hz := lfShift hper x P
  simp_rw [he] at hz
  rw [intervalIntegral.integral_const_mul] at hz
  have ha : lfE (k*P/T) ≠ 1 := by
    apply lfEN
    · rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<P),
        abs_of_pos (by positivity : (0:ℝ)<T),div_lt_one (by positivity)]
      exact hsmall
    · have hk : k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
      exact div_ne_zero (mul_ne_zero hk (by positivity)) (by positivity)
  exact (mul_eq_zero.mp (show (lfE (k*P/T)-1)*(∫ y in x..x+T, g y) = 0 by
    rw [sub_mul,one_mul,hz,sub_self])).resolve_left (sub_ne_zero.mpr ha)

private lemma lfIS {E : Type} [NormedAddCommGroup E] {a b : ℝ} {s : Finset ℕ}
    {f : ℕ → ℝ → E} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun y => ∑ i ∈ s, f i y) volume a b := by
  rw [show (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i by ext;rw [Finset.sum_apply]]
  exact IntervalIntegrable.sum s hf

private lemma lfWeighted (x : ℝ) {P T m : ℕ} (hp : 0 < P) (ht : 0 < T) (hd : P ∣ T)
    (hs : (m:ℝ)*P ≤ T) {f : ℝ → ℝ} (hf : Function.Periodic f (P:ℝ))
    (hi : IntervalIntegrable f volume x (x+T)) :
    (∫ y in x..x+T, lfW x T m y*f y) = (m:ℝ)*(∫ y in x..x+T, f y) := by
  let g (i j : ℕ) (y : ℝ) := lfE (((i:ℝ)-j)*(y-x)/T)*(f y:ℂ)
  have hgi (i j : ℕ) : IntervalIntegrable (g i j) volume x (x+T) := by
    have h : IntervalIntegrable (fun y => (f y:ℂ)) volume x (x+T) :=
      ⟨hi.1.ofReal,hi.2.ofReal⟩
    exact h.continuousOn_mul
      (lfEC.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)).continuousOn
  have he (y : ℝ) : ((lfW x T m y*f y:ℝ):ℂ) =
      ∑ i ∈ range m, ∑ j ∈ range m, g i j y := by
    rw [Complex.ofReal_mul,lfWexp]
    simp only [sum_mul,g]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => lfIS (fun j _ => hgi i j))]
  calc
    _ = ∑ _i ∈ range m, Complex.ofReal (∫ y in x..x+T, f y) := by
      refine sum_congr rfl fun i hi' => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => hgi i j),sum_eq_single_of_mem i hi']
      · simp only [g,sub_self,zero_mul,zero_div,lfE0,one_mul,intervalIntegral.integral_ofReal]
      intro j hj hji
      refine lfZero x hp ht hd hf i j (Ne.symm hji) (lt_of_lt_of_le ?_ hs)
      apply mul_lt_mul_of_pos_right _ (by positivity)
      rw [abs_lt]
      have h1 : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi'
      have h2 : (j:ℝ) < m := by exact_mod_cast mem_range.mp hj
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

private def lfS (A : ℕ) (u y : ℝ) := ∑ r ∈ Icc 1 A, lfMu r*lfD u (r^2) y
private def lfTerm (u : ℝ) (r s : ℕ) (y : ℝ) :=
  lfMu r * lfMu s * (lfD u (r^2) y * lfD u (s^2) y)
private lemma lfExpand (A : ℕ) (u y : ℝ) :
    lfS A u y ^ 2 = ∑ r ∈ Icc 1 A, ∑ s ∈ Icc 1 A, lfTerm u r s y := by
  rw [lfS,sq,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun s _ => by unfold lfTerm;ring
private lemma lfTI (u : ℝ) (r s : ℕ) (a b : ℝ) : IntervalIntegrable (lfTerm u r s) volume a b :=
  (lfIP u (r^2) (s^2) a b).const_mul _
private lemma lfSI (A : ℕ) (u a b : ℝ) :
    IntervalIntegrable (fun y => lfS A u y ^ 2) volume a b := by
  simp_rw [lfExpand]
  exact lfIS (fun r _ => lfIS (fun s _ => lfTI u r s a b))
private lemma lfTPer (u : ℝ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Function.Periodic (lfTerm u r s) (↑(r^2*s^2:ℕ):ℝ) := by
  intro y
  unfold lfTerm
  rw [lfLift (lfPer u (pow_pos hr 2)) (dvd_mul_right _ (s^2)) y,
      lfLift (lfPer u (pow_pos hs 2)) (dvd_mul_left _ (r^2)) y]

private lemma lfIntSum (x u : ℝ) (A T m : ℕ) (ht : 0 < T)
    (hd : ∀ r ∈ Icc 1 A, ∀ s ∈ Icc 1 A, r^2*s^2 ∣ T)
    (hs : ∀ r ∈ Icc 1 A, ∀ s ∈ Icc 1 A, (m:ℝ)*↑(r^2*s^2:ℕ) ≤ T) :
    (∫ y in x..x+T, lfW x T m y * lfS A u y^2) =
      (m:ℝ)*(∑ r ∈ Icc 1 A, ∑ s ∈ Icc 1 A, lfMu r*lfMu s*lfJ x u T (r^2) (s^2)) := by
  have hi (r s : ℕ) := (lfTI u r s x (x+T)).continuousOn_mul (lfWC x T m).continuousOn
  simp_rw [lfExpand,mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun r _ => lfIS (fun s _ => hi r s))]
  refine sum_congr rfl fun r hr => ?_
  rw [intervalIntegral.integral_finsetSum (fun s _ => hi r s)]
  refine sum_congr rfl fun s h => ?_
  have h1 : 0 < r := (mem_Icc.mp hr).1
  have h2 : 0 < s := (mem_Icc.mp h).1
  rw [lfWeighted x (by positivity : 0 < r^2*s^2) ht (hd r hr s h) (hs r hr s h)
      (lfTPer u h1 h2) (lfTI u r s _ _)]
  unfold lfTerm lfJ
  rw [intervalIntegral.integral_const_mul]


private lemma lfShort (x u Δ : ℝ) {m T A : ℕ} (hd : 0 ≤ Δ) (ht : 0 < (T:ℝ))
    (hs : Δ ≤ T) (hb : 8*m*Δ ≤ T) :
    (m:ℝ)^2/4*(∫ y in Set.Icc x (x+Δ), lfS A u y^2) ≤
      (∫ y in x..x+T, lfW x T m y * lfS A u y^2) := by
  have hx : x ≤ x+Δ := by linarith
  have hi (b : ℝ) := (lfSI A u x b).continuousOn_mul (lfWC x T m).continuousOn
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on hx ((lfSI A u x _).const_mul _) (hi _)
    (fun y hy => mul_le_mul_of_nonneg_right (lfWL ht hb y hy) (sq_nonneg _))).trans ?_
  exact intervalIntegral.integral_mono_interval le_rfl hx (by linarith)
    (Eventually.of_forall fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hi _)

set_option maxHeartbeats 1000000 in
private lemma lfFirst (x : ℝ) {R u Δ : ℝ} (hr : 1 ≤ R) (hu : 1 ≤ u) (hd : 0 ≤ Δ) :
    (∫ y in Set.Icc x (x+Δ), lfS ⌊Real.sqrt R⌋₊ u y^2) ≤
      2000*(Δ+R^2)*Real.sqrt u := by
  let A := ⌊Real.sqrt R⌋₊
  let L := Δ+R^2
  let m := A.factorial^2 * A.factorial^2
  let N := ⌈8*L⌉₊
  let T := m*N
  have hL : 1 ≤ L := by unfold L;nlinarith
  have hm : 0 < m := by unfold m; exact Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (pow_pos (Nat.factorial_pos _) _)
  have hn : 8*L ≤ N := Nat.le_ceil _
  have hn' : (N:ℝ) ≤ 9*L := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8*L)]
  have hn0 : 0 < N := by exact_mod_cast (by linarith : (0:ℝ) < N)
  have ht := Nat.mul_pos hm hn0
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have htl : (m:ℝ)*(8*L) ≤ T := by
    rw [show (T:ℝ) = (m:ℝ)*N by exact Nat.cast_mul m N]
    exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)
  have htu : (T:ℝ) ≤ (m:ℝ)*(9*L) := by
    rw [show (T:ℝ) = (m:ℝ)*N by exact Nat.cast_mul m N]
    exact mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg _)
  have hdL : Δ ≤ L := by unfold L;nlinarith
  have hΔ : Δ ≤ T := by nlinarith
  have hb : 8*m*Δ ≤ T := by nlinarith
  have hdiv (r : ℕ) (h : r ∈ Icc 1 A) : r^2 ∣ A.factorial^2 :=
    pow_dvd_pow_of_dvd (Nat.dvd_factorial (mem_Icc.mp h).1 (mem_Icc.mp h).2) _
  have hdiv' (r : ℕ) (h : r ∈ Icc 1 A) (s : ℕ) (h' : s ∈ Icc 1 A) : r^2*s^2 ∣ T :=
    dvd_mul_of_dvd_left (mul_dvd_mul (hdiv r h) (hdiv s h')) _
  have hl (r : ℕ) (h : r ∈ Icc 1 A) : (r:ℝ)^2 ≤ R := by
    have e : (r:ℝ) ≤ Real.sqrt R := (Nat.cast_le.mpr (mem_Icc.mp h).2).trans
      (Nat.floor_le (Real.sqrt_nonneg R))
    exact (pow_le_pow_left₀ (by positivity) e 2).trans_eq (Real.sq_sqrt (by linarith))
  have hs (r : ℕ) (h : r ∈ Icc 1 A) (s : ℕ) (h' : s ∈ Icc 1 A) :
      (m:ℝ)*↑(r^2*s^2:ℕ) ≤ T := by
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (hl r h) (hl s h') (sq_nonneg _)
      (by linarith)) (Nat.cast_nonneg m)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) htl
    unfold L;nlinarith
  have hmain := lfMain x hu A T (fun r h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hdiv r h) _) _)
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)^2/4 by positivity)
  refine (lfShort (A:=A) x u Δ hd (by exact_mod_cast ht : 0 < (T:ℝ)) hΔ hb).trans ?_
  rw [lfIntSum x u A T m ht hdiv' hs]
  refine (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg m)).trans ?_
  calc
    _ ≤ (m:ℝ)*(48*(m*(9*L))*Real.sqrt u) := by gcongr
    _ ≤ _ := by
      change _ ≤ (m:ℝ)^2/4*(2000*L*Real.sqrt u)
      nlinarith only [show 0 ≤ (m:ℝ)^2*L*Real.sqrt u from
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.sqrt_nonneg _)]


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SF2 : (let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let S : ℝ → ℝ → ℝ → ℝ := fun R x u =>
  ∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊, μ r *
   ((⌊(x+u)/(r:ℝ)^2⌋:ℝ) - (⌊x/(r:ℝ)^2⌋:ℝ) - u/(r:ℝ)^2)
∃ C : ℝ, 0 < C ∧ ∀ R B u x Δ : ℝ, 1 ≤ R → R ≤ B → 1 ≤ u → 0 ≤ Δ →
 let M : ℕ → ℕ → ℝ := fun r s =>
  let g := (Nat.gcd r s:ℝ)^2
  (g/((r:ℝ)*(s:ℝ)*Real.pi))^2 *
   (∑' k : ℕ, 2*(Real.sin (Real.pi*(k:ℝ)*u/g))^2/(k:ℝ)^2)
 (∫ y in Set.Icc x (x+Δ), (S R y u)^2) ≤ C*(Δ+R^2)*Real.sqrt u ∧
 (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → M r s ≤ C*u*((Nat.gcd r s:ℝ)/((r:ℝ)*(s:ℝ)))^2) ∧
 (∑ r ∈ Finset.Icc 1 ⌊Real.sqrt R⌋₊,
  ∑ s ∈ Finset.Ioc ⌊Real.sqrt R⌋₊ ⌊Real.sqrt B⌋₊, M r s) ≤ C*u*Real.log (2*R)/Real.sqrt R) := by
  intro mu S
  refine ⟨2000,by norm_num,?_⟩
  intro R B u x Δ hr hB hu hd M
  have h0 : 0 < u := by linarith
  have h1 : 0 < R := by linarith
  have h2 : 0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  refine ⟨?_,?_,?_⟩
  · have h (y : ℝ) : S R y u = lfS ⌊Real.sqrt R⌋₊ u y := by
      unfold S lfS
      refine sum_congr rfl fun r h => ?_
      rw [lfDP u (pow_pos (show 0 < r from (mem_Icc.mp h).1) 2),Nat.cast_pow]
      rfl
    simp_rw [h]
    exact lfFirst x hr hu hd
  · intro r s h k
    refine (lfMb hu h k).trans ?_
    gcongr
    norm_num
  · refine (lfCross hr hB hu).trans ?_
    gcongr
    norm_num
