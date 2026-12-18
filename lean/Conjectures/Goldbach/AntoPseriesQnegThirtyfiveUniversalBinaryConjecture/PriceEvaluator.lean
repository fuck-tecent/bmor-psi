import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceEvaluator
/-! A single reversed vector of price moments acts on the whole spline.
This avoids re-evaluating a polynomial at each residual sieve break. -/
namespace Disc35.Quote
open Grid Model Spline Pack Integrals MeasureTheory Set

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def gap (z i : ℕ) := Nat.sub (cut i) (Nat.mul 10000 z)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def charge (u : Bool) (z m i : ℕ) :=
  Nat.mul (rate u i) (Nat.sub (Nat.pow (gap z i) m) (Nat.pow (gap z (Nat.add i 1)) m))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def steps (z : ℕ) := (gap z 0 + 299) / 300

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def moment (u : Bool) (z m : ℕ) := force z fun a => force m fun k =>
  budget (charge u a k) (steps a)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def factor (d m : ℕ) := Nat.mul (Nat.pow 10000 (Nat.sub d m)) (Nat.div (fac d) (fac m))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def matrix (u : Bool) (n l i : ℕ) :=
  let m := Nat.mod i (stride n)
  let z := Nat.add l (Nat.mul 2 (Nat.div i (stride n)))
  Nat.mul (factor (deg n) m) (moment u z m)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def prRows (l : ℕ) := rowsFor (29-l)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def prBase (n : ℕ) := Nat.pow 2 (Nat.add 140 (Nat.mul 300 n))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def prOK (u : Bool) (p : List ℕ) := force p.length fun n => force (bottom p) fun l =>
  evalOK p (prBase n) (prRows l) (matrix u n l)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def prInt (u : Bool) (p : List ℕ) := force p.length fun n => force (bottom p) fun l =>
  execAt p (prBase n) (prRows l) (matrix u n l)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def common (d : ℕ) := Nat.mul (fac d) (Nat.pow 10000 d)


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem gap_eq (z i : ℕ) : gap z i = 289936 - 300*i - 10000*z := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem moment_sum (u : Bool) (z m : ℕ) :
    moment u z m = ∑ i ∈ Finset.range 967, charge u z m i := by
  have hb (n : ℕ) : budget (charge u z m) n = ∑ i ∈ Finset.range n, charge u z m i := by
    induction n with
    | zero => simp [budget]
    | succ n ih => rw [Finset.sum_range_succ,←ih]; rfl
  have hs : steps z ≤ 967 := by unfold steps; rw [gap_eq]; omega
  simp only [moment,force_eq,hb]
  rw [← Finset.sum_range_add_sum_Ico _ hs]
  refine (add_zero _).symm.trans (congrArg (_ + ·) (Eq.symm ?_))
  apply Finset.sum_eq_zero
  intro i hi
  have hx := (Finset.mem_Ico.mp hi).1
  unfold steps at hx
  rw [gap_eq] at hx
  have h1 : gap z i = 0 := by rw [gap_eq]; omega
  have h2 : gap z (i+1) = 0 := by rw [gap_eq]; omega
  change rate u i * (gap z i ^ m - gap z (i+1) ^ m) = 0
  rw [h1,h2,Nat.sub_self,Nat.mul_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem cut_matrix (u : Bool) (n l i : ℕ) (hi : limit n (prRows l) ≤ i) :
    matrix u n l i = 0 := by
  have hs : 0 < stride n := Nat.succ_pos _
  have hz := (Nat.le_div_iff_mul_le hs).mpr (show prRows l * stride n ≤ i by
    rw [Nat.mul_comm]; exact hi)
  have h0 : steps (l+2*(i/stride n)) = 0 := by
    change (29-l+1)/2 ≤ _ at hz
    unfold steps
    rw [gap_eq]; omega
  unfold matrix
  simp only [moment,force_eq]
  change _ * budget _ (steps (l+2*(i/stride n))) = 0
  rw [h0]
  exact Nat.mul_zero _

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
noncomputable def window (p : List ℕ) (i : ℕ) :=
  Ioc ((tick p (i+1):ℝ)/10000) ((tick p i:ℝ)/10000)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem pulse_int (z k : ℕ) (a b : ℝ) : IntegrableOn (pulse z k) (Ioc a b) := by
  have h : Continuous (fun x : ℝ => dp k (x-2*z)) := by unfold dp; fun_prop
  exact ((h.integrableOn_Icc (μ:=volume) (a:=a) (b:=b)).mono_set Ioc_subset_Icc_self).indicator (measurableSet_Ioi (a:=2*(z:ℝ)))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem prim (p : List ℕ) (z k i : ℕ) :
    (∫ x in (0:ℝ)..((tick p i:ℝ)/10000), pulse z k x) =
    dp (k+1) ((gap (bottom p+2*z) i:ℝ)/10000) := by
  let b : ℝ := (tick p i:ℝ)/10000
  let a : ℝ := 2*z
  have hb : 0 ≤ b := by unfold b; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hI : Ioc (0:ℝ) b ∩ Ioi a = Ioc a b := by
    ext x
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨lt_of_le_of_lt ha h.1,h.2⟩,h.1⟩⟩
  have hg : gap (bottom p+2*z) i = tick p i - 10000*(2*z) := by
    change cut i - 10000*(bottom p+2*z) = cut i - 10000*bottom p - 10000*(2*z)
    omega
  rw [intervalIntegral.integral_of_le hb,
    show pulse z k = (Ioi a).indicator (fun x => dp k (x-a)) from rfl,
    setIntegral_indicator measurableSet_Ioi,hI,hg]
  by_cases h : 10000*(2*z) ≤ tick p i
  · have h' : a ≤ b := by
      have h' : (10000:ℝ)*(2*z) ≤ tick p i := by exact_mod_cast h
      unfold a b; linarith
    rw [←intervalIntegral.integral_of_le h',
      intervalIntegral.integral_comp_sub_right (dp k),sub_self,dp_integral,Nat.cast_sub h]
    push_cast
    congr 1
    unfold b a
    ring
  have h' : b ≤ a := by
    have ht : (tick p i:ℝ) < 10000*(2*z) := by exact_mod_cast lt_of_not_ge h
    unfold b a; linarith
  rw [Ioc_eq_empty_of_le h',Nat.sub_eq_zero_of_le (le_of_not_ge h)]
  simp [dp_zero]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem band_jet (p : List ℕ) (z k i : ℕ) :
    (∫ x in window p i, pulse z k x) =
    dp (k+1) ((gap (bottom p+2*z) i:ℝ)/10000) -
      dp (k+1) ((gap (bottom p+2*z) (i+1):ℝ)/10000) := by
  have ht : tick p (i+1) ≤ tick p i := by
    change 289936-300*(i+1)-10000*bottom p ≤ 289936-300*i-10000*bottom p
    omega
  have hle : (tick p (i+1):ℝ)/10000 ≤ (tick p i:ℝ)/10000 := by gcongr
  have h0 : (0:ℝ) ≤ (tick p (i+1):ℝ)/10000 := by positivity
  rw [← prim,←prim,window,←intervalIntegral.integral_of_le hle]
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr (pulse_int _ _ _ _))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (pulse_int _ _ _ _))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem factor_dp (d m x : ℕ) (hm : m ≤ d) :
    (factor d m:ℝ) * (x:ℝ)^m = (common d:ℝ) * dp m ((x:ℝ)/10000) := by
  change (↑(10000^(d-m) * (fac d / fac m) : ℕ):ℝ) * _ =
    (↑(fac d * 10000^d:ℕ):ℝ) * _
  rw [Nat.cast_mul,fac_ratio hm,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,dp,div_pow]
  have h : (10000:ℝ)^d = 10000^(d-m)*10000^m := by
    rw [← pow_add,Nat.sub_add_cancel hm]
  rw [h]
  field_simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
noncomputable def priceFn (p : List ℕ) (u : Bool) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range 967, (rate u i:ℝ) * ∫ x in window p i, f x

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem matrix_spec (u : Bool) (p : List ℕ) (j : Jet) (hj : j.k+1 ≤ deg p.length) :
    (matrix u p.length (bottom p) (index (stride p.length) j):ℝ) =
      (common (deg p.length):ℝ) * priceFn p u (pulse j.z j.k) := by
  obtain ⟨hz,hk⟩ := coords hj
  let n := p.length
  let l := bottom p
  let i := index (stride n) j
  change (↑(factor (deg n) (i % stride n) *
    moment u (l+2*(i/stride n)) (i % stride n) : ℕ):ℝ) = _
  rw [hz,hk,moment_sum,Nat.cast_mul,Nat.cast_sum,priceFn,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd : gap (l+2*j.z) (a+1) ≤ gap (l+2*j.z) a := by rw [gap_eq,gap_eq];omega
  have hw := Nat.pow_le_pow_left hd (j.k+1)
  rw [band_jet]
  change (factor (deg n) (j.k+1):ℝ) * (↑(rate u a *
    (gap (l+2*j.z) a^(j.k+1)-gap (l+2*j.z) (a+1)^(j.k+1)):ℕ):ℝ) = _
  rw [Nat.cast_mul,Nat.cast_sub hw,Nat.cast_pow,Nat.cast_pow,mul_left_comm,mul_sub,
    factor_dp _ _ _ hj,factor_dp _ _ _ hj]
  unfold l
  ring


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem eval_int (s : List Jet) (p : List ℕ) (i : ℕ) :
    IntegrableOn (eval s) (window p i) := by
  induction s with
  | nil => simp [show eval [] = fun _ => 0 from rfl]
  | cons j l ih =>
    have hj : IntegrableOn (pulse j.z j.k) (window p i) := pulse_int _ _ _ _
    exact (hj.const_mul (j.c:ℝ)).add ih

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem test_price (u : Bool) (p : List ℕ) (s : List Jet)
    (hs : ∀ j ∈ s, j.k+1 ≤ deg p.length) :
    (test (stride p.length) (matrix u p.length (bottom p)) s:ℝ) =
      (common (deg p.length):ℝ) * priceFn p u (eval s) := by
  induction s with
  | nil => simp [test,priceFn,eval_nil]
  | cons j l ih =>
    have he : priceFn p u (eval (j::l)) =
        j.c * priceFn p u (pulse j.z j.k) + priceFn p u (eval l) := by
      unfold priceFn
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hj : IntegrableOn (pulse j.z j.k) (window p i) := pulse_int _ _ _ _
      simp only [eval_cons,value]
      rw [integral_add (hj.const_mul (j.c:ℝ)) (eval_int l p i),integral_const_mul]
      ring
    rw [he,test,listSum_cons,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      matrix_spec u p j (hs j (by simp))]
    unfold test at ih
    rw [ih (fun k hk => hs _ (List.mem_cons_of_mem _ hk))]
    ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem price_encl (p : List ℕ) (h : Valid p) (hne : p ≠ []) (u : Bool) :
    Encl (across big p) (across small p) (rawPrice u p) (priceFn p u (eval (product p))) := by
  have e (i : ℕ) := Encl.integrate (s:=window p i) (density_bound p h) (eval_int _ _ _)
  rw [mass_and_price_model _ _ hne,priceFn]
  refine ⟨(e 0).ap,(e 0).bp,Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (e i).nn,?_,?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm (across big p:ℝ)]
    exact mul_le_mul_of_nonneg_left (e i).lo (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (across small p:ℝ)]
  exact mul_le_mul_of_nonneg_left (e i).hi (Nat.cast_nonneg _)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
def prDiv (up : Bool) (p : List ℕ) := Nat.mul (common (deg p.length))
  (bif up then across small p else across big p)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem price_interval (p : List ℕ) (hp : Valid p) (hne : p ≠ []) (u : Bool)
    (ok : prOK u p = true) :
    Encl (prDiv false p) (prDiv true p) (rawPrice u p) (prInt u p) := by
  simp only [prOK,force_eq] at ok
  simp only [prInt,force_eq]
  have h := price_encl p hp hne u
  have hs := test_price u p (product p) (col_bound p hp)
  have hnn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (common (deg p.length))) h.pos
  rw [← hs] at hnn
  have he := exec_eq p hne _ _ _ (cut_matrix _ _ _) ok (by exact_mod_cast hnn)
  rw [← he,Int.cast_natCast] at hs
  have hf : 0 < common (deg p.length) := by
    change 0 < fac (deg p.length) * 10000^deg p.length
    rw [fac_eq]; positivity
  have res := (show Encl (common (deg p.length)) (common (deg p.length)) 1
    (common (deg p.length)) from ⟨hf,hf,by norm_num,by simp,by simp⟩).mul h
  rw [one_mul,←hs] at res
  exact res

end Disc35.Quote

namespace Disc35.Quote
open Model Prices

/- At all mesh points used here the one-sided lower rate is exactly
the signed difference. No truncation occurs. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem rate_spec (i : ℕ) (hi : i < 967) :
    (rate false i:ℝ) = 10000000000 - (slimLo i:ℝ) ∧
    (rate true i:ℝ) = 10000000000 + (slimHi i:ℝ) := by
  have h : everyBelow (fun j => Nat.ble (slimLo j) 10000000000) 967 = true := by
    decide +kernel
  have hh := Nat.ble_eq.mp (everyBelow_spec h _ hi)
  change (↑(10000000000 - slimLo i:ℕ):ℝ) = _ ∧ (↑(10000000000 + slimHi i:ℕ):ℝ) = _
  rw [Nat.cast_sub hh,Nat.cast_add,Nat.cast_ofNat]
  exact ⟨rfl,rfl⟩

theorem mesh_spec (i : ℕ) :
    cut i = 4999 * 64 - (100+i)*3*100 ∧
    (cut i > 0 ↔ i < 967) ∧ (4999*64)/(3*100)-100 = 966 := by
  change 289936-300*i = _ ∧ (289936-300*i > 0 ↔ _) ∧ _
  omega

end Disc35.Quote
