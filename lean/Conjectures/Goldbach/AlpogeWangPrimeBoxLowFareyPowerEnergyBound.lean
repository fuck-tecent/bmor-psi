import Mathlib

-- Character and divisor identities adapted from Conjectures.Goldbach.RamanujanSumBasics.
namespace WaveFourier
open Finset
noncomputable def E (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
lemma E_eq (x : ℝ) : E x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
  unfold E
  congr 1
  push_cast
  ring

lemma E_add (x y : ℝ) : E (x + y) = E x * E y := by
  have h : ((2 * Real.pi * (x + y) : ℝ) : ℂ) * Complex.I
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_add]

lemma E_zero : E 0 = 1 := by
  simp [E]

lemma E_nat (m : ℕ) : E (m : ℝ) = 1 := by
  have h : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
      = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  unfold E
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

lemma E_add_nat (x : ℝ) (m : ℕ) : E (x + (m : ℝ)) = E x := by
  rw [E_add, E_nat, mul_one]

lemma E_div_eq_one_iff (k n : ℕ) (hn : n ≠ 0) :
    E ((k : ℝ) / (n : ℝ)) = 1 ↔ n ∣ k := by
  have hcast : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (k : ℂ) / (n : ℂ) := by
    push_cast
    ring
  rw [E_eq, hcast, ← mul_div_assoc]
  exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn

lemma sum_E_range_mul (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range n, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) =
      if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hr : ∀ j : ℕ, E ((j : ℝ) * (k : ℝ) / (n : ℝ)) = (E ((k : ℝ) / (n : ℝ))) ^ j := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      have h1 : ((j + 1 : ℕ) : ℝ) * (k : ℝ) / (n : ℝ)
          = ((j : ℝ) * (k : ℝ) / (n : ℝ)) + ((k : ℝ) / (n : ℝ)) := by
        push_cast
        ring
      rw [h1, E_add, ih, pow_succ]
  simp_rw [hr]
  by_cases hdiv : n ∣ k
  · rw [ite_eq_left hdiv]
    have h1 : E ((k : ℝ) / (n : ℝ)) = 1 := (E_div_eq_one_iff k n hn0).mpr hdiv
    simp_rw [h1, one_pow]
    simp
  · rw [ite_eq_right hdiv]
    have hne : E ((k : ℝ) / (n : ℝ)) ≠ 1 := fun h => hdiv ((E_div_eq_one_iff k n hn0).mp h)
    have hpow : (E ((k : ℝ) / (n : ℝ))) ^ n = 1 := by
      have h2 : E ((k : ℝ) / (n : ℝ))
          = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ))) := by
        rw [E_eq]
        push_cast
        ring
      rw [h2, ← Complex.exp_nat_mul]
      have h3 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
          = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        calc (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) / (n : ℂ)))
            = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * ((k : ℂ) / (n : ℂ))) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by rw [mul_div_cancel₀ _ hnC]
          _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [h3, Complex.exp_nat_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul_neg (E ((k : ℝ) / (n : ℝ))) n
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (Ne.symm hne))

lemma sum_moebius_divisors (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hconv : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = ∑ x ∈ m.divisorsAntidiagonal,
          ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) x.fst) *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.snd) := by
    refine Finset.sum_nbij (fun d => (d, Nat.div m d)) ?_ ?_ ?_ ?_
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨Nat.mul_div_cancel' hdvd, hm0⟩
    · intro d1 _ d2 _ h
      exact congrArg Prod.fst h
    · intro x hx
      rcases x with ⟨a, b⟩
      have hx' : (a, b) ∈ m.divisorsAntidiagonal := Finset.mem_coe.mp hx
      rw [Nat.mem_divisorsAntidiagonal] at hx'
      have ha : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        subst ha0
        rw [zero_mul] at hx'
        omega
      refine ⟨a, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨b, hx'.1.symm⟩, hm0⟩), ?_⟩
      have hx'' : a * b = m := by simpa using hx'.1
      have hb' : Nat.div (a * b) a = b := Nat.mul_div_cancel_left b ha
      change (a,m.div a) = (a,b)
      rw [← hx'', hb']
    · intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have h1 : 0 < Nat.div m d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      dsimp only [Prod.fst, Prod.snd]
      have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) (Nat.div m d)) = 1 := by
        rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne (by omega)]
        simp
      rw [hz, mul_one, ArithmeticFunction.intCoe_apply]
  rw [hconv, ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

/-- Inclusion-exclusion step: the Moebius sum over the divisors of `q` that divide `a`. -/
lemma sum_moebius_indicator (a q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ (q.divisors).filter (fun d => d ∣ a), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
      = if Nat.Coprime a q then 1 else 0 := by
  have hq0 : q ≠ 0 := by omega
  have hqpos : 0 < q := by omega
  have hpos : 0 < Nat.gcd a q := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right a q) hqpos
  have hdiv : (Nat.gcd a q).divisors = (q.divisors).filter (fun d => d ∣ a) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd, -⟩
      have hd' := Nat.dvd_gcd_iff.mp hd
      exact ⟨⟨hd'.2, hq0⟩, hd'.1⟩
    · rintro ⟨⟨hdq, -⟩, hda⟩
      exact ⟨Nat.dvd_gcd_iff.mpr ⟨hda, hdq⟩, hpos.ne'⟩
  rw [← hdiv, sum_moebius_divisors (Nat.gcd a q) (by omega)]


private lemma orth (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∑ j ∈ range m, E ((j:ℝ)*(k:ℝ)/m) = if m ∣ k.natAbs then (m:ℂ) else 0 := by
  cases k with
  | ofNat n => simpa using sum_E_range_mul m n hm
  | negSucc n =>
    have hc := congrArg (starRingEnd ℂ) (sum_E_range_mul m (n+1) hm)
    have he (y : ℝ) : starRingEnd ℂ (E y) = E (-y) := by
      unfold E
      rw [← Complex.exp_conj]
      congr 1
      simp [map_ofNat]
    rw [map_sum] at hc
    simp_rw [he] at hc
    have hh (j : ℕ) : (j:ℝ)*(Int.negSucc n:ℝ)/m = -((j:ℝ)*((n+1:ℕ):ℝ)/m) := by
      push_cast
      ring
    simp_rw [hh]
    rw [hc]
    by_cases h : m ∣ n+1 <;> simp [h]

private lemma subgrid (n : ℤ) (q d : ℕ) (hq : 0 < q) (hd : d ∈ q.divisors) :
    ∑ a ∈ (range q).filter (fun a => d ∣ a), E ((a:ℝ)*n/q) =
      if q/d ∣ n.natAbs then ((q/d:ℕ):ℂ) else 0 := by
  have hdq := (Nat.mem_divisors.mp hd).1
  have hdpos := Nat.pos_of_mem_divisors hd
  have hmul : q = d * (q/d) := (Nat.mul_div_cancel' hdq).symm
  have hn : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq hdq) hdpos
  have hinner : ∑ a ∈ (Finset.range q).filter (fun a => d ∣ a),
      E ((a : ℝ) * (n : ℝ) / (q : ℝ)) =
      ∑ j ∈ Finset.range ((q / d)),
        E ((j : ℝ) * (n : ℝ) / (((q / d) : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun a => (a / d)) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      have e1 : d * (a / d) = a := Nat.mul_div_cancel' ha.2
      have e2 : d * (q / d) = q := Nat.mul_div_cancel' hdq
      have hlt : d * (a / d) < d * (q / d) := by
        rw [e1, e2]
        exact ha.1
      exact (Nat.mul_lt_mul_left hdpos).mp hlt
    · intro a1 ha1 a2 ha2 h
      have h1 : d ∣ a1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha1)).2
      have h2 : d ∣ a2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha2)).2
      have e1 : d * Nat.div a1 d = a1 := Nat.mul_div_cancel' h1
      have e2 : d * Nat.div a2 d = a2 := Nat.mul_div_cancel' h2
      have h' : Nat.div a1 d = Nat.div a2 d := h
      rw [← e1, ← e2, h']
    · intro b hb
      have hb' : b ∈ Finset.range ((q / d)) := Finset.mem_coe.mp hb
      rw [Finset.mem_range] at hb'
      refine ⟨d * b, Finset.mem_coe.mpr ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d b⟩
        rw [hmul]
        exact (Nat.mul_lt_mul_left hdpos).mpr hb'
      · exact Nat.mul_div_cancel_left b hdpos
    · intro a ha
      have hda : d ∣ a := (Finset.mem_filter.mp ha).2
      have h1 : d * (a / d) = a := Nat.mul_div_cancel' hda
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hnR : (((q / d) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (by omega : (q / d) ≠ 0)
      have hmulR : (q : ℝ) = (d : ℝ) * (((q / d) : ℕ) : ℝ) := by exact_mod_cast hmul
      have h1R : (a : ℝ) = (d : ℝ) * (((a / d) : ℕ) : ℝ) := by exact_mod_cast h1.symm
      congr 1
      rw [hmulR, h1R]
      field_simp
  rw [hinner]
  exact orth n _ hn

end WaveFourier

open Finset WaveFourier

private noncomputable def coeff (q : ℕ) (n : ℤ) : ℂ :=
  ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)

private theorem unit_fourier (q : ℕ) (n : ℤ) (hq : 0 < q) :
    (if n.natAbs.Coprime q then (q:ℂ)/q.totient else 0) =
      (∑ b ∈ range q, coeff q (b:ℤ)*E ((b:ℝ)*(n:ℝ)/q))/q.totient := by
  classical
  have hdiv (b : ℕ) : (q.gcd b).divisors = q.divisors.filter (fun d => d ∣ b) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',(Nat.gcd_pos_of_pos_left b hq).ne']
  have hc (b : ℕ) : coeff q b = ∑ d ∈ q.divisors,
      if d ∣ b then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ) else 0 := by
    change (∑ d ∈ (q.gcd b).divisors, _) = _
    rw [hdiv, sum_filter]
  let μ (d : ℕ) : ℂ := ArithmeticFunction.moebius d
  let A (b : ℕ) : ℂ := E ((b:ℝ)*n/q)
  have hs : (∑ b ∈ range q, coeff q b * A b) =
      (q:ℂ)*(if n.natAbs.Coprime q then (1:ℂ) else 0) := by
    simp_rw [hc, Finset.sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ d ∈ q.divisors, (d:ℂ)*μ (q/d) *
          (if q/d ∣ n.natAbs then ((q/d:ℕ):ℂ) else 0) := by
        refine sum_congr rfl fun d hd => ?_
        rw [← subgrid n q d hq hd, mul_sum, sum_filter]
        refine sum_congr rfl fun b _ => ?_
        split_ifs <;> simp [μ, A, *]
      _ = ∑ d ∈ q.divisors, (q:ℂ)*(if q/d ∣ n.natAbs then μ (q/d) else 0) := by
        refine sum_congr rfl fun d hd => ?_
        have h : (d:ℂ)*((q/d:ℕ):ℂ) = q := by exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
        split_ifs <;> simp_all [mul_right_comm]
      _ = _ := by
        rw [← mul_sum,Nat.sum_div_divisors q (fun j => if j ∣ n.natAbs then μ j else 0),← sum_filter]
        rw [show (∑ d ∈ q.divisors.filter (fun d => d ∣ n.natAbs), μ d) = _ from
          sum_moebius_indicator n.natAbs q hq]
  change (if n.natAbs.Coprime q then (q:ℂ)/q.totient else 0) =
    (∑ b ∈ range q, coeff q b * A b)/q.totient
  rw [hs]
  split_ifs <;> simp
-- Geometric sum estimate adapted from Conjectures.Goldbach.BinaryShiftThirteen.
private theorem goldbach_geometric_sum_le_inv_twice_round_distance (θ:ℝ) (K:ℕ)
  (hθ:0< |θ-(round θ:ℝ)|):
  ‖∑j∈Finset.range K,Complex.exp (((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)‖ ≤
   1/(2* |θ-(round θ:ℝ)|):=by
 let k:ℤ:=round θ
 let d:ℝ:=θ-(k:ℝ)
 let z:ℂ:=Complex.exp (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)
 have hpos:0< |d| :=hθ
 have habs: |d| ≤1/2:=abs_sub_round θ
 have hphase:z=Complex.exp (Complex.I*((2*Real.pi*d:ℝ):ℂ)):=by
  have hsplit:
    (((2*Real.pi*θ:ℝ):ℂ)*Complex.I)=
     Complex.I*((2*Real.pi*d:ℝ):ℂ)+
      (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I):=by
   dsimp [d]
   push_cast
   ring
  dsimp only [z]
  rw [hsplit,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
 have harg: |Real.pi*d| ≤Real.pi/2:=by
  rw [abs_mul,abs_of_pos Real.pi_pos,show Real.pi/2=Real.pi*(1/2) by ring]
  exact mul_le_mul_of_nonneg_left habs Real.pi_pos.le
 have hsin:2* |d| ≤ |Real.sin (Real.pi*d)| :=calc
  _=2/Real.pi* |Real.pi*d| :=by
   rw [abs_mul,abs_of_pos Real.pi_pos]
   field_simp [Real.pi_pos.ne']
  _≤_:=Real.mul_abs_le_abs_sin harg
 have hdenom:4* |d| ≤ ‖z-1‖ :=by
  rw [hphase,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2*Real.pi*d)/2=Real.pi*d by ring,
   Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  linarith only [hsin]
 have hunit: ‖z‖ =1:=Complex.norm_exp_ofReal_mul_I _
 have hprod: ‖∑j∈Finset.range K,z^j‖ * ‖z-1‖ ≤2:=by
  rw [← norm_mul,geom_sum_mul]
  calc
   _≤ ‖z^K‖ + ‖(1:ℂ)‖ :=norm_sub_le _ _
   _=2:=by norm_num [norm_pow,hunit]
 have hscaled: ‖∑j∈Finset.range K,z^j‖ *(4* |d|)≤2:=
  (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)).trans hprod
 have hterm (j:ℕ):
   Complex.exp (((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)=z^j:=by
  have he:(((2*Real.pi*(j:ℝ)*θ:ℝ):ℂ)*Complex.I)=
   (j:ℂ)*((((2*Real.pi*θ:ℝ):ℂ))*Complex.I):=by
   push_cast
   ring
  simpa only [z,he] using Complex.exp_nat_mul
   ((((2*Real.pi*θ:ℝ):ℂ))*Complex.I) j
 simp_rw [hterm]
 change ‖∑j∈Finset.range K,z^j‖ ≤1/(2* |d|)
 apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
 nlinarith only [hscaled]

private noncomputable def ph (x : ℝ) := Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

private theorem geo (x : ℝ) (N : ℕ) (hx : 0 < |x-(round x : ℝ)|) :
    ‖∑ n ∈ Finset.Icc 1 N, ph ((n : ℝ)*x)‖ ≤ 1/(2*|x-(round x : ℝ)|) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  have h (i : ℕ) : ph ((↑(1+i : ℕ) : ℝ)*x) =
      ph x * Complex.exp (((2*Real.pi*(i:ℝ)*x : ℝ) : ℂ)*Complex.I) := by
    unfold ph
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [← Finset.mul_sum, norm_mul, show ‖ph x‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
  exact goldbach_geometric_sum_le_inv_twice_round_distance x N hx


private theorem primitive_coeff (r n : ℕ) (hr : 0 < r) :
    coeff r n = ∑ b ∈ range r, (if b.Coprime r then (1:ℂ) else 0)*E ((b:ℝ)*n/r) := by
  classical
  have h1 (b : ℕ) : (if b.Coprime r then (1:ℂ) else 0) =
      ∑ j ∈ r.divisors, if j ∣ b then (ArithmeticFunction.moebius j : ℂ) else 0 := by
    rw [← sum_filter, sum_moebius_indicator b r hr]
  simp_rw [h1, sum_mul]
  rw [sum_comm]
  have h2 (j : ℕ) (hj : j ∈ r.divisors) :
      (∑ b ∈ range r, (if j ∣ b then (ArithmeticFunction.moebius j : ℂ) else 0)*E ((b:ℝ)*n/r)) =
       (if r/j ∣ n then ((r/j : ℕ):ℂ)*(ArithmeticFunction.moebius j : ℂ) else 0) := by
    have hh := subgrid (n:ℤ) r j hr hj
    simp only [Int.natAbs_natCast, Int.cast_natCast] at hh
    calc
      _ = (ArithmeticFunction.moebius j : ℂ)*(∑ b ∈ (range r).filter (fun b => j ∣ b), E ((b:ℝ)*n/r)) := by
        rw [mul_sum,sum_filter]
        apply sum_congr rfl
        intro b _
        split_ifs <;> simp
      _ = _ := by rw [hh]; split_ifs <;> ring
  rw [sum_congr rfl h2]
  have hv := Nat.sum_div_divisors r (fun j => if j ∣ n then (j:ℂ)*(ArithmeticFunction.moebius (r/j):ℂ) else 0)
  unfold coeff
  simp only [Int.natAbs_natCast]
  have he : (r.gcd n).divisors = r.divisors.filter (fun j => j ∣ n) := by
    ext j; simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hr.ne',(Nat.gcd_pos_of_pos_left n hr).ne']
  rw [he,sum_filter]
  rw [← hv]
  apply sum_congr rfl
  intro j hj
  rw [Nat.div_div_self (Nat.mem_divisors.mp hj).1 hr.ne']

private theorem c_bound (r n : ℕ) (hr : 0 < r) : ‖coeff r n‖ ≤ r := by
  rw [primitive_coeff r n hr]
  calc
    _ ≤ ∑ b ∈ range r, ‖(if b.Coprime r then (1:ℂ) else 0)*E ((b:ℝ)*n/r)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ range r, (1:ℝ) := by
      apply sum_le_sum
      intro b _
      split_ifs
      · rw [one_mul, show ‖E _‖ = 1 from Complex.norm_exp_ofReal_mul_I _]
      · simp
    _ = _ := by simp

private noncomputable def amp (q r b : ℕ) : ℂ :=
  (((if b.Coprime r then (ArithmeticFunction.moebius r : ℂ) else 0) -
    (if r=q then coeff q b else 0)) / (r.totient:ℂ))

private theorem amp_bound {q r b : ℕ} (hr : 0 < r) : ‖amp q r b‖ ≤ 2*r := by
  have hm : ‖(ArithmeticFunction.moebius r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=r))
  have ht : 1 ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  unfold amp
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (by linarith)).mpr
  apply (norm_sub_le _ _).trans
  have h1 : ‖(if b.Coprime r then (ArithmeticFunction.moebius r : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp_all
  have h2 : ‖(if r=q then coeff q b else 0)‖ ≤ r := by
    split_ifs with h
    · subst q; exact c_bound r b hr
    · simp
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r),(by exact_mod_cast hr : 1 ≤ (r:ℝ))]

private theorem amp_zero {a : ℤ} {q r b : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.natAbs.Coprime q) (h : ((q*r : ℕ):ℤ) ∣ a*r+(b:ℤ)*q) : amp q r b = 0 := by
  obtain ⟨z,hz⟩ := h
  push_cast at hz
  have hqdiv : (q:ℤ) ∣ a*r := ⟨(r:ℤ)*z-b, by linear_combination hz⟩
  have hrdiv : (r:ℤ) ∣ (b:ℤ)*q := ⟨(q:ℤ)*z-a, by linear_combination hz⟩
  have hc : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
  have hqr : q ∣ r := by exact_mod_cast hc.symm.dvd_of_dvd_mul_left hqdiv
  by_cases hb : b.Coprime r
  · have hrq : r ∣ q := by exact_mod_cast hb.isCoprime.symm.dvd_of_dvd_mul_left hrdiv
    obtain rfl := Nat.dvd_antisymm hrq hqr
    unfold amp
    rw [ite_eq_left hb,ite_eq_left rfl]
    simp [coeff,hb.symm.gcd_eq_one]
  · have hne : r ≠ q := by
      intro he
      subst r
      have hh : a+(b:ℤ) = (q:ℤ)*z := by
        apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by exact_mod_cast hq.ne')
        linear_combination hz
      apply hb
      obtain ⟨u,v,hu⟩ := hc
      apply Nat.isCoprime_iff_coprime.mp
      refine ⟨-u,v+u*z,?_⟩
      linear_combination hu - u*hh
    simp [amp,hb,hne]

private theorem weight_sum {N : ℕ} (hN : 0 < N) (ρ : ℕ → ℝ) (f : ℕ → ℂ) (B : ℝ)
    (hf : ∀ k : ℕ, ‖∑ n ∈ Icc 1 k, f n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, (ρ n : ℂ)*f n‖ ≤
       (|ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|)*B := by
  let g := fun n : ℕ => if n=0 then (0:ℂ) else f n
  have h (k : ℕ) : ∑ i ∈ range (k+1), g i = ∑ i ∈ Icc 1 k, f i := by
    rw [sum_range_succ', ← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [g,Nat.add_comm]
  have hh := sum_Ico_by_parts (fun n => (ρ n : ℂ)) g (show 1 < N+1 by omega)
  simp only [smul_eq_mul, Nat.add_sub_cancel,h,g] at hh
  have hleft : (∑ i ∈ Ico 1 (N+1), (ρ i:ℂ)*(if i=0 then 0 else f i)) =
      ∑ i ∈ Icc 1 N, (ρ i:ℂ)*f i := by
    rw [Ico_add_one_right_eq_Icc]; apply sum_congr rfl; intro i hi
    simp [show i ≠ 0 by have := (mem_Icc.mp hi).1; omega]
  rw [hleft] at hh
  simp only [show Icc 1 0 = (∅ : Finset ℕ) by decide,sum_empty,mul_zero,sub_zero] at hh
  rw [hh,add_mul,sum_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf N) (abs_nonneg _)
  · apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

private noncomputable def model (R n : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 R, (ArithmeticFunction.moebius r:ℂ)*coeff r n/(r.totient:ℂ)
private noncomputable def unitM (q n : ℕ) : ℂ := if n.Coprime q then (q:ℂ)/q.totient else 0

private theorem model_eq {q R : ℕ} (hq : 0 < q) (hR : q ≤ R) (n : ℕ) :
    model R n-unitM q n =
      ∑ r ∈ Icc 1 R, ∑ b ∈ range r, amp q r b*E ((b:ℝ)*n/r) := by
  classical
  let μ (r : ℕ) : ℂ := ArithmeticFunction.moebius r
  have qmem : q ∈ Icc 1 R := mem_Icc.mpr ⟨hq,hR⟩
  have term (r : ℕ) (hr : r ∈ Icc 1 R) :
      (∑ b ∈ range r, amp q r b*E ((b:ℝ)*n/r)) =
      μ r*coeff r n/(r.totient:ℂ) - (if q=r then unitM q n else 0) := by
    rw [primitive_coeff r n (mem_Icc.mp hr).1, mul_sum, Finset.sum_div]
    by_cases he : r=q
    · subst r
      rw [ite_eq_left rfl]
      have hh := unit_fourier q (n:ℤ) hq
      simp only [Int.natAbs_natCast,Int.cast_natCast] at hh
      change _ = _ - (if n.Coprime q then (q:ℂ)/q.totient else 0)
      rw [hh,Finset.sum_div,← sum_sub_distrib]
      apply sum_congr rfl
      intro b _
      simp only [amp,ite_true]
      split_ifs <;> dsimp only [μ] <;> ring
    · rw [ite_eq_right (Ne.symm he),sub_zero]
      apply sum_congr rfl
      intro b _
      simp only [amp,ite_eq_right he,sub_zero]
      split_ifs <;> dsimp only [μ] <;> ring
  rw [sum_congr rfl term,sum_sub_distrib]
  simp [model,μ,qmem]

private theorem crude_geo (a : ℤ) (q r b N : ℕ) (β : ℝ) (hq : 0 < q) (hr : 0 < r)
    (hne : ¬ ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q)
    (hβ : |β| ≤ 1/(2*(q:ℝ)*r)) :
    ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))‖ ≤ (q:ℝ)*r := by
  let x := (a:ℝ)/q+(b:ℝ)/r+β
  let δ := x-(round x:ℝ)
  let m : ℤ := a*r+b*(q:ℤ)-(↑(q*r):ℤ)*round x
  have hm : m ≠ 0 := fun hh => hne ⟨round x, sub_eq_zero.mp hh⟩
  have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |m| by rcases abs_cases m with h|h <;> omega)
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have em : (m:ℝ) = (q:ℝ)*r*δ-(q:ℝ)*r*β := by dsimp [m,δ,x]; push_cast; field_simp; ring
  have hh := abs_sub (q*(r:ℝ)*δ) (q*(r:ℝ)*β)
  rw [em] at hm1
  simp only [abs_mul,abs_of_pos qr,abs_of_pos rr] at hh
  have hβ' := (le_div_iff₀ (by positivity : 0 < 2*(q:ℝ)*r)).mp hβ
  have gap : 1 ≤ 2*(q:ℝ)*r*|δ| := by nlinarith only [hm1,hh,hβ']
  have hp : 0 < |δ| := by
    by_contra! hf
    rw [le_antisymm hf (abs_nonneg _),mul_zero] at gap
    norm_num at gap
  apply (geo x N hp).trans
  change 1/(2*|δ|) ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith only [gap]

private theorem model_bound (a : ℤ) (q R N : ℕ) (β : ℝ) (ρ : ℕ → ℝ) (hq : 0 < q)
    (hR : q ≤ R) (hN : 0 < N) (ha : a.natAbs.Coprime q)
    (hβ : |β| ≤ 1/(2*(q:ℝ)*R)) :
    ‖∑ n ∈ Icc 1 N, (ρ n:ℂ)*(model R n-unitM q n)*E ((n:ℝ)*((a:ℝ)/q+β))‖ ≤
      (|ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|)*(2*q*(R:ℝ)^4) := by
  classical
  let B := |ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let T (r b : ℕ) := ∑ n ∈ Icc 1 N, (ρ n:ℂ)*E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))
  have he (n r b : ℕ) : (ρ n:ℂ)*(amp q r b*E ((b:ℝ)*n/r))*E ((n:ℝ)*((a:ℝ)/q+β)) =
      amp q r b*((ρ n:ℂ)*E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))) := by
    rw [show (n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β) = (b:ℝ)*n/r+(n:ℝ)*((a:ℝ)/q+β) by ring,E_add]
    ring
  have ht (r : ℕ) (hr : r ∈ Icc 1 R) (b : ℕ) :
      ‖amp q r b*T r b‖ ≤ 2*R*(B*((q:ℝ)*R)) := by
    obtain ⟨hr0,hrR⟩ := mem_Icc.mp hr
    by_cases h : ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q
    · rw [amp_zero hq hr0 ha h,zero_mul,norm_zero]; positivity
    have hβr : |β| ≤ 1/(2*(q:ℝ)*r) := hβ.trans (by gcongr)
    have hv := weight_sum hN ρ _ ((q:ℝ)*r) (fun k => crude_geo a q r b k β hq hr0 h hβr)
    rw [norm_mul]
    apply (mul_le_mul (amp_bound (q:=q) (b:=b) hr0) hv (norm_nonneg _) (by positivity)).trans
    change 2*(r:ℝ)*(B*((q:ℝ)*r)) ≤ _
    gcongr
  have eq : (∑ n ∈ Icc 1 N, (ρ n:ℂ)*(model R n-unitM q n)*E ((n:ℝ)*((a:ℝ)/q+β))) =
      ∑ r ∈ Icc 1 R, ∑ b ∈ range r, amp q r b*T r b := by
    simp_rw [model_eq hq hR, mul_sum, sum_mul, he]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    simp only [T,mul_sum]
  rw [eq]
  calc
    _ ≤ ∑ r ∈ Icc 1 R, ∑ b ∈ range r, ‖amp q r b*T r b‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun r _ => norm_sum_le _ _)
    _ ≤ ∑ r ∈ Icc 1 R, ∑ _b ∈ range r, 2*(R:ℝ)*(B*((q:ℝ)*R)) :=
      sum_le_sum fun r hr => sum_le_sum fun b _ => ht r hr b
    _ ≤ ∑ _r ∈ Icc 1 R, (R:ℝ)*(2*R*(B*((q:ℝ)*R))) := by
      apply sum_le_sum
      intro r hr
      simp only [sum_const,card_range,nsmul_eq_mul]
      gcongr
      exact_mod_cast (mem_Icc.mp hr).2
    _ = _ := by simp [B]; ring

open MeasureTheory Filter

private theorem energy_assembly {Q : ℕ} {S : Set ℝ} (F : ℝ → ℂ) (G : ℕ → ℝ → ℂ)
    (tube : ℕ → Set ℝ) (U D : ℝ) (hF : Continuous F) (hG : ∀ d, Continuous (G d))
    (hS : MeasurableSet S) (hSI : S ⊆ Set.Ico 0 1)
    (ht : ∀ d, MeasurableSet (tube d)) (htI : ∀ d, tube d ⊆ Set.Ico 0 1)
    (_hD : 0 ≤ D)
    (hp : ∀ x ∈ S, ∃ d ∈ Icc 1 Q, x ∈ tube d ∧ ‖F x-G d x‖ ≤ D)
    (hE : ∀ d ∈ Icc 1 Q, (∫ x in tube d, ‖G d x‖^2) ≤ U) :
    (∫ x in S, ‖F x‖^2) ≤ 2*(Q:ℝ)*U+2*D^2 := by
  classical
  let A (d : ℕ) := (tube d).indicator fun x => ‖G d x‖^2
  have hAi (d : ℕ) : Integrable (A d) :=
    (integrable_indicator_iff (ht d)).mpr (((hG d).norm.pow 2).integrableOn_Icc.mono_set
      ((htI d).trans Set.Ico_subset_Icc_self))
  have hAn (d : ℕ) (x : ℝ) : 0 ≤ A d x := Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  let H := fun x => ∑ d ∈ Icc 1 Q, A d x
  have hHi : Integrable H := integrable_finsetSum _ fun d _ => hAi d
  have hHn (x : ℝ) : 0 ≤ H x := sum_nonneg fun d _ => hAn d x
  have hSfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono hSI) measure_Ico_lt_top).ne
  have hpt (x : ℝ) (hx : x ∈ S) : ‖F x‖^2 ≤ 2*H x+2*D^2 := by
    obtain ⟨d,hd,hx',hg⟩ := hp x hx
    have hle := single_le_sum (f:=fun j => A j x) (fun j _ => hAn j x) hd
    change A d x ≤ H x at hle
    rw [show A d x = ‖G d x‖^2 from Set.indicator_of_mem hx' _] at hle
    have hn : ‖F x‖ ≤ D+‖G d x‖ := by
      calc
        _ = ‖(F x-G d x)+G d x‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hg _)
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (F x),norm_nonneg (G d x)] : -(D+‖G d x‖) ≤ ‖F x‖) hn,sq_nonneg (D-‖G d x‖)]
  have hH : (∫ x in S, H x) ≤ (Q:ℝ)*U := by
    apply (setIntegral_le_integral hHi (ae_of_all _ hHn)).trans
    change (∫ x, ∑ d ∈ Icc 1 Q, A d x) ≤ _
    rw [integral_finsetSum _ fun d _ => hAi d]
    calc
      _ ≤ ∑ _d ∈ Icc 1 Q, U := by
        apply sum_le_sum
        intro d hd
        simpa only [A, integral_indicator (ht d)] using hE d hd
      _ = _ := by simp
  have hv : volume.real S ≤ 1 := by
    simpa using measureReal_mono (μ:=volume) hSI measure_Ico_lt_top.ne
  calc
    _ ≤ ∫ x in S, (2*H x+2*D^2) :=
      setIntegral_mono_on ((hF.norm.pow 2).integrableOn_Icc.mono_set (hSI.trans Set.Ico_subset_Icc_self))
        ((hHi.const_mul 2).integrableOn.add (integrableOn_const hSfin)) hS hpt
    _ = 2*(∫ x in S, H x)+volume.real S*(2*D^2) := by
      rw [integral_add (hHi.const_mul 2).integrableOn (integrableOn_const hSfin),
        integral_const_mul,setIntegral_const,smul_eq_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hv (sq_nonneg D)]

private theorem log_slack (B : ℕ) : ∀ᶠ X : ℕ in atTop,
    (1+Real.log (2*(X:ℝ)))^B ≤ (3:ℝ)^B*(X:ℝ)^(1/60:ℝ) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (B:ℝ) (show 0 < (1/60:ℝ) by norm_num)).bound
    (show 0 < (1:ℝ) by norm_num)).filter_mono (show Filter.map (fun n : ℕ => (n:ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh,hl.eventually_ge_atTop 1,eventually_ge_atTop 2] with X hX hlog hX2
  have hx : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  change 1 ≤ Real.log (X:ℝ) at hlog
  change ‖Real.log (X:ℝ)^(B:ℝ)‖ ≤ 1*‖(X:ℝ)^(1/60:ℝ)‖ at hX
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at hX
  apply le_trans _ (mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ (3:ℝ)^B))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by have : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by linarith [show 2 ≤ (X:ℝ) by exact_mod_cast hX2]); linarith)
  rw [Real.log_mul (by norm_num) hx.ne']
  linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

private theorem pow_budget (x t M C L : ℝ) (R Q : ℕ) (hx : 1 ≤ x) (ht : 1/15 < t)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hL : 0 ≤ L) (hL' : L ≤ C*x^(1/60:ℝ))
    (hR : (R:ℝ) ≤ x^(1/30:ℝ)) (hQ : (Q:ℝ) ≤ x^(1/60:ℝ)) :
    2*(Q:ℝ)*(M*x*L*(x^(-59/60:ℝ)+x^(-t))) +
        2*(M*(2*(Q:ℝ)*(R:ℝ)^4))^2 ≤ (4*M*C+8*M^2+1)*x^(1-1/200:ℝ) := by
  have xp : 0 < x := by linarith
  let P := x^(1/60:ℝ)
  let T := x^(1-1/200:ℝ)
  have hh (s : ℝ) (hs : 1+2/60+s ≤ 1-1/200) : P*x*P*x^s ≤ T := by
    change x^(1/60:ℝ)*x*x^(1/60:ℝ)*x^s ≤ _
    nth_rw 2 [← Real.rpow_one x]
    simp only [← Real.rpow_add xp]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hsq : (P*(x^(1/30:ℝ))^4)^2 ≤ T := by
    dsimp [P,T]
    rw [← Real.rpow_mul_natCast xp.le,← Real.rpow_add xp,← Real.rpow_mul_natCast xp.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
  have h1 : 2*(Q:ℝ)*(M*x*L*(x^(-59/60:ℝ)+x^(-t))) ≤ 4*M*C*T := by
    calc
      _ ≤ 2*P*(M*x*(C*P)*(x^(-59/60:ℝ)+x^(-t))) := by gcongr
      _ = (2*M*C)*(P*x*P*x^(-59/60:ℝ))+(2*M*C)*(P*x*P*x^(-t)) := by ring
      _ ≤ (2*M*C)*T+(2*M*C)*T := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hh _ (by norm_num)) (by positivity))
          (mul_le_mul_of_nonneg_left (hh _ (by linarith)) (by positivity))
      _ = _ := by ring
  have h2 : 2*(M*(2*(Q:ℝ)*(R:ℝ)^4))^2 ≤ 8*M^2*T := by
    calc
      _ ≤ 2*(M*(2*P*(x^(1/30:ℝ))^4))^2 := by gcongr
      _ = 8*M^2*(P*(x^(1/30:ℝ))^4)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  change _ ≤ (4*M*C+8*M^2+1)*T
  linarith


theorem Conjectures.Goldbach.AlpogeWangPrimeBoxLowFareyPowerEnergyBound :
by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    ∀ (t M : ℝ) (B : ℕ), 1/15 < t → t < 1/6 → 0 ≤ M →
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (V : ℕ → ℂ) (ρ : ℕ → ℝ) (a : ℝ → ℤ) (q : ℝ → ℕ),
          2 ≤ X → Measurable a → Measurable q →
          (∀ α ∈ Set.Ico (0 : ℝ) 1, 0 < q α ∧ (q α : ℝ) ≤ Real.sqrt (X : ℝ) ∧
            (a α).natAbs.Coprime (q α) ∧
            |α-(a α : ℝ)/(q α : ℝ)| ≤ 2/((q α : ℝ)*Real.sqrt (X : ℝ))) →
          |ρ (2*X)| + (∑ n ∈ Finset.Ico 1 (2*X), |ρ (n+1)-ρ n|) ≤ M →
          let R : ℕ := ⌊(X : ℝ)^(1/30 : ℝ)⌋₊
          let Q : ℕ := ⌊(X : ℝ)^(1/60 : ℝ)⌋₊
          let w := (X : ℝ)^(-59/60 : ℝ)
          let LB := 1+Real.log (2*(X : ℝ))
          let F := fun α : ℝ => ∑ n ∈ Finset.Icc 1 (2*X),
            (V n-(ρ n : ℂ)*g R n)*e ((n : ℝ)*α)
          let G := fun (d : ℕ) (α : ℝ) => ∑ n ∈ Finset.Icc 1 (2*X),
            (V n-(ρ n : ℂ)*u d n)*e ((n : ℝ)*α)
          let low := {α ∈ Set.Ico (0 : ℝ) 1 |
            (q α : ℝ)*(1+(X : ℝ)*|α-(a α : ℝ)/(q α : ℝ)|) < (X : ℝ)^(1/60 : ℝ)}
          (∀ d ∈ Finset.Icc 1 Q,
            (∫ α in {x ∈ Set.Ico (0 : ℝ) 1 |
              ∃ z : ℤ, |(d : ℝ)*x-(z : ℝ)| ≤ w}, ‖G d α‖^2) ≤
              M*(X : ℝ)*LB^B*(w+(X : ℝ)^(-t))) →
          (∫ α in low, ‖F α‖^2) ≤ K*(X : ℝ)^(1-1/200 : ℝ) := by
  classical
  dsimp only
  intro t M B ht _ hM
  let C := (3:ℝ)^B
  refine ⟨4*M*C+8*M^2+1,by dsimp [C]; positivity,?_⟩
  have hh := (tendsto_rpow_atTop (show (0:ℝ) < 57/60 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [log_slack B,hh.eventually_ge_atTop 2] with X hlog hxLarge
  intro V ρ a q hX ha hq happrox hb
  let x := (X:ℝ)
  let P := x^(1/60:ℝ)
  let R := ⌊x^(1/30:ℝ)⌋₊
  let Q := ⌊P⌋₊
  let w := x^(-59/60:ℝ)
  let L := (1+Real.log (2*x))^B
  let F := fun α : ℝ => ∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*model R n)*E ((n:ℝ)*α)
  let G := fun (d:ℕ) (α:ℝ) => ∑ n ∈ Icc 1 (2*X), (V n-(ρ n:ℂ)*unitM d n)*E ((n:ℝ)*α)
  let tube := fun (d : ℕ) => {α ∈ Set.Ico (0:ℝ) 1 | ∃ z : ℤ, |(d:ℝ)*α-(z:ℝ)| ≤ w}
  let low := {α ∈ Set.Ico (0:ℝ) 1 | (q α:ℝ)*(1+x*|α-(a α:ℝ)/(q α:ℝ)|)<P}
  change (∀ d ∈ Icc 1 Q, (∫ α in tube d, ‖G d α‖^2) ≤ M*x*L*(w+x^(-t))) →
    (∫ α in low, ‖F α‖^2) ≤ _
  intro henergy
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have xp : 0 < x := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos xp _
  have hQr : (Q:ℝ) ≤ P := Nat.floor_le hP.le
  have hRr : (R:ℝ) ≤ x^(1/30:ℝ) := Nat.floor_le (by positivity)
  have hQR : Q ≤ R := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/60 ≤ 1/30))
  have hw : w = P/x := by
    dsimp [w,P]; rw [← Real.rpow_sub_one xp.ne']; norm_num
  have hscale : 2*(R:ℝ)*w ≤ 1 := by
    have he : x^(1/30:ℝ)*w = x^(-(57/60):ℝ) := by
      dsimp [w]; rw [← Real.rpow_add xp]; norm_num
    change 2 ≤ x^(57/60:ℝ) at hxLarge
    calc
      _ ≤ 2*(x^(1/30:ℝ)*w) := by rw [← mul_assoc]; gcongr
      _ = 2/(x^(57/60:ℝ)) := by rw [he,Real.rpow_neg xp.le]; rfl
      _ ≤ _ := (div_le_one (by positivity)).mpr hxLarge
  have hms : MeasurableSet low := by
    change MeasurableSet (Set.Ico (0:ℝ) 1 ∩ {α : ℝ | (q α:ℝ)*(1+x*|α-(a α:ℝ)/(q α:ℝ)|)<P})
    apply measurableSet_Ico.inter
    apply measurableSet_lt _ measurable_const
    fun_prop
  have hmt (d : ℕ) : MeasurableSet (tube d) := by
    change MeasurableSet (Set.Ico (0:ℝ) 1 ∩ {α : ℝ | ∃ z : ℤ, |(d:ℝ)*α-(z:ℝ)| ≤ w})
    refine measurableSet_Ico.inter ?_
    simp_rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun z => measurableSet_le (by fun_prop) measurable_const
  have hL : 0 ≤ L := by
    dsimp [L]
    have : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
    positivity
  apply (energy_assembly F G tube (M*x*L*(w+x^(-t))) (M*(2*(Q:ℝ)*(R:ℝ)^4))
    (by dsimp [F,E]; fun_prop) (fun d => by dsimp [G,E]; fun_prop) hms (fun _ h => h.1)
    hmt (fun _ _ h => h.1) (by positivity) _ henergy).trans
  · exact pow_budget x t M C L R Q hx ht hM (by dsimp [C]; positivity) hL hlog hRr hQr
  · intro α hα
    obtain ⟨hd,_,hac,_⟩ := happrox α hα.1
    let d := q α
    let β := α-(a α:ℝ)/(d:ℝ)
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hlow : (d:ℝ)*(1+x*|β|)<P := hα.2
    have hdQ : d ≤ Q := Nat.le_floor (by nlinarith [mul_nonneg hd'.le (mul_nonneg xp.le (abs_nonneg β))])
    have hwidth : (d:ℝ)*|β| ≤ w := by
      rw [hw, le_div_iff₀ xp]
      nlinarith only [hlow,hd']
    have hdR := hdQ.trans hQR
    have hR0 : 0 < R := hd.trans_le hdR
    have hβ : |β| ≤ 1/(2*(d:ℝ)*R) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hwidth (show 0 ≤ 2*(R:ℝ) by positivity),hscale]
    refine ⟨d,mem_Icc.mpr ⟨hd,hdQ⟩,⟨hα.1,a α,?_⟩,?_⟩
    · have he : (d:ℝ)*α-(a α:ℝ) = (d:ℝ)*β := by dsimp [β]; field_simp
      simpa only [he,abs_mul,abs_of_pos hd'] using hwidth
    · have hh' := model_bound (a α) d R (2*X) β ρ hd hdR (by omega) hac hβ
      rw [show (a α:ℝ)/(d:ℝ)+β = α by dsimp [β]; ring] at hh'
      have he : G d α-F α =
          ∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*(model R n-unitM d n)*E ((n:ℝ)*α) := by
        dsimp only [F,G]; rw [← sum_sub_distrib]
        apply sum_congr rfl; intro n _; ring
      rw [norm_sub_rev,he]
      apply hh'.trans
      gcongr
