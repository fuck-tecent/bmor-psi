import Mathlib

section


open Finset MeasureTheory AddCircle Set
open scoped BigOperators

private noncomputable def ep (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)

private theorem ep_int (n : ℤ) : ep (n : ℝ) = 1 := by
  unfold ep
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast
  ring

end

section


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

end

open Finset WaveFourier Filter
/- Divisor estimates from goldbach-proofs, Taskaff37cc2582121318628cf4b, Apache-2.0 (racerace, 7a2ea728). -/
namespace CubicHuaDivisorTools

noncomputable section

private lemma divisor_factor_le {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : (2 : ℝ) ^ (1 / ε) ≤ K)
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : ℝ) + 1 ≤
      (if p < K then max 1 (1 / ((2 : ℝ) ^ ε - 1)) else 1) * ((p : ℝ) ^ ε) ^ a := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  split_ifs with hpK
  · set b : ℝ := (2 : ℝ) ^ ε with hb
    have hb1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
    have hbp : b ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    set M := max 1 (1 / (b - 1)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hb' : 0 < b - 1 := by linarith
    have hMb : 1 ≤ M * (b - 1) := by
      have h1 : 1 / (b - 1) ≤ M := le_max_right _ _
      calc (1 : ℝ) = 1 / (b - 1) * (b - 1) := by field_simp
        _ ≤ M * (b - 1) := by gcongr
    have hbern : 1 + (a : ℝ) * (b - 1) ≤ b ^ a := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ b - 1 by linarith) a
      simpa using h
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) + 1 ≤ M * (1 + a * (b - 1)) := by
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hMb)]
      _ ≤ M * b ^ a := by gcongr
      _ ≤ M * ((p : ℝ) ^ ε) ^ a := by gcongr
  · have hpK' : K ≤ p := not_lt.mp hpK
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε.le
            exact hK.trans (by exact_mod_cast hpK')
    calc (a : ℝ) + 1 ≤ 2 ^ a := by
          have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) a
          norm_num at h
          linarith
      _ ≤ ((p : ℝ) ^ ε) ^ a := by gcongr
      _ = 1 * ((p : ℝ) ^ ε) ^ a := (one_mul _).symm

/-- The divisor bound `τ(n) ≪_ε n^ε`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set K : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  have hK : (2 : ℝ) ^ (1 / ε) ≤ K := Nat.le_ceil _
  set M : ℝ := max 1 (1 / ((2 : ℝ) ^ ε - 1)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ K, by positivity, fun n hn => ?_⟩
  set g : ℕ → ℝ := fun p => if p < K then M else 1 with hg
  have hτ : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn]
    push_cast
    rfl
  have hn' : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_pow_comm (by positivity)]
  have hgK : ∏ p ∈ n.primeFactors, g p ≤ M ^ K := by
    have h1 : ∏ p ∈ n.primeFactors, g p = M ^ (n.primeFactors.filter (· < K)).card := by
      simp only [hg]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [h1]
    apply pow_le_pow_right₀ hM1
    calc (n.primeFactors.filter (· < K)).card ≤ (Finset.range K).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          simpa using hp.2
      _ = K := Finset.card_range K
  calc (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hτ
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p : ℝ) ^ ε) ^ (n.factorization p)) := by
        apply Finset.prod_le_prod₀ (fun p _ => by positivity)
        intro p hp
        exact divisor_factor_le hε hK (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p ∈ n.primeFactors, g p) * (n : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, hn']
    _ ≤ M ^ K * (n : ℝ) ^ ε := by gcongr



end
end CubicHuaDivisorTools

private theorem tot_ratio (q : ℕ) (hq : 0 < q) : (q:ℝ)/q.totient ≤ q.divisors.card := by
  rw [div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq)]
  exact_mod_cast (calc
    q = ∑ j ∈ q.divisors, j.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _j ∈ q.divisors, q.totient := sum_le_sum fun j hj =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hj))
    _ = _ := by simp)

private theorem geom_triv (N : ℕ) (x : ℝ) : ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*x)‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simp only [show ∀ t, ‖E t‖=1 from fun _ => Complex.norm_exp_ofReal_mul_I _,sum_const,
    Nat.card_Icc,Nat.add_one_sub_one,nsmul_eq_mul,mul_one]
  exact le_rfl

private theorem phase_int (x : ℝ) (j : ℤ) : E (x+(j:ℝ)) = E x := by rw [E_add,show E (j:ℝ)=1 from ep_int j,mul_one]

private theorem near_integer_geo (N : ℕ) (α δ : ℝ) (j : ℤ) (hα : α=δ+j)
    (hδ : |δ| ≤ 1/2) :
    ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*α)‖ * |δ| ≤ 1 := by
  have he (n : ℕ) : E ((n:ℝ)*α) = E ((n:ℝ)*δ) := by
    rw [hα,mul_add,← Int.cast_natCast n,← Int.cast_mul,phase_int]
  simp_rw [he]
  by_cases hz : δ=0
  · simp [hz]
  have hp := abs_pos.mpr hz
  have hround : |δ-(round δ:ℝ)| = |δ| := by
    have hr := abs_sub_round δ
    have hz' := abs_le.mp hδ
    have hrr := abs_le.mp hr
    have hr0 : (-1:ℤ) ≤ round δ := by exact_mod_cast (show (-1:ℝ) ≤ round δ by linarith [hrr.2,hz'.1])
    have hr1 : round δ ≤ (1:ℤ) := by exact_mod_cast (show (round δ:ℝ) ≤ 1 by linarith [hrr.1,hz'.2])
    interval_cases round δ <;> simp_all <;> grind
  have hg := geo δ N (hround.symm ▸ hp)
  rw [hround] at hg
  have h := (le_div_iff₀ (by positivity)).mp hg
  change ‖∑ n ∈ Icc 1 N, ph ((n:ℝ)*δ)‖*|δ| ≤ 1
  linarith

private theorem single_multiples (X k q : ℕ) (a : ℤ) (α β : ℝ) (hX : 2 ≤ X) (hk : 0 < k)
    (hq : 0 < q) (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β) (hqS : (q:ℝ) ≤ Real.sqrt X)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (N : ℕ) (hN : N ≤ 2*X) :
    ‖∑ j ∈ Icc 1 (N/k), E ((j:ℝ)*((k:ℝ)*α))‖ ≤
      24*(X:ℝ)/((q:ℝ)*(1+(X:ℝ)*|β|)) := by
  let S := Real.sqrt (X:ℝ)
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  let U := ‖∑ j ∈ Icc 1 (N/k), E ((j:ℝ)*((k:ℝ)*α))‖
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have sp : 0 < S := Real.sqrt_pos.mpr xp
  have ss : S*S = X := by rw [← sq,Real.sq_sqrt xp.le]
  have bp : 0 < B := by dsimp [B]; positivity
  have un : 0 ≤ U := norm_nonneg _
  have ht : U*(k:ℝ) ≤ 2*(X:ℝ) := by
    calc
      _ ≤ ((N/k:ℕ):ℝ)*k := mul_le_mul_of_nonneg_right (geom_triv _ _) kp.le
      _ ≤ _ := by exact_mod_cast (Nat.div_mul_le_self N k).trans hN
  have hb := (le_div_iff₀ (show 0 < (q:ℝ)*S by positivity)).mp hβ
  have hBS : B ≤ 3*S := by
    dsimp [B]
    have hh := mul_le_mul_of_nonneg_right hb sp.le
    change (q:ℝ) ≤ S at hqS
    rw [← ss]
    nlinarith only [hh,hqS]
  change U ≤ 24*(X:ℝ)/B
  rw [le_div_iff₀ bp]
  by_cases hbig : S ≤ 4*k
  · have hh := mul_le_mul_of_nonneg_left (hBS.trans (by linarith : 3*S ≤ 12*(k:ℝ))) un
    linarith
  have hsmall : (k:ℝ)*|β| ≤ 1/(2*q) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hbig) (mul_nonneg qp.le (abs_nonneg β))
    linarith
  by_cases hdv : (q:ℤ) ∣ a*(k:ℤ)
  · obtain ⟨z,hz⟩ := hdv
    have hp' : (k:ℝ)*α = (k:ℝ)*β+z := by
      rw [hα]
      have hh : (a:ℝ)*k=q*(z:ℝ) := by exact_mod_cast hz
      field_simp
      linarith
    have he := near_integer_geo (N/k) ((k:ℝ)*α) ((k:ℝ)*β) z hp' (by rw [abs_mul,abs_of_pos kp]; apply hsmall.trans; apply one_div_le_one_div_of_le <;> linarith)
    rw [abs_mul,abs_of_pos kp] at he
    change U*((k:ℝ)*|β|) ≤ 1 at he
    have hc : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
    have hdk : (q:ℤ) ∣ k := hc.symm.dvd_of_dvd_mul_left ⟨z,hz⟩
    have hqk : (q:ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk (show q ∣ k by exact_mod_cast hdk)
    have h1 := mul_le_mul_of_nonneg_left hqk un
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg β)
    have h3 : U*(q:ℝ)*|β| ≤ 1 := by linarith
    dsimp [B]
    nlinarith only [h1,ht,mul_le_mul_of_nonneg_right h3 xp.le,xp]
  · let z := round ((k:ℝ)*α)
    let m : ℤ := a*k-(q:ℤ)*z
    have hm : m ≠ 0 := fun h => hdv ⟨z,sub_eq_zero.mp h⟩
    have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |m| by rcases abs_cases m with h|h <;> omega)
    have e : (m:ℝ) = (q:ℝ)*((k:ℝ)*α-z)-(q:ℝ)*((k:ℝ)*β) := by dsimp only [m];push_cast;rw [hα];field_simp;ring
    rw [e] at hm1
    have h' := abs_sub ((q:ℝ)*((k:ℝ)*α-z)) ((q:ℝ)*((k:ℝ)*β))
    simp only [abs_mul,abs_of_pos qp,abs_of_pos kp] at h'
    have hc := (le_div_iff₀ (by positivity)).mp hsmall
    have gap : 1 ≤ 2*(q:ℝ)*|(k:ℝ)*α-z| := by nlinarith only [h',hc,hm1]
    have dp : 0 < |(k:ℝ)*α-z| := by by_contra! h; rw [le_antisymm h (abs_nonneg _),mul_zero] at gap; norm_num at gap
    have hu : U ≤ q := (geo _ _ dp).trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [gap]))
    have hh := mul_le_mul (hu.trans hqS) hBS bp.le sp.le
    nlinarith only [hh,ss,xp]

private theorem frac_unique {r s b c : ℕ} {i j : ℤ} (hr : 0 < r) (hs : 0 < s)
    (hb : b < r) (hc : c < s) (hp : b.Coprime r) (hp' : c.Coprime s)
    (h : (b:ℤ)*s-(c:ℤ)*r=(r:ℤ)*s*(i-j)) : r=s ∧ b=c := by
  have hrd : (r:ℤ) ∣ (b:ℤ)*s := ⟨(c:ℤ)+s*(i-j),by linear_combination h⟩
  have hsd : (s:ℤ) ∣ (c:ℤ)*r := ⟨(b:ℤ)-r*(i-j),by linear_combination -h⟩
  have hrs : r ∣ s := by exact_mod_cast hp.isCoprime.symm.dvd_of_dvd_mul_left hrd
  have hsr : s ∣ r := by exact_mod_cast hp'.isCoprime.symm.dvd_of_dvd_mul_left hsd
  obtain rfl := Nat.dvd_antisymm hrs hsr
  refine ⟨rfl,?_⟩
  have he : (b:ℤ)-(c:ℤ) = (r:ℤ)*(i-j) := by
    apply mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℤ)≠0)
    linear_combination h
  have hm := congrArg (fun z : ℤ => z % (r:ℤ)) (show (b:ℤ)=(r:ℤ)*(i-j)+c by linarith)
  simpa [Int.add_emod,Int.emod_eq_of_lt (by positivity : 0 ≤ (b:ℤ)) (by exact_mod_cast hb : (b:ℤ)<r),
    Int.emod_eq_of_lt (by positivity : 0 ≤ (c:ℤ)) (by exact_mod_cast hc : (c:ℤ)<r)] using hm

private theorem separated {R r s b c : ℕ} {α : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrR : r ≤ R) (hsR : s ≤ R) (hb : b < r) (hc : c < s) (hp : b.Coprime r) (hp' : c.Coprime s)
    (h1 : |α+b/(r:ℝ)-(round (α+b/(r:ℝ)):ℝ)| < 1/(2*(R:ℝ)^2))
    (h2 : |α+c/(s:ℝ)-(round (α+c/(s:ℝ)):ℝ)| < 1/(2*(R:ℝ)^2)) : r=s ∧ b=c := by
  let i := round (α+b/(r:ℝ))
  let j := round (α+c/(s:ℝ))
  let m : ℤ := (b:ℤ)*s-(c:ℤ)*r-(r:ℤ)*s*(i-j)
  let D := (α+b/(r:ℝ)-i)-(α+c/(s:ℝ)-j)
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have sp : 0<(s:ℝ) := by exact_mod_cast hs
  have Rp : 0<(R:ℝ) := by exact_mod_cast hr.trans_le hrR
  have hD : |D| < 1/(R:ℝ)^2 := by
    have hh := abs_sub (α+b/(r:ℝ)-i) (α+c/(s:ℝ)-j)
    change |α+b/(r:ℝ)-i| < _ at h1
    change |α+c/(s:ℝ)-j| < _ at h2
    change |(α+b/(r:ℝ)-i)-(α+c/(s:ℝ)-j)| < _
    linarith [show 1/(2*(R:ℝ)^2)+1/(2*(R:ℝ)^2)=1/(R:ℝ)^2 by ring]
  have he : (m:ℝ) = (r:ℝ)*s*D := by dsimp only [m,D];push_cast;field_simp;ring
  have hm : |(m:ℝ)| < 1 := by
    rw [he,abs_mul,abs_of_pos (mul_pos rp sp)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (r:ℝ)*s ≤ (R:ℝ)^2 by rw [sq];gcongr) (abs_nonneg D))
    have := (lt_div_iff₀ (sq_pos_of_pos Rp)).mp hD
    linarith only [this]
  have mz : m=0 := by
    have hh : |m| < (1:ℤ) := by exact_mod_cast hm
    rcases abs_cases m with h|h <;> omega
  exact frac_unique hr hs hb hc hp hp' (sub_eq_zero.mp mz)

private theorem model_wide (X R q N : ℕ) (a : ℤ) (α β D : ℝ) (hX : 2 ≤ X) (hN : N ≤ 2*X)
    (hq : 0 < q) (hqS : (q:ℝ) ≤ Real.sqrt X) (hR : 4*(R:ℝ) ≤ Real.sqrt X)
    (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (hB : (q:ℝ)*(1+(X:ℝ)*|β|) ≤ 3*Real.sqrt X)
    (hD : 0 ≤ D) (hφ : ∀ r ∈ Icc 1 R, (r:ℝ)/r.totient ≤ D) :
    ‖∑ n ∈ Icc 1 N, model R n*E ((n:ℝ)*α)‖ ≤
      (R:ℝ)^4+3*D*X/((q:ℝ)*(1+(X:ℝ)*|β|)) := by
  classical
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  let T := ((Icc 1 R) ×ˢ (range R)).filter (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1)
  let θ (p : ℕ × ℕ) := α+p.2/(p.1:ℝ)
  let K (p : ℕ × ℕ) := ((ArithmeticFunction.moebius p.1:ℂ)/(p.1.totient:ℂ)) *
    ∑ n ∈ Icc 1 N, E ((n:ℝ)*θ p)
  have hh (n : ℕ) : model R n*E ((n:ℝ)*α) =
      ∑ p ∈ T, ((ArithmeticFunction.moebius p.1:ℂ)/(p.1.totient:ℂ))*E ((n:ℝ)*θ p) := by
    dsimp [model,T]
    rw [sum_mul,sum_filter,sum_product]
    apply sum_congr rfl
    intro r hr
    rw [primitive_coeff r n (mem_Icc.mp hr).1,mul_sum,Finset.sum_div,sum_mul]
    rw [← sum_filter]
    have he : (range R).filter (fun b => b<r ∧ b.Coprime r) = (range r).filter (fun b => b.Coprime r) := by
      ext b; simp only [mem_filter,mem_range]; have := (mem_Icc.mp hr).2; omega
    rw [he,sum_filter]
    apply sum_congr rfl
    intro b _
    dsimp only [θ]
    rw [show (n:ℝ)*(α+b/(r:ℝ)) = (b:ℝ)*n/r+(n:ℝ)*α by ring,E_add]
    split_ifs <;> ring
  have hp (p : ℕ × ℕ) (h : p ∈ T) : p.1 ∈ Icc 1 R ∧ p.2<p.1 ∧ p.2.Coprime p.1 :=
    ⟨(mem_product.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have sp := Real.sqrt_pos.mpr xp
  have bp : 0<B := by dsimp [B];positivity
  let near (p : ℕ × ℕ) := |θ p-(round (θ p):ℝ)| < 1/(2*(R:ℝ)^2)
  have hsub (p u : ℕ × ℕ) (hpT : p ∈ T) (huT : u ∈ T) (hn : near p) (hu : near u) : p=u := by
    obtain ⟨pr,pb,pc⟩ := hp p hpT
    obtain ⟨ur,ub,uc⟩ := hp u huT
    obtain ⟨h1,h2⟩ := separated (mem_Icc.mp pr).1 (mem_Icc.mp ur).1 (mem_Icc.mp pr).2 (mem_Icc.mp ur).2 pb ub pc uc hn hu
    exact Prod.ext h1 h2
  have normk (p : ℕ×ℕ) (_h : p ∈ T) : ‖K p‖ ≤ (1/(p.1.totient:ℝ))*‖∑ n ∈ Icc 1 N, E ((n:ℝ)*θ p)‖ := by
    dsimp only [K];rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_intCast]
    gcongr
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
  have far (p : ℕ×ℕ) (h : p ∈ T) (hn : ¬ near p) : ‖K p‖ ≤ (R:ℝ)^2 := by
    obtain ⟨hr,_,_⟩ := hp p h
    have rp := (mem_Icc.mp hr).1
    have Rpos : 0<(R:ℝ) := by exact_mod_cast (show 0<R from rp.trans (mem_Icc.mp hr).2)
    have hδ : 1/(2*(R:ℝ)^2) ≤ |θ p-(round (θ p):ℝ)| := le_of_not_gt hn
    have hpos : 0 < |θ p-(round (θ p):ℝ)| := lt_of_lt_of_le (by positivity) hδ
    have hgeo := geo (θ p) N hpos
    apply (normk p h).trans
    calc
      _ ≤ 1 * (1/(2*|θ p-(round (θ p):ℝ)|)) := by
        apply mul_le_mul _ hgeo (norm_nonneg _) zero_le_one
        exact (div_le_one (by exact_mod_cast Nat.totient_pos.mpr rp)).mpr (by exact_mod_cast Nat.totient_pos.mpr rp)
      _ ≤ _ := by
        rw [one_mul,div_le_iff₀ (by positivity)]
        have hh := (div_le_iff₀ (by positivity)).mp hδ
        linarith only [hh]
  have anyp (p : ℕ×ℕ) (h : p ∈ T) : ‖K p‖ ≤ 3*D*X/B := by
    obtain ⟨hr,_,hc⟩ := hp p h
    have rp := (mem_Icc.mp hr).1
    have rr : 0 < (p.1:ℝ) := by exact_mod_cast rp
    let U := ‖∑ n ∈ Icc 1 N, E ((n:ℝ)*θ p)‖
    have fu : ‖K p‖ ≤ U/(p.1.totient:ℝ) := by simpa only [U,one_div,div_eq_mul_inv,mul_comm,mul_one] using normk p h
    have tp : 0 < (p.1.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr rp
    have ht := (div_le_iff₀ tp).mp (hφ _ hr)
    apply fu.trans
    rw [div_le_div_iff₀ tp bp]
    by_cases hd : ((q*p.1:ℕ):ℤ) ∣ a*p.1+(p.2:ℤ)*q
    · obtain ⟨z,hz⟩ := hd
      push_cast at hz
      have hθ : θ p = β+z := by
        have hreal : (a:ℝ)*p.1+(p.2:ℝ)*q=(q:ℝ)*p.1*(z:ℝ) := by exact_mod_cast hz
        dsimp [θ];rw [hα];field_simp;linarith
      have hqdiv : (q:ℤ) ∣ a*(p.1:ℤ) := ⟨(p.1:ℤ)*z-p.2,by linear_combination hz⟩
      have hi : IsCoprime a (q:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
      have hqr : q ∣ p.1 := by exact_mod_cast hi.symm.dvd_of_dvd_mul_left hqdiv
      have hle : (q:ℝ) ≤ p.1 := by exact_mod_cast Nat.le_of_dvd rp hqr
      have hb2 : |β| ≤ 1/2 := by
        apply hβ.trans
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 1 ≤ (p.1:ℝ) := by exact_mod_cast rp
        have h2 : (p.1:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hr).2
        nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (q:ℝ) by exact_mod_cast hq) sp.le]
      have hbnd := near_integer_geo N (θ p) β z hθ hb2
      change U*|β| ≤ 1 at hbnd
      have hu : U ≤ 2*(X:ℝ) := (geom_triv _ _).trans (by exact_mod_cast hN)
      have hb' : U*(1+(X:ℝ)*|β|) ≤ 3*X := by nlinarith only [hu,mul_le_mul_of_nonneg_right hbnd xp.le]
      dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_left hb' qp.le,mul_le_mul_of_nonneg_right (hle.trans ht) xp.le]
    · have hb' : |β| ≤ 1/(2*(q:ℝ)*p.1) := by
        apply hβ.trans
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : (p.1:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hr).2
        nlinarith [mul_le_mul_of_nonneg_left (show 4*(p.1:ℝ) ≤ Real.sqrt X by linarith) qp.le]
      have hθ : θ p = (a:ℝ)/q+(p.2:ℝ)/p.1+β := by dsimp [θ];rw [hα];ring
      have hu : U ≤ (q:ℝ)*p.1 := by dsimp only [U];rw [hθ];exact crude_geo a q p.1 p.2 N β hq rp hd hb'
      have hh := mul_le_mul hu hB bp.le (mul_nonneg qp.le rr.le)
      have hqX := mul_le_mul_of_nonneg_right hqS sp.le
      rw [Real.mul_self_sqrt xp.le] at hqX
      nlinarith only [hh,mul_le_mul_of_nonneg_right hqX rr.le,mul_le_mul_of_nonneg_right ht xp.le]
  have hcT : T.card ≤ R*R := by
    simpa [T] using card_filter_le ((Icc 1 R) ×ˢ range R) (fun p : ℕ × ℕ => p.2 < p.1 ∧ p.2.Coprime p.1)
  simp_rw [hh]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (norm_sum_le _ _).trans
  change (∑ p ∈ T, ‖K p‖) ≤ _
  have hf : (∑ p ∈ T.filter (fun p => ¬near p), ‖K p‖) ≤ (R:ℝ)^4 := by
    calc
      _ ≤ ∑ _p ∈ T.filter (fun p => ¬near p), (R:ℝ)^2 := sum_le_sum fun p hp' => far p (mem_filter.mp hp').1 (mem_filter.mp hp').2
      _ ≤ (R:ℝ)^2*(R:ℝ)^2 := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        calc
          _ ≤ (R:ℝ)*R := by exact_mod_cast (card_filter_le T (fun p => ¬near p)).trans hcT
          _ = _ := (sq _).symm
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not T near]
  rw [add_comm ((R:ℝ)^4)]
  apply add_le_add _ hf
  by_cases hn : (T.filter near).Nonempty
  · obtain ⟨p,hp'⟩ := hn
    have he : T.filter near = {p} := by
      apply eq_singleton_iff_unique_mem.mpr
      exact ⟨hp',fun u hu => hsub u p (mem_filter.mp hu).1 (mem_filter.mp hp').1 (mem_filter.mp hu).2 (mem_filter.mp hp').2⟩
    rw [he,sum_singleton]
    exact anyp p (mem_filter.mp hp').1
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

private theorem unit_wide (X d q N : ℕ) (a : ℤ) (α β D : ℝ) (hX : 2 ≤ X) (hN : N ≤ 2*X)
    (hd : 0 < d) (hq : 0 < q) (hqS : (q:ℝ) ≤ Real.sqrt X)
    (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (hcard : (d.divisors.card:ℝ) ≤ D) :
    ‖∑ n ∈ Icc 1 N, unitM d n*E ((n:ℝ)*α)‖ ≤
      D^2*(24*(X:ℝ)/((q:ℝ)*(1+(X:ℝ)*|β|))) := by
  classical
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  have hD : 0 ≤ D := (Nat.cast_nonneg _).trans hcard
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have bp : 0<B := by dsimp [B]; positivity
  have hunit (n : ℕ) : unitM d n = ((d:ℂ)/d.totient)*
      ∑ j ∈ d.divisors, if j ∣ n then (ArithmeticFunction.moebius j:ℂ) else 0 := by
    rw [←sum_filter,WaveFourier.sum_moebius_indicator n d hd]
    dsimp [unitM]
    split_ifs <;> ring
  have hj (k : ℕ) (hk : k ∈ d.divisors) : (∑ n ∈ Icc 1 N,
      (if k ∣ n then (ArithmeticFunction.moebius k:ℂ) else 0)*E ((n:ℝ)*α)) =
      (ArithmeticFunction.moebius k:ℂ)*(∑ j ∈ Icc 1 (N/k), E ((j:ℝ)*((k:ℝ)*α))) := by
    have kp := Nat.pos_of_mem_divisors hk
    simp only [ite_mul,zero_mul]
    rw [←sum_filter,←mul_sum]
    apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius k:ℂ)*z)
    symm
    apply Finset.sum_nbij (fun j : ℕ => j*k)
    · intro j hj
      obtain ⟨hj0,hjN⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hj0 kp,(Nat.le_div_iff_mul_le kp).mp hjN⟩,dvd_mul_left _ _⟩
    · intro i _ j _ hh;exact Nat.eq_of_mul_eq_mul_right kp hh
    · intro n hn
      obtain ⟨hn0,hnN⟩ := mem_Icc.mp (mem_filter.mp hn).1
      have dv := (mem_filter.mp hn).2
      refine ⟨n/k,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 dv) kp,Nat.div_le_div_right hnN⟩,Nat.div_mul_cancel dv⟩
    · intro j _
      rw [Nat.cast_mul,mul_assoc]
  simp_rw [hunit,mul_assoc,sum_mul]
  rw [← mul_sum,sum_comm,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  have hh : (d:ℝ)/d.totient ≤ D := (tot_ratio d hd).trans hcard
  calc
    _ ≤ D*(∑ k ∈ d.divisors, ‖∑ n ∈ Icc 1 N, (if k ∣ n then (ArithmeticFunction.moebius k:ℂ) else 0)*E ((n:ℝ)*α)‖) :=
      mul_le_mul hh (norm_sum_le _ _) (norm_nonneg _) hD
    _ ≤ D*∑ _k ∈ d.divisors, 24*(X:ℝ)/B := by
      apply mul_le_mul_of_nonneg_left _ hD
      apply sum_le_sum;intro k hk
      rw [hj k hk,norm_mul,Complex.norm_intCast]
      have hm : |(ArithmeticFunction.moebius k:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k))
      apply (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
      rw [one_mul]
      exact single_multiples X k q a α β hX (Nat.pos_of_mem_divisors hk) hq ha hα hqS hβ N hN
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,pow_two,mul_assoc]
      gcongr

private theorem wide_bound {X R d q : ℕ} {a : ℤ} {α β D M : ℝ} (ρ : ℕ → ℝ)
    (hX : 2 ≤ X) (hd : 0 < d) (hq : 0 < q) (hqS : (q:ℝ) ≤ Real.sqrt X)
    (hR : 4*(R:ℝ) ≤ Real.sqrt X) (hR4 : (R:ℝ)^4 ≤ Real.sqrt X)
    (ha : a.natAbs.Coprime q) (hα : α=(a:ℝ)/q+β)
    (hβ : |β| ≤ 2/((q:ℝ)*Real.sqrt X)) (hD : 1 ≤ D)
    (hφ : ∀ r ∈ Icc 1 R, (r:ℝ)/r.totient ≤ D) (hc : (d.divisors.card:ℝ) ≤ D)
    (hBV : |ρ (2*X)|+∑ n ∈ Ico 1 (2*X), |ρ (n+1)-ρ n| ≤ M) :
    ‖∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*((unitM d n-model R n)*E ((n:ℝ)*α))‖ ≤
      30*M*D^2*X/((q:ℝ)*(1+(X:ℝ)*|β|)) := by
  let B := (q:ℝ)*(1+(X:ℝ)*|β|)
  let S := Real.sqrt (X:ℝ)
  have xp : 0<(X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have sp : 0<S := Real.sqrt_pos.mpr xp
  have ss : S*S = X := Real.mul_self_sqrt xp.le
  have bp : 0<B := by dsimp [B];positivity
  have dp : 0 ≤ D := by linarith
  have hb := (le_div_iff₀ (show 0<(q:ℝ)*S by positivity)).mp hβ
  have hB : B ≤ 3*S := by
    dsimp [B];rw [← ss];have hh := mul_le_mul_of_nonneg_right hb sp.le
    change (q:ℝ) ≤ S at hqS
    nlinarith only [hh,hqS]
  let f (n : ℕ) := if n ≤ 2*X then (unitM d n-model R n)*E ((n:ℝ)*α) else 0
  have hsum (N : ℕ) : ∑ n ∈ Icc 1 N, f n =
      ∑ n ∈ Icc 1 (min N (2*X)), (unitM d n-model R n)*E ((n:ℝ)*α) := by
    dsimp [f]; rw [← sum_filter];congr 1;ext n;simp [and_assoc]
  have hf (N : ℕ) : ‖∑ n ∈ Icc 1 N, f n‖ ≤ 30*D^2*X/B := by
    rw [hsum]
    simp only [sub_mul,sum_sub_distrib]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (unit_wide X d q _ a α β D hX (min_le_right _ _) hd hq hqS ha hα hβ hc)
      (model_wide X R q _ a α β D hX (min_le_right _ _) hq hqS hR ha hα hβ hB dp hφ)).trans
    change D^2*(24*(X:ℝ)/B)+((R:ℝ)^4+3*D*X/B) ≤ _
    have h1 : (R:ℝ)^4*B ≤ 3*X := by nlinarith only [mul_le_mul hR4 hB bp.le sp.le,ss]
    have h2 : D ≤ D^2 := by nlinarith [mul_le_mul_of_nonneg_left hD dp]
    have h3 : 1 ≤ D^2 := hD.trans h2
    field_simp
    nlinarith only [h1,mul_le_mul_of_nonneg_right h2 xp.le,mul_le_mul_of_nonneg_right h3 xp.le]
  have he := weight_sum (by omega : 0 < 2*X) ρ f _ hf
  have hleft : (∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*f n) =
      ∑ n ∈ Icc 1 (2*X), (ρ n:ℂ)*((unitM d n-model R n)*E ((n:ℝ)*α)) := by
    apply sum_congr rfl;intro n hn;simp [f,(mem_Icc.mp hn).2]
  rw [hleft] at he
  apply he.trans
  calc
    _ ≤ M*(30*D^2*X/B) := mul_le_mul_of_nonneg_right hBV (by positivity)
    _ = _ := by ring


namespace Conjectures.Goldbach

theorem AlpogeWangRamanujanWideFareyProfileEnvelope :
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
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (d q : ℕ) (a : ℤ) (β : ℝ) (ρ : ℕ → ℝ),
          2 ≤ X → 0 < d → d ≤ X → 0 < q →
          (q : ℝ) ≤ Real.sqrt (X : ℝ) → a.natAbs.Coprime q →
          |β| ≤ 2/((q : ℝ)*Real.sqrt (X : ℝ)) →
          let R : ℕ := ⌊(X : ℝ)^(1/30 : ℝ)⌋₊
          let B := (q : ℝ)*(1+(X : ℝ)*|β|)
          let BV := |ρ (2*X)|+∑ n ∈ Finset.Ico 1 (2*X), |ρ (n+1)-ρ n|
          ‖∑ n ∈ Finset.Icc 1 (2*X), (ρ n : ℂ)*(u d n-g R n) *
            e ((n : ℝ)*((a : ℝ)/(q : ℝ)+β))‖ ≤ C*BV*(X : ℝ)^(1+ε)/B := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨C,hC,hdiv⟩ := CubicHuaDivisorTools.card_divisors_le_rpow (show 0 < ε/2 by linarith)
  let c := max 1 C
  refine ⟨30*c^2, by have : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _); positivity, ?_⟩
  have htend := (tendsto_rpow_atTop (show (0:ℝ) < 1/2-1/30 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [htend.eventually_ge_atTop 4] with X hlarge
  intro d q a β ρ hX hd hdX hq hqs hac hβ
  let x := (X:ℝ)
  let R := ⌊x^(1/30:ℝ)⌋₊
  let M := |ρ (2*X)|+∑ n ∈ Ico 1 (2*X), |ρ (n+1)-ρ n|
  have hx2 : 2 ≤ x := by dsimp [x];exact_mod_cast hX
  have xp : 0<x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hr : (R:ℝ) ≤ x^(1/30:ℝ) := Nat.floor_le (by positivity)
  have hrX : (R:ℝ) ≤ x := hr.trans (Real.rpow_le_self_of_one_le hx1 (by norm_num))
  let D := c*x^(ε/2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left 1 C) (Real.one_le_rpow hx1 (by linarith))
  have hcard (j:ℕ) (hj : 0<j) (hjX : (j:ℝ)≤x) : (j.divisors.card:ℝ) ≤ D := by
    apply (hdiv j hj.ne').trans
    dsimp only [D]
    gcongr
    exact le_max_right _ _
  have hR4 : (R:ℝ)^4 ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ (x^(1/30:ℝ))^4 := by gcongr
      _ ≤ _ := by rw [← Real.rpow_mul_natCast xp.le];apply Real.rpow_le_rpow_of_exponent_le hx1;norm_num
  change 4 ≤ x^(1/2-1/30:ℝ) at hlarge
  have hRs : 4*(R:ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ x^(1/2-1/30:ℝ)*x^(1/30:ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add xp];norm_num
  change ‖∑ n ∈ Icc 1 (2*X), ((ρ n:ℂ)*(unitM d n-model R n))*E ((n:ℝ)*((a:ℝ)/q+β))‖ ≤ (30*c^2)*M*x^(1+ε)/((q:ℝ)*(1+x*|β|))
  simp only [mul_assoc (ρ _ : ℂ)]
  have he := wide_bound (R:=R) (α:=(a:ℝ)/q+β) (β:=β) (M:=M) ρ hX hd hq hqs hRs hR4 hac rfl hβ hD
    (fun j hj => (tot_ratio j (mem_Icc.mp hj).1).trans (hcard j (mem_Icc.mp hj).1
      ((show (j:ℝ) ≤ R by exact_mod_cast (mem_Icc.mp hj).2).trans hrX)))
    (hcard d hd (by dsimp [x];exact_mod_cast hdX)) le_rfl
  have hh : 30*M*D^2*x = (30*c^2)*M*x^(1+ε) := by
    dsimp [D];rw [mul_pow,← Real.rpow_mul_natCast xp.le,Real.rpow_add xp,Real.rpow_one]
    norm_num
    ring
  exact he.trans_eq (congrArg (fun z : ℝ => z / ((q:ℝ)*(1+x*|β|))) hh)

end Conjectures.Goldbach
