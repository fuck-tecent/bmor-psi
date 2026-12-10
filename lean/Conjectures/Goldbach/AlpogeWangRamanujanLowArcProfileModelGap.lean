import Mathlib

open Finset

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


private theorem shell (q r N : ℕ) (a : ℤ) (β : ℝ) (hq : 0<q) (hr : 0<r)
    (hβ : |β|≤1/(2*(q:ℝ)*r)) :
    ∑ b ∈ (range r).filter (fun (b:ℕ) => ¬ ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q),
      ‖∑ n ∈ Icc 1 N, ph ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))‖ ≤
    12*(r:ℝ)*((q:ℝ)+1+Real.log r) := by
  let x (b : ℕ) : ℝ := a/q + b/(r:ℝ) + β
  let t : ℝ := (r:ℝ) * (a/q+β)
  let k (b : ℕ) : ℤ := round t + ↑b - (r:ℤ) * round (x b)
  let δ (b : ℕ) : ℝ := x b - round (x b)
  let S : Finset ℕ := (range r).filter (fun (b : ℕ) => ¬ ((q*r : ℕ) : ℤ) ∣ a*(r : ℤ)+(b : ℤ)*(q : ℤ))
  let W (j : ℕ) : ℝ := if j=0 then (q:ℝ)*r else r/(j:ℝ)
  let f (b : ℕ) : Bool × ℕ := (decide (k b < 0), (k b).natAbs)
  have qr : 0 < (q:ℝ) := by exact_mod_cast hq
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have rr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have err (b : ℕ) : |(r:ℝ)*δ b - (k b:ℝ)| ≤ 1/2 := by
    have e : (r:ℝ)*δ b - (k b:ℝ) = t - round t := by
      dsimp [δ,k,x,t]
      push_cast
      field_simp
      ring
    rw [e]
    exact abs_sub_round t
  have ka (b : ℕ) : |(k b:ℝ)| ≤ (r:ℝ)*|δ b| + 1/2 := by
    have h := abs_add_le ((r:ℝ)*δ b) (-((r:ℝ)*δ b - (k b:ℝ)))
    rw [show (r:ℝ)*δ b + -((r:ℝ)*δ b - (k b:ℝ)) = (k b:ℝ) by ring,
      abs_neg, abs_mul, abs_of_pos rr] at h
    linarith [err b]
  have km (b : ℕ) : (k b).natAbs ≤ r := by
    have h := ka b
    have hd : |δ b| ≤ 1/2 := abs_sub_round _
    have : ((k b).natAbs:ℝ) ≤ r := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      nlinarith [mul_le_mul_of_nonneg_left hd rr.le]
    exact_mod_cast this
  have gap (b : ℕ) (hb : b ∈ S) : 1 ≤ 2*(q:ℝ)*r*|δ b| := by
    let m : ℤ := a*(r:ℤ) + b*(q:ℤ) - (↑(q*r):ℤ)*round (x b)
    have hm : m ≠ 0 := by
      intro h
      apply (mem_filter.mp hb).2
      exact ⟨round (x b), sub_eq_zero.mp h⟩
    have hm1 : (1:ℝ) ≤ |(m:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |m| by rcases abs_cases m with h|h <;> omega)
    have em : (m:ℝ) = (q:ℝ)*r*δ b - (q:ℝ)*r*β := by
      dsimp [m,δ,x]
      push_cast
      field_simp
      ring
    have h := abs_sub (q*(r:ℝ)*δ b) (q*(r:ℝ)*β)
    rw [em] at hm1
    simp only [abs_mul,abs_of_pos qr,abs_of_pos rr] at h
    have hβ' := (le_div_iff₀ (by positivity : 0 < 2*(q:ℝ)*r)).mp hβ
    nlinarith only [hm1,h,hβ']
  have bound (b : ℕ) (hb : b ∈ S) :
      ‖∑ n ∈ Icc 1 N, ph ((n:ℝ)*x b)‖ ≤ W (k b).natAbs := by
    have hgap := gap b hb
    have hp : 0 < |δ b| := by
      by_contra! hf
      have hz := le_antisymm hf (abs_nonneg _)
      rw [hz,mul_zero] at hgap
      norm_num at hgap
    apply (geo (x b) N hp).trans
    change 1/(2*|δ b|) ≤ _
    by_cases h : (k b).natAbs=0
    · simp only [W,h,ite_true]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hgap]
    · simp only [W,h,ite_false]
      rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast Nat.pos_of_ne_zero h)]
      have hj : (1:ℝ) ≤ ((k b).natAbs:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hka := ka b
      rw [← Int.cast_abs,← Nat.cast_natAbs] at hka
      linarith
  have inj : Set.InjOn f (↑S : Set ℕ) := by
    intro b hb c hc h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change decide (k b < 0) = decide (k c < 0) at h₁
    change (k b).natAbs = (k c).natAbs at h₂
    have he : k b = k c := by
      have hs : k b < 0 ↔ k c < 0 := by simpa using h₁
      omega
    have hmod := congrArg (fun z : ℤ => z % (r:ℤ)) (show (b:ℤ) - r * round (x b) = (c:ℤ) - r * round (x c) by
      dsimp [k] at he
      linarith only [he])
    have hb' := mem_range.mp (mem_filter.mp hb).1
    have hc' := mem_range.mp (mem_filter.mp hc).1
    simp [Int.sub_emod, Int.emod_eq_of_lt (show 0 ≤ (b:ℤ) by positivity) (show (b:ℤ) < (r:ℤ) by exact_mod_cast hb'),
      Int.emod_eq_of_lt (show 0 ≤ (c:ℤ) by positivity) (show (c:ℤ) < (r:ℤ) by exact_mod_cast hc')] at hmod
    omega
  have boundS : (∑ b ∈ S, ‖∑ n ∈ Icc 1 N, ph ((n:ℝ)*x b)‖) ≤
      ∑ j ∈ ((univ : Finset Bool) ×ˢ range (r+1)), W j.2 := by
    apply Finset.sum_le_sum_of_injOn f
    · exact inj
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le (km i))⟩
    · exact bound
    · intros
      dsimp [W]
      split <;> positivity
  have hsum : ∑ j ∈ range (r+1), W j = (q:ℝ)*r + r*(harmonic r:ℝ) := by
    rw [sum_range_succ']
    simp only [W, Nat.add_one_ne_zero, ite_false, ite_true]
    rw [add_comm]
    congr 1
    simp [harmonic, div_eq_mul_inv, Finset.mul_sum]
  have hl := harmonic_le_one_add_log r
  have hl0 : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg rr1
  apply boundS.trans
  rw [Finset.sum_product]
  simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hl rr.le, mul_nonneg rr.le hl0, mul_nonneg rr.le qr.le]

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

private theorem coeff_eq_sum (q n : ℕ) (hq : 0 < q) :
    coeff q n = ∑ b ∈ (range q).filter (fun b => b.Coprime q), E ((b:ℝ)*n/q) := by
  classical
  have hh (b : ℕ) : (if b.Coprime q then E ((b:ℝ)*n/q) else 0) =
      ∑ d ∈ q.divisors, (if d ∣ b then (ArithmeticFunction.moebius d:ℂ)*E ((b:ℝ)*n/q) else 0) := by
    rw [← sum_filter, ← sum_mul, sum_moebius_indicator b q hq]
    split_ifs <;> simp
  rw [sum_filter]
  simp_rw [hh]
  rw [sum_comm]
  have hd (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ b ∈ range q, if d ∣ b then (ArithmeticFunction.moebius d:ℂ)*E ((b:ℝ)*n/q) else 0) =
      (if q/d ∣ n then ((q/d:ℕ):ℂ)*(ArithmeticFunction.moebius d:ℂ) else 0) := by
    rw [←sum_filter,←mul_sum]
    have H := subgrid (n:ℤ) q d hq hd
    simp only [Int.cast_natCast,Int.natAbs_natCast] at H
    rw [H]
    split_ifs <;> ring
  rw [sum_congr rfl hd]
  let D (d : ℕ) : ℂ := if d ∣ n then (d:ℂ)*(ArithmeticFunction.moebius (q/d):ℂ) else 0
  have flip : (∑ d ∈ q.divisors, D (q/d)) =
      ∑ d ∈ q.divisors, if q/d ∣ n then ((q/d:ℕ):ℂ)*(ArithmeticFunction.moebius d:ℂ) else 0 := by
    refine sum_congr rfl fun d hd => ?_
    simp only [D,Nat.div_div_self (Nat.mem_divisors.mp hd).1 hq.ne']
  rw [← flip,Nat.sum_div_divisors]
  change ∑ d ∈ (q.gcd n).divisors, _ = _
  have F : (q.gcd n).divisors = q.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',(Nat.gcd_pos_of_pos_left n hq).ne']
  rw [F,sum_filter]

private theorem coeff_bound (q b : ℕ) (hq : 0<q) : ‖coeff q b‖≤q.totient := by
  rw [coeff_eq_sum q b hq]
  apply (norm_sum_le _ _).trans
  simp only [E,Complex.norm_exp_ofReal_mul_I,sum_const,nsmul_eq_mul,mul_one]
  have h := (Nat.totient_eq_card_coprime q).symm
  simp_rw [Nat.coprime_comm (n := q)] at h
  exact_mod_cast h.le

-- Squarefree totient budget from Conjectures.Goldbach.WindowThinBasis.
namespace GoldbachShortWindow

/-! ### Subsection 5.2: Elementary Euler-product bounds on squarefree sums -/

theorem sum_telescoping_inv_mul_pred (Q : ℕ) :
    (∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 := by
  induction Q with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hm1 : m = 1
      · subst hm1; norm_num
      · have hm2 : 2 ≤ m := by omega
        have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        have hexact : ∀ N : ℕ, 1 ≤ N →
            (∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) = 1 - 1 / (N : ℝ) := by
          intro N
          induction N with
          | zero => intro h; omega
          | succ r ihr =>
            intro hr
            by_cases hr0 : r = 0
            · subst hr0; simp
            · have hr1 : 1 ≤ r := by omega
              have hs : Finset.Icc 2 (r + 1) = insert (r + 1) (Finset.Icc 2 r) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hn : r + 1 ∉ Finset.Icc 2 r := by simp
              rw [hs, Finset.sum_insert hn, ihr hr1]
              have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
              have hr1R : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast
              field_simp [hrR]
              ring
        rw [hexact (m + 1) (by omega)]
        have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

theorem sqfree_mult_sum_le_exp (Q : ℕ) (_hQ : 1 ≤ Q)
    (c : ℕ → ℝ) (hc0 : ∀ p, 0 ≤ c p) :
    (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) ≤
      Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0,
      by simp⟩
  have hf_eq : (∑ d ∈ Finset.Icc 1 Q, if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0) =
      ∑ d ∈ Finset.Icc 1 Q, f d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
    simp [f, hd0]
  rw [hf_eq]
  have hf_nonneg (d : ℕ) : 0 ≤ f d := by
    dsimp [f]
    split_ifs with h0 hs
    · exact le_rfl
    · exact Finset.prod_nonneg fun p _ => hc0 p
    · exact le_rfl
  have hf_mult : ArithmeticFunction.IsMultiplicative f := by
    refine ⟨by simp [f], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [f]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [f]
    have hsf : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    have hdisj : Disjoint a.primeFactors b.primeFactors := hab.disjoint_primeFactors
    simp only [f, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsf.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
    · simp [hsf, h1, h2]
  let A : ArithmeticFunction ℝ := f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hf_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, f d := ArithmeticFunction.coe_mul_zeta_apply
  let M := Q.factorial
  have hM : 0 < M := Nat.factorial_pos Q
  have hsub : Finset.Icc 1 Q ⊆ M.divisors := fun i hi => Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hi).1 (mem_Icc.mp hi).2,hM.ne'⟩
  have hprod := hA_mult.multiplicative_factorization A hM.ne'
  rw [hA_eq] at hprod
  have hApow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : A (p ^ k) = 1 + c p := by
    rw [hA_eq, Nat.sum_divisors_prime_pow hp]
    have hsplit : ∑ i ∈ Finset.range (k + 1), f (p ^ i) = f (p ^ 0) + f (p ^ 1) := by
      have h2 : ({0, 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
        omega
      symm
      rw [show f (p ^ 0) + f (p ^ 1) = ∑ i ∈ ({0, 1} : Finset ℕ), f (p ^ i) by simp]
      refine Finset.sum_subset h2 fun i hi hnot => ?_
      have hi2 : 2 ≤ i := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      have hns : ¬ Squarefree (p ^ i) := by
        intro hsf
        have hsq : p * p ∣ p ^ i := by
          rw [← pow_two]
          exact pow_dvd_pow p hi2
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hsq))
      simp [f, hns]
    rw [hsplit]
    have hf0 : f (p ^ 0) = 1 := by simp [f]
    have hf1 : f (p ^ 1) = c p := by
      simp [f, hp.ne_zero, hp.squarefree, hp.primeFactors]
    rw [hf0, hf1]
  have hsupp_sub : M.factorization.support ⊆ (Finset.Icc 1 Q).filter Nat.Prime := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hdvd : p ∣ Q.factorial := Nat.dvd_of_mem_primeFactors (M.support_factorization ▸ hp)
    have hle : p ≤ Q := (hprime.dvd_factorial).mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.pos, hle⟩, hprime⟩
  calc
    (∑ d ∈ Finset.Icc 1 Q, f d) ≤ ∑ d ∈ M.divisors, f d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hf_nonneg d
    _ = ∏ p ∈ M.factorization.support, A (p ^ M.factorization p) := by
      rw [hprod, Finsupp.prod]
    _ = ∏ p ∈ M.factorization.support, (1 + c p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors (M.support_factorization ▸ hp)
      have hk : 1 ≤ M.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      exact hApow p (M.factorization p) hprime hk
    _ ≤ ∏ p ∈ M.factorization.support, Real.exp (c p) := by
      refine Finset.prod_le_prod₀ (fun p _ => by linarith [hc0 p]) fun p _ => ?_
      linarith [Real.add_one_le_exp (c p)]
    _ = Real.exp (∑ p ∈ M.factorization.support, c p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) :=
      Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsupp_sub fun p _ _ => hc0 p)

theorem sqfree_totient_eq_prod {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h1 := Nat.totient_eq_prod_factorization hq.ne'
  have h2 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [h1, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hfac1 : q.factorization p = 1 := by
      have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
      have hle1 : q.factorization p ≤ 1 := by
        by_contra hgt
        have h2dvd : p * p ∣ q := by
          rw [← pow_two]
          exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans
            (Nat.ordProj_dvd q p)
        exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
      omega
    rw [hfac1]
    simp
  rw [h2, Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.cast_sub hprime.pos, Nat.cast_one]

theorem sqfree_div_totient_eq_sum {q : ℕ} (hq : 0 < q) (hsf : Squarefree q) :
    (q : ℝ) / (q.totient : ℝ) =
      ∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0 := by
  let g : ArithmeticFunction ℝ :=
    ⟨fun d => if d = 0 then 0 else if Squarefree d then 1 / (d.totient : ℝ) else 0, by simp⟩
  have hg_mult : ArithmeticFunction.IsMultiplicative g := by
    refine ⟨by simp [g], fun {a b} hab => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [g]
    have hsfm : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    simp only [g, ArithmeticFunction.coe_mk, mul_ne_zero ha hb, ha, hb, ite_false]
    by_cases h1 : Squarefree a <;> by_cases h2 : Squarefree b
    · rw [ite_eq_left (hsfm.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.totient_mul hab, Nat.cast_mul]
      ring
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
    · simp [hsfm, h1, h2]
  let A : ArithmeticFunction ℝ := g * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hA_mult : ArithmeticFunction.IsMultiplicative A :=
    hg_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hA_eq (m : ℕ) : A m = ∑ d ∈ m.divisors, g d := ArithmeticFunction.coe_mul_zeta_apply
  have hprod := hA_mult.multiplicative_factorization A hq.ne'
  rw [hA_eq] at hprod
  have hrhs : (∑ d ∈ q.divisors, if Squarefree d then 1 / (d.totient : ℝ) else 0) =
      ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [g, hd0]
  rw [hrhs, hprod, Finsupp.prod, Nat.support_factorization]
  have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    rw [Nat.cast_prod]
  rw [hqprod, sqfree_totient_eq_prod hq hsf, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hfac1 : q.factorization p = 1 := by
    have hge1 : 1 ≤ q.factorization p := hprime.dvd_iff_one_le_factorization hq.ne' |>.mp hdvd
    have hle1 : q.factorization p ≤ 1 := by
      by_contra hgt
      have h2dvd : p * p ∣ q := by
        rw [← pow_two]
        exact (pow_dvd_pow p (by omega : 2 ≤ q.factorization p)).trans (Nat.ordProj_dvd q p)
      exact hprime.ne_one (Nat.isUnit_iff.mp (hsf p h2dvd))
    omega
  rw [hfac1, pow_one, hA_eq, hprime.divisors, Finset.sum_pair hprime.ne_one.symm]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    linarith
  have hgp : g p = 1 / ((p : ℝ) - 1) := by
    simp only [g, ArithmeticFunction.coe_mk, hprime.ne_zero, ite_false, hprime.squarefree,
      ite_true, Nat.totient_prime hprime]
    rw [Nat.cast_sub hprime.pos, Nat.cast_one]
  have hg1 : g 1 = 1 := by simp [g]
  rw [hg1, hgp]
  field_simp [hp1]
  ring

theorem sum_sqfree_q_div_totient_le (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤ 3 * (Q : ℝ) := by
  let g : ℕ → ℝ := fun d => if Squarefree d then 1 / (d.totient : ℝ) else 0
  have hg0 (d : ℕ) : 0 ≤ g d := by dsimp [g]; split_ifs <;> positivity
  have hstep1 : (∑ q ∈ Finset.Icc 1 Q,
      if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0) ≤
      ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq0 := (Finset.mem_Icc.mp hq).1
    by_cases hsf : Squarefree q
    · rw [ite_eq_left hsf, sqfree_div_totient_eq_sum hq0 hsf]
    · rw [ite_eq_right hsf]
      exact Finset.sum_nonneg fun d _ => hg0 d
  have hswap : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
      ∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d := by
    have hrew : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, g d) =
        ∑ q ∈ Finset.Icc 1 Q, ∑ v ∈ q.divisorsAntidiagonal, g v.1 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.sum_divisorsAntidiagonal (fun d _ => g d)]
    rw [hrew]
    let S := Finset.Icc 1 Q
    have hf (q : ℕ) (hq : q ∈ S) :
        q.divisorsAntidiagonal = (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q) := by
      obtain ⟨hq0, hqQ⟩ := Finset.mem_Icc.mp hq
      ext ab
      constructor
      · intro hab
        have hm (a : ℕ) (ha : a ∈ q.divisors) : a ∈ S :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
            (Nat.le_of_dvd hq0 (Nat.dvd_of_mem_divisors ha)).trans hqQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hm _ (Nat.fst_mem_divisors_of_mem_antidiagonal hab),
            hm _ (Nat.snd_mem_divisors_of_mem_antidiagonal hab)⟩,
          (Nat.mem_divisorsAntidiagonal.mp hab).1⟩
      · intro hh
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hh).2, by omega⟩
    calc
      (∑ q ∈ S, ∑ v ∈ q.divisorsAntidiagonal, g v.1)
          = ∑ q ∈ S, ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 = q), g v.1 :=
        Finset.sum_congr rfl fun q hq => by rw [hf q hq]
      _ = ∑ v ∈ (S ×ˢ S).filter (fun ab : ℕ × ℕ => ab.1 * ab.2 ∈ S), g v.1 :=
        Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = ∑ d ∈ S, ∑ k ∈ S.filter (fun k => d * k ∈ S), g d := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
      _ = ∑ d ∈ S, ((Q / d : ℕ) : ℝ) * g d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 := (Finset.mem_Icc.mp hd).1
        have hkd : S.filter (fun k => d * k ∈ S) = Finset.Icc 1 (Q / d) := by
          ext k
          simp only [S, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hk, _⟩, _, hdk⟩
            exact ⟨hk, (Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hdk)⟩
          · rintro ⟨hk, hkx⟩
            exact ⟨⟨hk, hkx.trans (Nat.div_le_self _ _)⟩, Nat.mul_pos hd0 hk,
              by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hkx⟩
        rw [hkd, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  let c : ℕ → ℝ := fun p => if 2 ≤ p then 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 0
  have hc0 (p : ℕ) : 0 ≤ c p := by
    dsimp [c]
    split_ifs with h
    · have hp : (2 : ℝ) ≤ p := by exact_mod_cast h
      have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      exact div_nonneg zero_le_one this.le
    · exact le_rfl
  have hEuler := sqfree_mult_sum_le_exp Q hQ c hc0
  have hterm_eq (d : ℕ) (hd : d ∈ Finset.Icc 1 Q) :
      g d / (d : ℝ) = if Squarefree d then ∏ p ∈ d.primeFactors, c p else 0 := by
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    dsimp only [g]
    by_cases hsf : Squarefree d
    · rw [ite_eq_left hsf, ite_eq_left hsf]
      have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
        rw [Nat.cast_prod]
      have htot := sqfree_totient_eq_prod hd0 hsf
      rw [div_div, mul_comm (d.totient : ℝ) (d : ℝ), hdprod, htot, ← Finset.prod_mul_distrib,
        one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hprime := Nat.prime_of_mem_primeFactors hp
      simp [c, hprime.two_le, one_div]
    · simp [hsf]
  have hQsum : (∑ d ∈ Finset.Icc 1 Q, ((Q / d : ℕ) : ℝ) * g d) ≤
      (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdiv : ((Q / d : ℕ) : ℝ) ≤ (Q : ℝ) / (d : ℝ) :=
      (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self Q d)
    calc
      ((Q / d : ℕ) : ℝ) * g d ≤ ((Q : ℝ) / (d : ℝ)) * g d :=
        mul_le_mul_of_nonneg_right hdiv (hg0 d)
      _ = (Q : ℝ) * (g d / (d : ℝ)) := by ring
  have hsum_c : (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) ≤ 1 := by
    have hsub : (Finset.Icc 1 Q).filter Nat.Prime ⊆ Finset.Icc 2 Q := by
      intro p hp
      obtain ⟨h1, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Icc.mp h1).2⟩
    calc
      (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p)
          ≤ ∑ p ∈ Finset.Icc 2 Q, c p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hc0 p
      _ = ∑ k ∈ Finset.Icc 2 Q, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [c, (Finset.mem_Icc.mp hk).1]
      _ ≤ 1 := sum_telescoping_inv_mul_pred Q
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    (∑ q ∈ Finset.Icc 1 Q, if Squarefree q then (q : ℝ) / (q.totient : ℝ) else 0)
        ≤ (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, g d / (d : ℝ) := (hstep1.trans_eq hswap).trans hQsum
    _ ≤ (Q : ℝ) * Real.exp (∑ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, c p) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q)
      rw [Finset.sum_congr rfl hterm_eq]
      exact hEuler
    _ ≤ (Q : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_c) (Nat.cast_nonneg Q)
    _ ≤ (Q : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg Q)
    _ = 3 * (Q : ℝ) := by ring

end GoldbachShortWindow

private abbrev allowed (q r : ℕ) (a : ℤ) := (range r).filter
  (fun (b:ℕ) => ¬ ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q)

private noncomputable def K (r b q : ℕ) : ℂ :=
  (if b.Coprime r then (ArithmeticFunction.moebius r:ℂ)/r.totient else 0) -
  (if r=q then coeff q b/q.totient else 0)

private lemma kzero (q r b : ℕ) (a : ℤ) (hq : 0<q) (hr : 0<r)
    (ha : a.natAbs.Coprime q) (h : ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q) : K r b q=0 := by
  obtain ⟨z,hz⟩ := h
  push_cast at hz
  have hqd : (q:ℤ) ∣ a*(r:ℤ) := ⟨(r:ℤ)*z-b, by linarith only [hz]⟩
  have hrd : (r:ℤ) ∣ (b:ℤ)*q := ⟨(q:ℤ)*z-a, by linarith only [hz]⟩
  have hqr : q ∣ r := by
    have H := Int.natAbs_dvd_natAbs.mpr hqd
    simp only [Int.natAbs_natCast,Int.natAbs_mul] at H
    exact ha.symm.dvd_of_dvd_mul_left H
  by_cases he : r=q
  · subst r
    have hab : a+(b:ℤ)=(q:ℤ)*z := by
      apply mul_right_cancel₀ (show (q:ℤ)≠0 by exact_mod_cast hq.ne')
      linarith only [hz]
    have hb : b.Coprime q := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      let d := b.gcd q
      have hdb : (d:ℤ) ∣ b := by exact_mod_cast Nat.gcd_dvd_left b q
      have hdq : (d:ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_right b q
      have hda : (d:ℤ) ∣ a := by
        rw [show a=(q:ℤ)*z-b by linarith only [hab]]
        exact dvd_sub (dvd_mul_of_dvd_left hdq _) hdb
      have hd := Int.natAbs_dvd_natAbs.mpr hda
      simp only [Int.natAbs_natCast] at hd
      exact Nat.dvd_one.mp (show d ∣ 1 from ha.gcd_eq_one ▸ Nat.dvd_gcd hd (Nat.gcd_dvd_right b q))
    have cc : coeff q b = (ArithmeticFunction.moebius q:ℂ) := by simp [coeff,hb.symm.gcd_eq_one]
    unfold K
    rw [ite_eq_left hb,ite_eq_left rfl,cc,sub_self]
  · have hbc : ¬ b.Coprime r := by
      intro hb
      have H := Int.natAbs_dvd_natAbs.mpr hrd
      simp only [Int.natAbs_natCast,Int.natAbs_mul] at H
      exact he (Nat.dvd_antisymm (hb.symm.dvd_of_dvd_mul_left H) hqr)
    simp [K,hbc,he]

private noncomputable def weight (r q : ℕ) : ℝ :=
  (if Squarefree r then 1/(r.totient:ℝ) else 0) + if r=q then 1 else 0

private lemma kbound (r b q : ℕ) (hq : 0<q) : ‖K r b q‖ ≤ weight r q := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · by_cases hc : b.Coprime r <;> by_cases hs : Squarefree r
    · rw [ite_eq_left hc,ite_eq_left hs,norm_div,Complex.norm_natCast]
      simp [ArithmeticFunction.moebius_apply_of_squarefree hs,norm_pow]
    · rw [ite_eq_left hc,ite_eq_right hs,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
      simp
    · simp [hc,hs]
    · simp [hc,hs]
  · by_cases he : r=q
    · simp only [he,ite_true,norm_div,Complex.norm_natCast]
      exact (div_le_one (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr (coeff_bound q b hq)
    · simp [he]

-- Finite Abel summation from Conjectures.Goldbach.WindowPowerException.
private theorem prefix_variation_bound (n : ℕ) (f : ℕ → ℝ) (z : ℕ → ℂ)
    (U : ℝ) (_hU : 0≤U) (pre : ∀ j≤n, ‖∑ i ∈ range j, z i‖≤U) :
    ‖∑ i ∈ range n, (f i:ℂ)*z i‖ ≤
      (|f (n-1)|+∑ i ∈ range (n-1), |f (i+1)-f i|)*U := by
  have parts := sum_range_by_parts (fun i => (f i:ℂ)) z n
  simp only [smul_eq_mul,←Complex.ofReal_sub] at parts
  rw [parts]
  apply (norm_sub_le _ _).trans
  rw [add_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply add_le_add (mul_le_mul_of_nonneg_left (pre _ le_rfl) (abs_nonneg _))
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pre _ (by have := mem_range.mp hi; omega)) (abs_nonneg _)

private lemma abel (N : ℕ) (ρ : ℕ→ℝ) (z : ℕ→ℂ) (U : ℝ) (hU : 0≤U)
    (H : ∀ M, ‖∑ n ∈ Icc 1 M, z n‖ ≤ U) :
    ‖∑ n ∈ Icc 1 N, (ρ n:ℂ)*z n‖ ≤ (|ρ N|+∑ n ∈ Ico 1 N, |ρ (n+1)-ρ n|)*U := by
  rcases N with _|N
  · simpa using mul_nonneg (abs_nonneg (ρ 0)) hU
  have aux (M : ℕ) (f : ℕ→ℂ) : ∑ n ∈ Icc 1 M, f n = ∑ i ∈ range M, f (1+i) := by
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  have hp (j : ℕ) (_ : j≤N+1) : ‖∑ i ∈ range j,z (1+i)‖≤U := by rw [←aux];exact H j
  have h := prefix_variation_bound (N+1) (fun i=>ρ (1+i)) (fun i=>z (1+i)) U hU hp
  rw [aux,sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_cancel,Nat.add_comm 1 N,Nat.add_assoc] using h

private lemma combineK (R q n : ℕ) (hR : q ∈ Icc 1 R) (hq : 0<q) :
    (∑ r ∈ Icc 1 R,(ArithmeticFunction.moebius r:ℂ)*coeff r n/(r.totient:ℂ)) -
      (if n.Coprime q then (q:ℂ)/q.totient else 0) =
    ∑ r ∈ Icc 1 R, ∑ b ∈ range r, K r b q*E ((b:ℝ)*n/r) := by
  have h := unit_fourier q (n:ℤ) hq
  simp only [Int.natAbs_natCast,Int.cast_natCast] at h
  rw [h]
  simp only [K,sub_mul,sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    rw [coeff_eq_sum r n (mem_Icc.mp hr).1]
    simp_rw [ite_mul,zero_mul]
    rw [←sum_filter,←mul_sum]
    ring
  · simp_rw [ite_mul,zero_mul]
    rw [show (∑ x ∈ Icc 1 R, ∑ b ∈ range x,
        if x=q then coeff q b/(q.totient:ℂ)*E ((b:ℝ)*n/x) else 0) =
        ∑ b ∈ range q, coeff q b/(q.totient:ℂ)*E ((b:ℝ)*n/q) from by
          rw [sum_eq_single q]
          · simp
          · intro i _ hne
            simp [hne]
          · simp [hR]]
    rw [sum_div]
    apply sum_congr rfl
    intros
    ring

private lemma bound_row (q r R M : ℕ) (a : ℤ) (β : ℝ) (hq : 0<q) (hr' : 0<r) (hrR' : r≤R) (ha : a.natAbs.Coprime q) (hβ : |β| ≤ 1/(2*(q:ℝ)*R)) : ‖∑ n ∈ Icc 1 M,∑ b ∈ range r,K r b q*E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))‖ ≤
        weight r q*(12*(r:ℝ)*((q:ℝ)+1+Real.log R)) := by
      have hb := hβ.trans (by gcongr : 1/(2*(q:ℝ)*R) ≤ 1/(2*(q:ℝ)*r))
      have hsh := shell q r M a β hq hr' hb
      rw [sum_comm]
      simp_rw [←mul_sum]
      rw [← Finset.sum_filter_of_ne (p := fun (b:ℕ) => ¬ ((q*r:ℕ):ℤ) ∣ a*(r:ℤ)+(b:ℤ)*q)
        (fun b _ hn hd => hn (by rw [kzero q r b a hq hr' ha hd,zero_mul]))]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ b ∈ allowed q r a, weight r q*‖∑ n ∈ Icc 1 M,E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))‖ := by
          refine sum_le_sum fun b _ => ?_
          rw [norm_mul]
          gcongr
          exact kbound r b q hq
        _ ≤ _ := by
          rw [←mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by dsimp [weight]; split_ifs <;> positivity)
          apply hsh.trans
          gcongr

private theorem combined_budget (R q : ℕ) (hq : 0<q) (hqR : q≤R) :
    (∑ r ∈ Icc 1 R,weight r q*(12*(r:ℝ)*((q:ℝ)+1+Real.log R))) ≤
      96*(q:ℝ)*R*(1+Real.log (2*(R:ℝ)))^3 := by
  have hrR : 0<R := lt_of_lt_of_le hq hqR
  let L := 1+Real.log (2*(R:ℝ))
  let U := 96*(q:ℝ)*R*L^3
  let A := Icc 1 R
  have qR : q∈A := mem_Icc.mpr ⟨hq,hqR⟩
  have lR : 0≤Real.log (R:ℝ) := Real.log_nonneg (by exact_mod_cast hrR)
  have l₁ : 1≤L := by
    have hr1 : 1≤(R:ℝ) := by exact_mod_cast hrR
    dsimp [L]
    linarith only [Real.log_nonneg (show 1≤2*(R:ℝ) by linarith only [hr1])]
  have W : ∑ r ∈ A, weight r q*r ≤ 4*(R:ℝ) := by
    have hx (r : ℕ) : weight r q * r =
        (if Squarefree r then (r:ℝ)/r.totient else 0) + (if r=q then (r:ℝ) else 0) := by
      dsimp [weight]
      split_ifs <;> ring
    simp_rw [hx]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left qR]
    have t := GoldbachShortWindow.sum_sqfree_q_div_totient_le R hrR
    have qr : (q:ℝ)≤R := by exact_mod_cast hqR
    linarith only [t,qr]
  have factor (r : ℕ) : weight r q*(12*(r:ℝ)*((q:ℝ)+1+Real.log R)) =
      (weight r q*r)*(12*((q:ℝ)+1+Real.log R)) := by ring
  simp_rw [factor]
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right W (by positivity)).trans
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hlg : Real.log R≤L-1 := by
    dsimp [L];rw [add_sub_cancel_left];apply Real.log_le_log (by positivity);linarith only [show (0:ℝ)≤R by positivity]
  have hf : (q:ℝ)+1+Real.log R≤2*q*L := by nlinarith only [hq1,l₁,hlg,mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr l₁)]
  have hL3 : L≤L^3 := by nlinarith only [l₁,sq_nonneg (L-1),mul_nonneg (sub_nonneg.mpr l₁) (sq_nonneg L)]
  change _ ≤ U
  dsimp only [U]
  nlinarith only [mul_le_mul_of_nonneg_left hf (show 0≤48*(R:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hL3 (show 0≤96*(q:ℝ)*R by positivity)]

namespace Conjectures.Goldbach

theorem AlpogeWangRamanujanLowArcProfileModelGap :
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
    ∃ C : ℝ, 0 < C ∧
      ∀ (R q N : ℕ) (a : ℤ) (β : ℝ) (ρ : ℕ → ℝ),
        0 < q → q ≤ R → a.natAbs.Coprime q →
        |β| ≤ 1/(2*(q : ℝ)*(R : ℝ)) →
        ‖∑ n ∈ Finset.Icc 1 N, (ρ n : ℂ)*(g R n-u q n) *
          e ((n : ℝ)*((a : ℝ)/(q : ℝ)+β))‖ ≤
          C*(|ρ N| + ∑ n ∈ Finset.Ico 1 N, |ρ (n+1)-ρ n|) *
            (q : ℝ)*(R : ℝ)*(1+Real.log (2*(R : ℝ)))^3 := by
  classical
  intro e c g u
  refine ⟨96,by norm_num,?_⟩
  intro R q N a β ρ hq hqR ha hβ
  have hrR : 0<R := lt_of_lt_of_le hq hqR
  let L := 1+Real.log (2*(R:ℝ))
  let U := 96*(q:ℝ)*R*L^3
  let A := Icc 1 R
  have qR : q∈A := mem_Icc.mpr ⟨hq,hqR⟩
  have lR : 0≤Real.log (R:ℝ) := Real.log_nonneg (by exact_mod_cast hrR)
  have l₁ : 1≤L := by
    have hr1 : 1≤(R:ℝ) := by exact_mod_cast hrR
    dsimp [L]
    linarith only [Real.log_nonneg (show 1≤2*(R:ℝ) by linarith only [hr1])]
  have Upos : 0≤U := by dsimp [U];positivity
  let θ := (a:ℝ)/q+β
  let z (n : ℕ) := (g R n-u q n)*E ((n:ℝ)*θ)
  have H (M : ℕ) : ‖∑ n ∈ Icc 1 M,z n‖≤U := by
    let F (r b n : ℕ) := E ((n:ℝ)*((a:ℝ)/q+(b:ℝ)/r+β))
    have combine (n : ℕ) : z n = ∑ r ∈ A,∑ b ∈ range r,K r b q*F r b n := by
      change (_ - _)*E _=_
      have hK : g R n-u q n = _ := combineK R q n qR hq
      rw [hK,sum_mul]
      apply sum_congr rfl
      intro r _
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      rw [mul_assoc,← E_add]
      congr 2
      dsimp [F,θ]
      ring
    simp_rw [combine]
    rw [sum_comm]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (s:=A) (fun r hr => bound_row q r R M a β hq (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 ha hβ)).trans
    exact combined_budget R q hq hqR
  have hw := abel N ρ z U Upos H
  change ‖∑ n ∈ Icc 1 N, (ρ n:ℂ)*(g R n-u q n)*E ((n:ℝ)*θ)‖ ≤ _
  simp_rw [mul_assoc (ρ _:ℂ)]
  apply hw.trans_eq
  dsimp only [U,L]
  ring

end Conjectures.Goldbach
