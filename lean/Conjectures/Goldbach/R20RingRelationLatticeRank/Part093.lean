import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part000
import Conjectures.Goldbach.RhSchoenfeldPsi
import Mathlib
import Statements

section
namespace PrimeRelations.SignedBridge.Minor

open Finset Real
open private Sec12.eAdd Sec12.eAdd_add Sec12.norm_eAdd Sec12.norm_eAdd_sub_one_eq
  Sec12.sinSqWeight Sec12.sinSqWeight_self Sec12.parseval_trig_sum Sec12.V_N
  Sec5P1.norm_V_N_le_half_N_5a Sec5P1.N_roots_bounds_5a Sec5P1.dirichlet_approx_5a
  Sec5P1.S_N_add_int_5a Sec5P1.S_N_5a Sec3P4b.q_le_totient_mul_log2_add_one
  Sec3A2.sec3A_gen Assemble.sec3A2Kit from Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh

def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1/2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

noncomputable def smoothSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt n * sin (π * n / N)^2 : ℝ) : ℂ) *
    Complex.exp (2 * (π : ℂ) * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))

def majorArcs (N : ℕ) : Set ℝ :=
  {α | ∃ (q : ℕ) (a : ℤ), 0 < q ∧ a.natAbs.Coprime q ∧
    (q : ℝ) ≤ (11/10) * (log N)^2 ∧
    (N : ℝ) * |α - (a : ℝ) / q| * (q.totient : ℝ) ≤ 2 * log N}

private theorem first_difference {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    (Sec12.eAdd β - 1) * Sec12.V_N N β =
      ∑ n ∈ Icc 1 N, ((Sec12.sinSqWeight N (n-1) - Sec12.sinSqWeight N n : ℝ) : ℂ) *
        Sec12.eAdd ((n : ℝ) * β) := by
  unfold Sec12.V_N
  rw [sub_mul,one_mul,Finset.mul_sum]
  have hshift : ∑ n∈ Finset.Icc 1 N,Sec12.eAdd β*((Sec12.sinSqWeight N n : ℂ)*Sec12.eAdd ((n : ℝ)*β)) =
      ∑ n∈ Finset.Icc 1 N,(Sec12.sinSqWeight N (n - 1) : ℂ)*Sec12.eAdd ((n : ℝ)*β) :=by
    have h1 : Finset.Icc 1 N=insert N (Finset.Icc 1 (N - 1)) :=by
      ext n;simp only [Finset.mem_Icc,Finset.mem_insert];omega
    have h2 : Finset.Icc 1 N=insert 1 (Finset.Icc 2 N) :=by
      ext n;simp only [Finset.mem_Icc,Finset.mem_insert];omega
    conv_lhs=>rw [h1,Finset.sum_insert (by simp;omega),Sec12.sinSqWeight_self,Complex.ofReal_zero,zero_mul,mul_zero,zero_add]
    conv_rhs=>rw [h2,Finset.sum_insert (by simp)]
    have h0 : Sec12.sinSqWeight N (1 - 1)=0 :=by simp [Sec12.sinSqWeight]
    rw [h0,Complex.ofReal_zero,zero_mul,zero_add]
    refine Finset.sum_nbij (fun n=>n+1) ?_ ?_ ?_ ?_
    · intro n hn;rw [Finset.mem_Icc] at hn ⊢;omega
    · intro n1 _ n2 _ h;dsimp only at h;omega
    · intro m hm
      rw [Finset.mem_coe,Finset.mem_Icc] at hm
      refine ⟨m - 1,Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega,by omega⟩),?_⟩
      dsimp only;omega
    · intro n _
      rw [Nat.add_sub_cancel]
      have he : Sec12.eAdd β*Sec12.eAdd ((n : ℝ)*β)=Sec12.eAdd (((n+1 : ℕ) : ℝ)*β) :=by
        rw [← Sec12.eAdd_add];congr 1;push_cast;ring
      calc Sec12.eAdd β*((Sec12.sinSqWeight N n : ℂ)*Sec12.eAdd ((n : ℝ)*β))
          = (Sec12.sinSqWeight N n : ℂ)*(Sec12.eAdd β*Sec12.eAdd ((n : ℝ)*β)) :=by ring
        _=_ :=by rw [he]
  rw [hshift,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _=>by push_cast;ring

private theorem model_decay {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : |β| ≤ 1/10) :
    |β| * ‖Sec12.V_N N β‖ ≤ 13/25 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have stepSize (n : ℕ) (hn : n ∈ Icc 1 N) :
      |Sec12.sinSqWeight N (n-1) - Sec12.sinSqWeight N n| ≤ π / N := by
    let x := π * ((n-1 : ℕ) : ℝ) / N
    let y := π * (n : ℝ) / N
    have hxy : x - y = -(π / N) := by
      dsimp [x, y]
      rw [Nat.cast_sub (mem_Icc.mp hn).1, Nat.cast_one]
      ring
    have hid : sin x ^ 2 - sin y ^ 2 = sin (x-y) * sin (x+y) := by
      rw [sin_sub, sin_add]
      nlinarith only [cos_sq_add_sin_sq x, cos_sq_add_sin_sq y,
        congrArg (fun u : ℝ => u * sin y ^ 2) (cos_sq_add_sin_sq x),
        congrArg (fun u : ℝ => u * sin x ^ 2) (cos_sq_add_sin_sq y)]
    change |sin x ^ 2 - sin y ^ 2| ≤ _
    rw [hid, abs_mul]
    calc _ ≤ |x-y| * 1 := mul_le_mul abs_sin_le_abs (abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
         _ = _ := by rw [hxy, abs_neg, abs_of_nonneg (by positivity), mul_one]
  have varBound : ‖(Sec12.eAdd β - 1) * Sec12.V_N N β‖ ≤ π := by
    rw [first_difference hN]
    refine (norm_sum_le ..).trans ((sum_le_sum (f := fun n : ℕ =>
      ‖((Sec12.sinSqWeight N (n-1) - Sec12.sinSqWeight N n : ℝ) : ℂ) * Sec12.eAdd ((n : ℝ) * β)‖)
      (g := fun _ => π / (N : ℝ)) (fun n hn => ?_)).trans_eq ?_)
    · simpa only [norm_mul, Sec12.norm_eAdd, mul_one, Complex.norm_real, Real.norm_eq_abs] using stepSize n hn
    · simp [Nat.card_Icc, nsmul_eq_mul]
      field_simp
  have phaseBound : (25/13 : ℝ) * π * |β| ≤ ‖Sec12.eAdd β - 1‖ := by
    rw [Sec12.norm_eAdd_sub_one_eq]
    let x := π * |β|
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1/3 := (mul_le_mul pi_lt_d2.le hβ (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h3 : x^3 ≤ x/9 := by
      have cub := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx1 2) hx
      nlinarith only [cub]
    have ha : |sin (π * β)| = |sin x| := by
      rcases le_or_gt 0 β with hb | hb
      · simp [x, abs_of_nonneg hb]
      · simp [x, abs_of_neg hb]
    rw [ha]
    change 25/13 * π * |β| ≤ 2 * |sin x|
    nlinarith only [sin_ge_sub_cube hx, h3, hx, le_abs_self (sin x), show π * |β| = x by rfl]
  rw [norm_mul] at varBound
  have h := (mul_le_mul_of_nonneg_right phaseBound (norm_nonneg _)).trans varBound
  apply (le_of_mul_le_mul_left (a := (25/13 : ℝ)*π) _ (by positivity))
  linarith only [h]

private theorem log_square_bound {N : ℕ} (hp : (0 : ℝ) < N)
    (hroot : 370720 ≤ sqrt (sqrt (N : ℝ))) (hlog : 0 ≤ log (N : ℝ)) :
    100 * (log N)^2 ≤ sqrt (sqrt (N : ℝ)) := by
  let z := sqrt (sqrt (sqrt (N : ℝ)))
  have hz : 600 ≤ z := Real.le_sqrt_of_sq_le (by linarith only [hroot])
  have zp : 0 < z := by linarith
  have tangent := Real.log_le_sub_one_of_pos (div_pos zp (by norm_num : (0 : ℝ) < 2^9))
  rw [Real.log_div zp.ne' (by norm_num), Real.log_pow] at tangent
  dsimp [z] at tangent
  rw [Real.log_sqrt (sqrt_nonneg _), Real.log_sqrt (sqrt_nonneg _), Real.log_sqrt hp.le] at tangent
  change log ↑N / 2 / 2 / 2 - ↑(9 : ℕ) * log 2 ≤ z / 2^9 - 1 at tangent
  have hl : log (N : ℝ) ≤ z/10 := by linarith only [tangent, hz, Real.log_two_lt_d9]
  have hsq := pow_le_pow_left₀ hlog hl 2
  have zz : z^2 = sqrt (sqrt (N : ℝ)) := Real.sq_sqrt (sqrt_nonneg _)
  nlinarith only [hsq, zz]

private theorem denominator_bound {q : ℕ} {L : ℝ} (hq : 0 < q) (hL : 51 ≤ L)
    (large : L^2 ≤ (q : ℝ)) : 2*L ≤ (q.totient : ℝ) := by
  let r := sqrt (q : ℝ)
  have lr : L ≤ r := Real.le_sqrt_of_sq_le large
  have rp : 0 < r := by linarith
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have rr : r*r = q := Real.mul_self_sqrt qp.le
  have tangent := Real.log_le_sub_one_of_pos (div_pos rp (by norm_num : (0 : ℝ) < 2^4))
  rw [Real.log_div rp.ne' (by norm_num), Real.log_pow] at tangent
  change log (sqrt (q : ℝ)) - ↑(4 : ℕ) * log 2 ≤ r / 2^4 - 1 at tangent
  rw [Real.log_sqrt qp.le] at tangent
  have hpow : (2 : ℝ)^(Nat.log 2 q) ≤ q := by exact_mod_cast Nat.pow_log_le_self 2 hq.ne'
  have h := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at h
  have hl2 : (2/3 : ℝ) ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have count := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 q) (α := ℝ))
  have k : (Nat.log 2 q : ℝ) + 1 ≤ r/2 := by
    linarith only [h, count, tangent, hL, lr, Real.log_two_lt_d9]
  have hrat := Nat.cast_le (α := ℝ) |>.mpr (Sec3P4b.q_le_totient_mul_log2_add_one hq)
  push_cast at hrat
  have bound := hrat.trans (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg q.totient))
  have two : 2*r ≤ (q.totient : ℝ) := by
    apply le_of_mul_le_mul_right (a := r) _ rp
    nlinarith only [bound, rr]
  linarith only [lr, two]

private theorem moebius_norm (q : ℕ) :
    ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  have h : |(ArithmeticFunction.moebius q : ℤ)| ≤ 1 := by
    by_cases hs : Squarefree q
    · simp [ArithmeticFunction.moebius_apply_of_squarefree hs]
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  exact_mod_cast h

private noncomputable def rationalModel (N q : ℕ) (β : ℝ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * Sec12.V_N N β

private theorem approximate (grh : DirichletGRH) {N : ℕ} (hN : 18888854245460153466880 < N)
    (α : ℝ) : ∃ (q : ℕ) (a : ℤ), 0 < q ∧ a.natAbs.Coprime q ∧
      let β := α - (a : ℝ)/q
      |β| ≤ 1/10 ∧ ‖smoothSum N α - rationalModel N q β‖ ≤
        (916/1000 : ℝ) * (sqrt (N : ℝ) * sqrt (sqrt (N : ℝ))) * log N := by
  have roots := Sec5P1.N_roots_bounds_5a (N := N) hN
  have hp : (0 : ℝ) < N := roots.1
  let D := 13/20 * sqrt (N : ℝ)
  have Dpos : 0 < D := by dsimp [D]; positivity
  have D10 : 10 ≤ D := by dsimp [D]; linarith only [roots.2.1]
  have floorPos : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by norm_num; linarith only [D10])
  obtain ⟨q, a, hq, hqD, cop, approx'⟩ := Sec5P1.dirichlet_approx_5a α floorPos
  have qp : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have qD : (q : ℝ) ≤ D := (Nat.cast_le.mpr hqD).trans (Nat.floor_le Dpos.le)
  let β := α - (a : ℝ) / q
  have near : |β| ≤ 1 / ((q : ℝ) * D) :=
    approx'.trans (one_div_le_one_div_of_le (mul_pos qp Dpos)
      (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one D).le qp.le))
  have tenth : |β| ≤ 1/10 := near.trans (one_div_le_one_div_of_le (by norm_num)
    (by simpa using mul_le_mul q1 D10 (by norm_num) qp.le))
  
  set a_nat : ℕ :=(Int.emod a (q : ℤ)).toNat
  have hqZ_pos : (0 : ℤ) < (q : ℤ) :=by exact_mod_cast hq
  have hmod_nn : 0≤ Int.emod a (q : ℤ) :=Int.emod_nonneg a hqZ_pos.ne'
  have hmod_eq : (a_nat : ℤ)=Int.emod a (q : ℤ) :=Int.toNat_of_nonneg hmod_nn
  have ha_nat_eq : (a : ℤ)=(a_nat : ℤ)+(q : ℤ)*(a/(q : ℤ)) :=by
    have h4 : Int.emod a (q : ℤ)+(q : ℤ)*(a/(q : ℤ))=a :=Int.emod_add_mul_ediv a (q : ℤ)
    rw [hmod_eq];linarith
  have hcop_nat : Nat.Coprime a_nat q :=by
    have h1 : Int.gcd a (q : ℤ)=1 :=cop
    have h2 : Int.gcd (Int.emod a (q : ℤ)) (q : ℤ)=Int.gcd a (q : ℤ) :=Int.gcd_emod _ _
    have h4 : (Int.emod a (q : ℤ)).natAbs=a_nat :=by rw [← hmod_eq,Int.natAbs_natCast]
    unfold Nat.Coprime;unfold Int.gcd at h1 h2;rw [h4] at h2;simpa using h2.trans h1
  have hSN_shift : Sec5P1.S_N_5a N α=Sec5P1.S_N_5a N ((a_nat : ℝ)/(q : ℝ)+β) :=by
    have hα_eq : α=((a_nat : ℝ)/(q : ℝ)+β)+((a/(q : ℤ) : ℤ) : ℝ) :=by
      have haR : (a : ℝ)=(a_nat : ℝ)+(q : ℝ)*((a/(q : ℤ) : ℤ) : ℝ) :=by exact_mod_cast ha_nat_eq
      dsimp [β];rw [haR];field_simp [qp.ne'];ring
    rw [hα_eq,Sec5P1.S_N_add_int_5a]
  have : NeZero q := ⟨by omega⟩
  refine ⟨q, a, hq, cop, tenth, ?_⟩
  change ‖Sec5P1.S_N_5a N α - rationalModel N q β‖ ≤ _
  rw [hSN_shift]
  exact Sec3A2.sec3A_gen Assemble.sec3A2Kit grh hN hcop_nat qD near

private theorem model_minor {N q : ℕ} (hN : 2 ≤ N) (L51 : 51 ≤ log (N : ℝ))
    {α : ℝ} (hminor : α ∉ majorArcs N) {a : ℤ} (hq : 0 < q) (cop : a.natAbs.Coprime q)
    {β : ℝ} (beta_eq : β = α - (a : ℝ)/q) (tenth : |β| ≤ 1/10) :
    ‖rationalModel N q β‖ * log N ≤ (13/50 : ℝ) * N := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have Lpos : 0 < log (N : ℝ) := by linarith
  have fp : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have Mle : ‖rationalModel N q β‖ ≤ ‖Sec12.V_N N β‖ / q.totient := by
    unfold rationalModel
    rw [norm_mul, norm_div, Complex.norm_natCast]
    simpa only [one_div, div_eq_inv_mul, mul_one] using
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (moebius_norm q) fp.le) (norm_nonneg (Sec12.V_N N β))
  have model : ‖Sec12.V_N N β‖ * log (N : ℝ) ≤ (13/50 : ℝ) * N * q.totient := by
    by_cases small : (q : ℝ) ≤ 11/10 * (log N)^2
    · have outside : 2 * log N < (N : ℝ) * |β| * q.totient :=
        lt_of_not_ge (fun within => hminor ⟨q, a, hq, cop, small, beta_eq ▸ within⟩)
      have decay := model_decay (N := N) (by omega) tenth
      have bound := mul_le_mul_of_nonneg_right outside.le (norm_nonneg (Sec12.V_N N β))
      have dec := mul_le_mul_of_nonneg_right decay (mul_nonneg hp.le fp.le)
      nlinarith only [bound, dec, mul_nonneg hp.le fp.le]
    · have phi : 2 * log N ≤ (q.totient : ℝ) :=
        denominator_bound hq L51 (by nlinarith only [lt_of_not_ge small, sq_nonneg (log (N : ℝ))])
      have half : ‖Sec12.V_N N β‖ ≤ (N : ℝ)/2 := Sec5P1.norm_V_N_le_half_N_5a (by omega) β
      nlinarith only [mul_le_mul_of_nonneg_right half Lpos.le, mul_le_mul_of_nonneg_left phi hp.le]
  refine (mul_le_mul_of_nonneg_right Mle Lpos.le).trans ?_
  rwa [div_mul_eq_mul_div, div_le_iff₀ fp]

private theorem platform_budget {N : ℕ} (hp : (0 : ℝ) < N)
    (root : 370720 ≤ sqrt (sqrt (N : ℝ))) (hlog : 0 ≤ log (N : ℝ)) :
    (916/1000 : ℝ) * (sqrt (N : ℝ) * sqrt (sqrt (N : ℝ))) *
      log N * log N ≤ (1/100 : ℝ) * N := by
  let r := sqrt (sqrt (N : ℝ))
  have saving : 100 * (log N)^2 ≤ r := log_square_bound hp root hlog
  have rr : r*r = sqrt (N : ℝ) := Real.mul_self_sqrt (sqrt_nonneg _)
  have ss := Real.mul_self_sqrt hp.le
  have hprod : (sqrt (N : ℝ) * r) * r = N := by rw [mul_assoc, rr, ss]
  have weighted := mul_le_mul_of_nonneg_left saving (show 0 ≤ sqrt (N : ℝ) * r by positivity)
  change 916/1000 * (sqrt (N : ℝ) * r) * log N * log N ≤ _
  nlinarith only [weighted, hprod, hp.le]

theorem smooth_minor_bound (grh : DirichletGRH) {N : ℕ} (hN : 18888854245460153466880 < N)
    {α : ℝ} (hminor : α ∉ majorArcs N) :
    ‖smoothSum N α‖ ≤ (27/100 : ℝ) * N / log N := by
  have roots := Sec5P1.N_roots_bounds_5a (N := N) hN
  have hp : (0 : ℝ) < N := roots.1
  have L51 : (51 : ℝ) ≤ log N := by linarith only [roots.2.2.2.1]
  have Lpos : 0 < log (N : ℝ) := by linarith
  obtain ⟨q, a, hq, cop, tenth, gen⟩ := approximate grh hN α
  let β := α - (a : ℝ)/q
  let M := rationalModel N q β
  have mainBound : ‖M‖ * log N ≤ (13/50 : ℝ) * N :=
    model_minor (by omega) L51 hminor hq cop rfl tenth
  have errorBound : ‖smoothSum N α - M‖ * log N ≤ (1/100 : ℝ) * N :=
    (mul_le_mul_of_nonneg_right gen Lpos.le).trans (platform_budget hp roots.2.2.1 Lpos.le)
  have tri := norm_add_le (smoothSum N α - M) M
  rw [sub_add_cancel] at tri
  apply (le_div_iff₀ Lpos).mpr
  calc ‖smoothSum N α‖ * log N ≤ (‖smoothSum N α - M‖ + ‖M‖) * log N :=
          mul_le_mul_of_nonneg_right tri Lpos.le
       _ = _ := add_mul _ _ _
       _ ≤ _ := add_le_add errorBound mainBound
       _ = _ := by ring

open MeasureTheory
open scoped ComplexConjugate

noncomputable def sharpSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
    Complex.exp (2 * (π : ℂ) * Complex.I * (((n : ℝ) * α : ℝ) : ℂ))

theorem majorArcs_measurable (N : ℕ) : MeasurableSet (majorArcs N) := by
  unfold majorArcs
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases valid : 0 < q ∧ a.natAbs.Coprime q ∧ (q : ℝ) ≤ 11/10 * (log N)^2
  · convert (isClosed_le (f := fun α : ℝ => (N : ℝ) * |α - (a : ℝ)/q| * (q.totient : ℝ))
        (g := fun _ => 2 * log N) (by fun_prop) continuous_const).measurableSet using 1
    ext α
    exact ⟨fun h => h.2.2.2, fun h => ⟨valid.1, valid.2.1, valid.2.2, h⟩⟩
  · convert MeasurableSet.empty (α := ℝ) using 1
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => valid ⟨h.1, h.2.1, h.2.2.1⟩

private theorem sharp_energy (N : ℕ) :
    (∫ α in (0 : ℝ)..1, ‖sharpSum N α‖^2) ≤ log N * Chebyshev.psi N := by
  have h := Sec12.parseval_trig_sum (Icc 1 N) (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
  change (∫ α in (0 : ℝ)..1, ‖sharpSum N α‖^2) = _ at h
  rw [h]
  have psi : Chebyshev.psi N = ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi, Nat.floor_natCast, ← Icc_succ_left_eq_Ioc (0 : ℕ) N]
    rfl
  rw [psi, mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, pow_two]
  exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1) (Nat.cast_le.mpr (mem_Icc.mp hn).2)))
    ArithmeticFunction.vonMangoldt_nonneg

private theorem psi_bound {N : ℕ} (hN : 18888854245460153466880 < N) :
    Chebyshev.psi N ≤ (1387/1000 : ℝ) * N := by
  have roots := Sec5P1.N_roots_bounds_5a (N := N) hN
  have hp := roots.1
  let s := sqrt (N : ℝ)
  let r := sqrt s
  have rr : r*r = s := Real.mul_self_sqrt (sqrt_nonneg _)
  have ss : s*s = N := Real.mul_self_sqrt hp.le
  have rbig : 370720 ≤ r := roots.2.2.1
  have lsmall : log N ≤ 4*r := roots.2.2.2.2.1
  have nsmall : 2 * log N ≤ s / 2000 := by
    nlinarith only [lsmall, rr, mul_nonneg (show 0 ≤ r by positivity) (sub_nonneg.mpr rbig)]
  have logs : log 4 ≤ (13863/10000 : ℝ) := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith only [Real.log_two_lt_d9]
  have cheb := Chebyshev.psi_le (x := (N : ℝ)) (by exact_mod_cast (show 1 ≤ N by omega))
  change Chebyshev.psi N ≤ log 4 * N + 2*s*log N at cheb
  nlinarith only [cheb, mul_le_mul_of_nonneg_right logs hp.le, hp.le, ss,
    mul_le_mul_of_nonneg_right nsmall (show 0 ≤ s by positivity)]

theorem signed_minor_integral (grh : DirichletGRH) {N : ℕ} (hN : 18888854245460153466880 < N) :
    ‖∫ α in (0 : ℝ)..1, (majorArcs N)ᶜ.indicator (fun t =>
        sharpSum N t ^ 2 * conj (smoothSum N t) *
          Complex.exp (2 * (π : ℂ) * Complex.I * ((-(N : ℝ) * t : ℝ) : ℂ))) α‖ ≤
      (3/8 : ℝ) * (N : ℝ)^2 := by
  let C := (27/100 : ℝ) * N / log N
  have Lpos : 0 < log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have majorant (t : ℝ) : ‖(majorArcs N)ᶜ.indicator (fun α =>
      sharpSum N α ^ 2 * conj (smoothSum N α) * Sec12.eAdd (-(N : ℝ) * α)) t‖ ≤
      C * ‖sharpSum N t‖^2 := by
    by_cases ht : t ∈ majorArcs N
    · simp [ht, Set.indicator_of_notMem, mul_nonneg cpos (sq_nonneg _)]
    · simp only [Set.indicator_of_mem (Set.mem_compl ht), norm_mul, norm_pow,
        RCLike.norm_conj, Sec12.norm_eAdd, mul_one]
      simpa [C, mul_comm] using mul_le_mul_of_nonneg_right (smooth_minor_bound grh hN ht) (sq_nonneg ‖sharpSum N t‖)
  have cont : Continuous (fun α : ℝ => C * ‖sharpSum N α‖^2) := by unfold sharpSum; fun_prop
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun α => C * ‖sharpSum N α‖^2)
    zero_le_one (Filter.Eventually.of_forall fun t _ => majorant t) (cont.intervalIntegrable ..)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  calc C * (∫ α in (0 : ℝ)..1, ‖sharpSum N α‖^2)
      ≤ C * (log N * Chebyshev.psi N) := mul_le_mul_of_nonneg_left (sharp_energy N) cpos
    _ = (27/100 : ℝ) * N * Chebyshev.psi N := by dsimp [C]; field_simp
    _ ≤ (27/100 : ℝ) * N * ((1387/1000 : ℝ) * N) :=
      mul_le_mul_of_nonneg_left (psi_bound hN) (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg (N : ℝ)]

end PrimeRelations.SignedBridge.Minor
end

section
namespace PrimeRelations

open Finset GoldbachDensity

private noncomputable def oddWeight (i : ℕ) : ℝ := 1+1/(4*((i:ℝ)+1)^2)

private theorem odd_product (m : ℕ) : ∏ i ∈ range m, oddWeight i ≤ 3/2 := by
  have weighted (k : ℕ) (hk : 2≤k) :
      (∏ i ∈ range k, oddWeight i)*(1+4/(11*((k:ℝ)+1))) ≤ 3/2 := by
    induction k, hk using Nat.le_induction with
    | base => norm_num [prod_range_succ,oddWeight]
    | succ k hk ih =>
      rw [prod_range_succ]
      push_cast
      let z : ℝ := (k:ℝ)+1
      have hz : 3≤z := by dsimp [z]; linarith [show (2:ℝ)≤k by exact_mod_cast hk]
      have step : (1+1/(4*z^2))*(1+4/(11*(z+1))) ≤ 1+4/(11*z) := by
        have zp : 0<z := by linarith
        field_simp
        nlinarith
      have pos : 0≤∏ i ∈ range k, oddWeight i := prod_nonneg fun i _ => by unfold oddWeight; positivity
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left step pos).trans ih
  by_cases low : m<2
  · interval_cases m <;> norm_num [prod_range_succ,oddWeight]
  have pos : 0≤∏ i ∈ range m, oddWeight i := prod_nonneg fun i _ => by unfold oddWeight; positivity
  exact (le_mul_of_one_le_right pos (le_add_of_nonneg_right (by positivity : 0≤4/(11*((m:ℝ)+1))))).trans (weighted m (by omega))

private noncomputable def cut (n H : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if modulusOf t≤H then localProduct n t else 0

private theorem cut_insert {q n H : ℕ} {s : Finset ℕ} (hq : 0<q) (hn : q∉s) :
    cut n H (insert q s) = cut n H s + localTerm n q * cut n (H/q) s := by
  unfold cut
  rw [sum_powerset_insert hn, mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have ne : q∉t := fun h => hn (mem_powerset.mp ht h)
  simp only [modulusOf,localProduct,prod_insert ne,Nat.le_div_iff_mul_le hq,
    Nat.mul_comm q,mul_ite,mul_zero]

private theorem negative_product_bound (n : ℕ) (s : Finset ℕ)
    (pr : ∀ q∈s, q.Prime ∧ q≠2 ∧ ¬q∣n) :
    (∏ q∈s, (1+|localTerm n q|)) ≤ 3/2 := by
  let e := fun q : ℕ => (q-3)/2
  have shape (q : ℕ) (hq : q∈s) : q=2*(e q+1)+1 := by
    obtain ⟨pq,ne,_⟩ := pr q hq
    obtain ⟨j,hj⟩ := pq.odd_of_ne_two ne
    have := pq.two_le
    dsimp [e]; omega
  let m := s.sup e+1
  apply le_trans _ (odd_product m)
  apply prod_le_prod_of_injOn₀ e
  · intro a ha b hb h; have := shape a ha; have := shape b hb; omega
  · intro i hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=e) hq))
  · intro q hq
    have h : (q:ℝ) = 2*((e q:ℝ)+1)+1 := by exact_mod_cast shape q hq
    have pos : 0 < (q:ℝ)-1 := by have := (pr q hq).1.two_le; exact_mod_cast (by omega : 0 < (q:ℤ)-1)
    simp only [localTerm,ite_eq_right (pr q hq).2.2,neg_div,abs_neg,
      abs_of_nonneg (by positivity : 0≤1/((q:ℝ)-1)^2),oddWeight]
    rw [show ((q:ℝ)-1)^2=4*((e q:ℝ)+1)^2 by rw [h]; ring]
  · intro q hq; positivity
  · intro i hi hn; unfold oddWeight; exact le_add_of_nonneg_right (by positivity)

private theorem cut_negative {n H : ℕ} (s : Finset ℕ) (hH : 1≤H)
    (pr : ∀ q∈s, q.Prime ∧ q≠2 ∧ ¬q∣n) : (1/2 : ℝ) ≤ cut n H s := by
  have env := negative_product_bound n s pr
  rw [Finset.prod_one_add] at env
  let g := fun t : Finset ℕ =>
    (if modulusOf t≤H then localProduct n t else 0) + ∏ q∈t, |localTerm n q|
  have pos (t : Finset ℕ) : 0≤g t := by
    dsimp [g]
    rw [← Finset.abs_prod]
    change 0 ≤ (if modulusOf t ≤ H then localProduct n t else 0) + |localProduct n t|
    split
    · exact neg_le_iff_add_nonneg'.mp (neg_le_abs _)
    · simp
  have emp : (∅ : Finset ℕ)∈s.powerset := by simp
  have h := single_le_sum (f:=g) (fun t _ => pos t) emp
  have small : modulusOf ∅ ≤ H := by simpa [modulusOf] using hH
  have atEmpty : g ∅=2 := by simp [g,small,localProduct]; norm_num
  rw [atEmpty] at h
  change 2 ≤ ∑ t∈s.powerset, ((if modulusOf t≤H then localProduct n t else 0) +
    ∏ q∈t, |localTerm n q|) at h
  rw [sum_add_distrib] at h
  unfold cut
  linarith only [h,env]

private theorem cut_positive {n : ℕ} (s : Finset ℕ) (pr : ∀ q∈s, q.Prime ∧ q≠2) :
    ∀ H : ℕ, (if 0<H then (1/2:ℝ) else 0) ≤ cut n H s := by
  classical
  revert pr
  refine Finset.strongInductionOn s ?_
  intro s ih pr H
  by_cases hH : 0<H
  · rw [ite_eq_left hH]
    by_cases ex : ∃ q∈s, q∣n
    · obtain ⟨q,hq,dvd⟩ := ex
      have prime := (pr q hq).1
      have prev := ih (s.erase q) (erase_ssubset hq) (fun j hj => pr j (mem_erase.mp hj).2)
      have lo := prev H
      rw [ite_eq_left hH] at lo
      have nonneg : 0≤cut n (H/q) (s.erase q) := by
        have h := prev (H/q)
        split at h <;> linarith
      have fpos : 0≤localTerm n q := by
        rw [localTerm,ite_eq_left dvd]
        have : (1:ℝ)<q := by exact_mod_cast prime.one_lt
        positivity
      rw [← insert_erase hq,cut_insert prime.pos (notMem_erase q s)]
      exact lo.trans (le_add_of_nonneg_right (mul_nonneg fpos nonneg))
    · exact cut_negative s hH (fun q hq => ⟨(pr q hq).1,(pr q hq).2,fun d => ex ⟨q,hq,d⟩⟩)
  · rw [ite_eq_right hH]
    apply sum_nonneg
    intro t ht
    have pos : 0 < modulusOf t := prod_pos (fun q hq => (pr q (mem_powerset.mp ht hq)).1.pos)
    simp [show ¬modulusOf t≤H by omega]

theorem truncated_singular_one {n P : ℕ} (he : Even n) (hp : 2≤P) :
    (1 : ℝ) ≤ GoldbachDensity.truncatedSingular n P := by
  let s := primesThrough P
  have h2 : 2∈s := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have prev := cut_positive (n:=n) (s.erase 2) (fun q hq =>
    ⟨(mem_filter.mp (mem_erase.mp hq).2).2,(mem_erase.mp hq).1⟩)
  have x := prev P
  have y := prev (P/2)
  rw [ite_eq_left (by omega : 0<P)] at x
  rw [ite_eq_left (by omega : 0<P/2)] at y
  have ht : localTerm n 2=1 := by norm_num [localTerm,even_iff_two_dvd.mp he]
  change 1 ≤ cut n P s
  rw [← insert_erase h2,cut_insert (by decide : 0<2) (notMem_erase 2 s),ht,one_mul]
  linarith

theorem wheel_singular_one {d : ℕ} (even : Even d) (s : Finset ℕ)
    (pr : ∀ q ∈ s, q.Prime) (two : 2 ∈ s) :
    (1:ℝ) ≤ ∏ q ∈ s, (1+localTerm d q) := by
  let t := s.erase 2
  have pt (q : ℕ) (hq : q ∈ t) := pr q (mem_erase.mp hq).2
  have mp : 0 < modulusOf t := prod_pos fun q hq => (pt q hq).pos
  have b := cut_positive (n:=d) t (fun q hq => ⟨pt q hq,(mem_erase.mp hq).1⟩) (modulusOf t)
  rw [ite_eq_left mp] at b
  have full : cut d (modulusOf t) t = ∏ q ∈ t, (1+localTerm d q) := by
    rw [cut,Finset.prod_one_add]
    apply sum_congr rfl
    intro u hu
    have le : modulusOf u ≤ modulusOf t :=
      Nat.le_of_dvd mp (Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hu))
    simp [le,localProduct]
  rw [full] at b
  have fact : localTerm d 2 = 1 := by norm_num [localTerm,even_iff_two_dvd.mp even]
  rw [← insert_erase two,prod_insert (notMem_erase 2 s),fact]
  change 1 ≤ (1+1)*(∏ q ∈ t, (1+localTerm d q))
  linarith

theorem truncated_singular_two_thirds {n P : ℕ} (he : Even n) (hp : 2≤P) :
    (2/3 : ℝ) ≤ GoldbachDensity.truncatedSingular n P :=
  (by norm_num : (2/3:ℝ)≤1).trans (truncated_singular_one he hp)

private noncomputable def absCut (n H : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if modulusOf t≤H then |localProduct n t| else 0

private theorem absCut_insert {q n H : ℕ} {s : Finset ℕ} (hq : 0<q) (hn : q∉s) :
    absCut n H (insert q s) = absCut n H s + |localTerm n q| * absCut n (H/q) s := by
  unfold absCut
  rw [sum_powerset_insert hn,mul_sum]
  congr 1
  apply sum_congr rfl
  intro t ht
  have ne : q∉t := fun h => hn (mem_powerset.mp ht h)
  simp only [modulusOf,localProduct,prod_insert ne,Nat.le_div_iff_mul_le hq,
    Nat.mul_comm q,mul_ite,mul_zero,abs_mul]

private theorem variation_le {n : ℕ} (even : Even n) (s : Finset ℕ)
    (pr : ∀ q∈s, q.Prime) : ∀ H, absCut n H s ≤ 3*cut n H s := by
  classical
  revert pr
  refine Finset.strongInductionOn s ?_
  intro s ih pr H
  by_cases ex : ∃ q∈s, q∣n
  · obtain ⟨q,hq,dvd⟩ := ex
    have pq := pr q hq
    have prev := ih (s.erase q) (erase_ssubset hq) (fun j hj => pr j (mem_erase.mp hj).2)
    have fpos : 0≤localTerm n q := by
      rw [localTerm,ite_eq_left dvd]
      have : (1:ℝ)<q := by exact_mod_cast pq.one_lt
      positivity
    rw [← insert_erase hq,absCut_insert pq.pos (notMem_erase q s),
      cut_insert pq.pos (notMem_erase q s),abs_of_nonneg fpos]
    linarith only [prev H,mul_le_mul_of_nonneg_left (prev (H/q)) fpos]
  · have negs (q : ℕ) (hq : q∈s) : q.Prime ∧ q≠2 ∧ ¬q∣n :=
      ⟨pr q hq,fun e => ex ⟨q,hq,e ▸ even_iff_two_dvd.mp even⟩,fun d => ex ⟨q,hq,d⟩⟩
    by_cases hp : 1≤H
    · have bound := negative_product_bound n s negs
      rw [Finset.prod_one_add] at bound
      have bnd : absCut n H s ≤ 3/2 := le_trans (sum_le_sum fun t _ => by
        rw [← Finset.abs_prod]
        change (if modulusOf t≤H then |localProduct n t| else 0) ≤ |localProduct n t|
        split <;> first | exact le_rfl | exact abs_nonneg _) bound
      linarith only [bnd,cut_negative s hp negs]
    · have hz (t : Finset ℕ) (ht : t∈s.powerset) : ¬ modulusOf t≤H := by
        have : 0 < modulusOf t := prod_pos fun q hq => (pr q (mem_powerset.mp ht hq)).pos
        omega
      have z₁ : absCut n H s=0 := sum_eq_zero fun t ht => ite_eq_right (hz t ht)
      have z₂ : cut n H s=0 := sum_eq_zero fun t ht => ite_eq_right (hz t ht)
      simp [z₁,z₂]

theorem truncated_variation_le_three {n P : ℕ} (he : Even n) :
    (∑ t∈(primesThrough P).powerset, if modulusOf t≤P then |localProduct n t| else 0) ≤
      3*truncatedSingular n P :=
  variation_le he (primesThrough P) (fun _ hq => (mem_filter.mp hq).2) P

theorem truncated_variation_le {n P : ℕ} (he : Even n) :
    (∑ t∈(primesThrough P).powerset, if modulusOf t≤P then |localProduct n t| else 0) ≤
      5*truncatedSingular n P := by
  have pos : 0≤absCut n P (primesThrough P) :=
    sum_nonneg (fun t _ => by split <;> positivity)
  have h : absCut n P (primesThrough P) ≤ 3*truncatedSingular n P := truncated_variation_le_three he
  change absCut n P (primesThrough P) ≤ _
  linarith

end PrimeRelations
end

section
namespace PrimeRelations

open Finset Submodule
open scoped Classical

def support (m : ℕ) : Finset ℕ := (Icc 3 m).filter (fun p => p.Prime ∧ Odd p)

abbrev Vec := ℕ → ℤ

def unitVector (p : ℕ) : Vec := Pi.single p 1

def row (p q r s : ℕ) : Vec := unitVector p + unitVector q - unitVector r - unitVector s

def lattice (S : Finset ℕ) : Submodule ℤ Vec :=
  span ℤ {v | ∃ p q r s : ℕ, p ∈ S ∧ q ∈ S ∧ r ∈ S ∧ s ∈ S ∧ p+q=r+s ∧ v=row p q r s}

def index (p : ℕ) : ℤ := ((p : ℤ) - 3) / 2

def pivot (p : ℕ) : Vec :=
  unitVector p - (1 - index p) • unitVector 3 - index p • unitVector 5

private theorem index_balanced {p q r s : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r) (hs : Odd s)
    (he : p+q=r+s) : index p + index q = index r + index s := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  obtain ⟨c, hc⟩ := hr
  obtain ⟨d, hd⟩ := hs
  unfold index
  omega

theorem row_as_pivots {p q r s : ℕ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (hs : Odd s) (he : p+q=r+s) :
    row p q r s = pivot p + pivot q - pivot r - pivot s := by
  have hi := index_balanced hp hq hr hs he
  ext i
  simp only [row, pivot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (unitVector 5 i - unitVector 3 i) * hi

private theorem pivot_three : pivot 3 = 0 := by norm_num [pivot, index]
private theorem pivot_five : pivot 5 = 0 := by norm_num [pivot, index]

def rest (S : Finset ℕ) := (S.erase 3).erase 5

def model (S : Finset ℕ) : Submodule ℤ Vec := span ℤ (Set.range (fun p : ↥(rest S) => pivot p.1))

theorem lattice_le_model {S : Finset ℕ} (ho : ∀ p ∈ S, Odd p) : lattice S ≤ model S := by
  apply span_le.mpr
  rintro v ⟨p,q,r,s,hp,hq,hr,hs,he,rfl⟩
  have hmem (p : ℕ) (hp : p ∈ S) : pivot p ∈ model S := by
    by_cases h3 : p=3
    · rw [h3,pivot_three]; exact zero_mem _
    by_cases h5 : p=5
    · rw [h5,pivot_five]; exact zero_mem _
    exact subset_span ⟨⟨p, by simp [rest, hp, h3,h5]⟩, rfl⟩
  rw [row_as_pivots (ho p hp) (ho q hq) (ho r hr) (ho s hs) he]
  exact (model S).sub_mem ((model S).sub_mem ((model S).add_mem (hmem p hp) (hmem q hq))
    (hmem r hr)) (hmem s hs)

private theorem pivots_independent (S : Finset ℕ) :
    LinearIndependent ℤ (fun p : ↥(rest S) => pivot p.1) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hi5 := (mem_erase.mp i.2).1
  have hi3 := (mem_erase.mp (mem_erase.mp i.2).2).1
  have hentry (j : ↥(rest S)) : pivot j.1 i.1 = if j=i then 1 else 0 := by
    simp only [pivot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, unitVector,
      Pi.single_eq_of_ne hi3, Pi.single_eq_of_ne hi5, mul_zero, sub_zero]
    by_cases he : j=i
    · simp [he]
    · rw [Pi.single_eq_of_ne (fun heq => he (Subtype.ext heq.symm)), ite_eq_right he]
  have hx := congrFun hg i.1
  simpa [Finset.sum_apply, Pi.smul_apply, hentry] using hx

theorem model_rank (S : Finset ℕ) : Module.rank ℤ (model S) = ((rest S).card : Cardinal) := by
  classical
  rw [model, rank_span (pivots_independent S),
    Cardinal.mk_congr (Equiv.ofInjective _ (pivots_independent S).injective).symm,
    Cardinal.mk_fintype, Fintype.card_coe]

def witnessed (S : Finset ℕ) (p : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < p ∧ b < p ∧ c < p ∧ p+a=b+c

theorem lattice_eq_of_witnesses {S : Finset ℕ} (ho : ∀ p ∈ S, Odd p)
    (cover : ∀ p ∈ rest S, witnessed S p) : lattice S = model S := by
  refine le_antisymm (lattice_le_model ho) (span_le.mpr ?_)
  have all (p : ℕ) : p ∈ S → pivot p ∈ lattice S := by
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro hp
      by_cases h3 : p=3
      · rw [h3,pivot_three]; exact zero_mem _
      by_cases h5 : p=5
      · rw [h5,pivot_five]; exact zero_mem _
      obtain ⟨a,ha,b,hb,c,hc,hap,hbp,hcp,he⟩ := cover p (by simp [rest,hp,h3,h5])
      have hrow : row p a b c ∈ lattice S := subset_span ⟨p,a,b,c,hp,ha,hb,hc,he,rfl⟩
      have heq : pivot p = row p a b c + pivot b + pivot c - pivot a := by
        rw [row_as_pivots (ho p hp) (ho a ha) (ho b hb) (ho c hc) he]
        abel
      rw [heq]
      exact (lattice S).sub_mem ((lattice S).add_mem ((lattice S).add_mem hrow (ih b hbp hb))
        (ih c hcp hc)) (ih a hap ha)
  rintro _ ⟨p,rfl⟩
  exact all _ (mem_erase.mp (mem_erase.mp p.2).2).2

theorem rest_card {S : Finset ℕ} (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    (rest S).card = S.card - 2 := by
  have h5' : 5 ∈ S.erase 3 := mem_erase.mpr ⟨by decide, h5⟩
  rw [rest, card_erase_of_mem h5', card_erase_of_mem h3]
  omega

theorem rank_of_triangles {m : ℕ} (hm : 5 ≤ m) (cover : ∀ p ∈ rest (support m), witnessed (support m) p) :
    Module.rank ℤ (lattice (support m)) = ((support m).card - 2 : ℕ) := by
  have h3 : 3 ∈ support m := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
  have h5 : 5 ∈ support m := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, hm⟩, by decide⟩
  rw [lattice_eq_of_witnesses (fun _ hp => (mem_filter.mp hp).2.2) cover,
    model_rank, rest_card h3 h5]

theorem lattice_mono {S T : Finset ℕ} (hst : S ⊆ T) : lattice S ≤ lattice T := by
  apply span_mono
  rintro _ ⟨p,q,r,s,hp,hq,hr,hs,he,rfl⟩
  exact ⟨p,q,r,s,hst hp,hst hq,hst hr,hst hs,he,rfl⟩

theorem erase_isolated {S : Finset ℕ} {t : ℕ} (htop : ∀ x ∈ S, x ≤ t)
    (hn : ¬ witnessed S t) : lattice S = lattice (S.erase t) := by
  refine le_antisymm (span_le.mpr ?_) (lattice_mono (erase_subset _ _))
  rintro v ⟨a,b,c,d,ha,hb,hc,hd,he,rfl⟩
  have must (u v w : ℕ) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (he : t+u=v+w) : v=t ∨ w=t := by
    by_contra! h
    have hvl := htop v hv
    have hwl := htop w hw
    exact hn ⟨u,hu,v,hv,w,hw,by omega,by omega,by omega,he⟩
  have hlr : (a=t ∨ b=t) ↔ (c=t ∨ d=t) := by
    constructor
    · rintro (rfl | rfl)
      · exact must b c d hb hc hd he
      · exact must a c d ha hc hd (by omega)
    · rintro (rfl | rfl)
      · exact must d a b hd ha hb he.symm
      · exact must c a b hc ha hb (by omega)
  by_cases left : a=t ∨ b=t
  · obtain right := hlr.mp left
    suffices row a b c d = 0 by rw [this]; exact zero_mem _
    rcases left with e | e <;> rcases right with f | f <;> unfold row
    · rw [show b = d by omega, e, f]; abel
    · rw [show b = c by omega, e, f]; abel
    · rw [show a = d by omega, e, f]; abel
    · rw [show a = c by omega, e, f]; abel
  · have right := mt hlr.mpr left
    exact subset_span ⟨a,b,c,d,mem_erase.mpr ⟨fun e => left (.inl e),ha⟩,
      mem_erase.mpr ⟨fun e => left (.inr e),hb⟩,mem_erase.mpr ⟨fun e => right (.inl e),hc⟩,
      mem_erase.mpr ⟨fun e => right (.inr e),hd⟩,he,rfl⟩

theorem support_mono {m n : ℕ} (h : m ≤ n) : support m ⊆ support n := by
  intro p hp
  obtain ⟨hb,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hb).1, (mem_Icc.mp hb).2.trans h⟩,hp'⟩

def rankGoal (m : ℕ) : Prop :=
  Module.rank ℤ (lattice (support m)) = ((support m).card - 2 : ℕ)

theorem global_rank_iff_witnesses :
    (∀ m : ℕ, 5 ≤ m → rankGoal m) ↔
    ∀ p : ℕ, 7 ≤ p → p.Prime → witnessed (support p) p := by
  constructor
  · intro h p hp pp
    have op := pp.odd_of_ne_two (by omega)
    have hmem : p ∈ support p := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, pp, op⟩
    have he : (support p).erase p = support (p-1) := by
      ext a
      simp only [support,mem_erase,mem_filter,mem_Icc]
      constructor
      · rintro ⟨hne, ⟨hl,hu⟩, hh⟩
        exact ⟨⟨hl,by omega⟩,hh⟩
      · rintro ⟨⟨hl,hu⟩,hh⟩
        exact ⟨by omega,⟨hl,by omega⟩,hh⟩
    have hcard := card_erase_of_mem hmem
    rw [he] at hcard
    have hsub : {3,5,p} ⊆ support p := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, by omega⟩, by decide⟩
      · exact hmem
    have hsize : 3 ≤ (support p).card := by
      have hs := card_le_card hsub
      simpa [show 3 ≠ p by omega, show 5 ≠ p by omega] using hs
    by_contra hn
    have eqL := erase_isolated (S := support p) (fun _ hx => (mem_Icc.mp (mem_filter.mp hx).1).2) hn
    rw [he] at eqL
    have eqR := congrArg (fun s : Submodule ℤ Vec => Module.rank ℤ s) eqL
    rw [show Module.rank ℤ (lattice (support p)) = _ from h p (by omega),
      show Module.rank ℤ (lattice (support (p-1))) = _ from h (p-1) (by omega)] at eqR
    have eqNat : (support p).card - 2 = (support (p-1)).card - 2 := by exact_mod_cast eqR
    omega
  · intro h m hm
    apply rank_of_triangles hm
    intro p hp
    obtain ⟨h5,hp⟩ := mem_erase.mp hp
    obtain ⟨h3,hp⟩ := mem_erase.mp hp
    obtain ⟨hb,pp,op⟩ := mem_filter.mp hp
    obtain ⟨hmin,hmax⟩ := mem_Icc.mp hb
    have h7 : 7 ≤ p := by obtain ⟨z,hz⟩ := op; omega
    obtain ⟨a,ha,b,hb,c,hc,hh⟩ := h p h7 pp
    exact ⟨a,support_mono hmax ha,b,support_mono hmax hb,c,support_mono hmax hc,hh⟩

end PrimeRelations
end

section
namespace PrimeRelations

open Finset GoldbachDensity MeasureTheory Set Complex Real

private theorem sharp_tail {a y h : ℝ} (ha : 0<a) (hy : 0<y) (hh : 0<h) :
    ‖(∫ b : ℝ in -h..h, Complex.exp ((↑(-2*Real.pi*b*y):ℂ)*I) /
      ((a:ℂ)-2*Real.pi*b*I)^2) - y*Complex.exp ((-a:ℂ)*y)‖ ≤ 1/(18*h) := by
  let f := fun b : ℝ => Complex.exp ((↑(-2*Real.pi*b*y):ℂ)*I) / ((a:ℂ)-2*Real.pi*b*I)^2
  have hfull : ∫ b, f b = y*Complex.exp ((-a:ℂ)*y) := archimedean_integral ha hy
  have hf : Integrable f := by
    by_contra nh
    rw [integral_undef nh] at hfull
    exact (mul_ne_zero (by exact_mod_cast hy.ne') (Complex.exp_ne_zero _)) hfull.symm
  change ‖(∫ b in -h..h, f b)-_‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -h≤h),← hfull,
    ← integral_add_compl measurableSet_Ioc hf,sub_add_cancel_left,norm_neg,
    compl_Ioc,setIntegral_union (Set.disjoint_left.mpr (fun x hx hx' => by
      have l : x≤ -h := hx; have r : h<x := hx'; linarith)) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have dom (t : ℝ) (ht : t≠0) : ‖f t‖ ≤ (1/36)*(1/t^2) := by
    have normsq : ‖((a:ℂ)-2*Real.pi*t*I)‖^2 = a^2+(2*Real.pi*t)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp; ring
    dsimp only [f]
    rw [norm_div,Complex.norm_exp,norm_pow,normsq]
    simp only [mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_self,Real.exp_zero]
    rw [show (1/36:ℝ)*(1/t^2)=1/(36*t^2) by ring]
    apply one_div_le_one_div_of_le (by positivity)
    have pp : 36 ≤ (2*Real.pi)^2 := by nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
    nlinarith only [sq_nonneg a,mul_le_mul_of_nonneg_right pp (sq_nonneg t)]
  have hI := integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) hh
  have mass : (∫ t in Ioi h, t^(-2:ℝ))=1/h := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hh]; norm_num [Real.rpow_neg hh.le,one_div]
  have comp {g : ℝ → ℂ} (hg : Integrable g) (bd : ∀ t∈Ioi h, ‖g t‖≤(1/36)*(1/t^2)) :
      ‖∫ t in Ioi h, g t‖ ≤ (1/36)*(1/h) := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← mass,← integral_const_mul]
    apply setIntegral_mono_on hg.norm.integrableOn (hI.const_mul _) measurableSet_Ioi
    intro t ht
    simpa only [Real.rpow_neg (hh.trans ht).le,Real.rpow_two,one_div] using bd t ht
  have left : ‖∫ t in Iic (-h), f t‖ ≤ 1/36*(1/h) := by
    rw [← integral_comp_neg_Ioi]
    apply comp hf.comp_neg
    intro t ht
    simpa using dom (-t) (neg_ne_zero.mpr (hh.trans ht).ne')
  have right := comp hf fun t ht => dom t (hh.trans ht).ne'
  exact (norm_add_le ..).trans ((add_le_add left right).trans_eq (by ring))

theorem explicit_major_real_lower {P n : ℕ} {X : ℝ} (hP : 2≤P)
    (hx : 0<X) (lo : X/2≤n) (hi : (n:ℝ)≤X) (even : Even n) :
    (2/15:ℝ)*X ≤ (GoldbachDensity.majorArcCoefficient X P n).re := by
  let m : ℝ := n*Real.exp (-(n:ℝ)/X)
  let S := truncatedSingular n P
  have sLower : 1≤S := truncated_singular_one even hP
  have hp : 0<(P:ℝ) := by exact_mod_cast (by omega : 0<P)
  have hn : 0<(n:ℝ) := by linarith
  have mx : (3/10:ℝ)*X ≤ m := by
    let z : ℝ := n/X
    have zl : 1/2≤z := (le_div_iff₀ hx).mpr (by linarith)
    have zh : z≤1 := (div_le_one hx).mpr hi
    have hmono : MonotoneOn (fun u : ℝ => u*Real.exp (-u)) (Icc (1/2:ℝ) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (by fun_prop)
      · exact fun u _ => (by fun_prop : DifferentiableAt ℝ (fun u : ℝ => u*Real.exp (-u)) u).differentiableWithinAt
      · intro u hu
        have h := interior_subset hu
        have der : HasDerivAt (fun x : ℝ => x*Real.exp (-x)) (Real.exp (-u)+u*(Real.exp (-u)*(-1))) u := by
          convert! (hasDerivAt_id u).mul ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg) using 1
          simp
        rw [der.deriv]
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (Real.exp_pos (-u)).le]
    have hval := hmono (show (1/2:ℝ)∈Icc (1/2:ℝ) 1 by norm_num) ⟨zl,zh⟩ zl
    have half : (3/5:ℝ) ≤ Real.exp (-(1/2:ℝ)) := by
      rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have ee := Real.exp_one_lt_d9
      have sq : Real.exp (1/2:ℝ)^2=Real.exp 1 := by rw [sq,← Real.exp_add]; norm_num
      norm_num
      nlinarith [sq_nonneg (Real.exp (1/2:ℝ)-5/3)]
    have hmul := mul_le_mul_of_nonneg_right (show 3/10≤z*Real.exp (-z) by linarith only [half,hval]) hx.le
    dsimp [z,m] at *
    rw [← neg_div] at hmul
    convert! hmul using 1
    field_simp
  let T := (primesThrough P).powerset
  let err := fun s : Finset ℕ => if modulusOf s≤P then
    (localProduct n s:ℂ)*(dampedArcIntegral X P (modulusOf s) n-(m:ℂ)) else 0
  have eq : majorArcCoefficient X P n-(S*m:ℝ) = ∑ s∈T,err s := by
    unfold majorArcCoefficient S truncatedSingular
    push_cast
    rw [sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro s hs
    by_cases h : modulusOf s≤P <;> simp [err,h,mul_sub]
  have point (s : Finset ℕ) (hs : s∈T) : ‖err s‖ ≤
      (if modulusOf s≤P then |localProduct n s| else 0)*(X/18) := by
    have hq : 0 < modulusOf s := prod_pos (fun q hq => (mem_filter.mp ((mem_powerset.mp hs) hq)).2.pos)
    have hqr : 0 < (modulusOf s:ℝ) := by exact_mod_cast hq
    by_cases fit : modulusOf s≤P
    · simp only [err,ite_eq_left fit,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have bound := sharp_tail (inv_pos.mpr hx) hn (div_pos hp (mul_pos hqr hx))
      have model : (n:ℂ)*Complex.exp ((-(X⁻¹:ℝ):ℂ)*n) = (m:ℂ) := by
        dsimp [m]; push_cast; congr 2; ring
      simp only [Complex.ofReal_natCast] at bound
      rw [model] at bound
      refine bound.trans ?_
      field_simp
      exact_mod_cast fit
    · simp [err,fit]
  have EB : ‖majorArcCoefficient X P n-(S*m:ℝ)‖ ≤ 3*S*(X/18) := by
    rw [eq]
    apply (norm_sum_le ..).trans ((sum_le_sum point).trans ?_)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (truncated_variation_le_three even) (by positivity)
  have rev := Complex.re_le_norm (((S*m:ℝ):ℂ)-majorArcCoefficient X P n)
  rw [norm_sub_rev,Complex.sub_re,Complex.ofReal_re] at rev
  nlinarith only [rev,EB,mul_le_mul_of_nonneg_left mx (show 0≤S by linarith),mul_le_mul_of_nonneg_right sLower hx.le]

theorem explicit_major_two_fifteenths {P n : ℕ} {X : ℝ} (hP : 2≤P)
    (hx : 0<X) (lo : X/2≤n) (hi : (n:ℝ)≤X) (even : Even n) :
    (2/15:ℝ)*X ≤ ‖GoldbachDensity.majorArcCoefficient X P n‖ :=
  (explicit_major_real_lower hP hx lo hi even).trans (Complex.re_le_norm _)

theorem explicit_major_coefficient {P n : ℕ} {X : ℝ} (hP : 2≤P)
    (hx : 0<X) (lo : X/2≤n) (hi : (n:ℝ)≤X) (even : Even n) :
    (2/135:ℝ)*X ≤ ‖GoldbachDensity.majorArcCoefficient X P n‖ :=
  (mul_le_mul_of_nonneg_right (by norm_num : (2/135:ℝ)≤2/15) hx.le).trans
    (explicit_major_two_fifteenths hP hx lo hi even)

theorem two_denominator_upper {X : ℝ} (hx : 0<X) {n : ℕ} (hn : 0<n) (he : Even n) :
    (majorArcCoefficient X 2 n).re ≤ 2*n*Real.exp (-(n:ℝ)/X) + X/12 := by
  let v : ℝ := n*Real.exp (-(n:ℝ)/X)
  have one_arc (q : ℕ) (hq : 0<q) :
      (dampedArcIntegral X 2 q n).re ≤ v+(q:ℝ)*X/36 := by
    have hqr : 0<(q:ℝ) := by exact_mod_cast hq
    have t := sharp_tail (inv_pos.mpr hx) (Nat.cast_pos.mpr hn)
      (div_pos (by norm_num : (0:ℝ)<(2:ℕ)) (mul_pos hqr hx))
    have eq : (n:ℂ)*Complex.exp ((-(X⁻¹:ℝ):ℂ)*n) = (v:ℂ) := by
      dsimp [v]; push_cast; congr 2; ring
    simp only [Complex.ofReal_natCast] at t
    rw [eq] at t
    have er : ‖dampedArcIntegral X 2 q n-(v:ℂ)‖ ≤ (q:ℝ)*X/36 := t.trans_eq (by field_simp; norm_num)
    have sub := Complex.re_le_norm (dampedArcIntegral X 2 q n-(v:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at sub
    linarith
  have support : primesThrough 2={2} := by decide
  have subs : ({2}:Finset ℕ).powerset={∅,{2}} := by decide
  have f2 : localTerm n 2=1 := by norm_num [localTerm,even_iff_two_dvd.mp he]
  have model : majorArcCoefficient X 2 n=dampedArcIntegral X 2 1 n+dampedArcIntegral X 2 2 n := by
    unfold majorArcCoefficient
    rw [support,subs]
    simp [modulusOf,localProduct,f2]
  rw [model,Complex.add_re]
  change _ ≤ 2*(n:ℝ)*Real.exp (-(n:ℝ)/X)+X/12
  have a := one_arc 1 (by decide)
  have b := one_arc 2 (by decide)
  dsimp [v] at a b
  push_cast at a b
  linarith

end PrimeRelations
end

section
namespace PrimeRelations.ShortAnchor

open Finset AddCircle GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer MeasureTheory
open scoped Topology Classical

noncomputable def weakTargets (c : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun n => X/2<n ∧ Even n ∧ mangoldtConvolution n ≤ c*X

private theorem cutoffs_at_256 (X : ℝ) (hX : 256≤X) :
    ∃ M Q : ℕ, 2≤Q ∧ 0<Q ∧ Q≤M ∧ (M:ℝ)≤Real.sqrt X ∧
      2*(Q:ℝ)*Q<X ∧ 1/((M:ℝ)+1)≤2/Real.sqrt X ∧ (Q:ℝ)/X≤2/Real.sqrt X ∧
      X≤(Q:ℝ)^4 ∧ X/(Q:ℝ)≤X^(3/4:ℝ) := by
  let P₀ : ℕ := 2
  have hP : (P₀:ℝ)^4≤X := by dsimp [P₀]; norm_num; linarith
  have hX' : 0<X := by linarith
  let s := Real.sqrt X
  let t := Real.sqrt s
  let M := ⌊s⌋₊
  let Q := ⌊t⌋₊+1
  have hs : s^2=X := Real.sq_sqrt hX'.le
  have hs₀ : 0<s := Real.sqrt_pos.mpr hX'
  have ht : t^2=s := Real.sq_sqrt hs₀.le
  have ht₀ : 0<t := Real.sqrt_pos.mpr hs₀
  have ht4 : t^4 = X := by calc
    _ = (t^2)^2 := by ring
    _ = _ := by rw [ht,hs]
  have ht4le : 4 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) ht₀.le
    norm_num; linarith only [ht4,hX]
  have hQ : t<(Q:ℝ) := by simpa [Q] using Nat.lt_floor_add_one t
  have hQ' : (Q:ℝ)≤t+1 := by simpa [Q] using add_le_add_left (Nat.floor_le ht₀.le) 1
  have hQ₀ : 0<Q := by dsimp [Q]; omega
  have hQM : Q≤M := Nat.le_floor (hQ'.trans (by nlinarith only [ht,ht4le,sq_nonneg (t-2)]))
  have hPQ : (P₀:ℝ)≤t := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) ht₀.le
    rw [ht4]; exact hP
  have hsmall : 2*(Q:ℝ)*Q < X := by
    have hh : (Q:ℝ)^2 ≤ (t+1)^2 := pow_le_pow_left₀ (by positivity) hQ' 2
    have hh' : 2*(t+1)^2 ≤ 4*s := by nlinarith only [ht,ht4le,sq_nonneg (t-3)]
    have hs4 : 4<s := by nlinarith only [ht,ht4le,sq_nonneg (t-2)]
    nlinarith only [hh,hh',hs,mul_pos hs₀ (sub_pos.mpr hs4)]
  have hsM : s < (M:ℝ)+1 := Nat.lt_floor_add_one s
  have hQle : (Q:ℝ) ≤ s := (Nat.cast_le.mpr hQM).trans (Nat.floor_le hs₀.le)
  have htPow : t = X^(1/4:ℝ) := by
    dsimp [t,s]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hX'.le]; norm_num
  have hxPow : X / t = X^(3/4:ℝ) := by
    rw [htPow, show (3/4:ℝ) = 1-1/4 by norm_num, Real.rpow_sub hX',Real.rpow_one]
  refine ⟨M,Q,by exact_mod_cast hPQ.trans hQ.le,hQ₀,hQM,Nat.floor_le hs₀.le,hsmall,?_,?_,?_,?_⟩
  · exact (div_le_div_iff₀ (by positivity) hs₀).2 (by linarith only [hsM,show 0 ≤ (M:ℝ) by positivity])
  · apply (div_le_div_iff₀ hX' hs₀).2
    nlinarith only [mul_le_mul_of_nonneg_right hQle hs₀.le,hs,hX'.le]
  · rw [← ht4]; exact pow_le_pow_left₀ ht₀.le hQ.le 4
  · rw [← hxPow]; exact div_le_div_of_nonneg_left hX'.le ht₀ hQ.le

set_option maxHeartbeats 1500000 in

theorem weakTargets_below_major (grh : DirichletLZerosOnLine) {ε τ : ℝ} (he : 0<ε) (ht : τ<2/15) :
    ∃ K : ℝ, 0<K ∧ ∀ X : ℕ, 256≤X →
      ((weakTargets τ X).card : ℝ) ≤ K*(X:ℝ)^(1/2+ε) := by
  classical
  obtain ⟨L,hL,Hloc⟩ := rational_arc_error grh (show 0<ε/3 by positivity)
  obtain ⟨B,hB,Hminor⟩ := minor_profile_bound (show 0<ε/3 by positivity)
  obtain ⟨D,hD,Henergy⟩ := combined_arc_energy (show 0<ε/3 by positivity)
  let c : ℝ := 2/15
  have hc : 0<c := by norm_num [c]
  let F (X : ℕ) := positiveFrequencySeries (mangoldtWeight X)
  let V (X Q : ℕ) := arcModel X (Q:ℝ) Q (majorProfile X)
  let m (X Q n : ℕ) := fourierCoeff (fun t => (V X Q t)^2) (n:ℤ)
  let A := (L+B)^2*D
  have H (X : ℕ) (hN : 256≤X) : ∃ Q : ℕ,
      (∀ n : ℕ, X/2<n → n≤X → n % 2 = 0 → c*X≤‖m X Q n‖) ∧
      ∑ n ∈ range (X+1), ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m X Q n‖^2
        ≤ A*(X:ℝ)^(2+(1/2+ε)) := by
    have h256 : (256:ℝ)≤X := by exact_mod_cast hN
    have h1 : (1:ℝ)≤X := by linarith
    have hp : 0<(X:ℝ) := by linarith
    obtain ⟨M,Q,hPQ,hQ,hQM,hMs,hs,hdir,hwidth,hpow,hsize⟩ :=
      cutoffs_at_256 X h256
    have hQx : (Q:ℝ)≤X := ((Nat.cast_le.mpr hQM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
    refine ⟨Q,?_,?_⟩
    · intro n hh hn heven
      have hh' : X≤2*n := by omega
      have hreal : (X:ℝ)≤2*n := by exact_mod_cast hh'
      change _ ≤ ‖fourierCoeff (fun t => (arcModel X (Q:ℝ) Q (majorProfile X) t)^2) (n:ℤ)‖
      rw [arcModel_coeff_eq_majorArcCoefficient Q n hp hs (majorProfile_continuous hp)]
      exact PrimeRelations.explicit_major_two_fifteenths hPQ hp (by linarith) (Nat.cast_le.mpr hn) (Nat.even_iff.mpr heven)
    · let S := (X:ℝ)^(3/4+ε/3)
      have hsup := global_error_of_rational_approximations (F X) (majorProfile X)
        hp (Nat.cast_nonneg Q) hs (hQ.trans_le hQM) hQM hdir hwidth
        (show 0 ≤ B*S from mul_nonneg hB.le (Real.rpow_nonneg hp.le _))
        (A:=L*S)
        (fun i hi b hb => by
          obtain ⟨hq,hqM,_,ha⟩ := mem_majorArcIndices.mp hi
          exact Hloc X i b h256 hq ha ((Nat.cast_le.mpr hqM).trans hMs) hb)
        (fun i hi b _ hminor => by
          obtain ⟨hq,hqM,_,_⟩ := mem_majorArcIndices.mp hi
          exact Hminor hp hq hQ (((Nat.cast_le.mpr hqM).trans hMs).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hminor)
      have hF : MemLp (F X) 2 haarAddCircle := (series_continuous
        (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hV := arcModel_memLp X (Q:ℝ) Q _ (majorProfile_continuous hp) 2
      have hcoeff := finite_coefficient_error (range (X+1)) (F X) (V X Q) hF hV
        (Filter.Eventually.of_forall hsup)
      have hco (n : ℕ) : fourierCoeff (fun t => (F X t)^2) (n:ℤ) =
          ((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ) := mangoldt_series_coefficient h1 n
      simp only [hco] at hcoeff
      apply hcoeff.trans
      calc
        _ ≤ (L*S+B*S)^2 * (D*(X:ℝ)^(1+ε/3)) := mul_le_mul_of_nonneg_left
          (Henergy X Q h1 hQ hQx hs) (sq_nonneg _)
        _ = A*((X:ℝ)^(3/4+ε/3)*(X:ℝ)^(3/4+ε/3)*(X:ℝ)^(1+ε/3)) := by dsimp [A,S]; ring
        _ = _ := by rw [← Real.rpow_add hp,← Real.rpow_add hp]; congr 2; ring
  let gapSize := c-τ
  have hgap : 0<gapSize := sub_pos.mpr ht
  have Apos : 0<A := by dsimp [A]; positivity
  refine ⟨A/gapSize^2,by positivity,?_⟩
  intro X hNX
  have xp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  obtain ⟨Q,hfloor,hmean⟩ := H X hNX
  let Dn := fun n : ℕ => ‖((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n:ℝ):ℂ)-m X Q n‖
  let S := weakTargets τ X
  have sub : S ⊆ range (X+1) := filter_subset _ _
  have gap (n : ℕ) (hn : n∈S) : gapSize*X ≤ Dn n := by
    obtain ⟨upper,half,even,weak⟩ := mem_filter.mp hn
    have hm := hfloor n half (by have := mem_range.mp upper; omega) (Nat.even_iff.mp even)
    have posR : 0 ≤ mangoldtConvolution n := sum_nonneg (fun _ _ => by positivity)
    have ew : Real.exp (-(n:ℝ)/X)≤1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr n.cast_nonneg) xp.le)
    have small := (mul_le_mul_of_nonneg_right ew posR).trans_eq (one_mul _)
    have rev := norm_sub_norm_le (m X Q n) (((Real.exp (-(n:ℝ)/X)*mangoldtConvolution n):ℝ):ℂ)
    rw [norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le posR)] at rev
    dsimp [Dn]
    calc
      gapSize*X = c*X-τ*X := by dsimp [gapSize]; ring
      _ ≤ ‖m X Q n‖ - Real.exp (-(n:ℝ)/X)*mangoldtConvolution n :=
        sub_le_sub hm (small.trans weak)
      _ ≤ _ := rev
  have budget : (S.card:ℝ)*(gapSize*X)^2 ≤ A*(X:ℝ)^(2+(1/2+ε)) := calc
    _ = ∑ _n ∈ S, (gapSize*X)^2 := by simp
    _ ≤ ∑ n ∈ S,(Dn n)^2 := sum_le_sum fun n hn => pow_le_pow_left₀ (by positivity) (gap n hn) 2
    _ ≤ ∑ n ∈ range (X+1),(Dn n)^2 := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ ≤ _ := hmean
  rw [Real.rpow_add xp,Real.rpow_two] at budget
  change (S.card:ℝ) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hgap)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos xp)
  nlinarith only [budget]

theorem weakTargets_explicit_scale (grh : DirichletLZerosOnLine) {ε : ℝ} (he : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ X : ℕ, 256≤X →
      ((weakTargets (1/135) X).card : ℝ) ≤ K*(X:ℝ)^(1/2+ε) :=
  weakTargets_below_major grh he (by norm_num)

theorem weakTargets_bound (grh : DirichletLZerosOnLine) {ε : ℝ} (he : 0<ε) :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∃ N : ℕ, ∀ X≥N,
      ((weakTargets c X).card : ℝ) ≤ K*(X:ℝ)^(1/2+ε) := by
  obtain ⟨K,hK,h⟩ := weakTargets_explicit_scale grh he
  exact ⟨1/135,K,by norm_num,hK,256,h⟩

end PrimeRelations.ShortAnchor
end

section
namespace PrimeRelations.SignedBridge

open Finset MeasureTheory Real

noncomputable def kernel (t : ℝ) : ℝ :=
  sinc (π*t)^2 / (1+4*(π*t)^2)

open scoped ComplexConjugate

noncomputable def box (t : ℝ) : ℂ :=
  ∫ v in (0:ℝ)..1, Complex.exp ((2*((π*t:ℝ):ℂ)*Complex.I)*v)

noncomputable def laplace (t : ℝ) : ℂ :=
  ∫ v : ℝ in Set.Ioi 0, Complex.exp ((-1+2*((π*t:ℝ):ℂ)*Complex.I)*v)

private theorem box_eval (t : ℝ) :
    box t = Complex.exp (((π*t:ℝ):ℂ)*Complex.I)*(sinc (π*t):ℂ) := by
  let x := π*t
  change (∫ v in (0:ℝ)..1, Complex.exp ((2*(x:ℂ)*Complex.I)*v)) = _
  by_cases zero : x = 0
  · change _ = Complex.exp ((x:ℂ)*Complex.I)*(sinc x:ℂ)
    simp [zero]
  have nz : (x:ℂ) ≠ 0 := by exact_mod_cast zero
  let z := (x:ℂ)*Complex.I
  have h2 : (2*(x:ℂ)*Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero nz) Complex.I_ne_zero
  rw [integral_exp_mul_complex h2]
  simp only [Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  change _ = Complex.exp z*(sinc x:ℂ)
  rw [sinc_of_ne_zero zero,Complex.ofReal_div,Complex.ofReal_sin,div_eq_iff h2]
  have hplus : Complex.exp (2*(x:ℂ)*Complex.I) = Complex.exp z*Complex.exp z := by
    rw [← Complex.exp_add]; congr 1; dsimp [z]; ring
  have hneg : Complex.exp z * Complex.exp (-z) = 1 := by rw [← Complex.exp_add]; simp
  have hs : (2:ℂ)*Complex.sin x = (Complex.exp (-z)-Complex.exp z)*Complex.I := by
    simpa [z] using Complex.two_sin (x:ℂ)
  rw [hplus]
  have diff : (2:ℂ)*Complex.sin x*Complex.I = Complex.exp z-Complex.exp (-z) := by
    rw [hs,mul_assoc,Complex.I_mul_I]; ring
  calc
    _ = Complex.exp z*(Complex.exp z-Complex.exp (-z)) := by rw [mul_sub,hneg]
    _ = _ := by rw [← diff]; field_simp [nz]

theorem signed_transform (t : ℝ) :
    (Complex.exp (-(2*((π*t:ℝ):ℂ)*Complex.I)) * box t^2 * conj (laplace t)).re = kernel t := by
  let x : ℝ := π*t
  let z := (x:ℂ)*Complex.I
  have lap : laplace t = (1-2*z)⁻¹ := by
    unfold laplace
    rw [integral_exp_mul_complex_Ioi (by simp [Complex.mul_re])]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    change -1/(-1+2*(x:ℂ)*Complex.I) = _
    rw [show (-1+2*(x:ℂ)*Complex.I) = -(1-2*z) by dsimp [z]; ring]
    rw [neg_div_neg_eq,one_div]
  rw [box_eval, lap, mul_pow, ← Complex.exp_nat_mul]
  change (Complex.exp (-(2*(x:ℂ)*Complex.I)) * (Complex.exp ((2:ℕ)*z) * (sinc x:ℂ)^2) *
    conj ((1-2*z)⁻¹)).re = _
  rw [← mul_assoc,← Complex.exp_add,show -(2*(x:ℂ)*Complex.I)+(2:ℕ)*z = 0 by dsimp [z]; ring]
  simp only [Complex.exp_zero,one_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.conj_re,Complex.inv_re]
  have nr : Complex.normSq (1-2*z) = 1+4*x^2 := by
    rw [Complex.normSq_apply]
    simp [z,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]; ring
  rw [nr]
  simp [kernel,x,z,Complex.sub_re,Complex.mul_re,div_eq_mul_inv]

theorem kernel_nonneg (t : ℝ) : 0 ≤ kernel t := by
  unfold kernel
  positivity

theorem kernel_continuous : Continuous kernel := by
  unfold kernel
  exact (by fun_prop : Continuous (fun t : ℝ => sinc (π*t)^2)).div (by fun_prop)
    (fun t => by positivity)

private theorem sinc_lower {x : ℝ} (hx : 0 ≤ x) : 1-x^2/6 ≤ sinc x := by
  obtain rfl | pos := hx.eq_or_lt
  · simp
  rw [sinc_of_ne_zero pos.ne', le_div_iff₀ pos]
  linarith only [sin_ge_sub_cube hx]

private noncomputable def floorAt (b : ℝ) := (1-10*b^2/6)^2/(1+40*b^2)

private theorem kernel_floor {t b : ℝ} (ht : 0 ≤ t) (hb : t ≤ b) (cap : b ≤ 1/4) :
    floorAt b ≤ kernel t := by
  have b0 := ht.trans hb
  have ps : π^2 ≤ (10:ℝ) := by
    nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
  have tb : t^2 ≤ b^2 := pow_le_pow_left₀ ht hb 2
  have xs : (π*t)^2 ≤ 10*b^2 := by
    rw [mul_pow]; exact mul_le_mul ps tb (sq_nonneg _) (by norm_num)
  have b2 : b^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ b0 cap 2
  have nonneg : 0 ≤ 1-10*b^2/6 := by nlinarith only [b2]
  have sinBound := sinc_lower (mul_nonneg Real.pi_pos.le ht)
  have num := pow_le_pow_left₀ nonneg
    (show 1-10*b^2/6 ≤ sinc (π*t) by linarith only [sinBound,xs]) 2
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < 1+4*(π*t)^2)
    (show 1+4*(π*t)^2 ≤ 1+40*b^2 by linarith only [xs]) |>.trans
  exact div_le_div_of_nonneg_right num (by positivity)

theorem two_central_arcs :
    (54/100:ℝ) < 2 * ∫ t in (-(1/4):ℝ)..1/4, kernel t := by
  let edge := fun j : ℕ => (j:ℝ)/24
  have segment (j : ℕ) (hj : j < 6) :
      (1/24:ℝ)*floorAt (edge (j+1)) ≤ ∫ t in edge j..edge (j+1), kernel t := by
    have lj : (j:ℝ)+1 ≤ 6 := by exact_mod_cast (show j+1 ≤ 6 by omega)
    have order : edge j ≤ edge (j+1) := by dsimp [edge]; push_cast; linarith
    have h := intervalIntegral.integral_mono_on (μ:=volume) order
      (f:=fun _ => floorAt (edge (j+1))) (g:=kernel)
      (continuous_const.intervalIntegrable ..) (kernel_continuous.intervalIntegrable ..)
      (fun t ht => kernel_floor (le_trans (by dsimp [edge]; positivity) ht.1) ht.2
        (by dsimp [edge]; push_cast; linarith))
    simpa [intervalIntegral.integral_const,edge,smul_eq_mul,sub_div',
      show ∀ x : ℝ, (x+1)/24-x/24=1/24 by intro x; ring] using h
  have sum := sum_le_sum (fun j (hj : j ∈ range 6) => segment j (mem_range.mp hj))
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ =>
    kernel_continuous.intervalIntegrable ..)] at sum
  have four : (54/100:ℝ) < 4 * (∑ j ∈ range 6, (1/24:ℝ)*floorAt (edge (j+1))) := by
    norm_num [sum_range_succ,floorAt,edge]
  have flip : (∫ t in (-(1/4):ℝ)..0, kernel t) = ∫ t in (0:ℝ)..1/4, kernel t := by
    simpa [kernel, mul_neg, neg_sq] using
      (intervalIntegral.integral_comp_neg (a:=0) (b:=(1/4:ℝ)) (f:=kernel)).symm
  have adjacent := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (kernel_continuous.intervalIntegrable (-(1/4)) 0)
    (kernel_continuous.intervalIntegrable 0 (1/4))
  rw [flip] at adjacent
  have endpoints : edge 6 = 1/4 := by norm_num [edge]
  rw [endpoints,show edge 0 = 0 by norm_num [edge]] at sum
  linarith only [four,sum,adjacent]

end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge

open Real Finset

private theorem normalized_powers {P : ℝ} (hp : 10^20 ≤ P) :
    log P ^ 4 / sqrt P ≤ 47^4 / 10^10 ∧ log P ^ 5 / sqrt P ≤ 47^5 / 10^10 := by
  have positive : 0 < P := by linarith [show (0:ℝ)<10^20 by norm_num]
  let B : ℝ := 10^20
  have bpos : 0 < B := by norm_num [B]
  have l0 : log B ≤ 47 := by
    have h : (10:ℝ) ≤ exp (47/20) :=
      (show (10:ℝ) ≤ ∑ i ∈ range 8, (47/20:ℝ)^i / i.factorial by
        norm_num [sum_range_succ,Nat.factorial]).trans (sum_le_exp_of_nonneg (by norm_num) 8)
    have hh := log_le_iff_le_exp (by norm_num : (0:ℝ)<10) |>.2 h
    rw [show B=(10:ℝ)^20 by rfl,log_pow]; push_cast; linarith
  let u := (log P-log B)/10
  let s := exp u
  have gap : log B ≤ log P := log_le_log bpos hp
  have u0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr gap) (by norm_num)
  have s1 : 1 ≤ s := one_le_exp_iff.mpr u0
  have ls : log P ≤ 47*s := by
    have low : u+1 ≤ s := add_one_le_exp u
    calc
      log P = log B+10*u := by dsimp only [u]; ring
      _ ≤ 47+10*u := add_le_add l0 le_rfl
      _ ≤ _ := by linarith only [low,s1]
  have logs : 0 ≤ log P := log_nonneg (by linarith [show (1:ℝ)≤10^20 by norm_num])
  have expId : s^10 = P/B := by
    rw [show s^10 = exp (10*u) by exact (exp_nat_mul u 10).symm,
      show 10*u = log P-log B by dsimp [u]; ring,exp_sub,exp_log positive,exp_log bpos]
  have root : sqrt P = 10^10*s^5 := by
    have hs : (10:ℝ)^20*s^10=P := by
      rw [expId]; change B*(P/B)=P; field_simp
    apply (sq_eq_sq₀ (sqrt_nonneg P) (by dsimp [s]; positivity)).mp
    rw [sq_sqrt positive.le,← hs]; ring
  have p4 := pow_le_pow_left₀ logs ls 4
  have p5 := pow_le_pow_left₀ logs ls 5
  rw [mul_pow] at p4 p5
  have step : s^4 ≤ s^5 := by simpa [pow_succ (n:=4)] using
    (le_mul_of_one_le_right (by positivity : 0 ≤ s^4) s1)
  constructor
  · rw [div_le_div_iff₀ (sqrt_pos.mpr positive) (by norm_num),root]
    nlinarith only [p4,step]
  · rw [div_le_div_iff₀ (sqrt_pos.mpr positive) (by norm_num),root]
    linarith only [p5]

theorem cubic_replacement_budget {P : ℝ} (hp : 10^20 ≤ P) :
    let L := log P
    let r := L^2/sqrt P
    let d := r*(1.1*L^2+13*L)/4
    4*L*(3*r/4*(3.1*L+13*L*3.2)+3*d^2*(3.1*L)+1.1*L^2*d^3) < 0.068 := by
  intro L r d
  obtain ⟨h4,h5⟩ := normalized_powers hp
  let a := L^4/sqrt P
  let b := d*L
  have aB : a ≤ 47^4/10^10 := h4
  have bB : b ≤ (1.1*47^5+13*47^4)/(4*10^10) := by
    have eq : b=(1.1*(L^5/sqrt P)+13*a)/4 := by dsimp [b,d,r,a]; ring
    rw [eq]; dsimp [a,L]; linarith only [h4,h5]
  have logpos : 0 ≤ L := log_nonneg (by linarith [show (1:ℝ)≤10^20 by norm_num])
  have b0 : 0 ≤ b := by dsimp [b,d,r]; positivity
  have two := pow_le_pow_left₀ b0 bB 2
  have three := pow_le_pow_left₀ b0 bB 3
  calc
    _ = (3*(3.1+13*3.2))*a + (12*3.1)*b^2 + 4.4*b^3 := by
      dsimp only [a,b,d,r]; ring
    _ < _ := by linarith only [aB,two,three]

theorem exceptional_mass_budget {P : ℝ} (hp : 10^20 ≤ P) :
    3*P*(log P)^2*(2*sqrt P+2*log P) < P^2/1000 := by
  have pp : 0 < P := lt_of_lt_of_le (by norm_num) hp
  have lower := log_le_log (by norm_num : (0:ℝ)<2^5) (show (2:ℝ)^5 ≤ P by
    exact le_trans (by norm_num) hp)
  rw [log_pow] at lower
  norm_num only [Nat.cast_ofNat] at lower
  have h3 : 3 ≤ log P := by linarith only [lower,log_two_gt_d9]
  have s0 := sqrt_pos.mpr pp
  have scaled := (div_le_iff₀ s0).mp (normalized_powers hp).1
  have h4 : log P^4 ≤ sqrt P/2000 := by linarith only [scaled,s0]
  have h2 : 9*(log P)^2 ≤ (log P)^4 := by
    have z := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) h3 2
    nlinarith only [mul_le_mul_of_nonneg_right z (sq_nonneg (log P))]
  have ls : log P ≤ sqrt P := by nlinarith only [h4,h2,h3,sq_nonneg (log P-1)]
  calc
    _ ≤ 3*P*(log P)^2*(4*sqrt P) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [ls]
    _ = (4/3)*P*sqrt P*(9*(log P)^2) := by ring
    _ ≤ (4/3)*P*sqrt P*(sqrt P/2000) := by gcongr; exact h2.trans h4
    _ = P^2/1500 := by rw [show (4/3)*P*sqrt P*(sqrt P/2000)=P*(sqrt P)^2/1500 by ring,
                          sq_sqrt pp.le]; ring
    _ < _ := by linarith only [sq_pos_of_pos pp]

theorem log_bridge_range {P : ℝ} (hp : 10^20 ≤ P) : 46 ≤ log P := by
  have num : (2 : ℕ)^664 ≤ (10^20)^10 := by decide +kernel
  have real_bound : (2 : ℝ)^664 ≤ (10^20)^10 := by exact_mod_cast num
  have bound := real_bound.trans (pow_le_pow_left₀ (by norm_num) hp 10)
  have h := log_le_log (by positivity) bound
  rw [log_pow,log_pow] at h; norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_two_gt_d9]

theorem harmonic_replacement_budget {P : ℝ} (hp : 10^20 ≤ P) :
    let L := log P
    let r := L^2/sqrt P
    let d := r*(1.1*L^2+13*L)/4
    4*L*(3*r/4*(3.1*L+13*L*(2+0.34*L))+3*d^2*(3.1*L)+1.1*L^2*d^3) < 0.35 := by
  intro L r d
  obtain ⟨h4,h5⟩ := normalized_powers hp
  let a := L^4/sqrt P
  let c := L^5/sqrt P
  let b := d*L
  have aB : a ≤ 47^4/10^10 := h4
  have cB : c ≤ 47^5/10^10 := h5
  have bB : b ≤ (1.1*47^5+13*47^4)/(4*10^10) := by
    have eq : b=(1.1*c+13*a)/4 := by dsimp [b,d,r,a,c]; ring
    rw [eq]; linarith only [aB,cB]
  have logpos : 0 ≤ L := (by norm_num : (0:ℝ)≤46).trans (log_bridge_range hp)
  have b0 : 0 ≤ b := by dsimp [b,d,r]; positivity
  have two := pow_le_pow_left₀ b0 bB 2
  have three := pow_le_pow_left₀ b0 bB 3
  calc
    _ = (3*(3.1+13*2))*a + (3*13*0.34)*c + (12*3.1)*b^2 + 4.4*b^3 := by
      dsimp only [a,b,c,d,r]; ring
    _ < _ := by linarith only [aB,cB,two,three]

end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge

open Finset Real ArithmeticFunction GoldbachDensity
open scoped ComplexConjugate

noncomputable section

abbrev PrefixGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

private def classPsi (y : ℝ) (q r : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q n r), vonMangoldt n

private def gmFactor (y : ℝ) (q : ℕ) : ℝ :=
  log y ^ 2 / (8 * π) + Real.log q * log y / (2 * π) + 3 / 4 * log y + 1 / 2 * Real.log q

def PrefixGMInput : Prop :=
  PrefixGRH → ∀ (y : ℝ) (q r : ℕ), 100 ≤ y → 3 ≤ q → r.Coprime q →
    |classPsi y q r - y / q.totient| ≤ √y * gmFactor y q

def prefixPhase (q h n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * h * n / q)

private theorem phase_conj (q h n : ℕ) :
    conj (rationalPhase h q n) = prefixPhase q h n := by
  rw [rationalPhase, ← Complex.exp_conj]
  simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_I,
    Complex.conj_ofReal]
  unfold prefixPhase
  congr 1
  ring

private theorem phase_norm (q h n : ℕ) : ‖prefixPhase q h n‖ = 1 := by
  rw [← phase_conj, RCLike.norm_conj, rationalPhase, Complex.norm_exp]
  simp [Complex.div_natCast_re, Complex.mul_re, Complex.mul_im]

private theorem phase_periodic {q : ℕ} (hq : 0 < q) (h n : ℕ) :
    prefixPhase q h n = prefixPhase q h (n % q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn : (n : ℂ) = (n % q : ℕ) + (q : ℂ) * (n / q : ℕ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  unfold prefixPhase
  have e : 2 * (π : ℂ) * Complex.I * h * n / q =
      2 * π * Complex.I * h * (n % q : ℕ) / q +
      ((h * (n / q) : ℕ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    rw [hn]
    field_simp
  rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private def unitsBelow (q : ℕ) := (range q).filter (fun r => r.Coprime q)

private theorem units_card (q : ℕ) : (unitsBelow q).card = q.totient := by
  simp [unitsBelow, Nat.totient_eq_card_coprime, Nat.coprime_comm]

private theorem units_phase_sum {q h : ℕ} (hq : 0 < q) (hc : h.Coprime q) :
    (∑ r ∈ unitsBelow q, prefixPhase q h r) = ((moebius q : ℤ) : ℂ) := by
  simpa only [map_sum, map_intCast, phase_conj, unitsBelow] using
    congrArg (conj : ℂ → ℂ) (coprime_ramanujan_eq_moebius hq hc)

private theorem primeFactors_card_le_phi {q : ℕ} (hq : 0 < q) :
    q.primeFactors.card ≤ q.totient := by
  have sub : q.primeFactors ⊆ Icc 2 (q.totient + 1) := by
    intro p hp
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have le := Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd dvd)
    rw [Nat.totient_prime prime] at le
    exact mem_Icc.mpr ⟨prime.two_le, by omega⟩
  simpa [Nat.card_Icc] using card_le_card sub

private def badMass (y : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Coprime q), vonMangoldt n

private theorem badMass_bound {y : ℝ} {q : ℕ} (hy : 1 ≤ y) (hq : 0 < q) :
    badMass y q ≤ q.totient * (2 * √y) := by
  have hn : 1 ≤ ⌊y⌋₊ := (Nat.le_floor (by exact_mod_cast hy))
  have sub : (Icc 1 ⌊y⌋₊).filter (fun n => ¬ n.Coprime q) ⊆
      (range (⌊y⌋₊ + 1)).filter (fun n => ¬ n.Coprime q) := by
    intro n h
    obtain ⟨hi, hc⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hi).2; omega), hc⟩
  have logfloor := log_le_log (show (0 : ℝ) < ⌊y⌋₊ by exact_mod_cast hn)
    (Nat.floor_le (by linarith : 0 ≤ y))
  have ly : log y ≤ 2 * √y := by
    have h := Real.log_le_self (sqrt_nonneg y)
    rw [Real.log_sqrt (by linarith : 0 ≤ y)] at h
    linarith
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans
    ((Conjectures.Goldbach.FiniteFixedNonunitMangoldt q _ hq hn).trans
      (mul_le_mul (by exact_mod_cast primeFactors_card_le_phi hq) (logfloor.trans ly)
        (log_nonneg (by exact_mod_cast hn)) (by positivity)))

private theorem mod_log_bound {L : ℝ} (hl : 46 ≤ L) {q : ℕ} (hq : 0 < q)
    (hcut : (q : ℝ) ≤ 1.1 * L ^ 2) : Real.log q ≤ 0.18 * L := by
  have hL : 0 < L := by linarith
  have log46 : Real.log 46 ≤ 4 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    exact (show (46 : ℝ) ≤ ∑ i ∈ range 7, (4 : ℝ)^i / i.factorial by
      norm_num [sum_range_succ, Nat.factorial]).trans (sum_le_exp_of_nonneg (by norm_num) 7)
  have ht := log_le_sub_one_of_pos (show 0 < L / 46 by positivity)
  rw [Real.log_div hL.ne' (by norm_num)] at ht
  have h := log_le_log (Nat.cast_pos.mpr hq) hcut
  rw [log_mul (by norm_num) (by positivity), log_pow] at h
  linarith only [h, ht, log46, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.1), hl]

private theorem square_log_term {y H : ℝ} (hy : 1 ≤ y) (h : Real.log y ≤ H) :
    Real.log y ^ 2 / (8 * π) ≤ 0.04 * H^2 := by
  have piBound : 3.14 ≤ π := by linarith only [Real.pi_gt_d4]
  have inv : 1 / (8 * π) ≤ (0.04 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith only [piBound]
  rw [div_eq_inv_mul]
  exact mul_le_mul (by simpa using inv) (pow_le_pow_left₀ (log_nonneg hy) h 2)
    (sq_nonneg _) (by norm_num)

private theorem gm_bound {y H : ℝ} {q : ℕ} (hH : 46 ≤ H) (hy : 1 ≤ y)
    (hyH : log y ≤ H) (hq : 0 < q) (hqH : Real.log q ≤ 0.18 * H) :
    gmFactor y q ≤ 0.088 * H ^ 2 := by
  have hH0 : 0 ≤ H := by linarith
  have ly := log_nonneg hy
  have lq : 0 ≤ Real.log q := log_nonneg (by exact_mod_cast hq)
  have cross := mul_le_mul hqH hyH ly (by positivity : 0 ≤ 0.18 * H)
  have πlo : 3.14 ≤ π := by linarith only [Real.pi_gt_d4]
  have inv : 1 / (2 * π) ≤ (0.16 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith only [πlo]
  have a := square_log_term hy hyH
  have b : Real.log q * log y / (2 * π) ≤ 0.16 * (0.18 * H * H) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul (by simpa using inv) cross (mul_nonneg lq ly) (by norm_num)
  dsimp [gmFactor]
  calc
    _ ≤ 0.04 * H^2 + 0.16 * (0.18 * H * H) + 3/4 * H + 1/2 * (0.18*H) := by
      exact add_le_add (add_le_add (add_le_add a b) (by linarith)) (by linarith)
    _ ≤ _ := by nlinarith only [mul_nonneg hH0 (sub_nonneg.mpr hH), sq_nonneg H]

def rationalPrefixError (q h : ℕ) (y : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, (vonMangoldt n : ℂ) * prefixPhase q h n) -
    ((moebius q : ℤ) : ℂ) * (y / (q.totient : ℝ) : ℝ)

private theorem mod_coprime (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec q n,
    Nat.gcd_comm q n]

private theorem good_fiber {q r : ℕ} (hr : r ∈ unitsBelow q) (y : ℝ) :
    ((Icc 1 ⌊y⌋₊).filter (fun n => n.Coprime q)).filter (fun n => n % q = r) =
      (Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q n r) := by
  obtain ⟨lt, cop⟩ := mem_filter.mp hr
  have rr := Nat.mod_eq_of_lt (mem_range.mp lt)
  ext n
  simp only [mem_filter, Nat.ModEq, rr]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (mod_coprime n q).mp (h.2 ▸ cop)⟩, h.2⟩⟩

private theorem assemble_prefix {q h : ℕ} (hq : 0 < q) (hc : h.Coprime q)
    (y E : ℝ) (hE : ∀ r ∈ unitsBelow q, |classPsi y q r - y / q.totient| ≤ E) :
    ‖rationalPrefixError q h y‖ ≤ q.totient * E + badMass y q := by
  let I := Icc 1 ⌊y⌋₊
  let G := I.filter (fun n => n.Coprime q)
  let B := I.filter (fun n => ¬ n.Coprime q)
  let w := fun n => (vonMangoldt n : ℂ) * prefixPhase q h n
  have good : (∑ n ∈ G, w n) = ∑ r ∈ unitsBelow q, (classPsi y q r : ℂ) * prefixPhase q h r := by
    rw [← sum_fiberwise_of_maps_to (g := fun n => n % q) (t := unitsBelow q)
      (fun n hn => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hq),
        (mod_coprime n q).mpr (mem_filter.mp hn).2⟩) w]
    apply sum_congr rfl
    intro r hr
    rw [classPsi, Complex.ofReal_sum, sum_mul, ← good_fiber hr]
    exact sum_congr rfl fun n hn => by
      dsimp [w]
      rw [phase_periodic hq h n, (mem_filter.mp hn).2]
  have bad : ‖∑ n ∈ B, w n‖ ≤ badMass y q := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro n _
    rw [show ‖w n‖ = _ by exact norm_mul .., phase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg]
  have eqn : rationalPrefixError q h y =
      (∑ r ∈ unitsBelow q, ((classPsi y q r - y / q.totient : ℝ) : ℂ) * prefixPhase q h r) +
      ∑ n ∈ B, w n := by
    unfold rationalPrefixError
    change (∑ n ∈ I, w n) - _ = _
    rw [← sum_filter_add_sum_filter_not I (fun n => n.Coprime q) w, ← units_phase_sum hq hc,
      sum_mul, add_sub_right_comm]
    congr 1
    rw [good, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    rw [Complex.ofReal_sub]; ring
  rw [eqn]
  apply (norm_add_le ..).trans (add_le_add ?_ bad)
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _r ∈ unitsBelow q, E := by
      apply sum_le_sum
      intro r hr
      rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hE r hr
    _ = _ := by simp [units_card]

private theorem class_small_modulus {q r : ℕ} (hq : 0 < q) (hsmall : q ≤ 2)
    (hr : r ∈ unitsBelow q) {y : ℝ} (hy : 100 ≤ y) (grh : PrefixGRH) :
    |classPsi y q r - y / q.totient| ≤ √y * (Real.log y)^2 / (8 * π) + 2 * √y := by
  have f : q.totient = 1 := by interval_cases q <;> decide
  have uniq := card_eq_one.mp ((units_card q).trans f)
  obtain ⟨u, hu⟩ := uniq
  have same : ∀ s ∈ unitsBelow q, s = r := by
    rw [hu] at hr ⊢
    simpa using (mem_singleton.mp hr).symm
  have eqset : (Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q n r) =
      (Icc 1 ⌊y⌋₊).filter (fun n => n.Coprime q) := by
    rw [← good_fiber hr]
    exact filter_true_of_mem fun n hn => same _ (mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt n hq), (mod_coprime n q).mpr (mem_filter.mp hn).2⟩)
  have rh (s : ℂ) (hs : 1 / 2 < s.re) (hne : s ≠ 1) : riemannZeta s ≠ 0 := by
    simpa [DirichletCharacter.LFunction_modOne_eq] using grh 1 1 s hs (Or.inr hne)
  have sch := Conjectures.Goldbach.RhSchoenfeldPsi rh y (by linarith)
  have b := badMass_bound (by linarith : 1 ≤ y) hq
  rw [f, Nat.cast_one, one_mul] at b
  have bn : 0 ≤ badMass y q := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
  have total := sum_filter_add_sum_filter_not (Icc 1 ⌊y⌋₊) (fun n => n.Coprime q) vonMangoldt
  change _ + badMass y q = _ at total
  rw [classPsi, eqset, f, Nat.cast_one, div_one]
  rw [abs_le] at sch ⊢
  constructor <;> linarith

private theorem prefix_below_100 {q h : ℕ} (hq : 0 < q) (hc : h.Coprime q)
    {y H : ℝ} (hy : 0 ≤ y) (hsmall : y ≤ 100) (hH : 46 ≤ H) :
    ‖rationalPrefixError q h y‖ ≤ 0.09 * q.totient * √y * H^2 := by
  have f : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have bound_log : Real.log 100 ≤ 5 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    exact (show (100 : ℝ) ≤ ∑ i ∈ range 7, (5 : ℝ)^i / i.factorial by
      norm_num [sum_range_succ, Nat.factorial]).trans (sum_le_exp_of_nonneg (by norm_num) 7)
  have mass : ‖∑ n ∈ Icc 1 ⌊y⌋₊, (vonMangoldt n : ℂ) * prefixPhase q h n‖ ≤ y * 5 := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _n ∈ Icc 1 ⌊y⌋₊, (5 : ℝ) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn1, hny⟩ := mem_Icc.mp hn
        rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans ((log_le_log (by exact_mod_cast hn1)
          (((Nat.cast_le.mpr hny).trans (Nat.floor_le hy)).trans hsmall)).trans bound_log)
      _ ≤ _ := by
        simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        gcongr
        exact Nat.floor_le hy
  have mu : ‖((moebius q : ℤ) : ℂ)‖ ≤ (q.totient : ℝ) := by
    rw [← units_phase_sum hq hc]
    exact (norm_sum_le ..).trans_eq (by simp [phase_norm, units_card])
  have model : ‖((moebius q : ℤ) : ℂ) * ((y / q.totient : ℝ) : ℂ)‖ ≤ y := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (q.totient : ℝ) * (y / q.totient) := mul_le_mul_of_nonneg_right mu (by positivity)
      _ = y := by field_simp [show (q.totient : ℝ) ≠ 0 by linarith]
  have rootle : √y ≤ 10 := by nlinarith [sq_sqrt hy, sqrt_nonneg y]
  have yroot : y ≤ 10 * √y := by nlinarith [mul_nonneg (sqrt_nonneg y) (sub_nonneg.mpr rootle), sq_sqrt hy]
  have coeff : 60 ≤ 0.09 * (q.totient : ℝ) * H^2 := by
    have hs : (46 : ℝ)^2 ≤ H^2 := by gcongr
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr f) (sq_nonneg H)]
  calc
    _ ≤ y * 5 + y := (norm_sub_le ..).trans (add_le_add mass model)
    _ ≤ 60 * √y := by linarith
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right coeff (sqrt_nonneg y) using 1; ring

private theorem class_envelope {q r : ℕ} {y H : ℝ} (hq : 0 < q) (hr : r ∈ unitsBelow q)
    (gm : PrefixGMInput) (grh : PrefixGRH) (hy100 : 100 ≤ y) (hH : 46 ≤ H)
    (ly : Real.log y ≤ H) (lq : Real.log q ≤ 0.18 * H) :
    |classPsi y q r - y / q.totient| ≤ √y * (0.088 * H^2) := by
    have hy1 : 1 ≤ y := by linarith only [hy100]
    have H0 : 0 ≤ H := by linarith only [hH]
    by_cases large : 3 ≤ q
    · exact (gm grh y q r hy100 large (mem_filter.mp hr).2).trans
        (mul_le_mul_of_nonneg_left (gm_bound hH hy1 ly hq lq) (sqrt_nonneg y))
    · apply (class_small_modulus hq (by omega) hr hy100 grh).trans
      rw [show √y * (Real.log y)^2 / (8 * π) + 2 * √y =
        √y * ((Real.log y)^2 / (8 * π) + 2) by ring]
      apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg y)
      nlinarith only [square_log_term hy1 ly, mul_nonneg H0 (sub_nonneg.mpr hH), hH]

private theorem absorb_bad_mass {f s H : ℝ} (hf : 0 ≤ f) (hs : 0 ≤ s) (hH : 46 ≤ H) :
    f * (s * (0.088 * H^2)) + f * (2*s) ≤ 0.09 * f * s * H^2 := by
  have H0 : 0 ≤ H := by linarith only [hH]
  have c : 0.088 * H^2 + 2 ≤ 0.09 * H^2 := by
    nlinarith only [mul_nonneg H0 (sub_nonneg.mpr hH), hH]
  calc
    _ = (f*s) * (0.088 * H^2 + 2) := by ring
    _ ≤ (f*s) * (0.09 * H^2) := mul_le_mul_of_nonneg_left c (mul_nonneg hf hs)
    _ = _ := by ring

private theorem prefix_above_100 (gm : PrefixGMInput) (grh : PrefixGRH)
    {q h : ℕ} {y H : ℝ} (hq : 0 < q) (hc : h.Coprime q) (hy100 : 100 ≤ y)
    (hH : 46 ≤ H) (ly : Real.log y ≤ H) (lq : Real.log q ≤ 0.18 * H) :
    ‖rationalPrefixError q h y‖ ≤ 0.09 * q.totient * √y * H^2 := by
  have base := assemble_prefix hq hc y (√y * (0.088 * H^2))
    (fun r hr => class_envelope hq hr gm grh hy100 hH ly lq)
  have b := badMass_bound (by linarith only [hy100] : 1 ≤ y) hq
  exact base.trans ((add_le_add (le_refl _) b).trans
    (absorb_bad_mass (Nat.cast_nonneg q.totient) (sqrt_nonneg y) hH))

theorem rational_prefix_discrepancy (gm : PrefixGMInput) (grh : PrefixGRH)
    {P y : ℝ} {q h : ℕ} (hP : 10^20 ≤ P) (hy : 0 ≤ y) (hq : 0 < q)
    (hc : h.Coprime q) (cut : (q : ℝ) ≤ 1.1 * (Real.log P)^2) :
    ‖rationalPrefixError q h y‖ ≤
      0.09 * q.totient * √y * (Real.log P + max 0 (Real.log (y / P)))^2 := by
  let H := Real.log P + max 0 (Real.log (y / P))
  have hl := log_bridge_range hP
  have L_le : Real.log P ≤ H := by dsimp [H]; linarith only [le_max_left 0 (Real.log (y / P))]
  have hH := hl.trans L_le
  by_cases small : y ≤ 100
  · exact prefix_below_100 hq hc hy small hH
  have hy100 : 100 ≤ y := (lt_of_not_ge small).le
  have hPpos : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have ly : Real.log y ≤ H := by
    dsimp [H]
    rw [Real.log_div (by linarith only [hy100] : y ≠ 0) hPpos.ne']
    linarith only [le_max_right 0 (Real.log y - Real.log P)]
  have lq : Real.log q ≤ 0.18 * H := (mod_log_bound hl hq cut).trans
    (mul_le_mul_of_nonneg_left L_le (by norm_num))
  exact prefix_above_100 gm grh hq hc hy100 hH ly lq

open MeasureTheory

theorem rational_prefix_abel (q h : ℕ) {X : ℝ} (hX : 0 ≤ X)
    (w dw : ℝ → ℂ) (hw : ∀ x, HasDerivAt w (dw x) x) (hdw : Continuous dw) :
    let M := ((moebius q : ℤ) : ℂ) / q.totient
    (∑ n ∈ Icc 1 ⌊X⌋₊, w n * ((vonMangoldt n : ℂ) * prefixPhase q h n)) -
        M * (∫ x in (0:ℝ)..X, w x) =
      w X * rationalPrefixError q h X -
        ∫ x in (0:ℝ)..X, dw x * rationalPrefixError q h x := by
  intro M
  let c := fun n : ℕ => (vonMangoldt n : ℂ) * prefixPhase q h n
  let A := fun x : ℝ => ∑ n ∈ Icc 1 ⌊x⌋₊, c n
  have trim (N : ℕ) (g : ℕ → ℂ) (hg : g 0 = 0) :
      ∑ n ∈ Icc 0 N, g n = ∑ n ∈ Icc 1 N, g n := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, hg, zero_add, ← Icc_add_one_left_eq_Ioc]
    rfl
  have D : deriv w = dw := funext fun x => (hw x).deriv
  have hi : IntegrableOn (deriv w) (Set.Icc 0 X) := D ▸ hdw.integrableOn_Icc
  have abel := sum_mul_eq_sub_integral_mul c hX (fun t _ => (hw t).differentiableAt) hi
  simp_rw [D, trim _ c (by simp [c]), trim _ (fun n => w n * c n) (by simp [c])] at abel
  rw [← intervalIntegral.integral_of_le hX] at abel
  change (∑ n ∈ Icc 1 ⌊X⌋₊, w n * c n) =
    w X * A X - ∫ t in (0:ℝ)..X, dw t * A t at abel
  have lin (x : ℝ) : HasDerivAt (fun t : ℝ => M * (t : ℂ)) M x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul M
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := X) (fun x _ => hw x) (fun x _ => lin x)
    (hdw.intervalIntegrable ..) (intervalIntegrable_const)
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, intervalIntegral.integral_mul_const] at ibp
  have eqE (x : ℝ) : rationalPrefixError q h x = A x - M * (x : ℂ) := by
    dsimp only [rationalPrefixError, A, c, M]
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have ia : IntervalIntegrable (fun x => dw x * A x) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hX).mpr
      (integrableOn_mul_sum_Icc c (m:=1) (a:=0) (b:=X) le_rfl hdw.integrableOn_Icc)
  have ib : IntervalIntegrable (fun x : ℝ => dw x * (M * (x : ℂ))) volume 0 X :=
    (hdw.mul (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable ..
  change (∑ n ∈ Icc 1 ⌊X⌋₊, w n * c n) - _ = _
  simp_rw [eqE, mul_sub]
  rw [intervalIntegral.integral_sub ia ib, abel, mul_comm M (∫ x in (0:ℝ)..X, w x), ibp]
  ring

private theorem box_prefix_envelope (gm : PrefixGMInput) (grh : PrefixGRH)
    {P x : ℝ} {q h : ℕ} (hP : 10^20 ≤ P) (hx : 0 ≤ x) (hxP : x ≤ P)
    (hq : 0 < q) (hc : h.Coprime q) (cut : (q : ℝ) ≤ 1.1 * (Real.log P)^2) :
    ‖rationalPrefixError q h x‖ ≤ 0.09 * q.totient * √P * (Real.log P)^2 := by
  have pp : 0 < P := lt_of_lt_of_le (by norm_num) hP
  have ln : Real.log (x/P) ≤ 0 :=
    Real.log_nonpos (div_nonneg hx pp.le) ((div_le_one pp).mpr hxP)
  have bound := rational_prefix_discrepancy gm grh hP hx hq hc cut
  rw [max_eq_left ln, add_zero] at bound
  exact bound.trans (by gcongr)

private theorem scaled_exp_deriv (P x : ℝ) (z : ℂ) :
    HasDerivAt (fun y : ℝ => Complex.exp (z * ((y/P : ℝ) : ℂ)))
      (Complex.exp (z * ((x/P : ℝ) : ℂ)) * (z / P)) x := by
  have castD : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h := ((castD.div_const (P : ℂ)).const_mul z).cexp
  simp_rw [Complex.ofReal_div]
  simpa only [div_eq_mul_inv, one_mul] using h

theorem rational_box_discrepancy (gm : PrefixGMInput) (grh : PrefixGRH)
    {P : ℝ} {q h : ℕ} (hP : 10^20 ≤ P) (hq : 0 < q) (hc : h.Coprime q)
    (cut : (q : ℝ) ≤ 1.1 * (Real.log P)^2) (t : ℝ) :
    ‖(∑ n ∈ Icc 1 ⌊P⌋₊, Complex.exp ((2 * ((π*t : ℝ) : ℂ) * Complex.I) *
        ((n / P : ℝ) : ℂ)) * ((vonMangoldt n : ℂ) * prefixPhase q h n)) -
      (((moebius q : ℤ) : ℂ) / q.totient) * (P : ℂ) * box t‖ ≤
      0.09 * q.totient * √P * (Real.log P)^2 * (1 + 2*π*|t|) := by
  have pp : 0 < P := lt_of_lt_of_le (by norm_num) hP
  let E := 0.09 * q.totient * √P * (Real.log P)^2
  let z : ℂ := 2 * ((π*t : ℝ) : ℂ) * Complex.I
  let W := fun x : ℝ => Complex.exp (z * (x : ℂ))
  let w := fun x : ℝ => W (x/P)
  let dw := fun x : ℝ => w x * (z / P)
  have hw (x : ℝ) : HasDerivAt w (dw x) x := scaled_exp_deriv P x z
  have hdw : Continuous dw := by
    exact (continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)).mul continuous_const
  have wn (x : ℝ) : ‖w x‖ = 1 := by simp [w, W, z, Complex.norm_exp, Complex.mul_re]
  have zn : ‖z‖ = 2 * π * |t| := by
    simp [z, Real.norm_eq_abs, abs_of_pos pi_pos, mul_assoc]
  have D (x : ℝ) : ‖dw x‖ = 2*π*|t|/P := by
    simp only [dw, norm_mul, wn, norm_div, zn, Complex.norm_real, Real.norm_of_nonneg pp.le, one_mul]
  have bound (x : ℝ) (hx : 0 ≤ x) (hxp : x ≤ P) : ‖rationalPrefixError q h x‖ ≤ E :=
    box_prefix_envelope gm grh hP hx hxp hq hc cut
  have intBound : ‖∫ x in (0:ℝ)..P, dw x * rationalPrefixError q h x‖ ≤
      (2*π*|t|/P * E) * |P-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le pp.le] at hx
    rw [norm_mul, D]
    exact mul_le_mul_of_nonneg_left (bound x hx.1.le hx.2) (by positivity)
  have model : (∫ x in (0:ℝ)..P, w x) = (P : ℂ) * box t := by
    change (∫ x in (0:ℝ)..P, W (x/P)) = _
    rw [intervalIntegral.integral_comp_div W pp.ne', zero_div, div_self pp.ne']
    rfl
  let M := ((moebius q : ℤ) : ℂ) / q.totient
  change ‖(∑ n ∈ Icc 1 ⌊P⌋₊, w n * _) - M * (P : ℂ) * box t‖ ≤ _
  rw [mul_assoc M, ← model, rational_prefix_abel q h pp.le w dw hw hdw]
  apply (norm_sub_le ..).trans
  rw [norm_mul, wn, one_mul]
  calc
    _ ≤ E + (2*π*|t|/P * E) * |P-0| := add_le_add (bound P pp.le le_rfl) intBound
    _ = E * (1 + 2*π*|t|) := by rw [sub_zero, abs_of_pos pp]; field_simp

end
end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.Certificate

open Finset

def check (f : ℕ → ℕ → Bool) (start len code : ℕ) : Bool :=
  match len with
  | 0 => true
  | k+1 => f start (code % 1024) && check f (start+1) k (code/1024)

def Covers (f : ℕ → ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∃ a, f i a = true

theorem checked (f : ℕ → ℕ → Bool) (lo len code : ℕ) (ok : check f lo len code = true) :
    Covers f lo (lo+len) := by
  induction len generalizing lo code with
  | zero => intro i h₁ h₂; omega
  | succ k ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    intro i hi hj
    by_cases h : i = lo
    · exact h ▸ ⟨_,ha⟩
    · exact ih (lo+1) (code/1024) hb i (by omega) (by omega)

theorem join {f : ℕ → ℕ → Bool} {lo mid hi : ℕ} (a : Covers f lo mid) (b : Covers f mid hi) :
    Covers f lo hi := fun i hl hh => by
  by_cases e : i < mid
  · exact a i hl e
  · exact b i (by omega) hh

def divisibleAt (M i _ : ℕ) := M % (i+1) == 0

private theorem coprime_test {M n B : ℕ} (hn : 2 ≤ n) (hb : n ≤ B^2)
    (cover : Covers (divisibleAt M) 0 B) (h : (M % n).gcd n = 1) : n.Prime := by
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0<n) hp
  have hB : n.minFac ≤ B := by nlinarith only [hs,hb]
  have hmin := (Nat.minFac_prime (by omega : n≠1)).two_le
  obtain ⟨a,ha⟩ := cover (n.minFac-1) (by omega) (by omega)
  have ha' := of_decide_eq_true (p := M % ((n.minFac-1)+1) = 0) ha
  rw [show n.minFac-1+1 = n.minFac by omega] at ha'
  have dd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_of_mod_eq_zero ha')
  rw [Nat.gcd_rec n M,h] at dd
  have := Nat.dvd_one.mp dd
  omega

def primeCheck (m100 m10000 n : ℕ) : Bool :=
  if n ≤ 10 then n == 2 || n == 3 || n == 5 || n == 7
  else if n ≤ 100 then (2520 % n).gcd n == 1
  else if n ≤ 10000 then (m100 % n).gcd n == 1
  else decide (n ≤ 100000000) && ((m10000 % n).gcd n == 1)

theorem primeCheck_sound {A B : ℕ} (ha : Covers (divisibleAt A) 0 100)
    (hb : Covers (divisibleAt B) 0 10000) (n : ℕ) (ok : primeCheck A B n = true) : n.Prime := by
  unfold primeCheck at ok
  split_ifs at ok with h10 h100 h10000
  · simp only [Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with ((rfl|rfl)|rfl)|rfl <;> decide
  · exact coprime_test (by omega) (by omega : n ≤ 10^2)
      (checked (divisibleAt 2520) 0 10 0 (by decide)) (beq_iff_eq.mp ok)
  · exact coprime_test (by omega) (by omega : n ≤ 100^2) ha (beq_iff_eq.mp ok)
  · obtain ⟨h,hh⟩ := Bool.and_eq_true_iff.mp ok
    exact coprime_test (by omega) (by simpa using of_decide_eq_true h : n ≤ 10000^2) hb (beq_iff_eq.mp hh)

def small (f : ℕ → Bool) (i q : ℕ) : Bool :=
  let p := 7+2*i
  decide (3<q ∧ q<p ∧ 3<p+3-q ∧ p+3-q<p) && f q && f (p+3-q)

def gaps (f : ℕ → Bool) (i a : ℕ) : Bool :=
  let c := a+2*(i+1)
  decide (3 ≤ a ∧ c ≤ 40000) && f a && f c

def blocks (f : ℕ → Bool) (i a : ℕ) : Bool :=
  decide (a<10000) && f (40000+10000*i+a)

theorem all_to_limit (f : ℕ → Bool) (sound : ∀ n, f n = true → n.Prime)
    (hs : Covers (small f) 0 24997) (hg : Covers (gaps f) 0 10000)
    (hb : Covers (blocks f) 0 9996) :
    ∀ p : ℕ, 7 ≤ p → p ≤ 100000000 → p.Prime → witnessed (support p) p := by
  intro p hp hmax pp
  have op := pp.odd_of_ne_two (by omega)
  have mem {v : ℕ} (hpr : v.Prime) (hl : 3 ≤ v) (hh : v < p) : v ∈ support p :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hh.le⟩,hpr,hpr.odd_of_ne_two (by omega)⟩
  by_cases low : p ≤ 50000
  · let i := (p-7)/2
    have hi : p = 7+2*i := by obtain ⟨a,e⟩ := op; dsimp [i]; omega
    obtain ⟨q,hq⟩ := hs i (by omega) (by omega)
    simp only [small, Bool.and_eq_true, decide_eq_true_eq, ← hi] at hq
    obtain ⟨⟨⟨h1,h2,h3,h4⟩,hq⟩,hr⟩ := hq
    exact ⟨3,mem Nat.prime_three (by decide) (by omega),q,mem (sound q hq) (by omega) h2,
      p+3-q,mem (sound _ hr) (by omega) h4,by omega,h2,h4,by omega⟩
  · let j := (p-40000)/10000 - 1
    have hj : j < 9996 := by dsimp [j]; omega
    obtain ⟨o,ho⟩ := hb j (by omega) hj
    simp only [blocks, Bool.and_eq_true, decide_eq_true_eq] at ho
    let b := 40000+10000*j+o
    have pb : b.Prime := sound b ho.2
    have hbp : b < p := by dsimp [b,j]; have := ho.1; omega
    have hgap : p-b ≤ 20000 := by dsimp [b,j]; omega
    let i := (p-b)/2-1
    have hdist : p = b + 2*(i+1) := by
      have ob := pb.odd_of_ne_two (by dsimp [b]; omega)
      obtain ⟨x,hx⟩ := ob
      obtain ⟨y,hy⟩ := op
      dsimp [i]; omega
    obtain ⟨a,ha⟩ := hg i (by omega) (by dsimp [i]; omega)
    simp only [gaps, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨⟨hal,hcu⟩,ha⟩,hc⟩ := ha
    exact ⟨a,mem (sound a ha) hal (by omega),b,mem pb (by dsimp [b]; omega) hbp,
      a+2*(i+1),mem (sound _ hc) (by omega) (by omega),by omega,hbp,by omega,by omega⟩

theorem rank_through_limit (cover : ∀ p : ℕ, 7 ≤ p → p ≤ 100000000 → p.Prime →
    witnessed (support p) p) : ∀ m : ℕ, 5 ≤ m → m ≤ 100000000 → rankGoal m := by
  intro m hm hbound
  apply rank_of_triangles hm
  intro p hp
  obtain ⟨h5,hp⟩ := mem_erase.mp hp
  obtain ⟨h3,hp⟩ := mem_erase.mp hp
  obtain ⟨hpm,pp,op⟩ := mem_filter.mp hp
  obtain ⟨hp3,hpM⟩ := mem_Icc.mp hpm
  obtain ⟨k,hk⟩ := op
  obtain ⟨a,ha,b,hb,c,hc,h⟩ := cover p (by omega) (hpM.trans hbound) pp
  exact ⟨a,support_mono hpM ha,b,support_mono hpM hb,c,support_mono hpM hc,h⟩

end PrimeRelations.Certificate
end

section
namespace PrimeRelations

open Finset MeasureTheory
open scoped Classical

noncomputable def missingDiff (p H : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 H).filter fun d => Even d ∧
    ¬∃ a ∈ support (p-1), ∃ c ∈ support (p-1), a+d=c

theorem missingDiff_of_exception {p u : ℕ} (hu : 2≤u) (lt : u<p) (pp : p.Prime)
    (bad : ¬ witnessed (support p) p) :
    Nat.primeCounting p ≤ (missingDiff p (p-u)).card + Nat.primeCounting u + 1 := by
  classical
  let s := p.primesLE \ u.primesLE
  have inTop : p∈s := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,pp⟩,
    fun h => (not_le.mpr lt) (Nat.mem_primesLE.mp h).1⟩
  have bound {b : ℕ} (hb : b ∈ s.erase p) : u<b ∧ b<p ∧ b.Prime := by
    obtain ⟨hne,hb'⟩ := mem_erase.mp hb
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hb'
    obtain ⟨hl,pb⟩ := Nat.mem_primesLE.mp hm
    exact ⟨lt_of_not_ge (fun e => hn (Nat.mem_primesLE.mpr ⟨e,pb⟩)),lt_of_le_of_ne hl hne,pb⟩
  have inj := card_le_card_of_injOn (s := s.erase p) (t := missingDiff p (p-u))
    (fun b => p-b) (by
      intro b hb
      obtain ⟨lb,hlt,pb⟩ := bound hb
      have ob := pb.odd_of_ne_two (by omega)
      have op := pp.odd_of_ne_two (by omega)
      have ev : Even (p-b) := by
        obtain ⟨j,hj⟩ := ob
        obtain ⟨k,hk⟩ := op
        exact ⟨k-j,by omega⟩
      change p-b ∈ missingDiff p (p-u)
      simp only [missingDiff,mem_filter,mem_Icc]
      refine ⟨⟨by omega,by omega⟩,ev,?_⟩
      rintro ⟨a,ha,c,hc,e⟩
      have mb : b∈support p := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hlt.le⟩,pb,ob⟩
      exact bad ⟨a,support_mono (Nat.sub_le ..) ha,b,mb,c,support_mono (Nat.sub_le ..) hc,
        by have := (mem_Icc.mp (mem_filter.mp ha).1).2; omega,hlt,
        by have := (mem_Icc.mp (mem_filter.mp hc).1).2; omega,by omega⟩)
    (by intro a ha b hb e; change p-a=p-b at e; have := (bound ha).2.1; have := (bound hb).2.1; omega)
  rw [card_erase_of_mem inTop,show s.card = Nat.primeCounting p - Nat.primeCounting u by
    rw [show s=p.primesLE \ u.primesLE by rfl,card_sdiff_of_subset (Nat.primesLE_mono lt.le),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]] at inj
  omega

def piEstimate (K : ℝ) : Prop := ∀ n : ℕ, 2657≤n →
    |(Nat.primeCounting n : ℝ) - ((∫ t in (2:ℝ)..(n:ℝ), 1/Real.log t)+K)| ≤
      Real.sqrt n * Real.log n / (8*Real.pi)

private theorem logIntegral_interval {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    IntervalIntegrable (fun t : ℝ => 1/Real.log t) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply continuousOn_const.div
  · apply Real.continuousOn_log.mono
    intro t ht
    exact ne_of_gt (by linarith [ht.1] : 0<t)
  · intro t ht
    exact (Real.log_pos (lt_of_lt_of_le ha ht.1)).ne'

theorem schoenfeld_missing_differences {K : ℝ} (estimate : piEstimate K)
    {p u : ℕ} (lo : 2657≤u) (lt : u<p) (pp : p.Prime)
    (width : Real.sqrt p * (Real.log p)^2 ≤ (p:ℝ)-u)
    (bad : ¬ witnessed (support p) p) :
    (11/12 : ℝ) * ((p:ℝ)-u) / Real.log p - 1 ≤ ((missingDiff p (p-u)).card : ℝ) := by
  let L := Real.log (p:ℝ)
  let E := Real.sqrt p * L / (8*Real.pi)
  have pu : (u:ℝ)≤p := by exact_mod_cast lt.le
  have u2 : (2:ℝ)≤u := by exact_mod_cast (by omega : 2≤u)
  have lp : 0<L := Real.log_pos (by linarith)
  have elog := Real.log_le_log (by linarith : (0:ℝ)<u) pu
  have er : Real.sqrt u * Real.log u / (8*Real.pi) ≤ E := by
    dsimp [E,L]
    gcongr
  have fu := abs_le.mp (estimate u lo)
  have fp := abs_le.mp (estimate p (lo.trans lt.le))
  have combine := intervalIntegral.integral_add_adjacent_intervals
    (logIntegral_interval (by norm_num : (1:ℝ)<2) u2)
    (logIntegral_interval (by linarith : (1:ℝ)<u) pu)
  have lower : ((p:ℝ)-u)/L ≤ ∫ t in (u:ℝ)..(p:ℝ), 1/Real.log t := by
    have mono := intervalIntegral.integral_mono_on (μ:=volume) pu
      (continuous_const.intervalIntegrable ..) (logIntegral_interval (by linarith) pu)
      (fun t ht => one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1]))
        (Real.log_le_log (by linarith [ht.1]) ht.2))
    simpa [L,div_eq_mul_inv] using mono
  have count : ((p:ℝ)-u)/L - 2*E ≤ (Nat.primeCounting p : ℝ)-Nat.primeCounting u := by
    have fpl : -E ≤ (Nat.primeCounting p : ℝ) -
        ((∫ t in (2:ℝ)..(p:ℝ),1/Real.log t)+K) := fp.1
    linarith only [fpl,fu.2,er,combine,lower]
  have loss : 2*E ≤ ((p:ℝ)-u)/(12*L) := by
    have hw : Real.sqrt p * L^2 ≤ (p:ℝ)-u := width
    have hpi := Real.pi_gt_three
    have step : Real.sqrt p*L/(8*Real.pi) ≤ Real.sqrt p*L/24 :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) lp.le) (by norm_num) (by linarith)
    apply (le_div_iff₀ (by positivity : 0<12*L)).mpr
    have step' := mul_le_mul_of_nonneg_right step (by positivity : 0≤24*L)
    dsimp [E]
    nlinarith only [step',hw]
  have comb : (Nat.primeCounting p : ℝ) ≤ (missingDiff p (p-u)).card + (Nat.primeCounting u:ℝ) + 1 := by
    exact_mod_cast missingDiff_of_exception (by omega) lt pp bad
  change 11/12*((p:ℝ)-u)/L - 1 ≤ _
  rw [mul_div_assoc]
  rw [show ((p:ℝ)-u)/(12*L)=(((p:ℝ)-u)/L)/12 by ring] at loss
  linarith only [loss,count,comb]

end PrimeRelations
end

section
namespace PrimeRelations.SignedBridge

open Finset Real

private theorem totient_floor (q : ℕ) :
    q ≤ (if 2 ∣ q then 2 else 1)*q.totient^2 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp =>
    cases j with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have pos : 1 ≤ p^k := Nat.pow_pos hp.pos
      by_cases two : p=2
      · subst p
        rw [ite_eq_left (dvd_pow_self 2 (Nat.succ_ne_zero k)),pow_succ 2 k]
        norm_num only [Nat.reduceSub,mul_one]
        nlinarith [Nat.mul_le_mul_left (2^k) pos]
      · have big : 3 ≤ p := by have := hp.two_le; omega
        have odd := hp.odd_of_ne_two two
        have nd : ¬ 2 ∣ p^(k+1) := by
          exact fun h => odd.not_two_dvd_nat (Nat.prime_two.dvd_of_dvd_pow h)
        rw [ite_eq_right nd,one_mul,mul_pow,pow_succ p k]
        have fac : p ≤ (p-1)^2 := by
          have sub : p-1+1=p := by omega
          nlinarith [Nat.mul_le_mul_left (p-1) (show 2≤p-1 by omega)]
        have extra : p^k ≤ (p^k)^2 := by nlinarith [Nat.mul_le_mul_left (p^k) pos]
        exact Nat.mul_le_mul extra fac
  | coprime a b ha hb cop ia ib =>
    rw [Nat.totient_mul cop,mul_pow]
    have either : 2 ∣ a*b ↔ 2 ∣ a ∨ 2 ∣ b := Nat.prime_two.dvd_mul
    by_cases ea : 2 ∣ a
    · have eb : ¬2 ∣ b := fun h => Nat.prime_two.not_dvd_one
        (cop ▸ Nat.dvd_gcd ea h)
      simp only [ite_eq_left ea] at ia
      simp only [ite_eq_right eb,one_mul] at ib
      rw [ite_eq_left (dvd_mul_of_dvd_left ea b)]
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul ia ib
    · simp only [ite_eq_right ea,one_mul] at ia
      by_cases eb : 2 ∣ b
      · simp only [ite_eq_left eb] at ib
        rw [ite_eq_left (dvd_mul_of_dvd_right eb a)]
        simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul ia ib
      · simp only [ite_eq_right eb,one_mul] at ib
        rw [ite_eq_right (fun h => (either.mp h).elim ea eb),one_mul]
        exact Nat.mul_le_mul ia ib

theorem totient_square_bound (q : ℕ) : q ≤ 2*q.totient^2 := by
  refine (totient_floor q).trans ?_
  split_ifs <;> omega

theorem reciprocal_totient_squares (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, 1/(q.totient:ℝ)^2) ≤ 2*(1+log Q) := by
  have point (q : ℕ) (hq : q ∈ Icc 1 Q) : 1/(q.totient:ℝ)^2 ≤ 2*(q:ℝ)⁻¹ := by
    have q0 : 0 < q := (mem_Icc.mp hq).1
    have f0 : 0 < q.totient := Nat.totient_pos.mpr q0
    have bound : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast totient_square_bound q
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [bound]
  have cap := harmonic_le_one_add_log Q
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at cap
  exact (sum_le_sum point).trans (by rw [← mul_sum]; linarith only [cap])

private theorem reciprocal_root_sum (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, 1/sqrt q) ≤ 2*sqrt Q := by
  induction Q with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have nn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have np : (0:ℝ) < ↑(n+1:ℕ) := by positivity
    have inc : sqrt n ≤ sqrt (n+1:ℕ) := sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have s := sq_sqrt np.le
    have u := sq_sqrt nn
    have step : 1/sqrt (n+1:ℕ) ≤ 2*(sqrt (n+1:ℕ)-sqrt n) := by
      rw [div_le_iff₀ (sqrt_pos.mpr np)]
      nlinarith only [s,u,sq_nonneg (sqrt (n+1:ℕ)-sqrt n),
        (show (↑(n+1:ℕ):ℝ) = n+1 by push_cast; rfl)]
    linarith only [step,ih]

theorem reciprocal_totients (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, 1/(q.totient:ℝ)) ≤ 2*sqrt (2*Q) := by
  have point (q : ℕ) (hq : q∈Icc 1 Q) : 1/(q.totient:ℝ) ≤ sqrt 2*(1/sqrt q) := by
    have qp : 0 < q := (mem_Icc.mp hq).1
    have fp := Nat.totient_pos.mpr qp
    have zr : (0:ℝ) ≤ q.totient := Nat.cast_nonneg _
    have sq : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by exact_mod_cast totient_square_bound q
    have rt := sqrt_le_sqrt sq
    rw [sqrt_mul (by norm_num),sqrt_sq zr] at rt
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [rt]
  have total := sum_le_sum point
  rw [← mul_sum] at total
  rw [sqrt_mul (by norm_num)]
  exact total.trans (by linarith only [mul_le_mul_of_nonneg_left (reciprocal_root_sum Q) (sqrt_nonneg 2)])

end PrimeRelations.SignedBridge
end

section
namespace PrimeRelations.SignedBridge.Moment

theorem member_dvd_selected {k base bits j : ℕ} (range : j < 2^k)
    (mem : bits.testBit j = true) : base+2*j ∣ selectedProd k base bits := by
  induction k generalizing base bits j with
  | zero =>
    have h : j=0 := by simpa using range
    subst j
    simp [selectedProd, mem]
  | succ k ih =>
    have nonempty : bits ≠ 0 := by intro eq; simp [eq] at mem
    rw [selectedProd, ite_eq_right_iff.mpr (fun h => (nonempty h).elim)]
    by_cases left : j < 2^k
    · apply dvd_mul_of_dvd_left (ih left ?_)
      simp [Nat.one_shiftLeft, left, mem]
    · have jrange : j-2^k < 2^k := by rw [pow_succ] at range; omega
      have hj : 2^k+(j-2^k)=j := by omega
      have bit : (bits >>> 2^k).testBit (j-2^k) = true := by
        simpa only [Nat.testBit_shiftRight,hj] using mem
      have id : base+2*j = (base+2*2^k)+2*(j-2^k) := by omega
      rw [id]
      exact dvd_mul_of_dvd_right (ih jrange bit) _

theorem member_dvd_range (k base : ℕ) {j : ℕ} (hj : j < 2^k) :
    base+j ∣ rangeProd k base := by
  induction k generalizing base j with
  | zero =>
    have h : j=0 := by simpa using hj
    simp [rangeProd, h]
  | succ k ih =>
    rw [rangeProd]
    by_cases small : j < 2^k
    · exact dvd_mul_of_dvd_left (ih base small) _
    · have jr : j-2^k < 2^k := by rw [pow_succ] at hj; omega
      rw [show base+j=(base+2^k)+(j-2^k) by omega]
      exact dvd_mul_of_dvd_right (ih _ jr) _

theorem coprime_of_inverse {a m inverse : ℕ} (ok : (a*inverse) % m = 1) :
    a.Coprime m := by
  have d₁ := Nat.gcd_dvd_left a m
  have d₂ := Nat.gcd_dvd_right a m
  have d₃ : a.gcd m ∣ a*inverse := dvd_mul_of_dvd_left d₁ _
  have d₄ : a.gcd m ∣ (a*inverse) % m := (Nat.dvd_mod_iff d₂).mpr d₃
  rw [ok] at d₄
  exact Nat.dvd_one.mp d₄

theorem selected_prime {k base bits b m prod j : ℕ} (range : j < 2^k)
    (mem : bits.testBit j = true) (lo : 2 ≤ base+2*j) (hi : base+2*j ≤ b^2)
    (factors : ∀ q : ℕ, q.Prime → q ≤ b → q ∣ m)
    (subset : selectedProd k base bits ∣ prod) (unit : prod.Coprime m) :
    (base+2*j).Prime := by
  let v := base+2*j
  by_contra bad
  have size := Nat.minFac_sq_le_self (show 0<v by dsimp [v]; omega) bad
  have limit : v.minFac ≤ b := by
    have hv : v ≤ b^2 := hi
    nlinarith only [size,hv]
  have pf := Nat.minFac_prime (show v ≠ 1 by dsimp [v]; omega)
  have left := (Nat.minFac_dvd v).trans ((member_dvd_selected range mem).trans subset)
  have div := Nat.dvd_gcd left (factors _ pf limit)
  rw [show prod.gcd m = 1 from unit] at div
  have h := Nat.dvd_one.mp div
  exact pf.ne_one h

theorem range_factors (k : ℕ) (q : ℕ) (pq : q.Prime) (hq : q ≤ 2^k) :
    q ∣ rangeProd k 1 := by
  have pos := pq.pos
  have h := member_dvd_range k 1 (j:=q-1) (by omega)
  simpa only [show 1+(q-1)=q by omega] using h

theorem balanced_factorial (k n : ℕ) :
    rangeProd k (n+1) * n.factorial = (n+2^k).factorial := by
  induction k generalizing n with
  | zero => simp [rangeProd,Nat.factorial_succ]
  | succ k ih =>
    rw [rangeProd, show n+1+2^k = n+2^k+1 by omega]
    calc
      _ = rangeProd k (n+2^k+1) * (rangeProd k (n+1) * n.factorial) := by ring
      _ = _ := by rw [ih,ih,pow_succ]; congr 1; omega

theorem coverMod_factors (k : ℕ) (q : ℕ) (pq : q.Prime) (hq : q ≤ 2^k) :
    q ∣ coverMod k := by
  induction k with
  | zero => have := pq.two_le; simp only [pow_zero] at hq; omega
  | succ k ih =>
    rw [coverMod]
    by_cases small : q ≤ 2^k
    · exact dvd_mul_of_dvd_left (ih small) _
    · let n : ℕ := 2^k
      have fact : rangeProd k 1 = n.factorial := by simpa [n] using balanced_factorial k 0
      have prod : rangeProd k (n+1) = (n+n).choose n * n.factorial := by
        apply Nat.mul_right_cancel n.factorial_pos
        rw [Nat.add_choose_mul_factorial_mul_factorial]
        exact balanced_factorial k n
      have hq' : q ≤ n+n := by dsimp [n]; rw [pow_succ] at hq; omega
      have prim := pq.dvd_choose_add (lt_of_not_ge small) (lt_of_not_ge small) hq'
      apply dvd_mul_of_dvd_right _ _
      change q ∣ rangeProd k (n+1) / rangeProd k 1
      rw [prod,fact,Nat.mul_div_cancel _ n.factorial_pos]
      exact prim

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.ShortAnchor

open Finset ArithmeticFunction GoldbachDensityTransfer

def lowerPair (p a : ℕ) : Prop :=
  ∃ b c : ℕ, b.Prime ∧ c.Prime ∧ b < p ∧ c < p ∧ p+a=b+c

theorem no_lower_pair_mass {p a : ℕ} (h : 1≤p) (bad : ¬lowerPair p a) :
    mangoldtConvolution (p+a) ≤
      2*(Chebyshev.psi (p+a : ℕ)-Chebyshev.theta (p+a : ℕ)+Chebyshev.psi a)*Real.log (p+a : ℕ) := by
  classical
  let n := p+a
  let L := Real.log (n:ℝ)
  let high := fun k : ℕ => if k.Prime then 0 else vonMangoldt k
  let low := fun k : ℕ => if k≤a then vonMangoldt k else 0
  let wrong := fun k => high k + low k
  have one : (1:ℝ)≤n := by exact_mod_cast (by dsimp [n]; omega : 1≤n)
  have lpos : 0≤L := Real.log_nonneg one
  have bound (k : ℕ) (hk : k≤n) : vonMangoldt k≤L := by
    by_cases hz : k=0
    · simpa [hz] using lpos
    exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hz))
      (by exact_mod_cast hk))
  have wpos (k : ℕ) : 0≤wrong k := by
    simp only [wrong,high,low]; split_ifs <;> positivity
  have wbad (k : ℕ) (hk : ¬k.Prime ∨ k≤a) : vonMangoldt k≤wrong k := by
    rcases hk with hh | hh <;> simp only [wrong,high,low] <;> split_ifs <;> simp_all [vonMangoldt_nonneg]
  have point (k : ℕ) (hk : k∈range (n+1)) : vonMangoldt k * vonMangoldt (n-k) ≤
      wrong k*L+wrong (n-k)*L := by
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    have m := Nat.sub_le n k
    by_cases b : ¬k.Prime ∨ k≤a
    · exact (mul_le_mul (wbad k b) (bound _ m) vonMangoldt_nonneg (wpos _)).trans
        (le_add_of_nonneg_right (mul_nonneg (wpos _) lpos))
    · have rest : ¬(n-k).Prime ∨ n-k≤a := by
        by_contra! poss
        push Not at b
        exact bad ⟨k,n-k,b.1,poss.1,by dsimp [n] at *; omega,by dsimp [n] at *; omega,
          by dsimp [n] at *; omega⟩
      rw [mul_comm (vonMangoldt k)]
      exact (mul_le_mul (wbad _ rest) (bound _ hkn) vonMangoldt_nonneg (wpos _)).trans
        (le_add_of_nonneg_left (mul_nonneg (wpos _) lpos))
  have hi : ∑ k ∈ range (n+1), high k = Chebyshev.psi n - Chebyshev.theta n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
    rw [show range (n+1) = insert 0 (Ioc 0 n) by ext k; simp,sum_insert (by simp)]
    simp only [high,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add,ite_not]
  have lo : ∑ k ∈ range (n+1), low k = Chebyshev.psi a := by
    have sub : range (a+1) ⊆ range (n+1) := range_mono (by dsimp [n]; omega)
    rw [← sum_subset sub (fun i _hi hn => by
      have hi' : a < i := by have := mt mem_range.mpr hn; omega
      simp [low,not_le.mpr hi'])]
    rw [show range (a+1)=insert 0 (Ioc 0 a) by ext k; simp,sum_insert (by simp)]
    simp only [low,Nat.zero_le,ite_true,ArithmeticFunction.map_zero,zero_add,Chebyshev.psi,Nat.floor_natCast]
    exact sum_congr rfl fun k hk => ite_eq_left (mem_Ioc.mp hk).2
  have reflect_sum : (∑ k ∈ range (n+1), wrong (n-k)) = ∑ k ∈ range (n+1), wrong k := by
    simpa using sum_range_reflect wrong (n+1)
  have all := sum_le_sum point
  rw [sum_add_distrib,← sum_mul,← sum_mul,reflect_sum] at all
  simp only [wrong,sum_add_distrib,hi,lo] at all
  exact all.trans_eq (by ring)

theorem no_lower_pair_bound {p a : ℕ} (h : 1≤p) (bad : ¬lowerPair p a) :
    mangoldtConvolution (p+a) ≤
      2*(2*Real.sqrt (p+a : ℕ)*Real.log (p+a : ℕ) +
        ((a:ℝ)+1)*Real.log (p+a : ℕ))*Real.log (p+a : ℕ) := by
  let n := p+a
  have one : (1:ℝ)≤n := by exact_mod_cast (by dsimp [n]; omega : 1≤n)
  have lpos := Real.log_nonneg one
  have endMass : Chebyshev.psi a ≤ ((a:ℝ)+1)*Real.log n := by
    rw [Chebyshev.psi,Nat.floor_natCast]
    calc
      _ ≤ ∑ _k ∈ Ioc 0 a, Real.log n := sum_le_sum fun k hk => vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (mem_Ioc.mp hk).1)
          (by exact_mod_cast ((mem_Ioc.mp hk).2.trans (show a≤n by dsimp [n]; omega))))
      _ = (a:ℝ)*Real.log n := by simp
      _ ≤ _ := by linarith
  exact (no_lower_pair_mass h bad).trans (by
    change 2*(Chebyshev.psi n-Chebyshev.theta n+Chebyshev.psi a)*Real.log n ≤ _
    gcongr
    exact Chebyshev.psi_sub_theta_le one)

end PrimeRelations.ShortAnchor
end

section
namespace PrimeRelations.ShortAnchor

open Finset GoldbachDensityTransfer
open scoped Classical

noncomputable def badAnchors (p H : ℕ) : Finset ℕ := by
  classical
  exact (H.primesLE.erase 2).filter fun a => ¬ lowerPair p a

theorem badAnchors_le_weak {p H : ℕ} (pp : p.Prime) (h7 : 7≤p) (hH : H<p) {c : ℝ}
    (budget : let X := ((2*p:ℕ):ℝ)
      2 * (2*Real.sqrt X*Real.log X + ((H:ℝ)+1)*Real.log X) * Real.log X ≤ c*X) :
    (badAnchors p H).card ≤ (weakTargets c (2*p)).card := by
  classical
  have cover (a : ℕ) (hab : a ∈ badAnchors p H) : p+a ∈ weakTargets c (2*p) := by
    obtain ⟨ha,bad⟩ := mem_filter.mp hab
    obtain ⟨ne,hin⟩ := mem_erase.mp ha
    obtain ⟨al,pa⟩ := Nat.mem_primesLE.mp hin
    have lt := pa.two_le
    have oddSum := (pp.odd_of_ne_two (by omega)).add_odd (pa.odd_of_ne_two ne)
    have nu : ((p+a:ℕ):ℝ)≤(2*p:ℕ) := by exact_mod_cast (by omega : p+a≤2*p)
    have pos : (0:ℝ)<(p+a:ℕ) := by exact_mod_cast (by omega : 0<p+a)
    have L : 0≤Real.log (p+a:ℕ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤p+a))
    have logmono := Real.log_le_log pos nu
    have hbad := no_lower_pair_bound (a:=a) (by omega : 1≤p) bad
    simp only [weakTargets,mem_filter,mem_range]
    refine ⟨by omega,by omega,oddSum,hbad.trans (le_trans ?_ budget)⟩
    gcongr
  exact card_le_card_of_injOn (fun a => p+a) cover (fun a _ b _ h => Nat.add_left_cancel h)

theorem finite_anchor_test (grh : DirichletLZerosOnLine) {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ (p H : ℕ), 128≤p → p.Prime → H<p →
      (let X := ((2*p:ℕ):ℝ)
       270*(2*Real.sqrt X*Real.log X + ((H:ℝ)+1)*Real.log X)*Real.log X ≤ X) →
      K*((2*p:ℕ):ℝ)^(1/2+ε) < ((H.primesLE.erase 2).card:ℝ) →
      ∃ a ∈ H.primesLE.erase 2, lowerPair p a := by
  classical
  obtain ⟨K,pos,weak⟩ := weakTargets_explicit_scale grh hε
  refine ⟨K,pos,?_⟩
  intro p H hp pp small budget many
  have cap := badAnchors_le_weak pp (by omega : 7≤p) small (c:=1/135) (by
    dsimp only at budget ⊢
    linarith only [budget])
  have less := (le_trans (Nat.cast_le.mpr cap) (weak (2*p) (by omega))).trans_lt many
  by_contra! bad
  have all : badAnchors p H=H.primesLE.erase 2 := by
    ext a
    simp only [badAnchors,mem_filter,and_iff_left_iff_imp]
    exact bad a
  rw [all] at less
  exact (lt_irrefl _ less)

theorem finite_test_gap {X : ℝ} (lo : 200000000≤X) (hi : X≤10^10) (H : ℕ) :
    X < 270*(2*Real.sqrt X*Real.log X + ((H:ℝ)+1)*Real.log X)*Real.log X := by
  have xp : 0<X := by linarith
  have exp16 : Real.exp 16 < X := by
    have e3 : Real.exp 1<3 := by linarith [Real.exp_one_lt_d9]
    have e16 := pow_lt_pow_left₀ e3 (Real.exp_pos 1).le (by decide : (16:ℕ)≠0)
    rw [← Real.exp_nat_mul] at e16
    norm_num at e16
    linarith
  have log16 : 16<Real.log X := (Real.lt_log_iff_exp_lt xp).mpr exp16
  have root : Real.sqrt X≤100000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num at hi ⊢; exact hi⟩
  have l2 : 256<(Real.log X)^2 := by nlinarith [sq_nonneg (Real.log X-16)]
  have grow : Real.sqrt X<540*(Real.log X)^2 := by linarith
  have mass := mul_lt_mul_of_pos_left grow (Real.sqrt_pos.mpr xp)
  have extra : 0≤((H:ℝ)+1)*(Real.log X)^2 := by positivity
  nlinarith only [mass,Real.sq_sqrt xp.le,extra]

private theorem sq_le_two_pow (k : ℕ) (hk : 4≤k) : k^2≤2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ 2 k]
    nlinarith [Nat.mul_le_mul_right k hk]

theorem eventual_short_anchor_majority (grh : DirichletLZerosOnLine) :
    ∃ P : ℕ, ∀ p : ℕ, P≤p → p.Prime →
      ∃ H : ℕ, H<p ∧ H^4≤p^3 ∧ p^3≤(64*H)^4 ∧
        2*(badAnchors p H).card < (H.primesLE.erase 2).card := by
  obtain ⟨c,K,hc,hK,N,weak⟩ := weakTargets_bound grh (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨k₀,hk₀⟩ := exists_nat_gt (max (400000/c) (10000*(K+1)))
  let start := max (max k₀ 4) N
  refine ⟨2^(8*start),?_⟩
  intro p hp pp
  let k := Nat.log 2 p / 8
  have hp0 := pp.pos
  have ks : start≤k := by
    have loglo := (Nat.le_log_iff_pow_le (by decide : 1<2) pp.ne_zero).mpr hp
    dsimp [k]; omega
  have k4 : 4≤k := (le_max_right _ _).trans ((le_max_left _ _).trans ks)
  have k0 : k₀≤k := (le_max_left _ _).trans ((le_max_left _ _).trans ks)
  let t : ℕ := 2^k
  have powlo : t^8 ≤ p := by
    rw [show t^8=2^(8*k) by dsimp [t]; rw [← pow_mul]; congr 1; omega]
    exact (Nat.le_log_iff_pow_le (by decide : 1<2) pp.ne_zero).mp (by dsimp [k]; omega)
  have powhi : p < 256*t^8 := by
    have bound := Nat.lt_pow_succ_log_self (by decide : 1<2) p
    have lim : Nat.log 2 p + 1 ≤ 8*k+8 := by dsimp [k]; omega
    refine bound.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) lim).trans_eq ?_)
    rw [pow_add,show 8*k=k*8 by omega,pow_mul]; dsimp [t]; ring
  have t16 : 16≤t := Nat.pow_le_pow_right (by decide : 0<2) k4
  have kt : k^2≤t := sq_le_two_pow k k4
  have klet : k≤t := by nlinarith
  have tpow : t ≤ t^8 := Nat.le_self_pow (by decide) _
  have h7 : 7≤p := by omega
  have nle : N ≤ 2*p := by have := (le_max_right (max k₀ 4) N).trans ks; omega
  let H := t^6
  have Hsmall : H<p := lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1<t) (by decide : 6<8)) powlo
  let X := 2*p
  have xnat : X≤512*t^8 := by dsimp [X]; omega
  have xup : (X:ℝ)≤512*(t:ℝ)^8 := by exact_mod_cast xnat
  have xlo : (t:ℝ)^8≤(X:ℝ) := by exact_mod_cast (by dsimp [X]; omega : t^8≤X)
  have tr : 1≤(t:ℝ) := by exact_mod_cast (by omega : 1≤t)
  have tpos : 0<(t:ℝ) := by linarith
  have kr : 4≤(k:ℝ) := by exact_mod_cast k4
  have sqr : (k:ℝ)^2 ≤ (t:ℝ) := by exact_mod_cast kt
  have ck : 400000 < c*k := by
    have hk : 400000/c < (k:ℝ) := (le_max_left _ _).trans_lt (hk₀.trans_le (by exact_mod_cast k0))
    linarith only [(div_lt_iff₀ hc).mp hk]
  have Kk : 10000*(K+1) < (k:ℝ) :=
    (le_max_right _ _).trans_lt (hk₀.trans_le (by exact_mod_cast k0))
  have logX : Real.log (X:ℝ) ≤ 11*k := by
    have expUp : X ≤ 2^(8*k+9) := by
      rw [pow_add,show 8*k=k*8 by omega,pow_mul]; dsimp [t] at xnat; omega
    have posX : 0<(X:ℝ) := by dsimp [X]; positivity
    have le := Real.log_le_log posX (show (X:ℝ) ≤ (2:ℝ)^(8*k+9) by exact_mod_cast expUp)
    rw [Real.log_pow] at le
    push_cast at le
    have l2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_nonneg (show 0≤8*(k:ℝ)+9 by positivity) (sub_nonneg.mpr l2)]
  have sqrtX : Real.sqrt (X:ℝ) ≤ 32*(t:ℝ)^4 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, xup.trans (by nlinarith [show 0≤(t:ℝ)^8 by positivity])⟩
  have budget : 2*(2*Real.sqrt (X:ℝ)*Real.log X + ((H:ℝ)+1)*Real.log X)*Real.log X ≤ c*X := by
    have lpos : 0≤Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (by dsimp [X]; omega : 1≤X))
    have t6 : (1:ℝ)≤(t:ℝ)^6 := one_le_pow₀ tr
    have comp : (t:ℝ)^4≤(t:ℝ)^6 := pow_le_pow_right₀ tr (by decide)
    have hpref : 2*Real.sqrt (X:ℝ)+(H:ℝ)+1 ≤ 66*(t:ℝ)^6 := by
      dsimp [H]; push_cast; linarith
    have lg2 := pow_le_pow_left₀ lpos logX 2
    have rate : 15972*(k:ℝ)^2 ≤ c*(t:ℝ)^2 := by
      have tk : (k:ℝ)≤t := by exact_mod_cast klet
      have ct := mul_le_mul_of_nonneg_left tk hc.le
      nlinarith only [sqr,mul_nonneg (by linarith only [ct,ck] : 0≤c*(t:ℝ)-15972) tpos.le]
    calc
      _ = 2*(2*Real.sqrt (X:ℝ)+(H:ℝ)+1)*(Real.log (X:ℝ))^2 := by ring
      _ ≤ 2*(66*(t:ℝ)^6)*(11*(k:ℝ))^2 := by gcongr
      _ = (t:ℝ)^6*(15972*(k:ℝ)^2) := by ring
      _ ≤ (t:ℝ)^6*(c*(t:ℝ)^2) := mul_le_mul_of_nonneg_left rate (by positivity)
      _ = c*(t:ℝ)^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left xlo hc.le
  have wx := weak X nle
  have wup : ((weakTargets c X).card:ℝ) ≤ 512*K*(t:ℝ)^5 := by
    have root := Real.rpow_le_rpow (Nat.cast_nonneg X) xup (by norm_num : 0≤(1/2+1/8:ℝ))
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul tpos.le] at root
    norm_num at root
    have cf : (512:ℝ)^(5/8:ℝ)≤512 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    calc
      _ ≤ K*(X:ℝ)^(1/2+1/8:ℝ) := wx
      _ ≤ K*(512*(t:ℝ)^5) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        norm_num at *
        exact root.trans (mul_le_mul_of_nonneg_right cf (by positivity))
      _ = _ := by ring
  have h4H : 4≤H := by have := Nat.le_self_pow (by decide : 6≠0) t; dsimp [H]; omega
  have cheb := Chebyshev.pi_ge_of_four_le h4H
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1<H) : (1:ℝ)<H))] at cheb
  have logH : Real.log (H:ℝ) = 6*k*Real.log 2 := by
    dsimp [H,t]
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast; ring
  rw [logH] at cheb
  have cn : (t:ℝ)^6 ≤ H.primeCounting*(6*k) := by
    have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    apply le_of_mul_le_mul_right (a:=Real.log 2) _ l2
    dsimp [H] at cheb; push_cast at cheb
    linarith only [cheb]
  have in2 : 2∈H.primesLE := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have card2 := card_erase_add_one in2
  rw [Nat.primesLE_card_eq_primeCounting] at card2
  have ar : (H.primeCounting:ℝ) = ((H.primesLE.erase 2).card:ℝ)+1 := by exact_mod_cast card2.symm
  have more : 2*(weakTargets c X).card < (H.primesLE.erase 2).card := by
    by_contra! hn
    have cc : (H.primeCounting:ℝ) ≤ 1024*K*t^5+1 := by
      rw [ar]
      linarith [show ((H.primesLE.erase 2).card:ℝ)≤2*(weakTargets c X).card by exact_mod_cast hn]
    have prod := mul_le_mul_of_nonneg_right cc (show 0≤6*(k:ℝ) by positivity)
    have kt' : 6144*K*(k:ℝ)+6*k < t := by nlinarith [mul_pos (sub_pos.mpr Kk) (show 0<(k:ℝ) by positivity)]
    have sep := mul_lt_mul_of_pos_right kt' (show 0<(t:ℝ)^5 by positivity)
    have one5 := one_le_pow₀ (n:=5) tr
    nlinarith only [cn,prod,sep,mul_nonneg (show 0≤6*(k:ℝ) by positivity) (sub_nonneg.mpr one5)]
  have fail := badAnchors_le_weak pp h7 Hsmall budget
  refine ⟨H,Hsmall,?_,?_,lt_of_le_of_lt (Nat.mul_le_mul_left 2 fail) more⟩
  · calc
      H^4 = (t^8)^3 := by dsimp [H]; ring
      _ ≤ p^3 := Nat.pow_le_pow_left powlo _
  · calc
      p^3 ≤ (256*t^8)^3 := Nat.pow_le_pow_left powhi.le _
      _ = (64*H)^4 := by dsimp [H]; ring

theorem eventual_short_anchor (grh : DirichletLZerosOnLine) :
    ∃ P : ℕ, ∀ p : ℕ, P≤p → p.Prime →
      ∃ a : ℕ, a.Prime ∧ Odd a ∧ a<p ∧ a^4≤p^3 ∧ lowerPair p a := by
  classical
  obtain ⟨P,hP⟩ := eventual_short_anchor_majority grh
  refine ⟨P,fun p hp pp => ?_⟩
  obtain ⟨H,Hsmall,power,_,more⟩ := hP p hp pp
  have ex : ∃ a ∈ H.primesLE.erase 2, lowerPair p a := by
    by_contra! bad
    have all : badAnchors p H=H.primesLE.erase 2 := by
      ext a
      simp only [badAnchors,mem_filter,and_iff_left_iff_imp]
      exact bad a
    rw [all] at more
    omega
  obtain ⟨a,ha,repr⟩ := ex
  obtain ⟨ha2,ha⟩ := mem_erase.mp ha
  obtain ⟨ale,pa⟩ := Nat.mem_primesLE.mp ha
  refine ⟨a,pa,pa.odd_of_ne_two ha2,ale.trans_lt Hsmall,?_,repr⟩
  calc
    a^4 ≤ H^4 := Nat.pow_le_pow_left ale _
    _ ≤ p^3 := power

end PrimeRelations.ShortAnchor
end

section
namespace PrimeRelations

open Finset
open scoped Classical

noncomputable def exceptional (t : ℕ) : Finset ℕ := by
  classical
  exact (support (2*t)).filter (fun p => t < p ∧ ¬ witnessed (support p) p)

theorem exceptional_times_support (t : ℕ) :
    (exceptional t).card * (support t).card ≤ t := by
  classical
  let code := fun x : ℕ × ℕ => (x.1-x.2)/2
  have bounds {p a : ℕ} (hp : p ∈ exceptional t) (ha : a ∈ support t) :
      t < p ∧ p ≤ 2*t ∧ a ≤ t ∧ 2*code (p,a) = p-a := by
    obtain ⟨hp₀,hp₁,_⟩ := mem_filter.mp hp
    obtain ⟨hp₂,_,⟨u,hu⟩⟩ := mem_filter.mp hp₀
    obtain ⟨ha₂,_,⟨v,hv⟩⟩ := mem_filter.mp ha
    obtain ⟨_,hpt⟩ := mem_Icc.mp hp₂
    obtain ⟨_,hat⟩ := mem_Icc.mp ha₂
    exact ⟨hp₁,hpt,hat,by dsimp [code]; omega⟩
  have rulesOut {p q a b : ℕ} (hp : p ∈ exceptional t) (hq : q ∈ exceptional t)
      (ha : a ∈ support t) (hb : b ∈ support t) (hlt : q < p)
      (he : code (p,a) = code (q,b)) : False := by
    obtain ⟨htp,_,hat,hd⟩ := bounds hp ha
    obtain ⟨htq,_,hbt,hd'⟩ := bounds hq hb
    have mq : q ∈ support p := by
      obtain ⟨mq,_⟩ := mem_filter.mp hq
      obtain ⟨lq,pq⟩ := mem_filter.mp mq
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp lq).1,hlt.le⟩,pq⟩
    exact (mem_filter.mp hp).2.2 ⟨b,support_mono htp.le hb,q,mq,a,support_mono htp.le ha,
      by omega,hlt,by omega,by omega⟩
  have h := card_le_card_of_injOn (s := exceptional t ×ˢ support t) (t := Icc 1 t) code
    (by
      rintro ⟨p,a⟩ hpa
      obtain ⟨hp,ha⟩ := mem_product.mp hpa
      obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds hp ha
      change 2*code (p,a) = p-a at h₄
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
    (by
      rintro ⟨p,a⟩ hpa ⟨q,b⟩ hqb he
      obtain ⟨hp,ha⟩ := mem_product.mp hpa
      obtain ⟨hq,hb⟩ := mem_product.mp hqb
      have ep : p = q := by
        rcases lt_trichotomy p q with h | h | h
        · exact (rulesOut hq hp hb ha h he.symm).elim
        · exact h
        · exact (rulesOut hp hq ha hb h he).elim
      obtain ⟨htp,_,hat,hd⟩ := bounds hp ha
      obtain ⟨htq,_,hbt,hd'⟩ := bounds hq hb
      change 2*code (p,a) = p-a at hd
      change 2*code (q,b) = q-b at hd'
      exact Prod.ext ep (show a=b by omega))
  simpa using h

theorem exceptional_card_le {t : ℕ} (ht : 4 ≤ t) :
    ((exceptional t).card : ℝ) ≤ 2 * Real.log t / Real.log 2 := by
  classical
  have eqS : support t = t.primesLE.erase 2 := by
    ext p
    simp only [support,mem_filter,mem_Icc,mem_erase,Nat.primesLE_eq_filter_range,mem_range]
    constructor
    · rintro ⟨⟨ha,hb⟩,pp,_⟩
      exact ⟨by omega,by omega,pp⟩
    · rintro ⟨h2,hp,pp⟩
      have hmin := pp.two_le
      exact ⟨⟨by omega,by omega⟩,pp,pp.odd_of_ne_two h2⟩
  have two : 2 ∈ t.primesLE := by
    simp [Nat.primesLE_eq_filter_range, Nat.prime_two, show 2<t+1 by omega]
  have three : 3 ∈ support t := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,by decide⟩
  have pos := card_pos.mpr ⟨3,three⟩
  have size : t.primesLE.card ≤ 2*(support t).card := by
    have eqc := congrArg Finset.card eqS
    rw [card_erase_of_mem two] at eqc
    omega
  have hprod : ((exceptional t).card:ℝ) * (support t).card ≤ t := by
    exact_mod_cast exceptional_times_support t
  have ltlog : 0 < Real.log (t:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<t))
  have pi := Chebyshev.pi_ge_of_four_le ht
  rw [← Nat.primesLE_card_eq_primeCounting,div_le_iff₀ ltlog] at pi
  have size' : (t.primesLE.card:ℝ) ≤ 2*(support t).card := by exact_mod_cast size
  have pi' := pi.trans (mul_le_mul_of_nonneg_right size' ltlog.le)
  have hlow := mul_le_mul_of_nonneg_left pi' (Nat.cast_nonneg (α:=ℝ) (exceptional t).card)
  have hupp := mul_le_mul_of_nonneg_right hprod ltlog.le
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  apply le_of_mul_le_mul_right (a := (t:ℝ)) _ (by exact_mod_cast (by omega : 0<t))
  nlinarith only [hlow,hupp]

end PrimeRelations
end
