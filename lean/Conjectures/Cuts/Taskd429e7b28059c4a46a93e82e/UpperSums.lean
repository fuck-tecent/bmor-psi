import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.FourPoleEven
import Conjectures.Goldbach.GmUnsmoothPsiAp

section
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole Even4AP.FourPoleEven

noncomputable section

namespace PrimeAP

/- The four-pole estimate used below is from
Conjectures.Cuts.Taskdb224990207d55f40b279c8c.FourPoleEven.
For prime moduli the prime-power correction vanishes and all nonprincipal
characters are primitive. It suffices to check the resulting quadratic at
one radius per modulus, then compare its growth with the exponential. -/

/-- Starting point of the analytic bound for the given prime modulus. -/
def upperCut (q : ℕ) : ℕ :=
  match q with
  | 3 => 10520000000000
  | 5 => 9521000000000
  | 7 => 9332000000000
  | 11 => 9280000000000
  | 13 => 9286000000000
  | 17 => 9306000000000
  | 19 => 9316000000000
  | 23 => 9331000000000
  | 29 => 9345000000000
  | 31 => 9347000000000
  | 37 => 9350000000000
  | 41 => 9349000000000
  | 43 => 9347000000000
  | 47 => 9344000000000
  | 53 => 9336000000000
  | 59 => 9326000000000
  | 61 => 9322000000000
  | 67 => 9311000000000
  | 71 => 9302000000000
  | 73 => 9298000000000
  | 79 => 9285000000000
  | 83 => 9276000000000
  | 89 => 9263000000000
  | 97 => 9244000000000
  | 101 => 9235000000000
  | 103 => 9230000000000
  | _ => 10000000000000

namespace SharpBase

private def radius (q : ℕ) : ℕ := Nat.sqrt (upperCut q)

def core (Q L f : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Q * L - 0.4865 * L + 0.6280 * Q -
    0.7286 + 6.688676 / f

theorem core_poly (Q L f : ℝ) (hQ : 0 ≤ Q) (hL : 0 ≤ L) :
    core Q L f ≤
      0.159156 * L ^ 2 + 0.318311 * Q * L - 0.4865 * L + 0.6280 * Q -
        0.7286 + 6.688676 / f := by
  have h1 : 1 / (2 * Real.pi) ≤ (0.159156 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d6]
  have h2 : 1 / Real.pi ≤ (0.318311 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d6]
  unfold core
  gcongr

theorem core_raise {Q L f t Z : ℝ} (hQ : Q ≤ 5) (hL : L ≤ 14) (ht : 0 ≤ t)
    (hZ : core Q L f ≤ Z) : core Q (L + t) f ≤ Z + 7 * t + 0.2 * t ^ 2 := by
  have hp : 0 < 2 * Real.pi := by positivity
  have h1 : (1 / (2 * Real.pi)) * (2 * L * t + t ^ 2) ≤ 0.16 * (28 * t + t ^ 2) := by
    have h1' : 1 / (2 * Real.pi) ≤ (0.16 : ℝ) := by
      rw [div_le_iff₀ hp]
      linarith only [Real.pi_gt_d4]
    apply le_trans _ (mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ 28 * t + t ^ 2))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hL ht]
  have h2 : (1 / Real.pi) * (Q * t) ≤ 0.32 * (5 * t) := by
    have h2' : 1 / Real.pi ≤ (0.32 : ℝ) := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith only [Real.pi_gt_d4]
    apply le_trans _ (mul_le_mul_of_nonneg_right h2' (by positivity : 0 ≤ 5 * t))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ ht) (by positivity)
  unfold core at *
  linarith only [h1, h2, hZ, ht, sq_nonneg t]

private def value (r f B E : ℝ) : ℝ :=
  (1 + 0.55 * (4 * f / r)) * B + (50.17 + 8 * E) / r + 4 * (1 + 1.2 * (4 * f / r))

/- Put √x = r exp t, with r the radius at the lower endpoint. The error
divided by √x grows at most quadratically in t and log x at most linearly.
The cubic (1 + t / 3)^3 therefore suffices to control their product. -/
theorem final_growth {r t A E : ℝ} (hr : 2800000 ≤ r) (ht : 0 ≤ t)
    (hA : A ≤ 35) (hE : E ≤ 31) (h : A * (3361 * E) ≤ r) :
    (A + 8 * t + t ^ 2) * (3361 * (E + 2 * t)) ≤ r * Real.exp t := by
  have hexp : (t / 3 + 1) ^ 3 ≤ Real.exp t := by
    rw [show Real.exp t = Real.exp (t / 3) ^ 3 by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 3
  have hr₀ : 0 ≤ r := by linarith only [hr]
  have hpoly : 0 ≤ (t / 3 + 1) ^ 3 - 1 := by
    linarith only [ht, sq_nonneg t, pow_nonneg ht 3]
  apply le_trans _ (mul_le_mul_of_nonneg_left hexp hr₀)
  linarith only [h, ht, sq_nonneg t, pow_nonneg ht 3,
    mul_le_mul_of_nonneg_right hA ht, mul_le_mul_of_nonneg_right hE ht,
    mul_le_mul_of_nonneg_right hE (sq_nonneg t), mul_le_mul_of_nonneg_right hr hpoly]

private theorem final_bound {r x t Q L f B E : ℝ}
    (hx : 1 < x) (hf : 0 ≤ f) (hf' : f ≤ 105)
    (hr : 3000000 ≤ r) (hrx : r ≤ Real.sqrt x)
    (ht : 0 ≤ t) (hy : r * Real.exp t = Real.sqrt x)
    (hlx : Real.log x ≤ E + 2 * t) (hE₀ : 0 ≤ E) (hE : E ≤ 31)
    (hQ : Q ≤ 5) (hL : L ≤ 14) (hZ : core Q L f ≤ B)
    (hB₀ : 0 ≤ B) (hB : B ≤ 29) (h : value r f B E * (3361 * E) ≤ r) :
    Real.sqrt x * (
        (1 + 0.55 * (4 * f / Real.sqrt x)) * core Q (L+t) f +
        (50.17 + 8 * Real.log x) / Real.sqrt x +
        4 * (1 + 1.2 * (4 * f / Real.sqrt x))) ≤ x / (3361 * Real.log x) := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hlog := Real.log_pos hx
  have hs := Real.sqrt_pos.mpr hx₀
  have hr₀ : 0 < r := by linarith only [hr]
  have hδ : 4 * f / Real.sqrt x ≤ 4 * f / r := by gcongr
  have hδ' : 4 * f / r ≤ 0.001 := by
    rw [div_le_iff₀ hr₀]
    linarith only [hr,hf']
  have h₁ := core_raise hQ hL ht hZ
  have h₂ : (50.17 + 8 * Real.log x) / Real.sqrt x ≤
      (50.17 + 8 * E) / r + 0.001 * t := by
    apply le_trans (div_le_div_of_nonneg_left (by positivity) hr₀ hrx)
    rw [div_le_iff₀ hr₀, add_mul, div_mul_cancel₀ _ hr₀.ne']
    linarith only [mul_le_mul_of_nonneg_right hr ht,hlx,ht]
  have h₃ : (1 + 0.55 * (4 * f / Real.sqrt x)) * core Q (L+t) f ≤
      (1 + 0.55 * (4 * f / r)) * (B + 7 * t + 0.2 * t ^ 2) := by
    by_cases h' : core Q (L+t) f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h').trans (by positivity)
    · exact mul_le_mul (by linarith only [hδ]) h₁ (le_of_not_ge h') (by positivity)
  have hA : value r f B E ≤ 35 := by
    have h₄ : (50.17 + 8 * E) / r ≤ 0.001 := by
      rw [div_le_iff₀ hr₀]
      linarith only [hr,hE]
    unfold value
    linarith only [hB,hδ',h₄,mul_le_mul_of_nonneg_right hδ' hB₀]
  rw [le_div_iff₀ (by positivity)]
  have h₅ := final_growth (by linarith only [hr] : 2800000 ≤ r) ht hA hE h
  rw [hy] at h₅
  rw [mul_assoc]
  apply le_trans _ (Real.mul_self_sqrt hx₀.le).le
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h₅) hs.le
  unfold value
  exact mul_le_mul (by linarith only [h₂,h₃,hδ,ht,sq_nonneg t,
    mul_le_mul_of_nonneg_right hδ' ht, mul_le_mul_of_nonneg_right hδ' (sq_nonneg t)])
    (by linarith only [hlx]) (by positivity) (by positivity)

/- The integer b bounds the quadratic at the endpoint in millionths.
The last two inequalities in endpointOK check this bound and the bound
for the whole expression, with denominators cleared in each case. -/
private def budget (q : ℕ) : ℕ :=
  let f := q - 1
  let j := q - 2
  let r := radius q
  let u := logHi r - logLo (2*f)
  let l := logLo r - logHi (2*f)
  let g := logHi q
  (159156 * u ^ 2 * f + 318311 * j * g * u + 628000 * j * g * 10 ^ 6 +
      6688676 * 10 ^ 12 - (486500 * l * f * 10 ^ 6 + 728600 * f * 10 ^ 12)) /
    (10 ^ 12 * f) + 1

private def endpointOK (q : ℕ) : Prop :=
  let f := q - 1
  let j := q - 2
  let r := radius q
  let u := logHi r - logLo (2*f)
  let l := logLo r - logHi (2*f)
  let g := logHi q
  let b := budget q
  let e := 2 * logHi r
  9000000000000 ≤ upperCut q ∧
    upperCut q ≤ (if q = 3 then 11000000000000 else 10000000000000) ∧
    e ≤ 31000000 ∧ logHi (2*f) ≤ logLo r ∧ logLo (2*f) ≤ logHi r ∧
    u ≤ 14000000 ∧ g ≤ 5000000 ∧ b ≤ 29000000 ∧
    159156 * u ^ 2 * f + 318311 * j * g * u + 628000 * j * g * 10 ^ 6 +
        6688676 * 10 ^ 12 ≤
      b * f * 10 ^ 12 + 486500 * l * f * 10 ^ 6 + 728600 * f * 10 ^ 12 ∧
    ((10*r+22*f)*b + (501700000+80*e) + 4*(10*r+48*f)*1000000) * 3361 * e ≤
      10 * r * r * 10 ^ 12

private theorem endpointOK_of_prime {q : ℕ} (h₃ : 3 ≤ q) (h₁ : q ≤ 105) (hp : q.Prime) :
    endpointOK q := by
  have h : ∀ p ∈ Finset.Icc 3 105, p.Prime → endpointOK p := by
    unfold endpointOK
    decide +kernel
  exact h q (Finset.mem_Icc.mpr ⟨h₃,h₁⟩) hp

private theorem endpoint_scale {r f b e : ℕ} (hr : 0 < r)
    (h : ((10*r+22*f)*b + (501700000+80*e) + 4*(10*r+48*f)*1000000) * 3361 * e ≤
      10 * r * r * 10 ^ 12) :
    value (r:ℝ) (f:ℝ) ((b:ℝ) / 1000000) ((e:ℝ) / 1000000) *
      (3361 * ((e:ℝ) / 1000000)) ≤ (r:ℝ) := by
  have h' : ((10*(r:ℝ)+22*f)*b + (501700000+80*e) + 4*(10*r+48*f)*1000000) * 3361 * e ≤
      10 * r * r * 10 ^ 12 := by exact_mod_cast h
  unfold value
  field_simp
  linarith only [h']

theorem endpoint_real {f j g u l b : ℕ} (hf : 0 < f)
    (h : 159156 * u ^ 2 * f + 318311 * j * g * u + 628000 * j * g * 10 ^ 6 +
        6688676 * 10 ^ 12 ≤
      b * f * 10 ^ 12 + 486500 * l * f * 10 ^ 6 + 728600 * f * 10 ^ 12) :
    0.159156 * ((u:ℝ) / 1000000) ^ 2 +
      0.318311 * ((j:ℝ) * ((g:ℝ) / 1000000) / f) * ((u:ℝ) / 1000000) -
      0.4865 * ((l:ℝ) / 1000000) + 0.6280 * ((j:ℝ) * ((g:ℝ) / 1000000) / f) -
      0.7286 + 6.688676 / f ≤ (b:ℝ) / 1000000 := by
  have hr : 159156 * (u:ℝ) ^ 2 * f + 318311 * j * g * u + 628000 * j * g * 10 ^ 6 +
        6688676 * 10 ^ 12 ≤
      (b:ℝ) * f * 10 ^ 12 + 486500 * l * f * 10 ^ 6 + 728600 * f * 10 ^ 12 := by
    exact_mod_cast h
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (f : ℝ))
  have hf' : (f : ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [hr]

theorem core_compare {Q L R U V f : ℝ} (hQ₀ : 0 ≤ Q) (hL₀ : 0 ≤ L)
    (hQ : Q ≤ R) (hU : L ≤ U) (hV : V ≤ L) :
    0.159156 * L ^ 2 + 0.318311 * Q * L - 0.4865 * L + 0.6280 * Q - 0.7286 +
      6.688676 / f ≤
    0.159156 * U ^ 2 + 0.318311 * R * U - 0.4865 * V + 0.6280 * R - 0.7286 +
      6.688676 / f := by
  have : 0 ≤ R := hQ₀.trans hQ
  gcongr

private theorem endpoint {q : ℕ} (h₃ : 3 ≤ q) (h₁ : q ≤ 105) (hp : q.Prime) :
    let f := ((q - 1 : ℕ) : ℝ)
    let r := (radius q : ℝ)
    let Q := ((q - 2 : ℕ) : ℝ) * Real.log (q:ℝ) / f
    let L := Real.log r - Real.log (2*f)
    let E := ((2 * logHi (radius q) : ℕ) : ℝ) / 1000000
    let B := (budget q : ℝ) / 1000000
    2 * Real.log r ≤ E ∧ E ≤ 31 ∧ Q ≤ 5 ∧ L ≤ 14 ∧ core Q L f ≤ B ∧
      B ≤ 29 ∧ value r f B E * (3361 * E) ≤ r := by
  intro f r Q L E B
  have he := endpointOK_of_prime h₃ h₁ hp
  unfold endpointOK at he
  dsimp only at he
  obtain ⟨hcut,_,hR,h₀,h₂,hU,hG,hB,h,hvalue⟩ := he
  have hr : 1 ≤ radius q := Nat.le_sqrt.mpr (by omega)
  have hf : 0 < q - 1 := by omega
  have hf' : 0 < f := by dsimp [f]; positivity
  have hq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
  have hr' := logLo_le_log_le_logHi hr
  have hg' := (logLo_le_log_le_logHi (n:=q) (by omega)).2
  have h2' := logLo_le_log_le_logHi (n:=2 * (q-1)) (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h2'
  let u := logHi (radius q) - logLo (2 * (q - 1))
  let l := logLo (radius q) - logHi (2 * (q - 1))
  have hL₁ : (l : ℝ) / 1000000 ≤ L := by
    unfold l L f r
    rw [Nat.cast_sub h₀]
    linarith only [hr'.1, h2'.2]
  have hL₂ : L ≤ (u : ℝ) / 1000000 := by
    unfold u L f r
    rw [Nat.cast_sub h₂]
    linarith only [hr'.2, h2'.1]
  have hL₀ : 0 ≤ L := le_trans (by positivity) hL₁
  have hQ : Q ≤ ((q-2:ℕ) : ℝ) * ((logHi q : ℝ) / 1000000) / f := by
    unfold Q
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg' (by positivity)) hf'.le
  have hQ₀ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, endpoint_scale hr hvalue⟩
  · unfold E r
    push_cast
    linarith only [hr'.2]
  · have hr' : ((2 * logHi (radius q) : ℕ) : ℝ) ≤ 31000000 := by exact_mod_cast hR
    unfold E
    linarith only [hr']
  · have h : (logHi q : ℝ) ≤ 5000000 := by exact_mod_cast hG
    have hlog : Real.log (q:ℝ) ≤ 5 := by linarith only [hg',h]
    have hqf : ((q-2:ℕ) : ℝ) ≤ f := by unfold f; exact_mod_cast (by omega : q-2 ≤ q-1)
    unfold Q
    rw [div_le_iff₀ hf', mul_comm (5:ℝ)]
    exact mul_le_mul hqf hlog hq hf'.le
  · have h : (u : ℝ) ≤ 14000000 := by unfold u; exact_mod_cast hU
    linarith only [hL₂,h]
  · apply le_trans (core_poly Q L f hQ₀ hL₀)
    apply le_trans _ (endpoint_real hf h)
    exact core_compare hQ₀ hL₀ hQ hL₂ hL₁
  · have hb : (budget q : ℝ) ≤ 29000000 := by exact_mod_cast hB
    unfold B
    linarith only [hb]

private theorem bound_of_threshold {q n : ℕ} (h₃ : 3 ≤ q) (h₁ : q ≤ 105) (hp : q.Prime)
    (hn : upperCut q ≤ n) :
    let x := (n : ℝ)
    let f := ((q - 1 : ℕ) : ℝ)
    let Q := ((q - 2 : ℕ) : ℝ) * Real.log (q:ℝ) / f
    let δ := 4 * f / Real.sqrt x
    Real.sqrt x * (
        (1 + 0.55 * δ) * core Q (Real.log (2 / δ)) f +
        (50.17 + 8 * Real.log x) / Real.sqrt x +
        4 * (1 + 1.2 * δ)) ≤ x / (3361 * Real.log x) := by
  intro x f Q δ
  let r := (radius q : ℝ)
  let t := Real.log (Real.sqrt x) - Real.log r
  let L := Real.log r - Real.log (2 * f)
  have hcut : 9000000000000 ≤ upperCut q := (endpointOK_of_prime h₃ h₁ hp).1
  have hr : 3000000 ≤ r := by
    unfold r
    exact_mod_cast (Nat.le_sqrt.mpr hcut : 3000000 ≤ radius q)
  have hr₀ : 0 < r := by linarith only [hr]
  have hy : r ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    unfold r x
    rw [sq]
    exact_mod_cast (Nat.le_sqrt.mp le_rfl : radius q * radius q ≤ upperCut q).trans hn
  have hx : 1 < x := by unfold x; exact_mod_cast (by omega : 1 < n)
  have hx₀ : 0 < x := by linarith only [hx]
  have hf : 0 < f := by unfold f; exact_mod_cast (by omega : 0 < q - 1)
  have hs := Real.sqrt_pos.mpr hx₀
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hr₀ hy)
  have he : r * Real.exp t = Real.sqrt x := by
    unfold t
    rw [Real.exp_sub, Real.exp_log hs, Real.exp_log hr₀]
    field_simp
  have hf' : f ≤ 105 := by unfold f; exact_mod_cast (by omega : q - 1 ≤ 105)
  have hL : Real.log (2 / δ) = L + t := by
    have : 2 / δ = Real.sqrt x / (2 * f) := by unfold δ; field_simp; ring
    rw [this, Real.log_div hs.ne' (by positivity)]
    unfold L t
    ring
  obtain ⟨hlogr,hE,hQ,hL',hZ,hB,hvalue⟩ := endpoint h₃ h₁ hp
  have hlx : Real.log x ≤ ((2 * logHi (radius q) : ℕ) : ℝ) / 1000000 + 2 * t := by
    unfold t r
    linarith only [Real.log_sqrt hx₀.le,hlogr]
  rw [hL]
  exact final_bound hx hf.le hf' hr hy ht he hlx (by positivity) hE hQ hL' hZ
    (by positivity) hB hvalue

theorem prime_pole {q : ℕ} (hp : q.Prime) : primePoleSumEven q = 0 := by
  have hu : divOut q 7 q = 1 := by
    rw [divOut, ite_eq_right (by simp [hp.one_lt]), Nat.div_self hp.pos]
    rw [divOut, ite_eq_left]
    right
    rw [Nat.mod_eq_of_lt hp.one_lt]
    decide
  unfold primePoleSumEven
  apply Finset.sum_eq_zero
  intro p h
  obtain ⟨hd,hprime⟩ := Finset.mem_filter.mp h
  rw [hp.divisors, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact (hprime.ne_one rfl).elim
  · simp [hu]

theorem prime_phi {q : ℕ} (hp : q.Prime) : phiPrimInt q = ((q-2:ℕ) : ℤ) := by
  have : 1 ∉ ({q} : Finset ℕ) := by simpa using hp.ne_one.symm
  rw [phiPrimInt, hp.divisors, Finset.sum_insert this, Finset.sum_singleton,
    Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp]
  simp only [Nat.totient_one, show ArithmeticFunction.moebius 1 = 1 by decide +kernel,
    Nat.cast_one, one_mul, mul_one]
  have h := hp.two_le
  omega

theorem psi_eq {q a n : ℕ} :
    (∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) =
      psiAP (n : ℝ) q a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    obtain ⟨hk,hka⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2), hka⟩
  · intro k hk hk'
    have h₀ : k = 0 := by
      obtain ⟨hk,hka⟩ := Finset.mem_filter.mp hk
      by_contra hne
      exact hk' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩,hka⟩)
    simp [h₀]

end SharpBase

open SharpBase

theorem upperCut_le {q : ℕ} (h3 : 3 ≤ q) (h105 : q ≤ 105) (hp : q.Prime) :
    upperCut q ≤ (if q = 3 then 11000000000000 else 10000000000000) :=
  (endpointOK_of_prime h3 h105 hp).2.1

theorem upper_of_cut (hGRH : GRHHyp) {q a n : ℕ}
    (h3 : 3 ≤ q) (h105 : q ≤ 105) (hp : q.Prime) (hc : a.Coprime q)
    (hn : upperCut q ≤ n) :
    |(∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log n) := by
  have : NeZero q := ⟨hp.ne_zero⟩
  have hpf : q.primeFactors.card ≤ 3 := by simp [hp.primeFactors]
  have hn' : (9000000000000 : ℝ) ≤ n := by
    exact_mod_cast (show 9000000000000 ≤ upperCut q from (endpointOK_of_prime h3 h105 hp).1).trans hn
  have hb := psiAP_abs_le_of_all_hadamard hGRH h3 h105 hpf hc hn'
  dsimp only at hb
  have : 1 ∉ ({q} : Finset ℕ) := by simpa using hp.ne_one.symm
  rw [hp.divisors, Finset.sum_insert this, Finset.sum_singleton,
    Nat.totient_prime hp, prime_pole hp, prime_phi hp] at hb
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Int.cast_natCast,
    zero_div, add_zero] at hb
  rw [psi_eq, Nat.totient_prime hp]
  exact hb.trans (bound_of_threshold h3 h105 hp hn)

theorem upper (hGRH : GRHHyp) {q a n : ℕ}
    (h3 : 3 ≤ q) (h105 : q ≤ 105) (hp : q.Prime) (hc : a.Coprime q)
    (hn : (if q = 3 then 11000000000000 else 10000000000000) ≤ n) :
    |(∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log n) := by
  exact upper_of_cut hGRH h3 h105 hp hc ((upperCut_le h3 h105 hp).trans hn)

end PrimeAP
end
end

section
/-!
Adapted from the analytic section of
Conjectures.Cuts.Taskdb224990207d55f40b279c8c.FourPoleEven
by 1t1b5i7, 97e63d23f, Apache-2.0.
Here we retain the smoothed estimate at intermediate centers and use
a wider smoothing interval to allow a sharper comparison with short sums.
-/

namespace PrimeAP.Sharp
open PrimePowerAP.FourPole Even4AP.FourPoleEven
noncomputable section

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux


-- Analytic estimates adapted from Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19.
/-! ### Part 5: All-Character Hadamard 4-Pole Bound & Unified Slab Verifier -/

private def harmLo (p q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 60, (10 ^ 9 * q) / (p + j * q)

private def digUb1e9 (p q : ℕ) : ℤ :=
  1000 * (logHi (p + 60 * q) : ℤ) - 1000 * (logLo q : ℤ) - (harmLo p q : ℤ)

private lemma digUb1e9_checks :
    digUb1e9 5 8 + digUb1e9 9 8 ≤ -1824688000 ∧
    digUb1e9 3 2 + digUb1e9 2 1 ≤ 475556000 ∧
    digUb1e9 4 1 + digUb1e9 9 2 ≤ 2660636000 ∧
    digUb1e9 25 1 + digUb1e9 51 2 ≤ 6429480000 := by decide +kernel

private lemma all_char_hadamard_4pole_bound (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105)
    (Z : DirichletCharacter ℂ d → Finset ℂ)
    (hZ : ∀ χ : DirichletCharacter ℂ d, ∀ s ∈ Z χ,
      0 < s.re ∧ s.re < 1 ∧
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter.LFunction s = 0)) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) ≤
      (2242 / 1000 : ℝ) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
      (d.totient : ℝ) * (293973 / 100000 : ℝ) + (6688676 / 1000000 : ℝ) + primePoleSumEven d := by
  classical
  have hL1 : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ ψ : DirichletCharacter ℂ m, ψ.LFunction = riemannZeta := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext x; rw [Subsingleton.elim x 1]; simp
    rw [hψ]; exact DirichletCharacter.LFunction_modOne_eq
  have heven_prim : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.Even ↔ χ.Even) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hd1 : 1 ≤ d := by omega
    have hcop : Nat.Coprime (d - 1) d := by
      rw [Nat.coprime_self_sub_left hd1]; exact Nat.coprime_one_left d
    have hneg_eq : χ.primitiveCharacter (-1 : ZMod χ.conductor) = χ (-1 : ZMod d) := by
      have h1 : ((d - 1 : ℕ) : ZMod d) = (-1 : ZMod d) := by
        rw [Nat.cast_sub hd1, ZMod.natCast_self, zero_sub, Nat.cast_one]
      have h2 : ((d - 1 : ℕ) : ZMod χ.conductor) = (-1 : ZMod χ.conductor) := by
        rw [Nat.cast_sub hd1, (ZMod.natCast_eq_zero_iff d χ.conductor).mpr χ.conductor_dvd_level,
          zero_sub, Nat.cast_one]
      rw [← h1, ← h2]
      simpa using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
    change χ.primitiveCharacter (-1 : ZMod χ.conductor) = 1 ↔ χ (-1 : ZMod d) = 1
    rw [hneg_eq]
  -- Single-pole all-character bound
  have h_pole_all : ∀ a : ℝ, 1 / 2 < a →
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) +
        (1 / (a - 1 / 2) + 1 / (a + 1 / 2)) +
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) := by
    intro a ha
    have hper : ∀ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) +
        (1 / 2) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) +
        (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) := by
      intro χ
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      simp_rw [sq_abs]
      by_cases hχ1 : χ = 1
      · have hq1 : χ.conductor = 1 := by subst hχ1; exact DirichletCharacter.conductor_one
        have hLeq : χ.primitiveCharacter.LFunction = riemannZeta := hL1 hq1 χ.primitiveCharacter
        have hZζ : ∀ s ∈ Z χ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := fun s hs => by
          have := hZ χ s hs; rwa [hLeq] at this
        have hζ := hadamard_riemannZeta hGRH ha (Z χ) hZζ
        have hev1 : χ.Even := by
          subst hχ1
          change (1 : DirichletCharacter ℂ d) (-1 : ZMod d) = 1
          exact MulChar.one_apply isUnit_one.neg
        rw [hLeq, hq1, Nat.cast_one, Real.log_one, zero_sub, ite_eq_left hev1, add_zero, ite_eq_left hχ1]
        linarith only [hζ]
      · have hq2 : 2 ≤ χ.conductor := two_le_conductor_of_ne_one χ hχ1
        have hprim := hadamard_primitive_dirichlet hGRH hq2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive ha
          (Z χ) (hZ χ)
        have hq0 : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast (by omega : 0 < χ.conductor)
        have hlogdiv : Real.log ((χ.conductor : ℝ) / Real.pi) = Real.log (χ.conductor : ℝ) - Real.log Real.pi :=
          Real.log_div hq0.ne' Real.pi_pos.ne'
        have hev_iff : χ.primitiveCharacter.Even ↔ χ.Even := heven_prim χ
        have hite_ev : (if χ.primitiveCharacter.Even then (0 : ℝ) else 1) = if χ.Even then (0 : ℝ) else 1 := by
          by_cases h : χ.Even
          · rw [ite_eq_left (hev_iff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hp => h (hev_iff.mp hp)), ite_eq_right h]
        rw [hlogdiv, hite_ev] at hprim
        rw [ite_eq_right hχ1, add_zero]
        exact hprim
    have hsum_all := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper χ
    simp only [Finset.sum_add_distrib] at hsum_all
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have ht1 : ∑ χ : DirichletCharacter ℂ d, (1 / 2 : ℝ) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) =
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, (sum_log_conductor_eq (d := d)).1,
        Finset.sum_const, hcard_univ, nsmul_eq_mul]
    have ht2 : ∑ χ : DirichletCharacter ℂ d,
          (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) := by
      obtain ⟨hcE, hcO, h2φ⟩ := card_even_odd_char (d := d) hd3
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun χ : DirichletCharacter ℂ d => χ.Even)]
      have hE_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_left (Finset.mem_filter.mp hχ).2, add_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcE, nsmul_eq_mul]
      have hO_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_right (Finset.mem_filter.mp hχ).2]
          congr 3; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcO, nsmul_eq_mul]
      have h2φR : (2 : ℝ) * ((d.totient / 2 : ℕ) : ℝ) = (d.totient : ℝ) := by exact_mod_cast h2φ
      rw [hE_sum, hO_sum, ← h2φR]; ring
    have ht3 : ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) ≤
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) :=
      sum_logDeriv_prim_le (d := d) (σ := 1 / 2 + a) (by linarith)
    have ht4 : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) =
        1 / (a - 1 / 2) + 1 / (a + 1 / 2) := by
      simp
    linarith only [hsum_all, ht1, ht2, ht3, ht4]
  -- Digamma bounds via digUb1e9
  have hdig_nat : ∀ p q : ℕ, 0 < p → 0 < q →
      (Complex.digamma (((p : ℝ) / (q : ℝ)) : ℂ)).re ≤ (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) := by
    intro p q hp hq
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 := digamma_re_le_shift (x := (p : ℝ) / (q : ℝ)) (by positivity) 60
    have hlog_eq : Real.log ((p : ℝ) / (q : ℝ) + (60 : ℕ)) =
        Real.log ((p + 60 * q : ℕ) : ℝ) - Real.log (q : ℝ) := by
      rw [← Real.log_div (by positivity) hqR.ne']
      congr 1; push_cast; field_simp [hqR.ne']
    have hlog_hi := (logLo_le_log_le_logHi (n := p + 60 * q) (by omega)).2
    have hlog_lo := (logLo_le_log_le_logHi (n := q) (by omega)).1
    have hharm : (harmLo p q : ℝ) / (10 ^ 9 : ℝ) ≤ ∑ j ∈ Finset.range 60, 1 / ((p : ℝ) / (q : ℝ) + (j : ℝ)) := by
      unfold harmLo
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hden_pos : (0 : ℝ) < (p : ℝ) + (j : ℝ) * (q : ℝ) := by positivity
      have hdm : (((10 ^ 9 * q) / (p + j * q) : ℕ) : ℝ) * ((p + j * q : ℕ) : ℝ) ≤ ((10 ^ 9 * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (10 ^ 9 * q) (p + j * q)
      push_cast at hdm
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hident : ((p : ℝ) / (q : ℝ) + (j : ℝ)) * (q : ℝ) = (p : ℝ) + (j : ℝ) * (q : ℝ) := by
        field_simp [hqR.ne']
      nlinarith only [hdm, hident, hqR]
    have hdig_cast : (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) =
        ((logHi (p + 60 * q) : ℝ) - (logLo q : ℝ)) / 1000000 - (harmLo p q : ℝ) / (10 ^ 9 : ℝ) := by
      unfold digUb1e9; push_cast; ring
    have harg : ((((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) = (((p : ℝ) : ℂ) / ((q : ℝ) : ℂ)) :=
      Complex.ofReal_div (p : ℝ) (q : ℝ)
    rw [harg] at h1
    linarith only [h1, hlog_eq, hlog_hi, hlog_lo, hharm, hdig_cast]
  obtain ⟨hd0c, hd1c, hd2c, hd3c⟩ := digUb1e9_checks
  have hdig0 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ -114043 / 250000 := by
    have ha := hdig_nat 5 8 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 8 (by norm_num) (by norm_num)
    have hc : (digUb1e9 5 8 : ℝ) + (digUb1e9 9 8 : ℝ) ≤ -1824688000 := by exact_mod_cast hd0c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig1 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 118889 / 1000000 := by
    have ha := hdig_nat 3 2 (by norm_num) (by norm_num)
    have hb := hdig_nat 2 1 (by norm_num) (by norm_num)
    have hc : (digUb1e9 3 2 : ℝ) + (digUb1e9 2 1 : ℝ) ≤ 475556000 := by exact_mod_cast hd1c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig2 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 665159 / 1000000 := by
    have ha := hdig_nat 4 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 4 1 : ℝ) + (digUb1e9 9 2 : ℝ) ≤ 2660636000 := by exact_mod_cast hd2c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig3 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 160737 / 100000 := by
    have ha := hdig_nat 25 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 51 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 25 1 : ℝ) + (digUb1e9 51 2 : ℝ) ≤ 6429480000 := by exact_mod_cast hd3c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  -- Apply h_pole_all to the 4 poles
  have hp0 := h_pole_all (3 / 4) (by norm_num)
  have hp1 := h_pole_all (5 / 2) (by norm_num)
  have hp2 := h_pole_all (15 / 2) (by norm_num)
  have hp3 := h_pole_all (99 / 2) (by norm_num)
  -- Prime sum bound across the 4 poles
  have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]
    tauto
  have hprime_comb :
      (1227 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
      (573 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1))) +
      (937 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1))) +
      (1747 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) ≤
      primePoleSumEven d := by
    unfold primePoleSumEven
    rw [hpf_eq]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpd : p ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2N : 2 ≤ p := hp_prime.two_le
    have hdivOut_eq : d / p ^ d.factorization p = divOut p 7 d := by
      have hlt : d < p ^ 7 := by
        have h27 : (2 : ℕ) ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp2N 7
        omega
      obtain ⟨hr1, hndvd, k, hk⟩ := divOut_spec hp2N (by omega) hlt
      have hfac_eq : d.factorization p = k := by
        rw [hk, Nat.factorization_mul (pow_ne_zero k hp_prime.ne_zero) (by omega),
          Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      conv_lhs => rw [hfac_eq, hk]
      exact Nat.mul_div_cancel_left _ (pow_pos hp_prime.pos k)
    rw [hdivOut_eq]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2N
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith only [hpR])
    let lb0 : ℝ := if p = 2 then (237 / 100 : ℝ) else (131 / 100 : ℝ) * (p : ℝ)
    have hrpow0 : lb0 ≤ (p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) := by
      have heq : (1 / 2 : ℝ) + 3 / 4 = 5 / 4 := by norm_num
      rw [heq]
      have h4 : lb0 ^ 4 ≤ ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul (by linarith only [hpR])]
        norm_num
        by_cases hp2 : p = 2
        · subst hp2; dsimp [lb0]; norm_num
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
          dsimp [lb0]; rw [ite_eq_right hp2]
          have h131 : (131 / 100 : ℝ) ^ 4 ≤ 3 := by norm_num
          have hp4 : 0 ≤ (p : ℝ) ^ 4 := by positivity
          calc ((131 / 100 : ℝ) * (p : ℝ)) ^ 4 = (131 / 100 : ℝ) ^ 4 * (p : ℝ) ^ 4 := by ring
            _ ≤ 3 * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h131 hp4
            _ ≤ (p : ℝ) * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hp3 hp4
            _ = (p : ℝ) ^ 5 := by ring
      by_contra hlt
      have hlt' : (p : ℝ) ^ (5 / 4 : ℝ) < lb0 := lt_of_not_ge hlt
      have hlt4 : ((p : ℝ) ^ (5 / 4 : ℝ)) ^ 4 < lb0 ^ 4 :=
        pow_lt_pow_left₀ hlt' (Real.rpow_nonneg (by linarith only [hpR]) _) (by norm_num)
      linarith only [h4, hlt4]
    have hrpow1 : (p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) = (p : ℝ) ^ 3 := by
      rw [show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hrpow2 : (p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) = (p : ℝ) ^ 8 := by
      rw [show (1 / 2 : ℝ) + 15 / 2 = (8 : ℕ) by norm_num, Real.rpow_natCast]
    have hrpow3 : (p : ℝ) ^ 8 ≤ (p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) := by
      rw [show (1 / 2 : ℝ) + 99 / 2 = (50 : ℕ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_right₀ (by linarith only [hpR]) (by norm_num)
    have hden0 : 0 < lb0 - 1 := by
      dsimp [lb0]
      split_ifs
      · norm_num
      · linarith only [hpR]
    have hden1 : 0 < (p : ℝ) ^ 3 - 1 := by
      have h23 : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hpR 3
      linarith only [h23]
    have hden2 : 0 < (p : ℝ) ^ 8 - 1 := by
      have h28 : (2 : ℝ) ^ 8 ≤ (p : ℝ) ^ 8 := pow_le_pow_left₀ (by norm_num) hpR 8
      linarith only [h28]
    by_cases hgt2 : 2 < (divOut p 7 d).totient
    · rw [ite_eq_left hgt2]
      have hcoef_eq : (((divOut p 7 d).totient : ℝ) - 2) = (((divOut p 7 d).totient - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcoef_eq]
      have h0 : 1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) ≤ 1 / (lb0 - 1) :=
        one_div_le_one_div_of_le hden0 (by linarith only [hrpow0])
      have h3 : 1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) ≤ 1 / ((p : ℝ) ^ 8 - 1) :=
        one_div_le_one_div_of_le hden2 (by linarith only [hrpow3])
      rw [hrpow1, hrpow2]
      have hnn : 0 ≤ (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ) := by positivity
      have hcomb :
          (1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) +
          (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) +
          (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) +
          (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1)) ≤
          (1227 / 1000 : ℝ) / (lb0 - 1) +
          (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
          ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by
        have h0' : (1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) ≤
            (1227 / 1000 : ℝ) * (1 / (lb0 - 1)) :=
          mul_le_mul_of_nonneg_left h0 (by norm_num)
        have h3' : (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1)) ≤
            (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
        have ha0 : (1227 / 1000 : ℝ) * (1 / (lb0 - 1)) =
            (1227 / 1000 : ℝ) / (lb0 - 1) := by ring
        have ha1 : (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) = (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) := by ring
        have ha2 : (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) + (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) =
            ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1) := by ring
        linarith only [h0', h3', ha0, ha1, ha2]
      have hmul := mul_le_mul_of_nonneg_left hcomb hnn
      rw [← show (1227 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
          (573 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 3 - 1))) +
          (937 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ 8 - 1))) +
          (1747 / 1000 : ℝ) * ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) =
          ((((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ)) *
            ((1227 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1)) +
             (573 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 3 - 1)) +
             (937 / 1000 : ℝ) * (1 / ((p : ℝ) ^ 8 - 1)) +
             (1747 / 1000 : ℝ) * (1 / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) by ring] at hmul
      dsimp only [lb0] at hmul
      by_cases hp2eq : p = 2 <;> simp only [hp2eq, ↓reduceIte] at hmul ⊢ <;> exact hmul
    · rw [ite_eq_right hgt2]
      have hcoef_np : (((divOut p 7 d).totient : ℝ) - 2) ≤ 0 := by
        have : (divOut p 7 d).totient ≤ 2 := by omega
        have : ((divOut p 7 d).totient : ℝ) ≤ 2 := by exact_mod_cast this
        linarith
      have h0 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) := div_nonneg hlogp_nn (by linarith)
      have h1 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1) := by rw [hrpow1]; exact div_nonneg hlogp_nn hden1.le
      have h2 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1) := by rw [hrpow2]; exact div_nonneg hlogp_nn hden2.le
      have h3 : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) := div_nonneg hlogp_nn (by linarith)
      have hn0 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h0
      have hn1 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h1
      have hn2 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h2
      have hn3 := mul_nonpos_of_nonpos_of_nonneg hcoef_np h3
      linarith only [hn0, hn1, hn2, hn3]
  -- Combine weighted sum over the 4 poles!
  have hH_split :
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) =
      (1227 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (573 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (937 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (1747 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) := by
    simp only [H_poles, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hφ_nn : (0 : ℝ) ≤ (d.totient : ℝ) := Nat.cast_nonneg _
  have hd_mul0 := mul_le_mul_of_nonneg_left hdig0 hφ_nn
  have hd_mul1 := mul_le_mul_of_nonneg_left hdig1 hφ_nn
  have hd_mul2 := mul_le_mul_of_nonneg_left hdig2 hφ_nn
  have hd_mul3 := mul_le_mul_of_nonneg_left hdig3 hφ_nn
  rw [hH_split]
  linarith only [hp0, hp1, hp2, hp3, hd_mul0, hd_mul1, hd_mul2, hd_mul3, hprime_comb]

private lemma sum_zeros_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 2) (hU_ge : 10000 ≤ 2 / δ)
    (hT12 : (10 ^ 12 : ℝ) ≤ T) (hUT : 7 / 5 * (2 / δ) ≤ T)
    (Zf : DirichletCharacter ℂ d → Finset ℂ)
    (hZf : ∀ χ : DirichletCharacter ℂ d, ∀ z : ℂ,
      z ∈ Zf χ ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         χ.primitiveCharacter.LFunction z = 0)) :
    let φ : ℝ := (d.totient : ℝ)
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) * (φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L +
        0.6280 * avgQ - 0.7286 + 6.688676 / φ + primePoleSumEven d / φ)) := by
  classical
  intro φ L avgQ
  set U : ℝ := 2 / δ
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by have := totient_ge_two_of_three_le hd3; omega : 0 < d.totient)
  have hlogpi_lo : (1.144703 : ℝ) ≤ Real.log Real.pi := by
    have h1 : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have h2 : Real.log (3141592 / 1000000 : ℝ) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) h1
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    have ha := (logLo_le_log_le_logHi (n := 3141592) (by norm_num)).1
    have hb := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).2
    have ha' : 14960233 ≤ logLo 3141592 := by decide +kernel
    have hb' : logHi 1000000 ≤ 13815530 := by decide +kernel
    have haR : (14960233 : ℝ) ≤ (logLo 3141592 : ℝ) := by exact_mod_cast ha'
    have hbR : (logHi 1000000 : ℝ) ≤ 13815530 := by exact_mod_cast hb'
    push_cast at ha hb; linarith only [h2, ha, hb, haR, hbR]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSumEven d / φ
  have hper_split : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) *
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hZm := hZf χ
    rw [← Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)]
    have hflt_gt : (Zf χ).filter (fun z => ¬ |z.im| ≤ 60) = (Zf χ).filter (fun z => 60 < |z.im|) := by
      ext z; simp [not_le]
    rw [hflt_gt]
    have hlow_part :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
            (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have hm1 := (mellinKernel_bound_half hδ0 hδ12 hre).1
      have hnorm_eq : ‖z‖ = Real.sqrt (1 / 4 + |z.im| ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply, hre, sq_abs]; ring_nf
      have hgrid := grid_majorant_ok (abs_nonneg z.im) hz60
      have hinv : 1 / ‖z‖ ≤ H_poles |z.im| := by rw [hnorm_eq]; exact hgrid
      have hm_le : ‖mellinKernel δ z‖ ≤ 1 + δ ^ 2 / 8 := by linarith only [hm1, sq_nonneg δ]
      have h1' : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := by
        calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
          _ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := mul_le_mul hm_le hinv (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hhi_part :
        ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
            (analyticOrderNatAt χq.LFunction z : ℝ) *
              (if |z.im| ≤ 7 / 5 * U then
                (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
               else U ^ 2 / |z.im| ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have him0 : 0 < |z.im| := by linarith only [hz60]
      have hnorm_ge : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hinv : 1 / ‖z‖ ≤ 1 / |z.im| := one_div_le_one_div_of_le him0 hnorm_ge
      have hbound : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) *
          (if |z.im| ≤ 7 / 5 * U then
            (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3) := by
        split_ifs with hleU
        · have hmD := mellinKernel_bound_optionD hδ0 hδ12 hre hz60.le hleU
          have hpoly_nn : 0 ≤ 1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4 := by
            have hu_nn : 0 ≤ |z.im| / U := div_nonneg him0.le (by linarith only [hU_ge])
            have hu14 : |z.im| / U ≤ 7 / 5 := by rw [div_le_iff₀ (by linarith only [hU_ge])]; exact hleU
            have hu2 : (|z.im| / U) ^ 2 ≤ 49 / 25 := by nlinarith only [hu_nn, hu14]
            nlinarith only [hu2, pow_nonneg hu_nn 4]
          have hmD' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) *
              (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) :=
            hmD.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg δ]) hpoly_nn)
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4)) * (1 / |z.im|) :=
                mul_le_mul hmD' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * ((1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|) := by ring
        · have hm2 := (mellinKernel_bound_half hδ0 hδ12 hre).2 him0
          have hU2 : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
          have hm2' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2 := by
            have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖z‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖z‖ ^ 2 := by
              rw [← hU2]; ring
            rw [h1] at hm2
            exact hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [him0, hnorm_ge]))
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2) * (1 / |z.im|) :=
                mul_le_mul hm2' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * (U ^ 2 / |z.im| ^ 3) := by ring
      have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hH_split_z :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| =
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) := by
      have := Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)
        (fun z => (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|)
      rw [hflt_gt] at this; linarith only [this]
    have htail_H := tail_H_lower_3line_bound χq hχq hT12 (Zf χ) hZm
    have htail_w := tail_w_upper_optionD_bound χq hχq hU_ge hUT (Zf χ) hZm
    have hc8 : 0 ≤ 1 + δ ^ 2 / 8 := by positivity
    have hsum_in :
        (∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) +
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) *
          (if |z.im| ≤ 7 / 5 * U then (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3)) ≤
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
        ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
          0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760) := by
      linarith only [hH_split_z, htail_H, htail_w]
    have hmul := mul_le_mul_of_nonneg_left hsum_in hc8
    linarith only [hlow_part, hhi_part, hmul]
  have hsum_χ := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper_split χ
  rw [← Finset.mul_sum] at hsum_χ
  have hhad := all_char_hadamard_4pole_bound hGRH hd3 hd105 Zf fun χ s hs => by
    have h := (hZf χ s).mp hs
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hQsum : ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) = φ * avgQ := by
    rw [(sum_log_conductor_eq (d := d)).1]; dsimp [avgQ]; field_simp [hφ0.ne']
  have hinner :
      ∑ χ : DirichletCharacter ℂ d,
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) ≤ φ * Z_core := by
    have hrearr :
        ∑ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) +
        ((1 / Real.pi) * L - 1.6140) * (∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ)) +
        φ * ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) +
          ((1 / Real.pi) * L - 1.6140) * Real.log (χ.conductor : ℝ) +
          ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := fun χ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      rfl
    rw [hrearr, hQsum]
    have hhad' :
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) ≤
        2.242 * (φ * avgQ - φ * Real.log Real.pi) + φ * 2.93973 + 6.688676 + primePoleSumEven d := by
      have hcond_eq : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) = φ * avgQ := by
        dsimp [avgQ]; field_simp [hφ0.ne']
      rw [hcond_eq] at hhad
      norm_num at hhad ⊢
      exact hhad
    have hbase_le : φ * (2.93973 - 2.242 * Real.log Real.pi - 1.1020) ≤ φ * (-0.7286) := by
      refine mul_le_mul_of_nonneg_left ?_ hφ0.le
      linarith only [hlogpi_lo]
    have hZ_alg : φ * Z_core =
        φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ - 0.7286) +
        6.688676 + primePoleSumEven d := by
      dsimp [Z_core]; field_simp [hφ0.ne']
    linarith only [hhad', hbase_le, hZ_alg]
  exact hsum_χ.trans (mul_le_mul_of_nonneg_left hinner (by positivity))

private lemma smoothed_char_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (hpf3 : d.primeFactors.card ≤ 3)
    {x y δ T : ℝ} (hx : (7840000000000 : ℝ) ≤ x)
    (hδ_eq : δ = 5.3 * (d.totient : ℝ) / Real.sqrt x) (hT_eq : T = x ^ 2)
    (hyl : x * Real.exp (-δ) ≤ y) (hyh : y ≤ x * Real.exp δ)
    (χ : DirichletCharacter ℂ d) :
    ∃ Z : Finset ℂ,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
       ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
           ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
         (if χ = 1 then ((y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) else 0)‖ ≤
         Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
         (50.17 + 8 * Real.log x)) := by
  classical
  set φ : ℝ := (d.totient : ℝ)
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (2800000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 105 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd105
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    rw [hδ_eq, div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by rw [hT_eq]; nlinarith only [hx]
  have hT2 : 2 ≤ T := by linarith only [hT12]
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyl
  have hy2 : 2 ≤ y := by
    have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    nlinarith only [he, hyl, hx, hδ_le]
  have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
    have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
      rw [Real.sqrt_mul hx0.le]
      congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    rw [← hsq]; exact Real.sqrt_le_sqrt hyh
  have hlogy_ub : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
      calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hyh (Real.exp_pos _).le
        _ = x * (Real.exp δ * Real.exp δ) := by ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
    calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
      _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogy_ub2 : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have h1 : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy0 hyh
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [h1, hδ0]
  have hlogd_hi : Real.log (d : ℝ) ≤ 4.66 := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (105 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd105)
    have h2 := (logLo_le_log_le_logHi (n := 105) (by norm_num)).2
    have h3 : logHi 105 ≤ 4653969 := by decide +kernel
    have h3R : (logHi 105 : ℝ) ≤ 4653969 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  let M_fn : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have h_one_explicit : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
      ∃ Z : Finset ℂ,
        (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ ψ.LFunction z = 0) ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * ψ (n : ZMod m)) -
          (M_fn : ℂ) +
          ∑ z ∈ Z, ((analyticOrderNatAt ψ.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
          32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
            (50 + 5 * (Real.log y + δ - 1 / 8)) := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext z; rw [Subsingleton.elim z 1]; simp
    subst hψ
    exact smoothed_explicit_sharp_one hGRH hy2 hδ0 hδ12 hT2
  set q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 3 * (Real.log x + 2 * δ) := by
    have hpfR : (d.primeFactors.card : ℝ) ≤ 3 := by exact_mod_cast hpf3
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le; nlinarith only [this, hy2])
    exact mul_le_mul hpfR hlogy_ub hlog_nn (by norm_num)
  have hgm_small : ∀ q' : ℕ, q' ≤ d →
      32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
    intro q' hq'
    have hexp_d : Real.exp δ ≤ 2 := by
      have h1 := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12
      nlinarith only [h1, hδ0, hδ_le]
    have hsy_exp : Real.sqrt y * Real.exp (δ / 2) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt y * Real.exp (δ / 2) ≤ Real.sqrt x * Real.exp (δ / 2) * Real.exp (δ / 2) :=
            mul_le_mul_of_nonneg_right hsy_le (Real.exp_pos _).le
        _ = Real.sqrt x * Real.exp δ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.sqrt x * 2 := mul_le_mul_of_nonneg_left hexp_d hsx_pos.le
        _ = 2 * Real.sqrt x := by ring
    have hlog_ub : Real.log ((q' : ℝ) * T) + 6 ≤ x := by
      have hqR : (q' : ℝ) ≤ 105 := by exact_mod_cast (hq'.trans hd105)
      have hlogT : Real.log T ≤ 4 * Real.sqrt x := by
        have hT4 : Real.log T = 4 * Real.log (Real.sqrt x) := by
          rw [hT_eq, ← Real.sq_sqrt hx0.le, show (Real.sqrt x ^ 2) ^ 2 = Real.sqrt x ^ 4 by ring, Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos hsx_pos
        linarith only [hT4, h2]
      have hlogqT : Real.log ((q' : ℝ) * T) ≤ Real.log (105 * T) := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp only [Nat.cast_zero, zero_mul, Real.log_zero]; exact Real.log_nonneg (by nlinarith only [hT2])
        · have hqp : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          exact Real.log_le_log (mul_pos hqp (by positivity)) (mul_le_mul_of_nonneg_right hqR (by positivity))
      have h100T : Real.log (105 * T) = Real.log 105 + Real.log T := Real.log_mul (by norm_num) (by positivity)
      have h100 : Real.log 105 ≤ 105 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 105)]
      have h4sx : 4 * Real.sqrt x + 111 ≤ x := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
        nlinarith only [hsq, hsx_ge]
      linarith only [hlogT, hlogqT, h100T, h100, h4sx]
    have hden_ge : 64 * x ^ 3 ≤ δ ^ 2 * T ^ 2 := by
      have h1 : δ ^ 2 * T ^ 2 = (5.3 * φ) ^ 2 * x ^ 3 := by
        rw [hδ_eq, hT_eq, div_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
      have h64 : (64 : ℝ) ≤ (5.3 * φ) ^ 2 := by nlinarith only [hφ2]
      rw [h1]; exact mul_le_mul_of_nonneg_right h64 (pow_nonneg hx0.le 3)
    have hnum_le : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) ≤ 64 * Real.sqrt x * x := by
      have h1 : 32 * (Real.sqrt y * Real.exp (δ / 2)) ≤ 64 * Real.sqrt x := by linarith only [hsy_exp]
      have hlog_nn : 0 ≤ Real.log ((q' : ℝ) * T) + 6 := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp
        · have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          have hqT1 : (1 : ℝ) ≤ (q' : ℝ) * T := by nlinarith only [hq1, hT2]
          linarith only [Real.log_nonneg hqT1]
      calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6)
          = (32 * (Real.sqrt y * Real.exp (δ / 2))) * (Real.log ((q' : ℝ) * T) + 6) := by ring
        _ ≤ (64 * Real.sqrt x) * x := mul_le_mul h1 hlog_ub hlog_nn (by positivity)
        _ = 64 * Real.sqrt x * x := by ring
    calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2)
        ≤ (64 * Real.sqrt x * x) / (64 * x ^ 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ ≤ 0.01 := by
          rw [div_le_iff₀ (by positivity)]
          have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
          have hx2_big : (10000 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
          have hx3 : 64 * Real.sqrt x * x ≤ 64 * x ^ 2 := by nlinarith only [hsx_le_x, hx0]
          nlinarith only [hx3, hx2_big, hx]
  have hZs_norm : ∀ (Z : Finset ℂ),
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χq.LFunction z = 0) →
      ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
    intro Z hZm
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ :=
          norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rcases (hZm z).mp hz with ⟨h0, h1, _, hzero⟩
          have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
          rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_of_re_eq_half hy0 hre]
          ring
  have hnorm3 : ∀ u v w : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v + w‖ + ‖w‖ := by
    intro u v w
    have h1 : u = (u - v) + (v + w) - w := by ring
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  by_cases hχ1 : χ = 1
  · have hq1 : q = 1 := by dsimp [q]; subst hχ1; exact DirichletCharacter.conductor_one
    obtain ⟨Z, hZm, hZb⟩ := h_one_explicit hq1 χq
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_left hχ1]
    have hgm1 : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
      simpa using hgm_small 1 (by omega)
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) - (M_fn : ℂ))
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)) - (M_fn : ℂ))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    rw [sub_sub_sub_cancel_right] at htri
    linarith only [htri, heuler, heuler_ub, hZb, hgm1, hlogy_ub2, hzs, hδ_le]
  · have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
    have hqd : q ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    obtain ⟨Z, hZm, hZb⟩ := smoothed_explicit_sharp hGRH hq2 hqd χq hχq hy2 hδ0 hδ12 hT2
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_right hχ1, sub_zero]
    have hgm2 := hgm_small q hqd
    have hlow8 : (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 ≤ 50 := by
      have h1 := zeroSum_bound_8 (qmax := d) (by omega)
      linarith only [h1, hlogd_hi]
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    linarith only [htri, heuler, heuler_ub, hZb, hgm2, hlow8, hlogy_ub2, hzs, hδ_le]


def smoothSum (d a : ℕ) (δ y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
  if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0

def mainTerm (δ y : ℝ) : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2

lemma ap_smooth (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (hpf3 : d.primeFactors.card ≤ 3)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : (7840000000000 : ℝ) ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let δ : ℝ := 5.3 * φ / Real.sqrt x
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      |φ * smoothSum d a δ y - mainTerm δ y| ≤
      φ * Real.sqrt x * (
        (1 + 0.55 * δ) *
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
           0.7286 + 6.688676 / φ + primePoleSumEven d / φ) +
        (50.17 + 8 * Real.log x) / Real.sqrt x) := by
  classical
  intro φ δ L avgQ
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (2800000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 105 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd105
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp [δ]; rw [div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  set U : ℝ := 2 / δ
  have hU_ge : 10000 ≤ U := by
    dsimp [U, δ]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 5.3 * φ / Real.sqrt x ≤ 557 / 2800000 := by
      calc 5.3 * φ / Real.sqrt x ≤ 557 / Real.sqrt x := by gcongr; linarith only [hφ100]
        _ ≤ 557 / 2800000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  set T : ℝ := x ^ 2
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by dsimp [T]; nlinarith only [hx]
  have hUT : 7 / 5 * U ≤ T := by
    have hU_le_sx : U ≤ Real.sqrt x := by
      dsimp [U, δ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hφ2, hsx_pos]
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    dsimp [T]; nlinarith only [hU_le_sx, hsx_le_x, hx]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSumEven d / φ
  let S_ap (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0
  let M_fn (y : ℝ) : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have hap_y : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      |φ * S_ap y - M_fn y| ≤ φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x) := by
    intro y hyl hyh
    have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
      have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
        rw [Real.sqrt_mul hx0.le]
        congr 1
        refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
        rw [← Real.exp_add]; ring_nf
      rw [← hsq]; exact Real.sqrt_le_sqrt hyh
    have hex_char : ∀ χ : DirichletCharacter ℂ d,
        ∃ Z : Finset ℂ,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
           ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
               ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             (if χ = 1 then (M_fn y : ℂ) else 0)‖ ≤
             Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.17 + 8 * Real.log x)) := fun χ => by
      obtain ⟨Z, hZ1, hZ2⟩ := smoothed_char_all_hadamard hGRH hd3 hd105 hpf3 hx rfl rfl hyl hyh χ
      refine ⟨Z, hZ1, ?_⟩
      convert hZ2
    choose Zf hZf using hex_char
    have hZ_all_sum := sum_zeros_all_hadamard hGRH hd3 hd105 hδ0 hδ12 hU_ge hT12 hUT Zf (fun χ => (hZf χ).1)
    dsimp only at hZ_all_sum
    have hZ_core_nn : 0 ≤ φ * Z_core := by
      have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) :=
        Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun z _ => by positivity
      have hle : 0 ≤ (1 + δ ^ 2 / 8) * (φ * Z_core) := hnn.trans hZ_all_sum
      have hc8 : 0 < 1 + δ ^ 2 / 8 := by positivity
      nlinarith only [hle, hc8]
    have hfac_le : Real.sqrt y * (1 + δ ^ 2 / 8) ≤ Real.sqrt x * (1 + 0.55 * δ) := by
      have hexp2 : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 := by
        have h1 := exp_sub_one_le_of_nonneg_le_half (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
        linarith only [h1]
      have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
        have h1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hexp2 (by positivity)
        have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ / 2 + (3 / 8) * δ ^ 2 + (1 / 16) * δ ^ 3 + (1 / 32) * δ ^ 4 := by ring
        have hd2 : δ ^ 2 ≤ δ / 100 := by nlinarith only [hδ0, hδ_le]
        have hd3 : δ ^ 3 ≤ δ / 10000 := by nlinarith only [hδ0, hδ_le, hd2]
        have hd4 : δ ^ 4 ≤ δ / 1000000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [h1, hexp_alg, hd2, hd3, hd4, hδ0]
      calc Real.sqrt y * (1 + δ ^ 2 / 8)
          ≤ (Real.sqrt x * Real.exp (δ / 2)) * (1 + δ ^ 2 / 8) := mul_le_mul_of_nonneg_right hsy_le (by positivity)
        _ = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) := mul_le_mul_of_nonneg_left hprod hsx_pos.le
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have horth := smooth_orthogonality (d := d) ha y δ
    have hS_ap_eq : ((φ * S_ap y - M_fn y : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
           if χ = 1 then (M_fn y : ℂ) else 0) := by
      have hSapC : ((φ * S_ap y : ℝ) : ℂ) =
          (d.totient : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            if Nat.ModEq d n a then
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
            else 0 := by
        dsimp [φ, S_ap]; push_cast; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
      have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        have hinv : IsUnit (a : ZMod d)⁻¹ := by rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
        exact MulChar.one_apply hinv
      have hM_sum : ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * (if χ = 1 then (M_fn y : ℂ) else 0) =
          (M_fn y : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
        · rw [ha1, one_mul, ite_eq_left rfl]
        · intro χ _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Complex.ofReal_sub, hSapC, horth]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum]
    have habs_norm : |φ * S_ap y - M_fn y| = ‖((φ * S_ap y - M_fn y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_norm, hS_ap_eq]
    calc ‖∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖
        ≤ ∑ χ : DirichletCharacter ℂ d, ‖χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ d,
            (Real.sqrt y * (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
              ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.17 + 8 * Real.log x)) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)).trans (hZf χ).2
      _ = Real.sqrt y * (∑ χ : DirichletCharacter ℂ d,
            (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
             ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖)) +
          φ * (50.17 + 8 * Real.log x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * (φ * Z_core)) + φ * (50.17 + 8 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hZ_all_sum (Real.sqrt_nonneg y)) le_rfl
      _ = (Real.sqrt y * (1 + δ ^ 2 / 8)) * (φ * Z_core) + φ * (50.17 + 8 * Real.log x) := by ring
      _ ≤ (Real.sqrt x * (1 + 0.55 * δ)) * (φ * Z_core) + φ * (50.17 + 8 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hfac_le hZ_core_nn) le_rfl
      _ = φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.17 + 8 * Real.log x) / Real.sqrt x) := by
          field_simp [hsx_pos.ne']

  exact hap_y

end
end PrimeAP.Sharp
end

section
/-!
The short interval wheel adapts the complete-period injection and the
nonunit estimate of Conjectures.Goldbach.GmUnsmoothPsiAp, Part3Wheel.
Only the block index is translated. Its origin is the first integer
strictly past the left endpoint.
-/

open Conjectures.Goldbach.GmUnsmoothPsiApAux
open Finset

noncomputable section

namespace PrimeAP

private theorem interval_count {q a W : ℕ} (hW : 1 ≤ W) (hq : 1 ≤ q)
    (hcop : W.Coprime q) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (((Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n a ∧ n.Coprime W)).card : ℝ) ≤
      ((y - x) / ((W : ℝ) * q) + 1) * W.totient := by
  let L := ⌊x⌋₊ + 1
  let N := ⌊(y - x) / ((W : ℝ) * q)⌋₊
  let T := range (N + 1) ×ˢ (range W).filter (fun u => W.Coprime u)
  have hT : T.card = (N + 1) * W.totient := by
    rw [card_product, card_range, ← Nat.totient_eq_card_coprime]
  have hcard : ((Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n a ∧ n.Coprime W)).card ≤
      (N + 1) * W.totient := by
    rw [← hT]
    refine card_le_card_of_injOn (fun n => ((n - L) / (W * q), n % W)) ?_ ?_
    · intro n hn
      simp only [mem_coe, mem_filter, mem_Ioc] at hn
      simp only [T, mem_coe, mem_product, mem_range, mem_filter]
      refine ⟨Nat.lt_succ_of_le ?_, Nat.mod_lt n hW, ?_⟩
      · have hl : L ≤ n := hn.1.1
        have hu : (n : ℝ) ≤ y := (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (by linarith))
        have hw : (0 : ℝ) < W := by exact_mod_cast hW
        have hd : (0 : ℝ) < q := by exact_mod_cast hq
        apply Nat.le_floor
        apply (le_div_iff₀ (by positivity : 0 < (W : ℝ) * q)).mpr
        have h := Nat.div_mul_le_self (n-L) (W*q)
        have h' : (((n-L)/(W*q) : ℕ) : ℝ) * ((W : ℝ) * q) ≤ ((n-L : ℕ) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_sub hl] at h'
        unfold L at h'
        rw [Nat.cast_add, Nat.cast_one] at h'
        linarith only [h', hu, Nat.lt_floor_add_one x]
      · apply Nat.coprime_iff_gcd_eq_one.mpr
        rw [Nat.gcd_comm W (n % W), ← Nat.gcd_rec W n, Nat.gcd_comm]
        exact hn.2.2
    · intro m hm n hn heq
      simp only [mem_coe, mem_filter, mem_Ioc] at hm hn
      have hdiv : (m-L)/(W*q) = (n-L)/(W*q) := (Prod.ext_iff.mp heq).1
      have hmodW : Nat.ModEq W m n := (Prod.ext_iff.mp heq).2
      have hmodq : Nat.ModEq q m n := hm.2.1.trans hn.2.1.symm
      have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodW, hmodq⟩
      have hmL : L ≤ m := hm.1.1
      have hnL : L ≤ n := hn.1.1
      have hr : (m-L) % (W*q) = (n-L) % (W*q) := hmod.sub_right hmL hnL
      have h₁ := Nat.div_add_mod (m-L) (W*q)
      rw [hdiv, hr, Nat.div_add_mod] at h₁
      omega
  have hN : (N : ℝ) ≤ (y - x) / ((W : ℝ) * q) := Nat.floor_le (by
    exact div_nonneg (sub_nonneg.mpr hxy) (by positivity))
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (by linarith only [hN]) (Nat.cast_nonneg _)

private def entries (q a W : ℕ) (x y : ℝ) :=
  (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n a ∧ n.Coprime W)

private theorem interval_count_lower {q a : ℕ} (hq : 1 ≤ q)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (y - x) / (q : ℝ) - 1 ≤ ((entries q a 1 x y).card : ℝ) := by
  let N := ⌊(y - x) / q⌋₊
  let l := ⌊x⌋₊ + 1
  let b := (a + q - (l % q)) % q
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hL : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hN : (N : ℝ) ≤ (y - x) / q := Nat.floor_le (div_nonneg (sub_nonneg.mpr hxy) hq'.le)
  have hab : Nat.ModEq q (l + b) a := by
    have hl := Nat.mod_lt l hq
    calc
      _ ≡ l % q + (a + q - l % q) [MOD q] :=
        (Nat.mod_modEq l q).symm.add (Nat.mod_modEq _ _)
      _ = a + q := by omega
      _ ≡ a [MOD q] := by simp [Nat.ModEq]
  have hM : ⌊x⌋₊ + q * N ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hL, (le_div_iff₀ hq').mp hN]
  have hcard : (range N).card ≤ (entries q a 1 x y).card := by
    refine card_le_card_of_injOn (fun i => q*i+(l+b)) ?_ ?_
    · intro i hi
      simp only [mem_coe, mem_range] at hi
      simp only [mem_coe, entries, mem_filter, mem_Ioc]
      have hmul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
      rw [Nat.mul_succ] at hmul
      have hb : b < q := Nat.mod_lt _ hq
      refine ⟨⟨?_, ?_⟩, Nat.ModEq.modulus_mul_add.trans hab, Nat.coprime_one_right _⟩ <;>
        unfold l <;> omega
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel hij)
  rw [card_range] at hcard
  have hc : (N : ℝ) ≤ ((entries q a 1 x y).card : ℝ) := Nat.cast_le.mpr hcard
  have hnot := Nat.lt_floor_add_one ((y - x) / q)
  unfold N at hc
  linarith only [hc, hnot]

private theorem interval_abs {q a : ℕ} (hq : 1 ≤ q) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |((entries q a 1 x y).card : ℝ) - (y - x) / q| ≤ 1 := by
  have h₁ := interval_count_lower (a := a) hq hx hxy
  have h₂ := interval_count (a := a) (by decide : 1 ≤ 1) hq (Nat.coprime_one_left q) hx hxy
  simp only [Nat.totient_one, Nat.cast_one, one_mul, mul_one] at h₂
  unfold entries at h₁ ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem entries_crt {q p : ℕ} (hc : p.Coprime q) (a c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, Nat.ModEq (p*q) n b ↔ Nat.ModEq q n a ∧ Nat.ModEq p n c := by
  obtain ⟨b, hb, ha⟩ := Nat.chineseRemainder hc c a
  refine ⟨b, fun n => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun h => ⟨h.2.trans ha, h.1.trans hb⟩, fun h => ⟨h.2.trans hb.symm, h.1.trans ha.symm⟩⟩

/-- Sift an interval in one progression, tracking its exact density and a discrepancy. -/
private structure Wheel (W t e k : ℕ) : Prop where
  pos : 0 < W
  count : W.primeFactors.card ≤ k
  discrepancy : ∀ {q a : ℕ}, 1 ≤ q → W.Coprime q → ∀ {x y : ℝ}, 1 ≤ x → x ≤ y →
    |((entries q a W x y).card : ℝ) - (y - x) * t / ((W : ℝ) * q)| ≤ e

private theorem wheel_two : Wheel 2 1 1 1 := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro q a hq hc x y hx hxy
  obtain ⟨b, hb⟩ := entries_crt hc a 1
  have heq : entries q a 2 x y = entries (2*q) b 1 x y := by
    ext n
    have odd : n.Coprime 2 ↔ Nat.ModEq 2 n 1 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
        Nat.ModEq, show (1 : ℕ) % 2 = 1 by decide]
      omega
    rw [entries, entries, mem_filter, mem_filter, hb, odd]
    exact ⟨fun h => ⟨h.1, h.2, Nat.coprime_one_right _⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [heq]
  have h := interval_abs (a := b) (by omega : 1 ≤ 2*q) hx hxy
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_one] using h

private theorem Wheel.step {W t e k p : ℕ} (h : Wheel W t e k) (hp : p.Prime)
    (hc : W.Coprime p) : Wheel (p * W) ((p-1)*t) (e+e) (k+1) := by
  refine ⟨Nat.mul_pos hp.pos h.pos, ?_, ?_⟩
  · rw [Nat.primeFactors_mul hp.ne_zero h.pos.ne', hp.primeFactors]
    have hcard := card_union_le ({p} : Finset ℕ) W.primeFactors
    rw [card_singleton] at hcard
    exact hcard.trans (by have := h.count; omega)
  intro q a hq hcop x y hx hxy
  obtain ⟨hpc, hwc⟩ := Nat.coprime_mul_iff_left.mp hcop
  obtain ⟨b, hb⟩ := entries_crt hpc a 0
  have hsum : (entries q a W x y).card =
      (entries q a (p*W) x y).card + (entries (p*q) b W x y).card := by
    have h1 : (entries q a W x y).filter (fun n => ¬p ∣ n) = entries q a (p*W) x y := by
      ext n
      rw [entries, entries, mem_filter, mem_filter, mem_filter, Nat.coprime_mul_iff_right,
        show n.Coprime p ↔ p.Coprime n from Nat.coprime_comm, hp.coprime_iff_not_dvd]
      tauto
    have h2 : (entries q a W x y).filter (fun n => p ∣ n) = entries (p*q) b W x y := by
      ext n
      rw [entries, entries, mem_filter, mem_filter, mem_filter, hb, Nat.modEq_zero_iff_dvd]
      tauto
    rw [← h1, ← h2, Nat.add_comm, card_filter_add_card_filter_not]
  have eqn : ((entries q a (p*W) x y).card : ℝ) =
      (entries q a W x y).card - ((entries (p*q) b W x y).card : ℝ) := by
    rw [hsum, Nat.cast_add]
    ring
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hw' : (0 : ℝ) < W := by exact_mod_cast h.pos
  have main : (y-x)*(((p-1)*t : ℕ) : ℝ) / (((p * W : ℕ) : ℝ)*q) =
      (y-x)*t / ((W : ℝ)*q) - (y-x)*t / ((W : ℝ)*((p*q : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [eqn, main, sub_sub_sub_comm, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (h.discrepancy hq hwc hx hxy)
    (h.discrepancy (Nat.mul_pos hp.pos hq) (Nat.coprime_mul_iff_right.mpr ⟨hc, hwc⟩) hx hxy))

private theorem psiAP_shift_le {q a W : ℕ} (hW : 1 ≤ W) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    {C : ℝ} (h : ((entries q a W x y).card : ℝ) + W.primeFactors.card ≤ C) :
    psiAP y q a - psiAP x q a ≤ C * Real.log y := by
  let S := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => Nat.ModEq q n a)
  let S₁ := S.filter (fun n => n.Coprime W)
  let S₂ := S.filter (fun n => ¬n.Coprime W)
  have hl : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hu : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hy := hx.trans hxy
  have hsub : (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq q n a) ⊆
      (Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q n a) :=
    filter_subset_filter _ (Icc_subset_Icc_right hu)
  have hdiff : (Icc 1 ⌊y⌋₊).filter (fun n => Nat.ModEq q n a) \
      (Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq q n a) = S := by
    ext n
    simp only [S, mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
    by_cases hn : Nat.ModEq q n a <;> simp [hn]
    omega
  have hsplit : psiAP y q a - psiAP x q a =
      (∑ n ∈ S₁, ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ S₂, ArithmeticFunction.vonMangoldt n := by
    unfold psiAP
    rw [← sum_sdiff_eq_sub hsub, hdiff, ← sum_filter_add_sum_filter_not S (fun n => n.Coprime W)]
  have h₁ : ∑ n ∈ S₁, ArithmeticFunction.vonMangoldt n ≤ (S₁.card : ℝ) * Real.log y := by
    calc
      _ ≤ ∑ _n ∈ S₁, Real.log y := by
        refine sum_le_sum fun n hn => ?_
        simp only [S₁, S, mem_filter, mem_Ioc] at hn
        have hn1 : 0 < n := Nat.lt_trans hl hn.1.1.1
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hn1)
            ((Nat.cast_le.mpr hn.1.1.2).trans (Nat.floor_le (by linarith))))
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  have h₂ : ∑ n ∈ S₂, ArithmeticFunction.vonMangoldt n ≤
      (W.primeFactors.card : ℝ) * Real.log y := by
    have hs : S₂ ⊆ (range (⌊y⌋₊ + 1)).filter (fun k => ¬ k.Coprime W) := by
      intro n hn
      simp only [S₂, S, mem_filter, mem_Ioc, mem_range] at hn ⊢
      exact ⟨Nat.lt_succ_of_le hn.1.1.2, hn.2⟩
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n)
      hs (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 := Conjectures.Goldbach.FiniteFixedNonunitMangoldt W ⌊y⌋₊ hW (hl.trans hu)
    have h3 : (W.primeFactors.card : ℝ) * Real.log (⌊y⌋₊ : ℝ) ≤
        (W.primeFactors.card : ℝ) * Real.log y :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hl.trans hu)
        (Nat.floor_le (by linarith))) (Nat.cast_nonneg _)
    exact h1.trans (h2.trans h3)

  rw [hsplit]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [S₁, S, filter_filter, entries] using h)
    (Real.log_nonneg hy)

private theorem Wheel.bound {W t e k q a d : ℕ} (hw : Wheel W t e k)
    (hq : 1 ≤ q) (hc : W.Coprime q) (hd : 1 ≤ d) {c h : ℕ}
    (hφ : 1000 * t * d ≤ c * W * q) (hadd : e + k ≤ h)
    {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    psiAP y q a - psiAP x q a ≤ ((c : ℝ) / 1000 * (y - x) / d + h) * Real.log y := by
  apply psiAP_shift_le hw.pos hx hxy
  have hcnt := (abs_le.mp (hw.discrepancy (a := a) hq hc hx hxy)).2
  have hbase : (t : ℝ) / ((W : ℝ) * q) ≤ ((c : ℝ) / 1000) / d := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hw' : (0 : ℝ) < W := by exact_mod_cast hw.pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    apply (div_le_div_iff₀ (by positivity) hd').mpr
    have hφ' : 1000 * (t : ℝ) * d ≤ (c : ℝ) * W * q := by exact_mod_cast hφ
    linarith only [hφ']
  have hadd' : (e : ℝ) + W.primeFactors.card ≤ h := by
    exact_mod_cast (Nat.add_le_add_left hw.count e).trans hadd
  have hmul := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr hxy)
  rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (y - x) ((c : ℝ) / 1000)] at hmul
  linarith only [hmul, hcnt, hadd']

private theorem wheel223092870 : Wheel 223092870 36495360 256 9 := by
  refine Wheel.step (p := 23) (W := 9699690) (t := 1658880) (e := 128) (k := 8) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 510510) (t := 92160) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 30030) (t := 5760) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 2310) (t := 480) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel74364290 : Wheel 74364290 18247680 128 8 := by
  refine Wheel.step (p := 23) (W := 3233230) (t := 829440) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 170170) (t := 46080) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 10010) (t := 2880) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 770) (t := 240) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 70) (t := 24) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 10) (t := 4) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel44618574 : Wheel 44618574 9123840 128 8 := by
  refine Wheel.step (p := 23) (W := 1939938) (t := 414720) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 102102) (t := 23040) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 6006) (t := 1440) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 462) (t := 120) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 42) (t := 12) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel31870410 : Wheel 31870410 6082560 128 8 := by
  refine Wheel.step (p := 23) (W := 1385670) (t := 276480) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 72930) (t := 15360) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 4290) (t := 960) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 330) (t := 80) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel20281170 : Wheel 20281170 3649536 128 8 := by
  refine Wheel.step (p := 23) (W := 881790) (t := 165888) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 46410) (t := 9216) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 2730) (t := 576) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel17160990 : Wheel 17160990 3041280 128 8 := by
  refine Wheel.step (p := 23) (W := 746130) (t := 138240) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 39270) (t := 7680) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 2310) (t := 480) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel13123110 : Wheel 13123110 2280960 128 8 := by
  refine Wheel.step (p := 23) (W := 570570) (t := 103680) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 19) (W := 30030) (t := 5760) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 2310) (t := 480) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel11741730 : Wheel 11741730 2027520 128 8 := by
  refine Wheel.step (p := 23) (W := 510510) (t := 92160) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 30030) (t := 5760) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 2310) (t := 480) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel9699690 : Wheel 9699690 1658880 128 8 := by
  refine Wheel.step (p := 19) (W := 510510) (t := 92160) (e := 64) (k := 7) ?_ (by decide) (by decide)
  refine Wheel.step (p := 17) (W := 30030) (t := 5760) (e := 32) (k := 6) ?_ (by decide) (by decide)
  refine Wheel.step (p := 13) (W := 2310) (t := 480) (e := 16) (k := 5) ?_ (by decide) (by decide)
  refine Wheel.step (p := 11) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two

private theorem wheel2310 : Wheel 2310 480 16 5 := by
  refine Wheel.step (p := 11) (W := 210) (t := 48) (e := 8) (k := 4) ?_ (by decide) (by decide)
  refine Wheel.step (p := 7) (W := 30) (t := 8) (e := 4) (k := 3) ?_ (by decide) (by decide)
  refine Wheel.step (p := 5) (W := 6) (t := 2) (e := 2) (k := 2) ?_ (by decide) (by decide)
  refine Wheel.step (p := 3) (W := 2) (t := 1) (e := 1) (k := 1) ?_ (by decide) (by decide)
  exact wheel_two


private theorem large_coprime {q : ℕ} (h13 : 13 ≤ q) (hp : q.Prime) : Nat.Coprime 2310 q := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  rw [show 2310 = 11 * (7 * (5 * (3 * 2))) by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with h|h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

private theorem large_coprime_extra {q : ℕ} (hq : 24 ≤ q) (hp : q.Prime) :
    Nat.Coprime 223092870 q := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  rw [show 223092870 = 23 * (19 * (17 * (13 * (11 * (7 * (5 * (3 * 2))))))) by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

theorem psiAP_short {q a : ℕ} (h13 : 13 ≤ q) (hp : q.Prime) {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) :
    psiAP y q a - psiAP x q a ≤ (0.208 * (y - x) / q + 485) * Real.log y := by
  convert wheel2310.bound (c := 208) (h := 485) (a := a)
    hp.one_lt.le (large_coprime h13 hp) hp.one_lt.le (by omega) (by decide) hx hxy using 1
  norm_num

theorem psiAP_short_phi_extra {q a : ℕ} (h3 : 3 ≤ q) (hp : q.Prime) {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) :
    psiAP y q a - psiAP x q a ≤ (0.164 * (y - x) / q.totient + 265) * Real.log y := by
  have hd : 1 ≤ q.totient := Nat.totient_pos.mpr hp.pos
  rw [show (0.164 : ℝ) = (↑(164 : ℕ) : ℝ) / 1000 by norm_num,
    show (265 : ℝ) = (↑(265 : ℕ) : ℝ) by norm_num]
  by_cases h24 : 24 ≤ q
  · exact wheel223092870.bound hp.one_lt.le (large_coprime_extra h24 hp) hd
      (by rw [Nat.totient_prime hp]; omega) (by decide) hx hxy
  have hcase : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
    have h23 : q ≤ 23 := by omega
    interval_cases q <;> first | omega | contradiction
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wheel74364290.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel44618574.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel31870410.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel20281170.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel17160990.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel13123110.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel11741730.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy
  · exact wheel9699690.bound hp.one_lt.le (by decide) hd
      (by rw [Nat.totient_prime hp]; decide) (by decide) hx hxy

theorem psiAP_short_phi {q a : ℕ} (h3 : 3 ≤ q) (hp : q.Prime) {x y : ℝ} (hx : 1 ≤ x)
    (hxy : x ≤ y) :
    psiAP y q a - psiAP x q a ≤ (0.208 * (y - x) / q.totient + 485) * Real.log y := by
  refine (psiAP_short_phi_extra h3 hp hx hxy).trans ?_
  have hx' : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hy' := Real.log_nonneg (hx.trans hxy)
  gcongr <;> norm_num

end PrimeAP
end
end
