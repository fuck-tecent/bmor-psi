import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace RunnerFourier443
open scoped BigOperators ComplexConjugate
open Finset Complex

abbrev R := ZMod 443
abbrev X := Fin 443
abbrev I₁ := Fin 12
def wave (k : R) (x : X) : ℂ := ZMod.stdAddChar (k * (x.val : R))

theorem wave_neg (k : R) (x : X) : wave (-k) x = conj (wave k x) := by
  simp only [wave, neg_mul, AddChar.map_neg_eq_conj]

theorem wave_zero (x : X) : wave 0 x = 1 := by
  simp only [wave, zero_mul, AddChar.map_zero_eq_one]

theorem wave_nat (n : ℕ) (x : X) :
    wave (n : R) x =
      Complex.exp (((2 * Real.pi * n * (x.val : ℝ) / 443 : ℝ) : ℂ) * I) := by
  unfold wave
  rw [show (n : R) * x.val = (((n : ℤ) * (x.val : ℤ) : ℤ) : R) by push_cast; rfl,
      ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem wave_hat (k : R) (x : X) :
    Complex.exp (-(2 * Real.pi * I * (k.val : ℂ) * (x.val : ℂ) / 443)) =
    wave (-k) x := by
  rw [wave_neg]
  have hk := wave_nat k.val x
  rw [ZMod.natCast_zmod_val] at hk
  rw [hk, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem wave_orthogonal (k : R) (hk : k ≠ 0) : ∑ x : X, wave (-k) x = 0 := by
  calc
    _ = ∑ j : R, ZMod.stdAddChar (-k * j) := by
      refine Fintype.sum_equiv (ZMod.finEquiv 443).toEquiv _ _ ?_
      intro x
      change ZMod.stdAddChar (-k * (x.val : R)) = ZMod.stdAddChar (-k * ZMod.finEquiv 443 x)
      rw [show (x.val : R) = ZMod.finEquiv 443 x from ZMod.natCast_zmod_val (ZMod.finEquiv 443 x)]
    _ = 0 := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 443 (neg_ne_zero.mpr hk))

def fm (r : I₁ → ℕ) (t : I₁ → X) (x : X) : ℕ :=
  (Finset.univ.filter (fun i : I₁ => (r i * x.val + 443 - (t i).val) % 443 < 43)).card

set_option maxRecDepth 4096 in
theorem mass (r : I₁ → ℕ) (t : I₁ → X) (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 221) :
    (∑ x : X, fm r t x) = 516 := by
  have hstrip (i : I₁) :
      (∑ x : X, if (r i * x.val + 443 - (t i).val) % 443 < 43 then (1 : ℕ) else 0) = 43 := by
    have hp : Nat.Prime 443 := by decide
    have hc : Nat.Coprime 443 (r i) :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hr i).1
        (lt_of_le_of_lt (hr i).2 (by decide)))
    let f : X → X := fun x =>
      ⟨(r i * x.val + 443 - (t i).val) % 443, Nat.mod_lt _ (by decide)⟩
    have hf : Function.Injective f := by
      intro x y h
      have he := congrArg Fin.val h
      change r i * x.val + 443 - (t i).val ≡ r i * y.val + 443 - (t i).val [MOD 443] at he
      rw [Nat.add_sub_assoc (t i).isLt.le (r i * x.val),
          Nat.add_sub_assoc (t i).isLt.le (r i * y.val)] at he
      have hxy := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ he)
      exact Fin.ext (hxy.eq_of_lt_of_lt x.isLt y.isLt)
    let e := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨hf,rfl⟩)
    calc
      _ = ∑ x : X, if x.val < 43 then (1 : ℕ) else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ x ∈ Finset.range 443, if x < 43 then (1 : ℕ) else 0 :=
        Fin.sum_univ_eq_sum_range (fun x => if x < 43 then (1 : ℕ) else 0) _
      _ = 43 := by
        have hrange : (Finset.range 443).filter (fun n => n < 43) = Finset.range 43 := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [← Finset.sum_filter, hrange]
        simp
  calc
    _ = ∑ x : X, ∑ i : I₁, if (r i * x.val + 443 - (t i).val) % 443 < 43 then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, fm]
    _ = ∑ i : I₁, ∑ x : X, if (r i * x.val + 443 - (t i).val) % 443 < 43 then 1 else 0 :=
      Finset.sum_comm
    _ = 516 := by simp only [hstrip, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]


def en (m : X → ℕ) (f : X → ℝ) : ℝ :=
  ∑ x : X, ((m x : ℝ) - 1) * (f x)^2
def trig (r : I₁ → ℕ) (a₀ : ℝ) (a b c d : I₁ → ℝ) (x : X) : ℝ :=
  a₀ + ∑ i : I₁,
    (a i * (wave (r i) x).re + b i * (wave (r i) x).im +
     c i * (wave (2 * (r i : R)) x).re + d i * (wave (2 * (r i : R)) x).im)

theorem trig_formula (r : I₁ → ℕ) (a₀ : ℝ) (a b c d : I₁ → ℝ) (x : X) :
    trig r a₀ a b c d x = a₀ + ∑ i : I₁,
      (a i * Real.cos (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
       b i * Real.sin (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
       c i * Real.cos (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
       d i * Real.sin (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443)) := by
  unfold trig
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2 * (r i : R) = ((2 * r i : ℕ) : R) by push_cast; rfl,
      wave_nat, wave_nat]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [show 2 * Real.pi * (2 * (r i : ℝ)) = 4 * Real.pi * (r i : ℝ) by ring]

def TR (r : I₁ → ℕ) (f : X → ℝ) : Prop :=
  ∃ (a₀ : ℝ) (a b c d : I₁ → ℝ), ∀ x, trig r a₀ a b c d x = f x

theorem tr_const (r : I₁ → ℕ) (a₀ : ℝ) : TR r (fun _ => a₀) := by
  refine ⟨a₀, 0, 0, 0, 0, ?_⟩
  intro x
  simp [trig]

theorem tr_add {r : I₁ → ℕ} {f g : X → ℝ} (hf : TR r f) (hg : TR r g) :
    TR r (fun x => f x + g x) := by
  obtain ⟨a₀,a,b,c,d,ha⟩ := hf
  obtain ⟨b₀,u,v,y,z,hb⟩ := hg
  refine ⟨a₀+b₀,a+u,b+v,c+y,d+z,?_⟩
  intro x
  dsimp only
  rw [← ha x, ← hb x]
  simp only [trig, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem tr_one (r : I₁ → ℕ) (i : I₁) (a b c d : ℝ) :
    TR r (fun x => a * (wave (r i) x).re + b * (wave (r i) x).im +
      c * (wave (2 * (r i : R)) x).re + d * (wave (2 * (r i : R)) x).im) := by
  refine ⟨0, fun j => if i=j then a else 0, fun j => if i=j then b else 0,
    fun j => if i=j then c else 0, fun j => if i=j then d else 0,?_⟩
  intro x
  unfold trig
  rw [zero_add, Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ h
    simp [Ne.symm h]


theorem tr_sum {ι : Type} (r : I₁ → ℕ) (s : Finset ι) (f : ι → X → ℝ)
    (h : ∀ i, TR r (f i)) : TR r (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tr_const r 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact tr_add (h i) ih

theorem tr_smul {r : I₁ → ℕ} {f : X → ℝ} (u : ℝ) (hf : TR r f) :
    TR r (fun x => u * f x) := by
  obtain ⟨a₀,a,b,c,d,h⟩ := hf
  refine ⟨u*a₀, fun i => u*a i, fun i => u*b i, fun i => u*c i, fun i => u*d i, ?_⟩
  intro x
  dsimp only
  rw [← h x]
  simp only [trig, mul_add, Finset.mul_sum, mul_assoc]

def theta (n : ℕ) (x : X) : ℝ := 2 * Real.pi * n * (x.val : ℝ) / 443

def shift (s : X) : ℝ := 2 * Real.pi * (s.val + 21 : ℝ) / 443

def phase (n : ℕ) (s : X) (x : X) : ℝ :=
  2 * Real.pi * ((n : ℝ) * (x.val : ℝ) - (s.val : ℝ) - 21) / 443

def pulse (n : ℕ) (s : X) (x : X) : ℝ :=
  Real.sin (phase n s x) - (1 / 2 : ℝ) * Real.sin (2 * phase n s x)

theorem phase_eq (n : ℕ) (s : X) (x : X) : phase n s x = theta n x - shift s := by
  unfold phase theta shift
  ring

theorem phase2_eq (n : ℕ) (s : X) (x : X) : 2 * phase n s x = theta (2*n) x - 2 * shift s := by
  unfold phase theta shift
  push_cast
  ring

theorem wr (n : ℕ) (x : X) : (wave n x).re = Real.cos (theta n x) := by
  rw [wave_nat, Complex.exp_ofReal_mul_I_re]; rfl

theorem wi (n : ℕ) (x : X) : (wave n x).im = Real.sin (theta n x) := by
  rw [wave_nat, Complex.exp_ofReal_mul_I_im]; rfl

theorem pulse_rep (r : I₁ → ℕ) (i : I₁) (s : X) : TR r (pulse (r i) s) := by
  let a := shift s
  have h := tr_one r i (-Real.sin a) (Real.cos a) (Real.sin (2*a)/2) (-Real.cos (2*a)/2)
  convert h using 1
  funext x
  unfold pulse
  rw [phase2_eq, phase_eq, show (2 * (r i : R)) = ((2 * r i : ℕ) : R) by push_cast; rfl,
      wr, wr, wi, wi, Real.sin_sub, Real.sin_sub]
  unfold a
  ring



theorem pulse_bound {n : ℕ} (s x : X) (hx : (n * x.val + 443 - s.val) % 443 < 43) :
    (pulse n s x)^2 ≤ (27 / 2000 : ℝ)^2 := by
  let m := n * x.val + 443 - s.val
  let y := 2 * Real.pi * ((m % 443 : ℕ) - (21:ℝ)) / 443
  let a : ℤ := (m/443 : ℕ) - (1:ℤ)
  have h₀ : (m % 443 : ℕ) ≤ 42 := Nat.le_of_lt_succ hx
  have h₁ : ((m % 443 : ℕ) : ℝ) ≤ 42 := by exact_mod_cast h₀
  have h₂ : 0 ≤ ((m % 443 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₃ := Nat.mod_add_div m 443
  have h₄ : m % 443 + 443 * (m/443) + s.val = n * x.val + 443 := by
    rw [h₃]
    unfold m
    omega
  have h₅ : ((m % 443 : ℕ) : ℝ) + 443 * ((m / 443 : ℕ) : ℝ) + s.val =
      (n : ℝ) * x.val + 443 := by exact_mod_cast h₄
  have he : phase n s x = y + (a : ℝ) * (2 * Real.pi) := by
    unfold phase y a
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linear_combination (-2 * Real.pi / 443) * h₅
  have hy : |y| ≤ 3/10 := by
    have hp := Real.pi_lt_d2
    have hplo := Real.pi_pos
    unfold y
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hplo.le h₂,
      mul_le_mul_of_nonneg_left h₁ hplo.le]
  have hsin : |Real.sin y| ≤ 3/10 := Real.abs_sin_le_abs.trans hy
  have hcos : |1 - Real.cos y| ≤ 9/200 := by
    have hh := Real.sin_sq_le_sq (x := y/2)
    have hsq : y^2 ≤ (3/10:ℝ)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg y) hy 2
    have hid : 1 - Real.cos y = 2 * (Real.sin (y/2))^2 := by
      have hc := Real.cos_two_mul' (y/2)
      rw [show 2 * (y/2) = y by ring] at hc
      nlinarith [Real.sin_sq_add_cos_sq (y/2)]
    rw [hid, abs_of_nonneg (by positivity)]
    nlinarith
  have hpl : pulse n s x = Real.sin y * (1 - Real.cos y) := by
    unfold pulse
    rw [Real.sin_two_mul, he, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    ring
  rw [hpl]
  have hb : |Real.sin y * (1 - Real.cos y)| ≤ 27 / 2000 := by
    rw [abs_mul]
    exact (mul_le_mul hsin hcos (abs_nonneg _) (by positivity)).trans (by norm_num)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

set_option maxRecDepth 4096 in
theorem strip_en (n : ℕ) (s : X) (hn : 1 ≤ n ∧ n ≤ 221) :
    (∑ x ∈ Finset.univ.filter (fun x : X => (n * x.val + 443 - s.val) % 443 < 43),
      (pulse n s x) ^ 2) ≤ (1 / 100 : ℝ) := by
  let f : X → ℕ := fun x => (n * x.val + 443 - s.val) % 443
  let A := Finset.univ.filter (fun x => f x < 43)
  have hp : Nat.Prime 443 := by decide
  have hc : Nat.Coprime 443 n :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn.1 (by omega))
  have hle : A.card ≤ (Finset.range 43).card := by
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x _ y _ he
      change n * x.val + 443 - s.val ≡ n * y.val + 443 - s.val [MOD 443] at he
      rw [Nat.add_sub_assoc s.isLt.le (n * x.val), Nat.add_sub_assoc s.isLt.le (n * y.val)] at he
      have hxy := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ he)
      exact Fin.ext (hxy.eq_of_lt_of_lt x.isLt y.isLt)
  rw [Finset.card_range] at hle
  refine (Finset.sum_le_card_nsmul A _ ((27 / 2000 : ℝ)^2)
    (fun x hx => pulse_bound s x (Finset.mem_filter.mp hx).2)).trans ?_
  rw [nsmul_eq_mul]
  have hh : (A.card : ℝ) ≤ 43 := by exact_mod_cast hle
  linarith



theorem wave_add (k l : R) (x : X) :
    wave (k + l) x = wave k x * wave l x := by
  simp only [wave, add_mul, AddChar.map_add_eq_mul]

theorem cos_vanish {k : R} (hk : k ≠ 0) (f : X → ℝ) (u : ℂ)
    (he : ∀ x, Complex.exp ((f x : ℂ) * I) = wave k x * u) :
    ∑ x : X, Real.cos (f x) = 0 := by
  have hz : (∑ x : X, wave k x) = 0 := by
    simpa only [neg_neg] using wave_orthogonal (-k) (neg_ne_zero.mpr hk)
  calc
    _ = (∑ x : X, wave k x * u).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl (fun x _ => by rw [← he, Complex.exp_ofReal_mul_I_re])
    _ = 0 := by rw [← Finset.sum_mul, hz, zero_mul, Complex.zero_re]

def sn (n : ℕ) (a : ℝ) (x : X) : ℝ := Real.sin (theta n x - a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem sn_inner (n m : ℕ) (a b : ℝ) (hb : (n+m) % 443 ≠ 0)
    (hd : n % 443 ≠ m % 443 ∨ n = m ∧ a = b) :
    ∑ x : X, sn n a x * sn m b x = if n = m then (443/2 : ℝ) else 0 := by
  have hp : (n:R) + (m:R) ≠ 0 := by
    rw [← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hb (Nat.mod_eq_zero_of_dvd h)
  have hsum : (∑ x : X, Real.cos ((theta n x - a) + (theta m x - b))) = 0 := by
    refine cos_vanish hp _ (Complex.exp (-((a+b:ℝ):ℂ) * I)) ?_
    intro x
    rw [wave_add, wave_nat, wave_nat, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold theta
    push_cast
    ring
  have hdiff : (∑ x : X, Real.cos ((theta n x - a) - (theta m x - b))) =
      if n = m then (443:ℝ) else 0 := by
    rcases hd with he | ⟨rfl, rfl⟩
    · rw [ite_eq_right (show n ≠ m from fun h => he (congrArg (· % 443) h))]
      have hm : (n:R) + -(m:R) ≠ 0 := by
        rw [← sub_eq_add_neg, sub_ne_zero]
        intro h
        have hh := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast] at hh
        exact he hh
      refine cos_vanish hm _ (Complex.exp (-((a-b:ℝ):ℂ) * I)) ?_
      intro x
      rw [wave_add, wave_neg, wave_nat, wave_nat, ← Complex.exp_conj, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      unfold theta
      push_cast
      ring
    · simp [X]
  have eq (x : X) : sn n a x * sn m b x =
      (Real.cos ((theta n x - a) - (theta m x - b)) -
      Real.cos ((theta n x - a) + (theta m x - b))) / 2 := by
    rw [Real.cos_sub, Real.cos_add]
    unfold sn
    ring
  simp_rw [eq, ← Finset.sum_div, Finset.sum_sub_distrib, hdiff, hsum, sub_zero]
  split <;> norm_num

set_option maxHeartbeats 500000 in
theorem wavelet_dot (n m : ℕ) (s t : X) (hn : 1 ≤ n ∧ n ≤ 221)
    (hm : 1 ≤ m ∧ m ≤ 221)
    (h : (n = m ∧ s = t) ∨ (n ≠ m ∧ (2*n) % 443 ≠ m ∧ (2*n+m) % 443 ≠ 0 ∧
          (2*m) % 443 ≠ n ∧ (2*m+n) % 443 ≠ 0)) :
    ∑ x : X, pulse n s x * pulse m t x =
    if n = m then (5/8:ℝ) * 443 else 0 := by
  have he (x : X) : pulse n s x * pulse m t x =
      sn n (shift s) x * sn m (shift t) x -
      1/2 * (sn (2*n) (2*shift s) x * sn m (shift t) x) -
      1/2 * (sn n (shift s) x * sn (2*m) (2*shift t) x) +
      1/4 * (sn (2*n) (2*shift s) x * sn (2*m) (2*shift t) x) := by
    unfold sn pulse
    rw [phase2_eq, phase2_eq, phase_eq, phase_eq]
    ring
  have hh : n = m → s = t := by tauto
  have h₀ := sn_inner n m (shift s) (shift t) (by omega)
    (by by_cases e : n = m; exact .inr ⟨e,congrArg shift (hh e)⟩; left; omega)
  have h₁ := sn_inner (2*n) m (2*shift s) (shift t) (by omega) (by left; omega)
  have h₂ := sn_inner n (2*m) (shift s) (2*shift t) (by omega) (by left; omega)
  have h₃ := sn_inner (2*n) (2*m) (2*shift s) (2*shift t) (by omega)
    (by by_cases e : n = m; exact .inr ⟨by omega, by rw [hh e]⟩; left; omega)
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    h₀, h₁, h₂, h₃]
  rw [ite_eq_right (show 2*n ≠ m by omega), ite_eq_right (show n ≠ 2*m by omega)]
  by_cases e : n=m
  · simp only [ite_eq_left e, ite_eq_left (show 2*n=2*m by omega)]
    norm_num
  · simp only [ite_eq_right e, ite_eq_right (show 2*n≠2*m by omega)]
    norm_num


def fh (m : X → ℕ) (k : R) : ℂ := ∑ x : X, (m x : ℂ) * wave (-k) x

def gfun (r : I₁ → ℕ) (m : X → ℕ) (x : X) : ℝ :=
  (2/443:ℝ) * ∑ i : I₁,
    ((fh m (r i) * wave (r i) x).re + (fh m (2 * (r i:R)) * wave (2 * (r i:R)) x).re)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem gformula (r : I₁ → ℕ) (m : X → ℕ) (x : X) :
    gfun r m x =
      (2 / 443 : ℝ) * ∑ i : Fin 12,
          ((fh m (r i : ZMod 443) * Complex.exp (2 * Real.pi * Complex.I * (r i : ℂ) * (x.val : ℂ) / 443)).re +
           (fh m (2 * r i : ZMod 443) * Complex.exp (4 * Real.pi * Complex.I * (r i : ℂ) * (x.val : ℂ) / 443)).re) := by
  unfold gfun
  refine congrArg (fun y : ℝ => 2/443 * y) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  have h₁ : wave (r i) x = Complex.exp (2 * Real.pi * I * (r i : ℂ) * (x.val : ℂ) / 443) := by
    rw [wave_nat]
    congr 1
    push_cast
    ring
  have h₂ : wave (2 * (r i:R)) x =
      Complex.exp (4 * Real.pi * I * (r i : ℂ) * (x.val : ℂ) / 443) := by
    rw [show 2 * (r i:R) = ((2 * r i : ℕ) : R) by push_cast; rfl, wave_nat]
    congr 1
    push_cast
    ring
  rw [h₁,h₂]

theorem g_rep (r : I₁ → ℕ) (m : X → ℕ) : TR r (gfun r m) := by
  apply tr_smul
  refine tr_sum r univ (fun i x =>
    (fh m (r i) * wave (r i) x).re + (fh m (2 * (r i:R)) * wave (2 * (r i:R)) x).re) ?_
  intro i
  convert tr_one r i (fh m (r i)).re (-(fh m (r i)).im)
    (fh m (2 * (r i:R))).re (-(fh m (2 * (r i:R))).im) using 1
  funext x
  simp only [Complex.mul_re]
  ring

set_option maxRecDepth 3072 in
theorem fh_dot (m : X → ℕ) (k : R) (hk : k ≠ 0) :
    (∑ x : X, ((m x:ℝ)-1)*(fh m k * wave k x).re) = ‖fh m k‖ ^ 2 := by
  have hw : (∑ x : X, wave k x) = 0 := by
    simpa only [neg_neg] using wave_orthogonal (-k) (neg_ne_zero.mpr hk)
  have eq : (∑ x : X, ((m x:ℂ)-1)*wave k x) = conj (fh m k) := by
    simp only [fh, wave_neg, map_sum, map_mul, Complex.conj_natCast,
      starRingEnd_self_apply, sub_mul, one_mul, Finset.sum_sub_distrib, hw, sub_zero]
  calc
    _ = (fh m k * ∑ x : X, ((m x:ℂ)-1)*wave k x).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_left_comm]
      simp
    _ = _ := by rw [eq, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem proj (r : I₁ → ℕ) (m : X → ℕ) (hr : ∀ i, 1 ≤ r i ∧ r i ≤ 221) :
    (∑ x : X, ((m x:ℝ)-1)*gfun r m x) =
      (2/443:ℝ) * ∑ i : I₁, (‖fh m (r i)‖^2 + ‖fh m (2 * (r i:R))‖^2) := by
  have ht (x : X) : ((m x:ℝ)-1)*gfun r m x =
      (2/443:ℝ) * ∑ i : I₁,
        (((m x:ℝ)-1)*(fh m (r i) * wave (r i) x).re +
         ((m x:ℝ)-1)*(fh m (2 * (r i:R)) * wave (2 * (r i:R)) x).re) := by
    unfold gfun
    rw [mul_left_comm]
    simp only [Finset.mul_sum, mul_add]
  simp_rw [ht, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (fun y : ℝ => 2/443 * y) ?_
  refine Finset.sum_congr rfl ?_
  intro i _
  have hn := hr i
  have hz (n : ℕ) (h₀ : 0 < n) (h₁ : n < 443) : (n:R) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h₀ h₁
  have h₂ : (2 * (r i:R)) ≠ 0 := by
    rw [show 2 * (r i:R) = ((2 * r i : ℕ) : R) by push_cast; rfl]
    exact hz _ (by omega) (by omega)
  rw [Finset.sum_add_distrib, fh_dot m _ (hz (r i) (by omega) (by omega)), fh_dot m _ h₂]


def bil (m : X → ℕ) (f g : X → ℝ) : ℝ := ∑ x : X, ((m x:ℝ)-1) * f x * g x

theorem bil_self (m : X → ℕ) (f : X → ℝ) : bil m f f = en m f := by
  simp only [bil, en, sq, mul_assoc]

theorem en_nonneg (m : X → ℕ) (f : X → ℝ) (hm : ∀ x, 1 ≤ m x) : 0 ≤ en m f := by
  exact sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hm x)) (sq_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem weighted_cs (m : X → ℕ) (f g : X → ℝ) (hm : ∀ x, 1 ≤ m x) :
    (bil m f g)^2 ≤ en m f * en m g := by
  let v := fun (h : X → ℝ) (x : X) => Real.sqrt ((m x:ℝ)-1) * h x
  have hs (h k : X → ℝ) : ∑ x : X, v h x * v k x = bil m h k := by
    apply Finset.sum_congr rfl
    intro x _
    have hp : 0 ≤ (m x:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm x)
    unfold v
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hp, mul_assoc]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (v f) (v g)
  simp only [sq, hs, bil_self] at h
  simpa only [sq] using h

theorem en_one (m : X → ℕ) (h : ∑ x : X, m x = 516) : en m (fun _ => 1) = 73 := by
  have hh : ∑ x : X, (m x:ℝ) = 516 := by exact_mod_cast h
  simp only [en, one_pow, mul_one, Finset.sum_sub_distrib, hh, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

set_option maxRecDepth 4096 in
theorem gram_eq (m : X → ℕ) (P : I₁ → X → ℝ) (c : I₁ → ℝ) :
    (∑ i : I₁, ∑ j : I₁, c i * c j * bil m (P i) (P j)) =
      en m (fun x => ∑ i : I₁, c i * P i x) := by
  simp only [bil, en, sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  have hi (i : I₁) :
      (∑ j : I₁, ∑ x : X, c i * c j * (((m x:ℝ)-1)*P i x*P j x)) =
      ∑ x : X, ∑ j : I₁, c i * c j * (((m x:ℝ)-1)*P i x*P j x) := Finset.sum_comm
  simp_rw [hi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => ?_)))
  ring

theorem schur_id (m : X → ℕ) (g : X → ℝ) (h : ∑ x : X, m x = 516) :
    let A := ∑ x : X, ((m x:ℝ)-1)*g x
    en m (fun x => A + (-73) * g x) = 73 * (73 * en m g - A^2) := by
  intro A
  have he (x : X) : ((m x:ℝ)-1)*(A + (-73)*g x)^2 =
      A^2 * (((m x:ℝ)-1)*1^2) - 146*A * (((m x:ℝ)-1)*g x) +
      73^2 * (((m x:ℝ)-1)*(g x)^2) := by ring
  unfold en
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hh := en_one m h
  unfold en at hh
  rw [hh]
  unfold A
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem witness (r : I₁ → ℕ) (m : X → ℕ) (f : X → ℝ) (hf : TR r f) (he : en m f < 0) :
    ∃ (a₀ : ℝ) (a b c d : I₁ → ℝ), en m (trig r a₀ a b c d) < 0 := by
  obtain ⟨a₀, a, b, c, d, eq⟩ := hf
  refine ⟨a₀, a, b, c, d, ?_⟩
  rw [funext eq]
  exact he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem gram_witness (r : I₁ → ℕ) (m : X → ℕ) (P : I₁ → X → ℝ) (g : X → ℝ)
    (h : ∑ x : X, m x = 516) (hp : ∀ i, TR r (P i)) (hg : TR r g)
    (hn : (∃ c : I₁ → ℝ, ∑ i : I₁, ∑ j : I₁, c i * c j * bil m (P i) (P j) < 0) ∨
        (73 * en m g < (∑ x : X, ((m x:ℝ)-1)*g x)^2)) :
    ∃ (a₀ : ℝ) (a b c d : I₁ → ℝ), en m (trig r a₀ a b c d) < 0 := by
  rcases hn with ⟨c,hc⟩ | hs
  · rw [gram_eq] at hc
    exact witness r m (fun x => ∑ i, c i * P i x) (tr_sum r univ (fun i x => c i * P i x) (fun i => tr_smul _ (hp i))) hc
  · refine witness r m _ (tr_add (tr_const r (∑ x : X, ((m x:ℝ)-1)*g x)) (tr_smul (-73) hg)) ?_
    rw [schur_id m g h]
    exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hs)


end RunnerFourier443
end
open RunnerFourier443
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem Conjectures.LonelyRunner.Mod443RationalWaveletGramCompression : (by
  classical
  exact
    ∀ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443),
      Function.Injective r →
      (∀ i : Fin 12, 1 ≤ r i ∧ r i ≤ 221) →
      (∀ i j : Fin 12, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) →
      let mult : Fin 443 → ℕ := fun x =>
        (Finset.univ.filter (fun i : Fin 12 => (r i * x.val + 443 - (t i).val) % 443 < 43)).card
      let φ : Fin 12 → Fin 443 → ℝ := fun i x =>
        2 * Real.pi * ((r i : ℝ) * (x.val : ℝ) - ((t i).val : ℝ) - 21) / 443
      let P : Fin 12 → Fin 443 → ℝ := fun i x => Real.sin (φ i x) - (1 / 2 : ℝ) * Real.sin (2 * φ i x)
      let M : Fin 12 → Fin 12 → ℝ := fun i j => ∑ x : Fin 443, ((mult x : ℝ) - 1) * P i x * P j x
      let fHat : ZMod 443 → ℂ := fun k =>
        ∑ x : Fin 443, (mult x : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (x.val : ℂ) / 443))
      let g : Fin 443 → ℝ := fun x =>
        (2 / 443 : ℝ) * ∑ i : Fin 12,
          ((fHat (r i : ZMod 443) * Complex.exp (2 * Real.pi * Complex.I * (r i : ℂ) * (x.val : ℂ) / 443)).re +
           (fHat (2 * r i : ZMod 443) * Complex.exp (4 * Real.pi * Complex.I * (r i : ℂ) * (x.val : ℂ) / 443)).re)
      let Q : ℝ → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → Fin 443 → ℝ :=
        fun a₀ a b c d x =>
          a₀ + ∑ i : Fin 12,
            (a i * Real.cos (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             b i * Real.sin (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             c i * Real.cos (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
             d i * Real.sin (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443))
      (∀ i j : Fin 12, ∑ x : Fin 443, P i x * P j x = if i = j then (5 / 8 : ℝ) * 443 else 0) ∧
      (∀ i : Fin 12,
        ∑ x ∈ Finset.univ.filter (fun x : Fin 443 => (r i * x.val + 443 - (t i).val) % 443 < 43), (P i x) ^ 2 ≤ (1 / 100 : ℝ)) ∧
      (∑ x : Fin 443, ((mult x : ℝ) - 1) * g x =
        (2 / 443 : ℝ) * ∑ i : Fin 12, (‖fHat (r i : ZMod 443)‖ ^ 2 + ‖fHat (2 * r i : ZMod 443)‖ ^ 2)) ∧
      ((∀ x : Fin 443, 1 ≤ mult x) →
        (∀ c : Fin 12 → ℝ, 0 ≤ ∑ i : Fin 12, ∑ j : Fin 12, c i * c j * M i j) ∧
        (∀ i j : Fin 12, 0 ≤ M i i ∧ (M i j) ^ 2 ≤ M i i * M j j) ∧
        ((∑ x : Fin 443, ((mult x : ℝ) - 1) * g x) ^ 2 ≤ 73 * ∑ x : Fin 443, ((mult x : ℝ) - 1) * (g x) ^ 2)) ∧
      (((∃ c : Fin 12 → ℝ, ∑ i : Fin 12, ∑ j : Fin 12, c i * c j * M i j < 0) ∨
        (73 * ∑ x : Fin 443, ((mult x : ℝ) - 1) * (g x) ^ 2 < (∑ x : Fin 443, ((mult x : ℝ) - 1) * g x) ^ 2)) →
        ∃ (a₀ : ℝ) (a b c d : Fin 12 → ℝ), ∑ x : Fin 443, ((mult x : ℝ) - 1) * (Q a₀ a b c d x) ^ 2 < 0)) := by
  classical
  intro r t hir hr hnd mult φ P M fHat g Q
  have hm : ∑ x : X, mult x = 516 := mass r t hr
  have hq : Q = trig r := by
    funext a₀ a b c d x
    exact (trig_formula r a₀ a b c d x).symm
  have hh : fHat = fh mult := by
    funext k
    unfold fHat fh
    simp only [wave_hat]
  have hg : g = gfun r mult := by
    funext x
    unfold g
    rw [hh]
    exact (gformula r mult x).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have he : (r i = r j ∧ t i = t j) ∨ (r i ≠ r j ∧ (2*r i) % 443 ≠ r j ∧
        (2*r i+r j) % 443 ≠ 0 ∧ (2*r j) % 443 ≠ r i ∧ (2*r j+r i) % 443 ≠ 0) := by
      by_cases e : i=j
      · exact Or.inl ⟨congrArg r e, congrArg t e⟩
      · exact Or.inr ⟨hir.ne e, (hnd i j e).1, (hnd i j e).2, hnd j i (Ne.symm e)⟩
    have hd := wavelet_dot (r i) (r j) (t i) (t j) (hr i) (hr j) he
    simp only [hir.eq_iff] at hd
    exact hd
  · intro i
    exact strip_en (r i) (t i) (hr i)
  · rw [hh, hg]
    exact proj r mult hr
  · intro hw
    refine ⟨?_, ?_, ?_⟩
    · intro c
      change 0 ≤ ∑ i, ∑ j, c i * c j * bil mult (P i) (P j)
      rw [gram_eq]
      exact en_nonneg mult _ hw
    · intro i j
      change 0 ≤ bil mult (P i) (P i) ∧
        (bil mult (P i) (P j))^2 ≤ bil mult (P i) (P i) * bil mult (P j) (P j)
      rw [bil_self, bil_self]
      exact ⟨en_nonneg mult _ hw, weighted_cs mult _ _ hw⟩
    · have hwc := weighted_cs mult (fun _ => 1) g hw
      rw [en_one mult hm] at hwc
      simp only [bil, mul_one] at hwc
      exact hwc
  · intro hneg
    rw [hq]
    have hg' : TR r g := by rw [hg]; exact g_rep r mult
    exact gram_witness r mult P g hm (fun i => pulse_rep r i (t i)) hg' hneg
