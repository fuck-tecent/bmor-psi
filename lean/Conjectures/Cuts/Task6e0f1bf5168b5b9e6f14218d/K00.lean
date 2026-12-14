import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
namespace CutSound.Nonunit
theorem finite_fixed_nonunit :
    ∀ q n : ℕ, 1 ≤ q → 1 ≤ n → (∑ k ∈ (Finset.range (n+1)).filter (fun k => ¬ Nat.Coprime k q), ArithmeticFunction.vonMangoldt k) ≤ (q.primeFactors.card:ℝ)*Real.log n := by
  intro q n hq hn
  let K := (Finset.range (n+1)).filter (fun k => ¬k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := (Finset.Icc 1 (Nat.log p n))
  have repr {k : ℕ} (hk : k ∈ T) :
      k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac^a = k := by
    obtain ⟨hkK,hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN,hbad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    rw [Nat.pow_minFac ha.ne',hp.minFac_eq]
    have hd : p ∣ q := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.2 h).pow_left a)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,a,Finset.mem_Icc.mpr ⟨ha,?_⟩,rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by have := Finset.mem_range.mp hkN; omega)
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T.filter (fun k => k.minFac=p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac=p) ⊆ (E p).image (fun a => p^a) := by
      intro k hk
      obtain ⟨hkT,hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac=p)).card ≤ Nat.log p n := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E,Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    calc
      _ = ∑ _k ∈ T.filter (fun k => k.minFac=p), Real.log (p:ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hkT,hbase⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply,ite_eq_left (Finset.mem_filter.mp hkT).2,hbase]
      _ ≤ (Nat.log p n:ℝ)*Real.log p := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p:ℝ)^(Nat.log p n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hpprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (fun h => hout (Finset.mem_filter.mpr ⟨hk,h⟩)))
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ T.filter (fun k => k.minFac=p), ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := Finset.sum_le_sum fiber
    _ = _ := by simp
end CutSound.Nonunit
end
section
noncomputable section
namespace CutSound
namespace LogSplit
open Finset
abbrev AF := ArithmeticFunction ℝ
noncomputable section
def D (f : AF) : AF := f.pmul ArithmeticFunction.log
theorem deriv_sub (f g : AF) : D (f-g) = D f - D g := by
  ext n
  simp [D,ArithmeticFunction.pmul_apply,sub_mul]
theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n=1 <;> simp [D,ArithmeticFunction.pmul_apply,ArithmeticFunction.one_apply,hn]
theorem deriv_mul (f g : AF) : D (f*g) = D f*g + f*D g := by
  ext n
  simp only [D,ArithmeticFunction.pmul_apply,ArithmeticFunction.add_apply,
    ArithmeticFunction.log_apply,ArithmeticFunction.mul_apply,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring
def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0
theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f*g) (a*b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i,j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i< a
  · rw [hf i hi,zero_mul]
  · have hj : j< b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj,mul_zero]
theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have : n = 0 := by omega
  simp [this]
theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn
  simp [D,ArithmeticFunction.pmul_apply,h _ hn]
def shortFactors (f : AF) (B : ℕ) : AF :=
  ⟨fun n => if n ≤ B then f n else 0,by simp⟩
def largeFactors (f : AF) (B : ℕ) : AF := f-shortFactors f B
private theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B+1) := by
  intro n hn
  have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0
  simp [h]
theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F*U=1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B+1)*(B+1)) :
    (D F*U) n = (D (shortFactors F B)*V) n + D (U*largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U*T
  have hs : S=F-T := by dsimp [S,T,largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF,deriv_one] at diff
  have cancel : D U * F = -(D F*U) := by linear_combination -diff
  have dQ : D Q*F = D T - (D F*U)*T := by
    calc
      _ = (D U*F)*T+(F*U)*D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel,hF]; ring
  have fact : (D F*U-D Q)*S-D S = D Q*T := by
    rw [hs,deriv_sub]
    calc
      _ = (D F)*(F*U) - (D F*U)*T - D Q*F + D Q*T - D F + D T := by ring
      _ = _ := by rw [hF,dQ]; ring
  have identity : D F*U - D Q - D S*V = D Q*T*V := by
    calc
      _ = (D F*U-D Q)*(S*V) - D S*V := by change _ = _ * (shortFactors F B*V) - _; rw [hS]; ring
      _ = ((D F*U-D Q)*S-D S)*V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B+1) := above_large F B
  have hQ : above Q (B+1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q*T*V) ((B+1)*(B+1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F*U) n - D Q n - (D S*V) n = (D Q*T*V) n at e
  rw [hzero n hn] at e
  change (D F*U) n = (D S*V) n + D Q n
  linarith only [e]
def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩
private theorem rough_mul (W : ℕ) (f g : AF) : rough W (f*g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f*g) n else 0) = _
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a*b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [if_pos ha,if_pos hb]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a,b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha,hb⟩)
      simp [rough,hb]
    · simp [rough,ha]
private theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n=1 <;> simp [rough,ArithmeticFunction.one_apply,hn]
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
private theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n = (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n=0 <;> simp [h,hn]
theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B+1)*(B+1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B)*V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors,rough,hB,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u,hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu,Units.mul_inv]
  refine ⟨_,inv,?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative,← rough_mul,ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq
end
end LogSplit
namespace LogShort
open LogSplit Finset
open scoped ArithmeticFunction.zeta
noncomputable section
def wheel : ℕ := 287516499033213450
def L25 : List ℕ := [9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99]
theorem all_dvd_wheel : ∀ q ∈ L25, q ∣ wheel := by decide +kernel
theorem modulus_dvd_wheel {q : ℕ} (hm : q ∈ L25) : q ∣ wheel := all_dvd_wheel q hm
def atoms (B : ℕ) : AF := shortFactors (rough wheel ζ) B - 1
theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 43 := by
  have small : ∀ k : Fin 43, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1:AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n=1 := small ⟨n,hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]
private theorem above_pow {A : AF} (ha : above A 43) (k : ℕ) :
    above (A^k) (43^k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1:AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha
private theorem power_rule (A : AF) (k : ℕ) :
    D (A^(k+1)) = (k+1 : ℕ) • (D A * A^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k+1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring
private theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A^k) n = 1 / ((k:ℝ)+1) * Real.log n * (A^(k+1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j:ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A^(k+1)) n * Real.log n = ((k+1:ℕ):ℝ) * (D A * A^k) n at h
  push_cast at h
  field_simp
  linarith only [h]
theorem remainder_identity (A V : AF) (hAV : (1 + A)*V = 1) (K n : ℕ) :
    (D A * V) n = (∑ k ∈ range K, (-1:ℝ)^k * (D A * A^k) n) +
      (-1:ℝ)^K * (D A * A^K * V) n := by
  induction K with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, one_mul, mul_one, zero_add]
  | succ K ih =>
    have hV : V = 1 - A*V := by
      have h : V + A*V = 1 := by rw [← hAV]; ring
      linear_combination h
    have split : D A * A^K * V = D A * A^K - D A * A^(K+1) * V := by
      calc
        _ = D A * A^K * (1 - A*V) := by rw [← hV]
        _ = _ := by ring
    have e := congrArg (fun f : AF => f n) split
    change (D A * A^K * V) n = (D A * A^K - D A * A^(K+1) * V) n at e
    rw [sub_apply] at e
    rw [ih, Finset.sum_range_succ, e, pow_succ]
    ring
theorem short_expansion (K B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough wheel ζ) B * V = 1) (n : ℕ) (hn : n < 43^(K+1)) :
    (D (shortFactors (rough wheel ζ) B) * V) n =
      ∑ k ∈ range K, (-1:ℝ)^k / ((k:ℝ)+1) * Real.log n * (atoms B^(k+1)) n := by
  let A := atoms B
  have ha : above A 43 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel ζ) B) := by
    dsimp [A,atoms]; rw [deriv_sub,deriv_one,sub_zero]
  have hAV : (1 + A)*V = 1 := by simpa [A,atoms] using hV
  have hz : above (D A * A^K * V) (43^(K+1)) := by
    have h := above_mul (above_mul (above_D ha) (above_pow ha K)) (above_one V)
    rwa [Nat.mul_one, ← pow_succ'] at h
  have point := remainder_identity A V hAV K n
  rw [hz n hn, mul_zero, add_zero] at point
  rw [← hD,point]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficient]
  dsimp [A]
  ring
abbrev terms : ℕ := 7
end
end LogShort
namespace WheelCertificate
open LogSplit LogShort Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section
def short (B n : ℕ) : ℝ :=
  ∑ k ∈ range terms, (-1:ℝ)^k / ((k:ℝ)+1) * Real.log n * (atoms B^(k+1)) n
def long (B : ℕ) : AF := D (rough wheel μ * largeFactors (rough wheel ζ) B)
def mass (B q a x : ℕ) :=
  ∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q) = (Nat.mod a q)), (short B n + long B n)
theorem mass_eq (B q a x : ℕ) (hB : 1 ≤ B) (ht : x < (B+1)*(B+1)) (hx : x < 43^(terms+1)) :
    mass B q a x = ∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q) = (Nat.mod a q)),
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion terms B hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm
theorem wheel_prime_factors : wheel.primeFactors.card = 13 := by decide +kernel
theorem full_mass_bounds (B q a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B+1)*(B+1)) (hx : x < 43^(terms+1)) :
    let ψ := ∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q) = (Nat.mod a q)), ArithmeticFunction.vonMangoldt n
    mass B q a x ≤ ψ ∧ ψ ≤ mass B q a x + 13 * Real.log x := by
  intro ψ
  let F := (range (x+1)).filter (fun n => (Nat.mod n q) = (Nat.mod a q))
  let bad := F.filter (fun n => ¬n.Coprime wheel)
  have split : ψ = mass B q a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
      exact Finset.sum_filter _ _
    rw [mass_eq B q a x hB ht hx,hbad]
    change _ = (∑ n ∈ F, if n.Coprime wheel then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Coprime wheel <;> simp [h])
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x+1)).filter (fun n => ¬n.Coprime wheel) := by
    intro n hn
    obtain ⟨hf,hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,hc⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f:=ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := CutSound.Nonunit.finite_fixed_nonunit wheel x (by decide) h1
  rw [wheel_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg],by linarith only [split,sup,h]⟩
end
end WheelCertificate
end CutSound
end
end
section
noncomputable section
namespace CutSound
namespace AtomTuples
open Finset LogSplit LogShort
open scoped ArithmeticFunction.zeta
noncomputable section
abbrev Atom (B : ℕ) := {a : Fin (B+1) // 1 < a.val ∧ a.val.Coprime wheel}
def value {B : ℕ} (a : Atom B) : ℕ := a.val.val
theorem value_pos {B : ℕ} (a : Atom B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
abbrev Tuple (B k : ℕ) := Fin k → Atom B
def product {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, value (t i)
def index {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (value (t i))
def point (m : ℕ+) : AF :=
  ⟨fun n ↦ if (m:ℕ)=n then 1 else 0, by simp [m.property.ne']⟩
private theorem point_mul (m n : ℕ+) : point (m*n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m:ℕ)*n=x then (1:ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m:ℕ)=p.1 then 1 else 0)*(if (n:ℕ)=p.2 then 1 else 0)
  by_cases h : (m:ℕ)*n=x
  · subst x
    have hm : ((m:ℕ),(n:ℕ)) ∈ ((m:ℕ)*n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u,v⟩ _ hne
      by_cases hu : (m:ℕ)=u
      · have hv : (n:ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have hprod : u*v=x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m:ℕ)=u
    · have hv : (n:ℕ) ≠ v := fun hv ↦ h (by simpa [hu,hv] using hprod)
      simp [hv]
    · simp [hu]
private def pointHom : ℕ+ →* AF where
  toFun := point
  map_one' := by ext n; simp [point, ArithmeticFunction.one_apply, eq_comm]
  map_mul' := point_mul
private def atomPos {B : ℕ} (a : Atom B) : ℕ+ := ⟨value a, value_pos a⟩
private theorem sum_at {ι : Type*} (S : Finset ι) (f : ι → AF) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, (f i) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,ArithmeticFunction.add_apply,ih]
private theorem atoms_eq (B : ℕ) (hB : 1 ≤ B) :
    atoms B = ∑ a : Atom B, pointHom (atomPos a) := by
  classical
  ext n
  rw [sum_at]
  change (if n ≤ B then if n.Coprime wheel then (ζ:AF) n else 0 else 0) - (1:AF) n =
    ∑ a : Atom B, if value a=n then (1:ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime wheel
  · let a : Atom B := ⟨⟨n,by omega⟩,hn.1,hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a,value,hn.2.1,hn.2.2,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply,show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb
      apply if_neg
      intro he
      exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n=0
      · simp [h0]
      by_cases h1 : n=1
      · simp [h1,hB,ArithmeticFunction.one_apply,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _
      apply if_neg
      rintro rfl
      exact hn ⟨a.prop.1, by have h := a.val.isLt; unfold value; omega, a.prop.2⟩
theorem power_as_tuples (B k n : ℕ) (hB : 1 ≤ B) :
    (atoms B ^ k) n = ∑ t : Tuple B k, if product t = n then (1:ℝ) else 0 := by
  rw [atoms_eq B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← map_prod]
  change (if ((∏ i, atomPos (t i) : ℕ+):ℕ) = n then (1:ℝ) else 0) = _
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1:ℝ) else 0) = _
  rw [map_prod]
  rfl
theorem weighted_power_as_tuples (q B k x c : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (Finset.range (x+1)).filter (fun n ↦ (Nat.mod n q)=(Nat.mod c q)),
      Real.log n * (atoms B^k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ (Nat.mod (product t) q)=(Nat.mod c q) then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
end
end AtomTuples
namespace LogBin
open Finset
def logBin (R n : ℕ) : ℕ := ⌊(R : ℝ) * Real.log (n : ℝ)⌋₊
theorem logBin_bounds {R n : ℕ} (hR : 0 < R) (hn : 0 < n) :
    (logBin R n : ℝ) / R ≤ Real.log n ∧ Real.log n < ((logBin R n : ℝ) + 1) / R := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hz := mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ)))
  unfold logBin
  rw [div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm (Real.log _)]
  exact ⟨Nat.floor_le hz, Nat.lt_floor_add_one _⟩
theorem logBin_mul_bounds {R n : ℕ} (hR : 0 < R) (hn : 0 < n) :
    (logBin R n : ℝ) ≤ (R : ℝ) * Real.log n ∧ (R : ℝ) * Real.log n < (logBin R n : ℝ) + 1 := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  obtain ⟨h1, h2⟩ := logBin_bounds hR hn
  rw [div_le_iff₀ hr] at h1
  rw [lt_div_iff₀ hr] at h2
  constructor <;> linarith
end LogBin
end CutSound
end
end
section
noncomputable section
namespace CutSound
namespace Boxes
open LogBin
structure Box where
  lo : ℤ
  hi : ℤ
def Contains (b : Box) (x : ℝ) : Prop := (b.lo:ℝ) ≤ x ∧ x ≤ (b.hi:ℝ)
def point (z : ℤ) : Box := ⟨z,z⟩
def add (b c : Box) : Box := ⟨b.lo+c.lo,b.hi+c.hi⟩
def neg (b : Box) : Box := ⟨-b.hi,-b.lo⟩
def sub (b c : Box) := add b (neg c)
def times (z : ℤ) (b : Box) : Box := if 0 ≤ z then ⟨z*b.lo,z*b.hi⟩ else ⟨z*b.hi,z*b.lo⟩
def posProd (b c : Box) : Box := ⟨(times c.lo b).lo,(times c.hi b).hi⟩
def reciprocal (z : ℤ) (d : ℕ) : Box := ⟨z/(d:ℤ),-((-z)/(d:ℤ))⟩
noncomputable def logarithm (R : ℕ) (n : ℕ) : Box := ⟨logBin R n,(logBin R n:ℤ)+1⟩
theorem point_ok (z : ℤ) : Contains (point z) (z:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (add b c) (x+y) := by
  simpa only [Contains,add,Int.cast_add] using And.intro (add_le_add h.1 k.1) (add_le_add h.2 k.2)
theorem neg_ok {b : Box} {x : ℝ} (h : Contains b x) : Contains (neg b) (-x) := by
  simpa only [neg,Contains,Int.cast_neg] using And.intro (neg_le_neg h.2) (neg_le_neg h.1)
theorem sub_ok {b c : Box} {x y : ℝ} (h : Contains b x) (k : Contains c y) :
    Contains (sub b c) (x-y) := by simpa only [sub,sub_eq_add_neg] using add_ok h (neg_ok k)
theorem times_ok (z : ℤ) {b : Box} {x : ℝ} (h : Contains b x) : Contains (times z b) ((z:ℝ)*x) := by
  by_cases pos : 0 ≤ z
  · have hz : 0 ≤ (z:ℝ) := by exact_mod_cast pos
    simpa only [times,ite_eq_left pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_left h.1 hz) (mul_le_mul_of_nonneg_left h.2 hz)
  · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge pos)
    simpa only [times,ite_eq_right pos,Contains,Int.cast_mul] using
      And.intro (mul_le_mul_of_nonpos_left h.2 hz) (mul_le_mul_of_nonpos_left h.1 hz)
theorem mul_ok {b c : Box} {x y : ℝ} (hx : 0 ≤ x) (h : Contains b x) (k : Contains c y) :
    Contains (posProd b c) (x*y) := by
  have low := (times_ok c.lo h).1.trans (mul_le_mul_of_nonneg_right k.1 hx)
  have high := (mul_le_mul_of_nonneg_right k.2 hx).trans (times_ok c.hi h).2
  exact ⟨by simpa only [posProd,mul_comm y x] using low,by simpa only [posProd,mul_comm y x] using high⟩
private theorem div_lower (z : ℤ) {d : ℕ} (hd : 0 < d) : ((z/(d:ℤ):ℤ):ℝ) ≤ (z:ℝ)/d := by
  have dr : (0:ℝ) < d := by exact_mod_cast hd
  have dn : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (le_div_iff₀ dr).mpr
  exact_mod_cast (Int.ediv_mul_le z dn)
theorem reciprocal_ok (z : ℤ) {d : ℕ} (hd : 0 < d) : Contains (reciprocal z d) ((z:ℝ)/d) := by
  refine ⟨div_lower z hd,?_⟩
  have h := neg_le_neg (div_lower (-z) hd)
  simpa only [reciprocal,Int.cast_neg,neg_div,neg_neg] using h
theorem log_ok {R : ℕ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    Contains (logarithm R n) ((R : ℝ) * Real.log (n : ℝ)) := by
  have h := logBin_mul_bounds hR hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  exact ⟨h.1, h.2.le⟩
def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩
theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩
end Boxes
end CutSound
end
end
section
noncomputable section
namespace CutSound
theorem mod_of_lt {a k : ℕ} (h : a < k) : Nat.mod a k = a := Nat.mod_eq_of_lt h
theorem mod_of_dvd {a k : ℕ} (h : k ∣ a) : Nat.mod a k = 0 := Nat.mod_eq_zero_of_dvd h
theorem mod_add (a b k : ℕ) :
    Nat.mod (a+b) k = Nat.mod (Nat.mod a k + Nat.mod b k) k := Nat.add_mod a b k
theorem mod_mod (a k : ℕ) : Nat.mod (Nat.mod a k) k = Nat.mod a k := Nat.mod_mod a k
theorem val_mod (k a : ℕ) : (a : ZMod k).val = Nat.mod a k := ZMod.val_natCast k a
namespace Density
open Finset
noncomputable def points (q w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ (Nat.mod n q) = a)
noncomputable def count (q w a : ℕ) (t : ℝ) := (points q w a t).card
private theorem mem_points {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ (Nat.mod n q) = a := by
  simp only [points,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto
theorem split {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (Nat.mod (p*b) q) = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w*p) a t + count q w b (t/p) := by
  classical
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t/p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬p ∣ n) = points q (w*p) a t := by
    ext n
    simp only [mem_filter,mem_points ht,Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p*m ∈ points q w a t ↔ m ∈ points q w b (t/p) := by
    have e : (Nat.mod (p*m) q) = a ↔ (Nat.mod m q) = b := by
      have h : (p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (Nat.mod (p*m) q) = (Nat.mod (p*b) q) ↔ (Nat.mod m q) = (Nat.mod b q) at h
      simpa only [hab,mod_of_lt hb] using h
    rw [mem_points ht,mem_points ht',Nat.cast_mul,Nat.coprime_mul_iff_left,
      le_div_iff₀ pp,mul_comm (m:ℝ) (p:ℝ),e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t/p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm,dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh,m,rfl⟩ := mem_filter.mp hn
      exact ⟨m,(product m).mp hh,rfl⟩
  unfold count
  rw [← kept,removed,add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm
def ErrorBound (q w : ℕ) (ρ E : ℝ) : Prop := ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t →
  |(count q w a t:ℝ) - ρ*t| ≤ E
def Invertible (q p : ℕ) : Prop := ∀ a : Fin q, a.val.Coprime q →
  ∃ b : Fin q, b.val.Coprime q ∧ (Nat.mod (p*b.val) q) = a.val
instance (q p : ℕ) : Decidable (Invertible q p) := by unfold Invertible; infer_instance
theorem lift {q w p : ℕ} {ρ E : ℝ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hi : Invertible q p) (prev : ErrorBound q w ρ E) :
    ErrorBound q (w*p) (ρ*(1-1/(p:ℝ))) (2*E) := by
  intro a ha hc t ht
  obtain ⟨b,hb,hab⟩ := hi ⟨a,ha⟩ hc
  have lhs := abs_le.mp (prev a ha hc t ht)
  have rhs := abs_le.mp (prev b.val b.isLt hb (t/p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq : (count q w a t:ℝ) = (count q (w*p) a t:ℝ) + (count q w b.val (t/p):ℝ) := by
    exact_mod_cast split hp hw hq b.isLt hab ht
  rw [show ρ*(1-1/(p:ℝ))*t = ρ*t-ρ*(t/p) by ring]
  exact abs_le.mpr ⟨by linarith only [eq,lhs.1,rhs.2],by linarith only [eq,lhs.2,rhs.1]⟩
end Density
namespace Long
open Finset WheelCertificate LogShort LogSplit Density
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
def divs (B x : ℕ) := (Icc 1 (x/B)).filter (fun d => d.Coprime wheel)
def factors (B n : ℕ) := n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime wheel ∧ dm.2.Coprime wheel)
theorem mass_eq (B n : ℕ) : long B n = ∑ dm ∈ factors B n,
    (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ) := by
  change ((rough wheel μ * largeFactors (rough wheel ζ) B) n) * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, factors, sum_filter]
  apply sum_congr rfl
  rintro ⟨d,m⟩ h
  obtain ⟨eq,hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d*m=n at eq
  have hm : m ≠ 0 := by intro z; simp [z] at eq; omega
  change (if d.Coprime wheel then (μ d : ℝ) else 0) *
      ((if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) -
       (if m ≤ B then (if m.Coprime wheel then ((ζ m : ℕ) : ℝ) else 0) else 0)) * Real.log n =
    (if B < m ∧ d.Coprime wheel ∧ m.Coprime wheel then (μ d : ℝ) * Real.log (d*m : ℕ) else 0)
  have hz : (ζ m : ℕ) = 1 := by simp [ArithmeticFunction.zeta_apply, hm]
  by_cases hB : m ≤ B
  · simp [hB, Nat.not_lt.mpr hB]
  · by_cases hd : d.Coprime wheel <;> by_cases hc : m.Coprime wheel <;>
      simp [hB, Nat.lt_of_not_ge hB, hd, hc, hz, eq]
    rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left ⟨hd, hc⟩]
def mults (q B x d a : ℕ) := (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ (Nat.mod (d*m) q)=a)
theorem sum_eq (q B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q)=a), long B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ) := by
  classical
  let rows := (range (x+1)).filter (fun n => (Nat.mod n q)=a)
  let pairs := rows.biUnion (factors B)
  let weight := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1*dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divs B x ∧ dm.2 ∈ mults q B x dm.1 a := by
    obtain ⟨d,m⟩ := dm
    change (d,m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion,rows,mem_filter,mem_range,factors,Nat.mem_divisorsAntidiagonal,
      divs,mults,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx,hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d*B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m*d ≤ x := by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos,(Nat.le_div_iff_mul_le hB).mpr hdx⟩,hd⟩,
        ⟨⟨hm,(Nat.le_div_iff_mul_le hdpos).mpr hmx⟩,hc,hr⟩⟩
    · rintro ⟨⟨⟨hdp,hdx⟩,hd⟩,⟨⟨hm,hmx⟩,hc,hr⟩⟩
      have pos : 0 < d*m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0< d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d*m, ⟨by omega,hr⟩,⟨rfl,pos.ne'⟩,hm,hd,hc⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, weight dm := by simp_rw [mass_eq]; rfl
    _ = ∑ dm ∈ pairs, weight dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divs B x, ∑ m ∈ mults q B x d a, weight (d,m) :=
      sum_finset_product pairs (divs B x) (fun d => mults q B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl
def mainTerm (B x d : ℕ) : ℝ := (x:ℝ)/d*(Real.log x-1) - B*(Real.log ((d:ℝ)*B)-1)
def nonzeroDivs (B x : ℕ) := (divs B x).filter fun d => μ d ≠ 0
end Long
end CutSound
end
end
section
noncomputable section
namespace CutSound
namespace LogAbel
open MeasureTheory Finset intervalIntegral
open scoped Interval
noncomputable section
def count (c : ℕ → ℝ) (t : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
theorem weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (hlog : 0 ≤ L+Real.log u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ*t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L+Real.log k)*c k) -
      ((L+Real.log u)*ρ*u - (L+Real.log b)*count c b - ρ*(u-b))| ≤
      E*(L+Real.log u+Real.log (u/b)) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L+Real.log t) = fun t => t⁻¹ := by
    ext t
    simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f:=fun t : ℝ => L+Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L+Real.log u)*count c u - (L+Real.log b)*count c b -
    ∫ t in b..u, t⁻¹ * count c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹*count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E*t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ-E*t⁻¹ ≤ t⁻¹*count c t ∧ t⁻¹*count c t ≤ ρ+E*t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low,high⟩
    have pos := hb.trans_le ht.1
    have hcanc : t*t⁻¹=1 := mul_inv_cancel₀ pos.ne'
    have hid : ρ*(t*t⁻¹)=ρ := by rw [hcanc,mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E*t⁻¹) = E*Real.log (u/b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu,le_rfl⟩) with ⟨low,high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog, ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog, ilo]⟩
end
end LogAbel
end CutSound
end
end
section
noncomputable section
namespace CutSound
namespace SharpLong
open Finset WheelCertificate LogShort LogSplit
open Density Long
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
def AtEndpoint (q w : ℕ) (ρ b e : ℝ) := ∀ a < q, a.Coprime q → |(count q w a b:ℝ) - ρ*b| ≤ e
theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u:ZMod q).val, ZMod.val_lt _⟩,ZMod.val_coe_unit_coprime u,?_⟩
  change (Nat.mod (d*(u:ZMod q).val) q) = a.val
  rw [← val_mod, Nat.cast_mul,ZMod.natCast_zmod_val]
  have eu : (d:ZMod q)*(u:ZMod q) = (a.val:ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc,← ZMod.coe_unitOfCoprime a.val ha,← Units.val_mul]
    simp [u]
  rw [eu,ZMod.val_natCast_of_lt a.isLt]
def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ (Nat.mod m q) = a then 1 else 0
theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    LogAbel.count (indicator q w a) t = (count q w a t:ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ (Nat.mod n q) = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ (Nat.mod n q) = a) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    by_cases z : n=0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold LogAbel.count indicator count points
  rw [Finset.sum_boole,sets]
theorem weight {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4*E+3*E₀ ≤ 3*D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) (ratio : 3*Real.log (u/b) ≤ L+Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*indicator q w a k) -
        ρ*(u*(L+Real.log u-1)-b*(L+Real.log b-1))| ≤ D*(L+Real.log u) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L+Real.log u := by linarith only [hmu,hL]
  have h := LogAbel.weighted (indicator q w a) hb hu lu (ρ:=ρ) (E:=E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el,er⟩ := abs_le.mp h
  obtain ⟨bl,br⟩ := abs_le.mp (ep a ha hc)
  have budget : E*(L+Real.log u+Real.log (u/b))+E₀*(L+Real.log b) ≤ D*(L+Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left ratio hE,mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD lu]
  exact abs_le.mpr ⟨by linarith only [el,mul_le_mul_of_nonneg_left br hL,budget],
    by linarith only [er,mul_le_mul_of_nonneg_left bl hL,budget]⟩
theorem ratio_small {B x d : ℕ} (bp : 0 < B) (dp : 0 < d) (xp : 0 < x) (power : x^2 ≤ B^3) :
    3*Real.log (((x:ℝ)/d)/B) ≤ Real.log d+Real.log ((x:ℝ)/d) := by
  have hpow : (x:ℝ)^2 ≤ (B:ℝ)^3 := by exact_mod_cast power
  have xr := (Nat.cast_pos.mpr xp : (0:ℝ) < x)
  have dr := (Nat.cast_pos.mpr dp : (0:ℝ) < d)
  have br := (Nat.cast_pos.mpr bp : (0:ℝ) < B)
  have logPow := Real.log_le_log (pow_pos xr 2) hpow
  have ld : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow,Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne',Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld,logPow]
theorem row {q B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (ep : AtEndpoint q wheel ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4*E+3*E₀ ≤ 3*D)
    (xp : 0 < x) (power : x^2 ≤ B^3) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - ρ*mainTerm B x d| ≤ D*Real.log x := by
  obtain ⟨hI,hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdX⟩ := mem_Icc.mp hI
  have dp : (0:ℝ) < d := by exact_mod_cast hdp
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B*d ≤ x)
  have dc := Nat.Coprime.of_dvd_right hdiv hcW
  obtain ⟨r,hr,hmod⟩ := inverse q d hq dc ⟨a,ha⟩ hc
  have congruence (m : ℕ) : (Nat.mod (d*m) q) = a ↔ (Nat.mod m q) = r.val := by
    have h : (d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h => h.mul_left d⟩
    change (Nat.mod (d*m) q) = (Nat.mod (d*r.val) q) ↔ (Nat.mod m q) = (Nat.mod r.val q) at h
    simpa only [hmod,mod_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight (w:=wheel) (by decide) r.isLt hr den ep hE he hD bp bound (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0:ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d:ℝ)+Real.log ((x:ℝ)/d) = Real.log (x:ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x:ℝ)/d⌋₊ = x/d := by rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [Nat.floor_natCast,floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z-ρ*mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul,Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel ∧ (Nat.mod m q) = r.val <;> simp [indicator,congruence m,hgood]
theorem total {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4*E+3*E₀ ≤ 3*D) (power : x^2 ≤ B^3) :
    |(∑ n ∈ (range (x+1)).filter (fun n => (Nat.mod n q) = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d:ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card:ℝ) * (D*Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D*Real.log x := mul_nonneg (by linarith only [he,hE,hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d:ℝ) * (∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (D*Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row hq hdiv ha hc den hB ep hE he hD hx power hd
        rw [if_pos hz,show (μ d:ℝ) * (∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*mainTerm B x d) = (μ d:ℝ)*((∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
                ρ*mainTerm B x d) by ring, abs_mul]
        have one : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl
end SharpLong
end CutSound
end
end
section
namespace CutSound.Rank
open Finset Density
def rank0 (q a n : ℕ) := (n+q-a)/q
def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n
theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n:ℝ)⌋₊).filter _).card = _
  rw [Nat.floor_natCast]
  have ap : 0 < a := by
    by_contra! h
    have e := Nat.eq_zero_of_le_zero h
    subst a
    have : q = 1 := by simpa using hc
    omega
  unfold rank0
  symm
  calc
    _ = (range ((n+q-a)/q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q*j+a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp (show j+1 ≤ (n+q-a)/q by omega)
        have sum : q*j+a ≤ n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm j q] at le; omega
        have rem : (Nat.mod (q*j+a) q) = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
        have cop : (q*j+a).Coprime q := by
          change Nat.gcd (q*j+a) q = 1
          have red : Nat.gcd (q*j+a) q = Nat.gcd (Nat.mod (q*j+a) q) q :=
            (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
          rw [red,rem]
          exact hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,sum⟩,cop,rem⟩
      · intro i hi j hj eq
        have h : q*i=q*j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_,h⟩,_,r⟩ := (by simpa only [mem_filter,mem_Icc] using hm : (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ (Nat.mod m q) = a)
        have e : q*(m/q) + Nat.mod m q = m := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m/q,mem_range.mpr ?_,e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul,Nat.mul_comm (m/q) q]
        omega
def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) := f a n - f ((Nat.mod (a*z) q)) (n/p)
def UnitInv (q p z : ℕ) := ∀ a : Fin q, a.val.Coprime q →
    ((Nat.mod (a.val*z) q)).Coprime q ∧ (Nat.mod (p*((Nat.mod (a.val*z) q))) q) = a.val
instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance
theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w*p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c,r⟩ := hz ⟨a,ha⟩ hc
  change ((Nat.mod (a*z) q)).Coprime q at c
  change (Nat.mod (p*((Nat.mod (a*z) q))) q) = a at r
  have b : Nat.mod (a*z) q < q := Nat.mod_lt (a*z) hq
  have eq := Density.split hp cw cq b r (t:=(n:ℝ)) (by positivity)
  have floors : count q w ((Nat.mod (a*z) q)) ((n:ℝ)/p) = count q w ((Nat.mod (a*z) q)) ((n/p : ℕ):ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast,Nat.floor_natCast,Nat.floor_natCast]
  rw [floors,hf a ha hc n,hf _ b c] at eq
  unfold step
  omega
abbrev numerator : ℕ := 44144787456000
def denominator (q : ℕ) := 304250263527210*q.totient
noncomputable def rho (q : ℕ) : ℝ := (numerator : ℝ)/denominator q
noncomputable def endpointError (q e : ℕ) : ℝ := (e : ℝ)/denominator q
def checked (q e : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (denominator q * f a 1000000000 ≤ numerator * 1000000000 + e ∧
      numerator * 1000000000 ≤ denominator q * f a 1000000000 + e)
theorem endpoint_of_rank {q w e : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel) (hW : LogShort.wheel ∣ w^4)
    (hd : 0 < denominator q) (ok : checked q e f = true) :
    SharpLong.AtEndpoint q LogShort.wheel (rho q) 1000000000 (endpointError q e) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime LogShort.wheel ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right 4).coprime_dvd_right hW⟩
  have rank : count q LogShort.wheel a 1000000000 = f a 1000000000 := by
    have eqn : points q LogShort.wheel a 1000000000 = points q w a 1000000000 := by
      ext n
      simp only [points,mem_filter,hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc 1000000000)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (denominator q : ℝ) * (f a 1000000000 : ℝ) ≤ numerator*1000000000 + (e : ℝ) := by
    exact_mod_cast bound.1
  have u : (numerator : ℝ)*1000000000 ≤ (denominator q : ℝ)*(f a 1000000000 : ℝ) + (e : ℝ) := by
    exact_mod_cast bound.2
  have pos : (0 : ℝ) < denominator q := by exact_mod_cast hd
  rw [rank,abs_le]
  unfold rho endpointError
  constructor <;> field_simp <;> linarith only [l,u]
end CutSound.Rank
end
section
noncomputable section
namespace CutSound
namespace Refined
open Finset AtomTuples LogBin
def fineBin (R n : ℕ) : ℕ := logBin (3*R) n
def coarse (R n : ℕ) : ℕ := fineBin R n / 3
def pairIdx (R n₁ n₂ : ℕ) : ℕ := (fineBin R n₁ + fineBin R n₂ + 1) / 3
def mixIdx (R M n : ℕ) : ℕ :=
  coarse R n + (if Nat.mod (fineBin R n) 3 = 2 ∧ M ≤ n then 1 else 0)
section Tuples
variable {B : ℕ}
def coarseT (R : ℕ) : Tuple B 1 → ℕ := fun t => coarse R (value (t 0))
def mixT (R M : ℕ) : Tuple B 1 → ℕ := fun t => mixIdx R M (value (t 0))
def pairT (R : ℕ) : Tuple B 2 → ℕ := fun t => pairIdx R (value (t 0)) (value (t 1))
def left {m n : ℕ} (t : Tuple B (m+n)) : Tuple B m := fun i => t (Fin.castAdd n i)
def right {m n : ℕ} (t : Tuple B (m+n)) : Tuple B n := fun i => t (Fin.natAdd m i)
def join {m n : ℕ} (f : Tuple B m → ℕ) (g : Tuple B n → ℕ) : Tuple B (m+n) → ℕ :=
  fun t => f (left t) + g (right t)
def idx1 (R : ℕ) : Tuple B 1 → ℕ := coarseT R
def idx2 (R : ℕ) : Tuple B 2 → ℕ := pairT R
def idx3 (R M : ℕ) : Tuple B 3 → ℕ := join (m := 2) (n := 1) (pairT R) (mixT R M)
def idx4 (R : ℕ) : Tuple B 4 → ℕ := join (m := 2) (n := 2) (pairT R) (pairT R)
def idx5 (R : ℕ) : Tuple B 5 → ℕ := join (m := 4) (n := 1) (idx4 R) (coarseT R)
def idx6 (R : ℕ) : Tuple B 6 → ℕ := join (m := 4) (n := 2) (idx4 R) (pairT R)
def idx7 (R : ℕ) : Tuple B 7 → ℕ := join (m := 5) (n := 2) (idx5 R) (pairT R)
def idx (R M : ℕ) : (k : ℕ) → Tuple B k → ℕ
  | 1 => idx1 R
  | 2 => idx2 R
  | 3 => idx3 R M
  | 4 => idx4 R
  | 5 => idx5 R
  | 6 => idx6 R
  | 7 => idx7 R
  | _ => fun _ => 0
def cnt (q : ℕ) {k : ℕ} (ix : Tuple B k → ℕ) (c i : ℕ) : ℕ :=
  (univ.filter (fun t : Tuple B k => ix t = i ∧ Nat.mod (product t) q = Nat.mod c q)).card
def IntervalOK (R : ℕ) (a b : ℤ) {k : ℕ} (ix : Tuple B k → ℕ) : Prop :=
  ∀ t : Tuple B k, 3 * (ix t : ℝ) + (a : ℝ) ≤ 3 * (R : ℝ) * Real.log (product t) ∧
    3 * (R : ℝ) * Real.log (product t) < 3 * (ix t : ℝ) + (b : ℝ)
end Tuples
def lowOff : ℕ → ℤ
  | 1 => 0 | 2 => -1 | 3 => -2 | 4 => -2 | 5 => -2 | 6 => -3 | 7 => -3 | _ => 0
def highOff : ℕ → ℤ
  | 1 => 3 | 2 => 3 | 3 => 6 | 4 => 6 | 5 => 9 | 6 => 9 | 7 => 12 | _ => 0
def row (q : ℕ) (a b : ℤ) {B k : ℕ} (ix : Tuple B k → ℕ) (c J : ℕ) : Boxes.Box :=
  ⟨∑ i ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + b ≤ 3*(J:ℤ)), (3*((i:ℕ):ℤ) + a) * (cnt q ix c i : ℤ),
   ∑ i ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + a ≤ 3*(J:ℤ)), (3*((i:ℕ):ℤ) + b) * (cnt q ix c i : ℤ)⟩
def rowK (q R M B k c J : ℕ) : Boxes.Box :=
  row q (lowOff k) (highOff k) (idx (B := B) R M k) c J
end Refined
def psi (q a n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1) with (Nat.mod k q) = (Nat.mod a q), ArithmeticFunction.vonMangoldt k
namespace Node
open Finset Boxes Refined Long
open scoped ArithmeticFunction.Moebius
abbrev cap : ℕ := 1000000000
abbrev F : ℕ := 281474976710656
def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 840 | 1 => -420 | 2 => 280 | 3 => -210 | 4 => 168 | 5 => -140 | 6 => 120 | _ => 0
def shortBox (q R M c J : ℕ) : Box :=
  sum (range 7) (fun m => times (coeff m) (rowK q R M cap (m+1) c J))
def invBox (D : Finset ℕ) : Box := sum D (fun d => reciprocal ((F:ℤ) * μ d) d)
def logBox (R : ℕ) (D : Finset ℕ) : Box := sum D (fun d => times (μ d) (logarithm R d))
def total (D : Finset ℕ) : ℤ := ∑ d ∈ D, μ d
def center (R B x J : ℕ) : Box :=
  let D := divs B x
  let lx : Box := ⟨3*(J:ℤ) - 3*(R:ℤ), 3*(J:ℤ) + 1 - 3*(R:ℤ)⟩
  let lb := sub (logarithm (3*R) B) (point ((3*R : ℕ) : ℤ))
  sub (times x (posProd lx (invBox D)))
    (times ((B:ℤ)*F) (add (times (total D) lb) (logBox (3*R) D)))
def fac (q : ℕ) : ℕ := F * Rank.denominator q
def den (q R : ℕ) : ℕ := 840 * (3*R) * fac q
def box (q R M D c x J : ℕ) : Box :=
  let f : ℤ := fac q
  let h : ℤ := Rank.numerator
  let nz : ℤ := (nonzeroDivs cap x).card
  let s := shortBox q R M c J
  let cc := center R cap x J
  ⟨f*s.lo + 840*h*cc.lo - 840*f*nz*(D:ℤ)*(3*(J:ℤ)+1),
   f*s.hi + 840*h*cc.hi + 840*f*(nz*(D:ℤ)+13)*(3*(J:ℤ)+1)⟩
def cellTest (Phi dn R3 Jt l u lo hi : ℤ) : Bool :=
  decide ((u*dn - Phi*lo)*(3360*Jt) ≤ dn*Phi*l*R3 ∧
    (Phi*hi - l*dn)*(3360*Jt) ≤ dn*Phi*l*R3)
end Node
def CellBound (q a l u : ℕ) : Prop :=
  let budget := (l : ℝ) / (3360 * Real.log (u : ℝ))
  2 ≤ l ∧ (u : ℝ) / q.totient - budget ≤ psi q a l ∧ psi q a u ≤ (l : ℝ) / q.totient + budget
def LongCert (q D : ℕ) : Prop :=
  ∃ E E₀ : ℝ, 0 ≤ E ∧ 0 ≤ E₀ ∧ 4*E + 3*E₀ ≤ 3*(D:ℝ) ∧
    Density.ErrorBound q LogShort.wheel (Rank.rho q) E ∧
    SharpLong.AtEndpoint q LogShort.wheel (Rank.rho q) Node.cap E₀
def LowCert (q : ℕ) : Prop :=
  ∃ (node : ℕ → ℕ) (N : ℕ), node 0 ≤ 10^12 ∧ 10^13 ≤ node N ∧
    ∀ a < q, a.Coprime q → ∀ i < N, CellBound q a (node i) (node (i+1))
end CutSound
end
end
section
noncomputable section
namespace CutSound.Refined
open Finset AtomTuples LogBin LogShort Boxes
theorem nmod_add_div (m k : ℕ) : Nat.mod m k + k * (m / k) = m := Nat.mod_add_div m k
theorem nmod_lt (m : ℕ) {k : ℕ} (hk : 0 < k) : Nat.mod m k < k := Nat.mod_lt m hk
theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ => value_pos (t i)
theorem fine_bounds {R : ℕ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) :
    (fineBin R n : ℝ) ≤ 3 * (R : ℝ) * Real.log n ∧
      3 * (R : ℝ) * Real.log n < (fineBin R n : ℝ) + 1 := by
  have h := logBin_mul_bounds (R := 3*R) (n := n) (by omega) hn
  have e : ((3*R : ℕ) : ℝ) = 3 * (R : ℝ) := by push_cast; try ring
  rw [e] at h
  exact h
theorem coarse_eq {R : ℕ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) : coarse R n = logBin R n := by
  obtain ⟨h1, h2⟩ := fine_bounds hR hn
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hz : 0 ≤ (R : ℝ) * Real.log n :=
    mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))
  have a1 : ((3 * (fineBin R n / 3) : ℕ) : ℝ) ≤ (fineBin R n : ℝ) := by
    exact_mod_cast (by omega : 3 * (fineBin R n / 3) ≤ fineBin R n)
  have a2 : (fineBin R n : ℝ) + 1 ≤ ((3 * (fineBin R n / 3) + 3 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : fineBin R n + 1 ≤ 3 * (fineBin R n / 3) + 3)
  push_cast at a1 a2
  symm
  unfold logBin coarse
  rw [Nat.floor_eq_iff hz]
  constructor <;> linarith
theorem cast_window {i s w : ℕ} {a b : ℤ} {y : ℝ} (h1 : 3*(i:ℤ) + a ≤ (s:ℤ))
    (h2 : (s:ℤ) + (w:ℤ) ≤ 3*(i:ℤ) + b) (hy1 : (s:ℝ) ≤ y) (hy2 : y < (s:ℝ) + (w:ℝ)) :
    3 * (i:ℝ) + (a:ℝ) ≤ y ∧ y < 3 * (i:ℝ) + (b:ℝ) := by
  have c1 : 3 * (i:ℝ) + (a:ℝ) ≤ (s:ℝ) := by exact_mod_cast h1
  have c2 : (s:ℝ) + (w:ℝ) ≤ 3 * (i:ℝ) + (b:ℝ) := by exact_mod_cast h2
  constructor <;> linarith
theorem ok_congr {R B k : ℕ} {a b a' b' : ℤ} {ix : Tuple B k → ℕ} (h : IntervalOK R a b ix)
    (ha : a' = a) (hb : b' = b) : IntervalOK R a' b' ix := by
  subst ha; subst hb; exact h
theorem product_one {B : ℕ} (t : Tuple B 1) : product t = value (t 0) := Fin.prod_univ_one _
theorem product_two {B : ℕ} (t : Tuple B 2) : product t = value (t 0) * value (t 1) :=
  Fin.prod_univ_two _
theorem product_join {B m n : ℕ} (t : Tuple B (m+n)) :
    product t = product (left t) * product (right t) := Fin.prod_univ_add _
theorem coarseT_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R 0 3 (coarseT (B := B) R) := by
  intro t
  obtain ⟨h1, h2⟩ := fine_bounds hR (value_pos (t 0))
  rw [product_one]
  refine cast_window (s := fineBin R (value (t 0))) (w := 1) ?_ ?_ h1 (by push_cast; exact h2)
  · simp only [coarseT, coarse]; omega
  · simp only [coarseT, coarse]; omega
theorem mixT_ok {R M B : ℕ} (hR : 0 < R) : IntervalOK R (-1) 3 (mixT (B := B) R M) := by
  intro t
  obtain ⟨h1, h2⟩ := fine_bounds hR (value_pos (t 0))
  rw [product_one]
  have d := nmod_add_div (fineBin R (value (t 0))) 3
  have m := nmod_lt (fineBin R (value (t 0))) (by decide : 0 < 3)
  refine cast_window (s := fineBin R (value (t 0))) (w := 1) ?_ ?_ h1 (by push_cast; exact h2)
  · simp only [mixT, mixIdx, coarse]
    split_ifs with hc
    · have h3 := hc.1
      omega
    · omega
  · simp only [mixT, mixIdx, coarse]
    split_ifs with hc
    · have h3 := hc.1
      omega
    · omega
theorem pairT_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R (-1) 3 (pairT (B := B) R) := by
  intro t
  have p0 := value_pos (t 0)
  have p1 := value_pos (t 1)
  obtain ⟨a1, a2⟩ := fine_bounds hR p0
  obtain ⟨b1, b2⟩ := fine_bounds hR p1
  have hl : 3 * (R:ℝ) * Real.log ((product t : ℕ) : ℝ) =
      3 * (R:ℝ) * Real.log (value (t 0)) + 3 * (R:ℝ) * Real.log (value (t 1)) := by
    rw [product_two, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr p0.ne')
      (Nat.cast_ne_zero.mpr p1.ne')]
    ring
  rw [hl]
  refine cast_window (s := fineBin R (value (t 0)) + fineBin R (value (t 1))) (w := 2)
    ?_ ?_ ?_ ?_
  · simp only [pairT, pairIdx]; omega
  · simp only [pairT, pairIdx]; omega
  · push_cast; linarith
  · push_cast; linarith
theorem join_ok {R B m n : ℕ} {a₁ b₁ a₂ b₂ : ℤ} {f : Tuple B m → ℕ} {g : Tuple B n → ℕ}
    (hf : IntervalOK R a₁ b₁ f) (hg : IntervalOK R a₂ b₂ g) :
    IntervalOK R (a₁ + a₂) (b₁ + b₂) (join f g) := by
  intro t
  obtain ⟨f1, f2⟩ := hf (left t)
  obtain ⟨g1, g2⟩ := hg (right t)
  have hl : 3 * (R:ℝ) * Real.log ((product t : ℕ) : ℝ) =
      3 * (R:ℝ) * Real.log (product (left t)) + 3 * (R:ℝ) * Real.log (product (right t)) := by
    rw [product_join, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (product_pos _).ne')
        (Nat.cast_ne_zero.mpr (product_pos _).ne')]
    ring
  rw [hl]
  simp only [join, Nat.cast_add, Int.cast_add]
  constructor <;> linarith
theorem idx1_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R 0 3 (idx1 (B := B) R) := coarseT_ok hR
theorem idx2_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R (-1) 3 (idx2 (B := B) R) := pairT_ok hR
theorem idx3_ok {R M B : ℕ} (hR : 0 < R) : IntervalOK R (-2) 6 (idx3 (B := B) R M) :=
  ok_congr (join_ok (m := 2) (n := 1) (pairT_ok hR) (mixT_ok hR)) (by norm_num) (by norm_num)
theorem idx4_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R (-2) 6 (idx4 (B := B) R) :=
  ok_congr (join_ok (m := 2) (n := 2) (pairT_ok hR) (pairT_ok hR)) (by norm_num) (by norm_num)
theorem idx5_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R (-2) 9 (idx5 (B := B) R) :=
  ok_congr (join_ok (m := 4) (n := 1) (idx4_ok hR) (coarseT_ok hR)) (by norm_num) (by norm_num)
theorem idx6_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R (-3) 9 (idx6 (B := B) R) :=
  ok_congr (join_ok (m := 4) (n := 2) (idx4_ok hR) (pairT_ok hR)) (by norm_num) (by norm_num)
theorem idx7_ok {R B : ℕ} (hR : 0 < R) : IntervalOK R (-3) 12 (idx7 (B := B) R) :=
  ok_congr (join_ok (m := 5) (n := 2) (idx5_ok hR) (pairT_ok hR)) (by norm_num) (by norm_num)
theorem idx_interval {R M B : ℕ} (hR : 0 < R) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    IntervalOK R (lowOff k) (highOff k) (idx (B := B) R M k) := by
  interval_cases k <;> simp only [lowOff, highOff, idx]
  · exact idx1_ok hR
  · exact idx2_ok hR
  · exact idx3_ok hR
  · exact idx4_ok hR
  · exact idx5_ok hR
  · exact idx6_ok hR
  · exact idx7_ok hR
theorem lowOff_gt {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) : -6 < lowOff k := by
  interval_cases k <;> simp only [lowOff] <;> norm_num
theorem cnt_tuples (q : ℕ) {B k : ℕ} (ix : Tuple B k → ℕ) (c i : ℕ) :
    cnt q ix c i = ∑ t : Tuple B k,
      if ix t = i ∧ Nat.mod (product t) q = Nat.mod c q then 1 else 0 := by
  unfold cnt
  rw [Finset.card_filter]
theorem weighted_cnt (q : ℕ) {B k : ℕ} (ix : Tuple B k → ℕ) (c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (cnt q ix c i : ℝ) =
      ∑ t : Tuple B k,
        if ix t ∈ S ∧ Nat.mod (product t) q = Nat.mod c q then w (ix t) else 0 := by
  classical
  simp_rw [cnt_tuples, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : Nat.mod (product t) q = Nat.mod c q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]
theorem row_lo_cast (q : ℕ) (a b : ℤ) {B k : ℕ} (ix : Tuple B k → ℕ) (c J : ℕ) :
    ((row q a b ix c J).lo : ℝ) =
      ∑ i ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + b ≤ 3*(J:ℤ)),
        (3*(i:ℝ) + (a:ℝ)) * (cnt q ix c i : ℝ) := by
  simp only [row]
  push_cast
  try rfl
theorem row_hi_cast (q : ℕ) (a b : ℤ) {B k : ℕ} (ix : Tuple B k → ℕ) (c J : ℕ) :
    ((row q a b ix c J).hi : ℝ) =
      ∑ i ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + a ≤ 3*(J:ℤ)),
        (3*(i:ℝ) + (b:ℝ)) * (cnt q ix c i : ℝ) := by
  simp only [row]
  push_cast
  try rfl
theorem window_bounds {R q B k c x J : ℕ} {a b : ℤ} {ix : Tuple B k → ℕ}
    (hR : 0 < R) (hB : 1 ≤ B) (hx : 0 < x) (ha : -6 < a) (hI : IntervalOK R a b ix)
    (jl : (J : ℝ) ≤ (R : ℝ) * Real.log x) (jh : 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1) :
    Contains (row q a b ix c J) (3 * (R : ℝ) *
      ∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod c q),
        Real.log n * (atoms B ^ k) n) := by
  classical
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have h3r : (0 : ℝ) ≤ 3 * (R : ℝ) := by positivity
  unfold Contains
  rw [weighted_power_as_tuples q B k x c hB, Finset.mul_sum]
  constructor
  · rw [row_lo_cast, weighted_cnt q ix c _ (fun i => 3*(i:ℝ) + (a:ℝ))]
    apply Finset.sum_le_sum
    intro t _
    obtain ⟨h1, h2⟩ := hI t
    have pp : (0 : ℝ) < (product t : ℝ) := by exact_mod_cast product_pos t
    have lp : 0 ≤ Real.log (product t : ℝ) := Real.log_nonneg (by exact_mod_cast product_pos t)
    by_cases hm : ix t ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + b ≤ 3*(J:ℤ)) ∧
        Nat.mod (product t) q = Nat.mod c q
    · rw [if_pos hm]
      have hb : 3*((ix t:ℕ):ℤ) + b ≤ 3*(J:ℤ) := (Finset.mem_filter.mp hm.1).2
      have hbR : 3*(ix t:ℝ) + (b:ℝ) ≤ 3*(J:ℝ) := by exact_mod_cast hb
      have hlt3 : 3 * (R:ℝ) * Real.log (product t : ℝ) < 3 * (R:ℝ) * Real.log x := by
        linarith
      have hlt : Real.log (product t : ℝ) < Real.log x :=
        lt_of_mul_lt_mul_left hlt3 h3r
      have hpx : (product t : ℝ) < x :=
        (Real.log_lt_log_iff pp (by exact_mod_cast hx)).mp hlt
      have hle : product t ≤ x := by exact_mod_cast hpx.le
      rw [if_pos ⟨hle, hm.2⟩]
      try dsimp only
      linarith
    · rw [if_neg hm]
      split_ifs
      · exact mul_nonneg h3r lp
      · simp
  · rw [row_hi_cast, weighted_cnt q ix c _ (fun i => 3*(i:ℝ) + (b:ℝ))]
    apply Finset.sum_le_sum
    intro t _
    obtain ⟨h1, h2⟩ := hI t
    have pp : (0 : ℝ) < (product t : ℝ) := by exact_mod_cast product_pos t
    have lp : 0 ≤ Real.log (product t : ℝ) := Real.log_nonneg (by exact_mod_cast product_pos t)
    have lp3 : 0 ≤ 3 * (R:ℝ) * Real.log (product t : ℝ) := mul_nonneg h3r lp
    by_cases hm : product t ≤ x ∧ Nat.mod (product t) q = Nat.mod c q
    · rw [if_pos hm]
      have hlx : Real.log (product t : ℝ) ≤ Real.log x :=
        Real.log_le_log pp (by exact_mod_cast hm.1)
      have hlx3 : 3 * (R:ℝ) * Real.log (product t : ℝ) ≤ 3 * (R:ℝ) * Real.log x :=
        mul_le_mul_of_nonneg_left hlx h3r
      have hR1 : 3*(ix t:ℝ) + (a:ℝ) < 3*(J:ℝ) + 1 := by linarith
      have hZ : 3*((ix t:ℕ):ℤ) + a < 3*(J:ℤ) + 1 := by exact_mod_cast hR1
      have hc1 : 3*((ix t:ℕ):ℤ) + a ≤ 3*(J:ℤ) := by omega
      have hc0 : ix t < J + 2 := by omega
      have hin : ix t ∈ (range (J+2)).filter (fun i : ℕ => 3*((i:ℕ):ℤ) + a ≤ 3*(J:ℤ)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc0, hc1⟩
      rw [if_pos ⟨hin, hm.2⟩]
      try dsimp only
      linarith
    · rw [if_neg hm]
      split_ifs
      · try dsimp only
        linarith
      · simp
theorem coeff_eq {m : ℕ} (hm : m < 7) :
    (Node.coeff m : ℝ) = 840 * ((-1:ℝ)^m / ((m:ℝ)+1)) := by
  interval_cases m <;> norm_num [Node.coeff]
theorem shortBox_ok {q R M c x J : ℕ} (hR : 0 < R) (hx : 0 < x)
    (jl : (J : ℝ) ≤ (R : ℝ) * Real.log x) (jh : 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1) :
    Contains (Node.shortBox q R M c J) (840 * (3 * (R:ℝ)) *
      ∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod c q),
        WheelCertificate.short Node.cap n) := by
  have hrow (m : ℕ) (hm : m ∈ range 7) :
      Contains (times (Node.coeff m) (rowK q R M Node.cap (m+1) c J))
        ((Node.coeff m : ℝ) * (3 * (R : ℝ) *
          ∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod c q),
            Real.log n * (atoms Node.cap ^ (m+1)) n)) := by
    have hm7 := mem_range.mp hm
    exact times_ok _ (window_bounds hR (by decide) hx (lowOff_gt (by omega) (by omega))
      (idx_interval hR (by omega) (by omega)) jl jh)
  have hs := sum_ok (range 7) hrow
  unfold Node.shortBox
  convert hs using 1
  simp only [WheelCertificate.short]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coeff_eq (mem_range.mp hm)]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring
end CutSound.Refined
end
end
section
noncomputable section
namespace CutSound.Node
open Finset Boxes Refined Long LogShort WheelCertificate Density
open scoped ArithmeticFunction.Moebius
theorem regroup (B x : ℕ) (bp : 0 < B) :
    ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d =
      (x:ℝ)*(Real.log x-1)*(∑ d ∈ divs B x, (μ d : ℝ)/d) -
      B*((∑ d ∈ divs B x, (μ d : ℝ))*(Real.log B-1) +
        ∑ d ∈ divs B x, (μ d : ℝ)*Real.log d) := by
  let D := divs B x
  change ∑ d ∈ D, _ = _
  calc
    _ = ∑ d ∈ D, ((x:ℝ)*(Real.log x-1)*((μ d:ℝ)/d) -
        B*((μ d:ℝ)*(Real.log B-1)+(μ d:ℝ)*Real.log d)) := by
      apply sum_congr rfl
      intro d hd
      have hp : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      rw [mainTerm,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr bp.ne')]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
theorem one_le_log {x : ℕ} (xp : 4 ≤ x) : 1 ≤ Real.log (x:ℝ) := by
  have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
    norm_num
  have hx4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) (by exact_mod_cast xp)
  norm_num at h2
  linarith
theorem center_ok {R B x J : ℕ} (hR : 0 < R) (bp : 0 < B) (xp : 4 ≤ x)
    (jl : (J : ℝ) ≤ (R : ℝ) * Real.log x) (jh : 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1) :
    Contains (center R B x J) ((F:ℝ) * (3 * (R:ℝ)) * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d) := by
  let D := divs B x
  have positive (d : ℕ) (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have h3R : 0 < 3*R := by omega
  have invH : Contains (invBox D) ((F:ℝ)*∑ d ∈ D, (μ d : ℝ)/d) := by
    have z := sum_ok D (fun d hd => reciprocal_ok ((F:ℤ)*μ d) (positive d hd))
    rw [Finset.mul_sum]
    simpa only [invBox,Int.cast_mul,Int.cast_natCast,mul_div_assoc] using z
  have logH : Contains (logBox (3*R) D) (((3*R : ℕ):ℝ)*∑ d ∈ D, (μ d : ℝ)*Real.log d) := by
    have z := sum_ok D (fun d hd => times_ok (μ d) (log_ok h3R (positive d hd)))
    change Contains (logBox (3*R) D) _ at z
    rw [Finset.mul_sum]
    convert z using 1
    apply sum_congr rfl
    intro d _
    ring
  have lx : Contains (⟨3*(J:ℤ) - 3*(R:ℤ), 3*(J:ℤ) + 1 - 3*(R:ℤ)⟩ : Box)
      (3*(R:ℝ)*Real.log x - 3*(R:ℝ)) := by
    unfold Contains
    push_cast
    constructor <;> linarith
  have lb := sub_ok (log_ok h3R bp) (point_ok ((3*R : ℕ):ℤ))
  have ge := one_le_log xp
  have xx := mul_ok (h:=lx) (k:=invH) (by
    have hr : (0:ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith only [ge, hr])
  have z := sub_ok (times_ok (x:ℤ) xx)
    (times_ok ((B:ℤ)*F) (add_ok (times_ok (total D) lb) logH))
  change Contains (center R B x J) _ at z
  rw [regroup B x bp]
  convert z using 1
  unfold total D
  push_cast
  try dsimp only
  ring
theorem sharp_bounds {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : SharpLong.AtEndpoint q wheel ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4*E+3*E₀ ≤ 3*D) (power : x^2 ≤ B^3) (hprod : x < (B+1)*(B+1))
    (hcap : x < 43^(terms+1)) :
    (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod a q), short B n) +
        ρ * (∑ d ∈ divs B x, (μ d:ℝ)*mainTerm B x d) -
        ((nonzeroDivs B x).card:ℝ)*(D*Real.log x) ≤ psi q a x ∧
      psi q a x ≤ (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod a q), short B n) +
        ρ * (∑ d ∈ divs B x, (μ d:ℝ)*mainTerm B x d) +
        ((nonzeroDivs B x).card:ℝ)*(D*Real.log x) + 13*Real.log x := by
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := SharpLong.total hq hdiv ha hc den hB hx hE ep he hD power
  have heq : mass B q a x =
      (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = Nat.mod a q), short B n) +
      (∑ n ∈ (range (x+1)).filter (fun n => Nat.mod n q = a), long B n) := by
    unfold mass
    rw [Finset.sum_add_distrib, mod_of_lt ha]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + 13 * Real.log x at hm
  rw [heq] at hm
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,le1],by linarith only [hm.2,le2]⟩
private theorem clear_den {f rd R₀ F₀ H ρ z d J L m S sl su cl cu v : ℝ}
    (hR : 0 < R₀) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (rden : rd = 840*R₀*f) (rcenter : rd*ρ = 840*H*(F₀*R₀))
    (hlog : R₀*L ≤ J) (slo : sl ≤ (840*R₀)*S) (shi : (840*R₀)*S ≤ su)
    (clo : cl ≤ F₀*R₀*m) (chi : F₀*R₀*m ≤ cu)
    (vl : S + ρ*m - z*(d*L) ≤ v) (vu : v ≤ S + ρ*m + z*(d*L) + 13*L) :
    f*sl+840*H*cl-840*f*z*d*J ≤ rd*v ∧ rd*v ≤ f*su+840*H*cu+840*f*(z*d+13)*J := by
  have rd0 : 0 ≤ rd := by rw [rden]; positivity
  have sL := mul_le_mul_of_nonneg_left slo hf
  have sU := mul_le_mul_of_nonneg_left shi hf
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840*H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840*H by positivity)
  have cE : rd*(ρ*m) = 840*H*(F₀*R₀*m) := by rw [← mul_assoc,rcenter]; ring
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*z*d by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840*f*(z*d+13) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl rd0
  have uv := mul_le_mul_of_nonneg_left vu rd0
  simp only [mul_add,mul_sub,cE] at lv uv
  rw [rden] at lv uv ⊢
  constructor <;> linarith only [sL,sU,cL,cU,eL,eU,lv,uv]
theorem rho_pos_den {q : ℕ} (hq : 0 < q) : 0 < Rank.denominator q := by
  unfold Rank.denominator
  exact Nat.mul_pos (by norm_num) (Nat.totient_pos.mpr hq)
theorem sound {q R M D a x J : ℕ} (hq : q ∈ L25) (hR : 0 < R) (ha : a < q) (hc : a.Coprime q)
    (L : LongCert q D) (xl : 4 ≤ x) (xu : x ≤ 11000000000000)
    (jl : (J : ℝ) ≤ (R : ℝ) * Real.log x) (jh : 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1) :
    Contains (box q R M D a x J) ((den q R : ℝ) * psi q a x) := by
  obtain ⟨E, E₀, hE, he, hD, err, ep⟩ := L
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le a) ha
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have power := (Nat.pow_le_pow_left xu 2).trans (by decide : (11000000000000:ℕ)^2 ≤ cap^3)
  have h := sharp_bounds (q:=q) (a:=a) (B:=cap) (x:=x) hq0 (modulus_dvd_wheel hq) ha hc err
    (by decide) (by omega) hE ep he hD power (xu.trans_lt (by decide)) (xu.trans_lt (by decide))
  have cc := center_ok (B := cap) hR (by decide) xl jl jh
  have ss := shortBox_ok (q := q) (M := M) (c := a) hR (by omega) jl jh
  unfold Contains at cc ss
  have rden : (den q R : ℝ) = 840*(3*(R:ℝ))*(fac q : ℝ) := by
    unfold den
    push_cast
    try ring
  have hpos : (0 : ℝ) < Rank.denominator q := by exact_mod_cast rho_pos_den hq0
  have rc : (den q R : ℝ)*Rank.rho q = 840*(Rank.numerator : ℝ)*((F : ℝ)*(3*(R:ℝ))) := by
    rw [rden]
    unfold fac Rank.rho
    push_cast
    field_simp <;> ring
  have upperLog : 3*(R:ℝ)*Real.log x ≤ 3*(J:ℝ)+1 := jh.le
  have bounds := clear_den (f := (fac q : ℝ)) (rd := (den q R : ℝ)) (R₀ := 3*(R:ℝ))
    (F₀ := (F:ℝ)) (H := (Rank.numerator:ℝ)) (ρ := Rank.rho q)
    (z := ((nonzeroDivs cap x).card : ℝ)) (d := (D:ℝ)) (J := 3*(J:ℝ)+1) (L := Real.log x)
    (m := ∑ d ∈ divs cap x, (μ d : ℝ)*mainTerm cap x d) (v := psi q a x)
    (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc upperLog ss.1 ss.2 cc.1 cc.2 h.1 h.2
  simpa only [box, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add,
    Int.cast_natCast, Int.cast_ofNat, Int.cast_one] using bounds
end CutSound.Node
end
end
section
noncomputable section
namespace CutSound.Cells
open Finset Boxes Node LogShort LogBin
theorem psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro l n hln
  unfold psi
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ hln))
  · intro k _ _
    exact ArithmeticFunction.vonMangoldt_nonneg
theorem interpolate (C : ℝ) (hC : 0 < C) (q a l n u : ℕ) (hl : 2 ≤ l) (hln : l ≤ n) (hnu : n ≤ u)
    (lower : (u : ℝ) / q.totient - (l : ℝ) / (C * Real.log (u : ℝ)) ≤ psi q a l)
    (upper : psi q a u ≤ (l : ℝ) / q.totient + (l : ℝ) / (C * Real.log (u : ℝ))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (C * Real.log (n : ℝ)) := by
  have hn : 1 < n := by omega
  have hnR : 1 < (n : ℝ) := by exact_mod_cast hn
  have hlnR : (l : ℝ) ≤ n := by exact_mod_cast hln
  have hnuR : (n : ℝ) ≤ u := by exact_mod_cast hnu
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnR
  have hden : 0 < C * Real.log (n : ℝ) := by positivity
  have hden' : C * Real.log (n : ℝ) ≤ C * Real.log (u : ℝ) := by
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith only [hnR]) hnuR) hC.le
  have budget : (l : ℝ) / (C * Real.log (u : ℝ)) ≤ (n : ℝ) / (C * Real.log (n : ℝ)) :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hden hden').trans
      (div_le_div_of_nonneg_right hlnR hden.le)
  have lowMain := div_le_div_of_nonneg_right hlnR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  have highMain := div_le_div_of_nonneg_right hnuR (Nat.cast_nonneg q.totient : (0 : ℝ) ≤ _)
  apply abs_le.mpr
  constructor
  · linarith only [lower, psi_mono q a hln, highMain, budget]
  · linarith only [upper, psi_mono q a hnu, lowMain, budget]
private theorem bracket (g : ℕ → ℕ) (n k : ℕ) (hk : 0 < k)
    (hl : g 0 ≤ n) (hu : n ≤ g k) : ∃ i < k, g i ≤ n ∧ n ≤ g (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : g k ≤ n
    · exact ⟨k, Nat.lt_succ_self k, h, hu⟩
    · have hp : 0 < k := by
        by_contra! eqn
        have hk0 : k = 0 := by omega
        exact h (hk0 ▸ hl)
      obtain ⟨i,hi,h₁,h₂⟩ := ih hp (by omega)
      exact ⟨i, by omega, h₁, h₂⟩
theorem low_of_cells {q a n N : ℕ} {node : ℕ → ℕ} (hN : 0 < N)
    (h0 : node 0 ≤ n) (h1 : n ≤ node N)
    (cert : ∀ i < N, CellBound q a (node i) (node (i+1))) :
    |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (3360 * Real.log (n : ℝ)) := by
  obtain ⟨i,hi,lo,up⟩ := bracket node n N hN h0 h1
  obtain ⟨h₂,l,u⟩ := cert i hi
  exact interpolate 3360 (by norm_num) q a _ n _ h₂ lo up l u
private theorem compare_bounds {h D r C l u lo hi v w : ℝ}
    (hp : 0 < h) (dp : 0 < D) (cp : 0 < C) (vl : lo ≤ D*v) (wu : D*w ≤ hi)
    (t₁ : (u*D-h*lo)*C ≤ D*h*l*r) (t₂ : (h*hi-l*D)*C ≤ D*h*l*r) :
    u/h-(l*r)/C ≤ v ∧ w ≤ l/h+(l*r)/C := by
  have pos : 0 < h*C*D := by positivity
  have l₁ := mul_le_mul_of_nonneg_left vl (show 0 ≤ h*C by positivity)
  have l₂ := mul_le_mul_of_nonneg_left wu (show 0 ≤ h*C by positivity)
  have eq₁ : (u/h-(l*r)/C)*(h*C*D) = (u*C-l*r*h)*D := by field_simp <;> ring
  have eq₂ : (l/h+(l*r)/C)*(h*C*D) = (l*C+l*r*h)*D := by field_simp <;> ring
  constructor
  · apply (le_of_mul_le_mul_right · pos)
    rw [eq₁]
    linarith only [l₁,t₁]
  · apply (le_of_mul_le_mul_right · pos)
    rw [eq₂]
    linarith only [l₂,t₂]
theorem cell {q R M D a l u Jl Ju Jt : ℕ} (hq : q ∈ L25) (hR : 0 < R) (ha : a < q)
    (hc : a.Coprime q) (L : LongCert q D) (hl : 4 ≤ l) (hlu : l ≤ u) (hu : u ≤ 11000000000000)
    (jll : (Jl : ℝ) ≤ (R : ℝ) * Real.log l) (jlh : 3 * (R : ℝ) * Real.log l < 3 * (Jl : ℝ) + 1)
    (jul : (Ju : ℝ) ≤ (R : ℝ) * Real.log u) (juh : 3 * (R : ℝ) * Real.log u < 3 * (Ju : ℝ) + 1)
    (hJt : 3 * (R : ℝ) * Real.log u ≤ Jt)
    (ok : cellTest q.totient (den q R) (3*R) Jt l u
      (box q R M D a l Jl).lo (box q R M D a u Ju).hi = true) :
    CellBound q a l u := by
  have lp := sound (M := M) hq hR ha hc L hl (hlu.trans hu) jll jlh
  have up := sound (M := M) hq hR ha hc L (hl.trans hlu) hu jul juh
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le a) ha
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hd : 0 < den q R := by
    unfold den fac
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
      (Nat.mul_pos (by norm_num) (Node.rho_pos_den hq0))
  have dp : (0 : ℝ) < den q R := by exact_mod_cast hd
  have rp : (0 : ℝ) < R := by exact_mod_cast hR
  have logp : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  have jtp : (0 : ℝ) < Jt := by
    have : 0 < 3 * (R : ℝ) * Real.log u := mul_pos (mul_pos (by norm_num) rp) logp
    linarith
  have cp : (0 : ℝ) < 3360*(Jt : ℝ) := by linarith
  have budget : (l : ℝ)*(3*(R : ℝ))/(3360*(Jt : ℝ)) ≤ (l : ℝ)/(3360*Real.log u) := by
    apply (div_le_div_iff₀ cp (mul_pos (by norm_num) logp)).2
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith only [mul_le_mul_of_nonneg_left hJt hl0]
  unfold cellTest at ok
  have tt := of_decide_eq_true ok
  have lh : ((u : ℝ)*den q R-(q.totient : ℝ)*(box q R M D a l Jl).lo)*(3360*(Jt : ℝ)) ≤
      (den q R : ℝ)*q.totient*l*(3*(R : ℝ)) := by exact_mod_cast tt.1
  have uh : ((q.totient : ℝ)*(box q R M D a u Ju).hi-(l : ℝ)*den q R)*(3360*(Jt : ℝ)) ≤
      (den q R : ℝ)*q.totient*l*(3*(R : ℝ)) := by exact_mod_cast tt.2
  obtain ⟨h₁,h₂⟩ := compare_bounds hp dp cp lp.1 up.2 lh uh
  exact ⟨by omega, h₁.trans' (sub_le_sub_left budget _), h₂.trans (add_le_add_right budget _)⟩
theorem paged_le {A Jt Jm Q : ℤ} (hJ : Jt ≤ Jm) (h0 : 0 ≤ Jt) (hQ : 0 ≤ Q)
    (h : A * (3360*Jm) ≤ Q) : A * (3360*Jt) ≤ Q := by
  rcases le_or_gt 0 A with hA | hA
  · nlinarith
  · nlinarith
theorem cellTest_of_paged {Phi dn R3 Jt Jm l u lo hi : ℤ} (hJ : Jt ≤ Jm) (h0 : 0 ≤ Jt)
    (hP : 0 ≤ Phi) (hd : 0 ≤ dn) (hR : 0 ≤ R3) (hl : 0 ≤ l)
    (ok : cellTest Phi dn R3 Jm l u lo hi = true) : cellTest Phi dn R3 Jt l u lo hi = true := by
  unfold cellTest at ok ⊢
  have tt := of_decide_eq_true ok
  have hQ : 0 ≤ dn*Phi*l*R3 := by positivity
  exact decide_eq_true ⟨paged_le hJ h0 hQ tt.1, paged_le hJ h0 hQ tt.2⟩
theorem node_window {R J x : ℕ} (hR : 0 < R) (hx : x = ⌈Real.exp ((J : ℝ) / R)⌉₊)
    (hbig : 3*R + 1 ≤ x) :
    (J : ℝ) ≤ (R : ℝ) * Real.log x ∧ 3 * (R : ℝ) * Real.log x < 3 * (J : ℝ) + 1 := by
  have rp : (0 : ℝ) < R := by exact_mod_cast hR
  have hy : 0 < Real.exp ((J : ℝ) / R) := Real.exp_pos _
  have c1 : Real.exp ((J : ℝ) / R) ≤ (x : ℝ) := by rw [hx]; exact Nat.le_ceil _
  have c2 : (x : ℝ) < Real.exp ((J : ℝ) / R) + 1 := by rw [hx]; exact Nat.ceil_lt_add_one hy.le
  have xp : (0 : ℝ) < x := hy.trans_le c1
  have hbR : 3*(R : ℝ) + 1 ≤ x := by exact_mod_cast hbig
  constructor
  · have h := Real.log_le_log hy c1
    rw [Real.log_exp] at h
    have h' := (div_le_iff₀ rp).mp h
    linarith
  · have h1 : Real.log x < Real.log (Real.exp ((J : ℝ) / R) + 1) := Real.log_lt_log xp c2
    have h2 := Real.log_le_sub_one_of_pos
      (show 0 < (Real.exp ((J : ℝ) / R) + 1) / Real.exp ((J : ℝ) / R) by positivity)
    rw [Real.log_div (by positivity) hy.ne', Real.log_exp] at h2
    have h3 : (Real.exp ((J : ℝ) / R) + 1) / Real.exp ((J : ℝ) / R) - 1 =
        1 / Real.exp ((J : ℝ) / R) := by
      rw [div_sub_one hy.ne']
      ring
    have key : Real.log x < (J : ℝ) / R + 1 / Real.exp ((J : ℝ) / R) := by linarith
    have hy3 : 3*(R : ℝ) ≤ Real.exp ((J : ℝ) / R) := by linarith
    have hfrac : 3*(R : ℝ) * (1 / Real.exp ((J : ℝ) / R)) ≤ 1 := by
      rw [mul_one_div, div_le_one hy]
      exact hy3
    have e : 3*(R : ℝ) * ((J : ℝ) / R) = 3*(J : ℝ) := by
      field_simp
      try ring
    calc 3 * (R : ℝ) * Real.log x
        < 3 * (R : ℝ) * ((J : ℝ) / R + 1 / Real.exp ((J : ℝ) / R)) :=
          mul_lt_mul_of_pos_left key (by linarith)
      _ = 3*(J : ℝ) + 3*(R : ℝ) * (1 / Real.exp ((J : ℝ) / R)) := by rw [mul_add, e]
      _ ≤ 3 * (J : ℝ) + 1 := by linarith
end CutSound.Cells
end
end
section
noncomputable section
namespace CutSound.Low
open LogShort
theorem moduli_cases {q : ℕ} (h3 : 3 ≤ q) (h100 : q ≤ 100) (ho : Odd q) (hnp : ¬ q.Prime) :
    q ∈ L25 := by
  have table : ∀ b : Fin 101, 3 ≤ b.val → Odd b.val → ¬ b.val.Prime → b.val ∈ L25 := by
    decide +kernel
  exact table ⟨q, by omega⟩ h3 ho hnp
theorem L25_pos {q : ℕ} (hq : q ∈ L25) : 0 < q := by
  have table : ∀ q ∈ L25, 0 < q := by decide
  exact table q hq
theorem main_of_certs (certs : ∀ q ∈ L25, LowCert q) {q a x : ℕ} (hq : q ∈ L25) (ha : a < q)
    (hc : a.Coprime q) (hx : 10^12 ≤ x) (hxu : x ≤ 10^13) :
    |psi q a x - (x : ℝ) / q.totient| ≤ (x : ℝ) / (3360 * Real.log (x : ℝ)) := by
  obtain ⟨node, N, h0, hN, cells⟩ := certs q hq
  have hNp : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exact absurd (hN.trans h0) (by norm_num)
    · exact h
  exact Cells.low_of_cells hNp (h0.trans hx) (hxu.trans hN) (cells a ha hc)
theorem entry_of
    (high : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1 →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.mod x12 x1 = Nat.mod x2 x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    (certs : ∀ q ∈ L25, LowCert q) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.mod x11 x1 = Nat.mod x2 x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hodd hnp hlt hcop hx
  by_cases hd : (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1
  · exact high x1 x2 x3 h3 h105 hodd hnp hlt hcop hx hd
  · push_neg at hd
    exact main_of_certs certs (moduli_cases h3 hd.2 hodd hnp) hlt hcop hx hd.1
end CutSound.Low
end
end
section
noncomputable section
namespace CutSound.Low14
open LogShort
theorem main_of_cert {q a x : ℕ} (c : LowCert q) (ha : a < q)
    (hc : a.Coprime q) (hx : 10^12 ≤ x) (hxu : x ≤ 10^13) :
    |psi q a x - (x : ℝ) / q.totient| ≤ (x : ℝ) / (3360 * Real.log (x : ℝ)) := by
  obtain ⟨node, N, h0, hN, cells⟩ := c
  have hNp : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exact absurd (hN.trans h0) (by norm_num)
    · exact h
  exact Cells.low_of_cells hNp (h0.trans hx) (hxu.trans hN) (cells a ha hc)
theorem log_nonneg_of {x : ℕ} (hx : (10 : ℕ) ^ (12 : ℕ) ≤ x) : 0 ≤ Real.log (x : ℝ) := by
  have h1 : (1 : ℕ) ≤ x := le_trans (Nat.one_le_pow _ _ (by norm_num)) hx
  exact Real.log_nonneg (by exact_mod_cast h1)
theorem entry_of
    (high : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1 →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.mod x12 x1 = Nat.mod x2 x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3))
    (pp : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      (∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9) → x2 < x1 →
      x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x12 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.mod x12 x1 = Nat.mod x2 x1,
        ArithmeticFunction.vonMangoldt x12 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3)
    (npp : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (51 : ℕ) → Odd x1 →
      (¬∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ (0 : ℕ) < x8 ∧ x1 = x7 ^ x8) → x2 < x1 →
      x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.mod x11 x1 = Nat.mod x2 x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) - Real.log ↑x3)
    (certs : ∀ q ∈ L25, 51 < q → LowCert q) :
    ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → Odd x1 → ¬Nat.Prime x1 →
      x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (12 : ℕ) ≤ x3 →
      |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with Nat.mod x11 x1 = Nat.mod x2 x1,
        ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤
        ↑x3 / ((3360 : ℝ) * Real.log ↑x3) := by
  intro x1 x2 x3 h3 h105 hodd hnp hlt hcop hx
  by_cases hd : (10 : ℕ) ^ (13 : ℕ) < x3 ∨ (100 : ℕ) < x1
  · exact high x1 x2 x3 h3 h105 hodd hnp hlt hcop hx hd
  · push_neg at hd
    have hl := log_nonneg_of hx
    by_cases h51 : x1 ≤ 51
    · by_cases hpp : ∃ (x8 : ℕ) (x9 : ℕ), Nat.Prime x8 ∧ (0 : ℕ) < x9 ∧ x1 = x8 ^ x9
      · have h := pp x1 x2 x3 h3 h51 hodd hnp hpp hlt hcop hx
        linarith
      · have h := npp x1 x2 x3 h3 h51 hodd hpp hlt hcop hx
        linarith
    · have h51' : 51 < x1 := by omega
      exact main_of_cert (certs x1 (Low.moduli_cases h3 hd.2 hodd hnp) h51') hlt hcop hx hd.1
end CutSound.Low14
end
end
section
namespace CutSound.GroupCyclic
open Finset Polynomial
abbrev Allowed (q : ℕ) := q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49 ∨ q = 81
def size : ℕ → ℕ
  | 9 => 6
  | 25 => 20
  | 27 => 18
  | 49 => 42
  | 81 => 54
  | _ => 1
def generator (q : ℕ) : ℕ := if q = 49 then 3 else 2
def res (q c : ℕ) := Nat.mod (generator q ^ c) q
def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)
def op (q i j : ℕ) := Nat.mod (i+j) (size q)
def subClass (q c i : ℕ) := Nat.mod (c+size q-i) (size q)
theorem tables {q : ℕ} (hm : Allowed q) :
    (∀ a : Fin q, a.val.Coprime q → locate q a.val < size q ∧ res q (locate q a.val) = a.val) ∧
    (∀ i j : Fin (size q), (res q i = res q j → i.val = j.val) ∧
      res q (op q i j) = Nat.mod (res q i * res q j) q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem size_pos {q : ℕ} (hm : Allowed q) : 0 < size q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
theorem q_pos {q : ℕ} (hm : Allowed q) : 0 < q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
theorem op_iff {q i j c : ℕ} (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  let m := size q
  change i < m at hi
  change j < m at hj
  change c < m at hc
  change Nat.mod (i+j) m = c ↔ j = Nat.mod (c+m-i) m
  have fold (x : ℕ) (hx : x < m+m) :
      Nat.mod x m = if x < m then x else x-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have eqn : x = (x-m)+m := by omega
      calc
        Nat.mod x m = Nat.mod ((x-m)+m) m := congrArg (fun a => Nat.mod a m) eqn
        _ = Nat.mod (x-m) m := Nat.add_mod_right _ _
        _ = x-m := Nat.mod_eq_of_lt (by omega)
  rw [fold (i+j) (by omega), fold (c+m-i) (by omega)]
  split_ifs <;> omega
theorem cls_spec {q n : ℕ} (hm : Allowed q) (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have hp : 0 < q := q_pos hm
  have h : (Nat.mod n q).Coprime q := by
    change Nat.gcd (Nat.mod n q) q = 1
    exact (Nat.gcd_rec q n).symm.trans ((Nat.gcd_comm q n).trans hn)
  exact (tables hm).1 ⟨Nat.mod n q, Nat.mod_lt n hp⟩ h
theorem cls_mul {q a b : ℕ} (hm : Allowed q) (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a*b) = op q (cls q a) (cls q b) := by
  obtain ⟨la,ea⟩ := cls_spec hm ha
  obtain ⟨lb,eb⟩ := cls_spec hm hb
  obtain ⟨lc,ec⟩ := cls_spec hm (Nat.Coprime.mul_left ha hb)
  have mpos : 0 < size q := size_pos hm
  have tab := (tables hm).2 ⟨_,la⟩ ⟨_,lb⟩
  apply ((tables hm).2 ⟨_,lc⟩ ⟨_,Nat.mod_lt _ mpos⟩).1
  change res q (cls q (a*b)) = res q (op q (cls q a) (cls q b))
  rw [ec,tab.2,ea,eb]
  exact Nat.mul_mod a b q
theorem cls_eq_iff {q n c : ℕ} (hm : Allowed q) (hn : n.Coprime q) (hc : c < size q) :
    cls q n = c ↔ Nat.mod n q = Nat.mod (res q c) q := by
  obtain ⟨h1,h2⟩ := cls_spec hm hn
  have qp : 0 < q := q_pos hm
  have reduced : Nat.mod (res q c) q = res q c := Nat.mod_eq_of_lt (Nat.mod_lt _ qp)
  rw [reduced]
  exact ⟨fun eqn => eqn ▸ h2.symm, fun eqn => ((tables hm).2 ⟨_,h1⟩ ⟨_,hc⟩).1 (h2.trans eqn)⟩
section Tuples
variable {α : Type*} [Fintype α] (val : α → ℕ)
def tprod {k : ℕ} (t : Fin k → α) : ℕ := ∏ i, val (t i)
theorem tprod_unit {q : ℕ} (hu : ∀ a, (val a).Coprime q) {k : ℕ} (t : Fin k → α) :
    (tprod val t).Coprime q := by
  unfold tprod
  exact Nat.Coprime.prod_left fun i _ => hu (t i)
theorem tprod_append {k₁ k₂ : ℕ} (u : Fin k₁ → α) (v : Fin k₂ → α) :
    tprod val (Fin.append u v) = tprod val u * tprod val v := by
  simp only [tprod, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
noncomputable def tpoly (q : ℕ) {k : ℕ} (I : (Fin k → α) → ℕ) (c : ℕ) : ℕ[X] :=
  ∑ t : Fin k → α, if cls q (tprod val t) = c then X ^ I t else 0
theorem poly_add {q : ℕ} (hm : Allowed q) (hu : ∀ a, (val a).Coprime q) {k₁ k₂ : ℕ}
    (I₁ : (Fin k₁ → α) → ℕ) (I₂ : (Fin k₂ → α) → ℕ) (I : (Fin (k₁ + k₂) → α) → ℕ)
    (hI : ∀ u v, I (Fin.append u v) = I₁ u + I₂ v) (c : ℕ) (hc : c < size q) :
    tpoly val q I c =
      ∑ d ∈ range (size q), tpoly val q I₁ d * tpoly val q I₂ (subClass q c d) := by
  unfold tpoly
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := α) k₁ k₂)
    (fun t : Fin (k₁ + k₂) → α => (if cls q (tprod val t) = c then X ^ I t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if cls q (tprod val (Fin.append u v)) = c then X ^ I (Fin.append u v) else 0) = _
  rw [tprod_append, hI, cls_mul hm (tprod_unit val hu u) (tprod_unit val hu v), pow_add]
  have hu' := (cls_spec hm (tprod_unit val hu u)).1
  have hv' := (cls_spec hm (tprod_unit val hu v)).1
  have key := op_iff hu' hv' hc
  rw [Finset.sum_eq_single (cls q (tprod val u))]
  · rw [ite_eq_left rfl]
    by_cases h : op q (cls q (tprod val u)) (cls q (tprod val v)) = c
    · rw [ite_eq_left h, ite_eq_left (key.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (key.mpr e)), mul_zero]
  · intro d _ hd
    rw [ite_eq_right (Ne.symm hd), zero_mul]
  · intro h
    exact (h (mem_range.mpr hu')).elim
theorem poly_coeff (q : ℕ) {k : ℕ} (I : (Fin k → α) → ℕ) (c i : ℕ) :
    (tpoly val q I c).coeff i =
      ∑ t : Fin k → α, if I t = i ∧ cls q (tprod val t) = c then 1 else 0 := by
  unfold tpoly
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : cls q (tprod val t) = c
  · rw [ite_eq_left h, coeff_X_pow]
    by_cases h2 : I t = i
    · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, h⟩]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]
  · rw [ite_eq_right h, coeff_zero, ite_eq_right (fun e => h e.2)]
theorem cls_tuple_iff {q : ℕ} (hm : Allowed q) (hu : ∀ a, (val a).Coprime q) {k : ℕ}
    (t : Fin k → α) {c : ℕ} (hc : c < size q) :
    cls q (tprod val t) = c ↔ Nat.mod (tprod val t) q = Nat.mod (res q c) q :=
  cls_eq_iff hm (tprod_unit val hu t) hc
end Tuples
end CutSound.GroupCyclic
end
section
namespace CutSound.Word
open Finset
def word (b n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i*b^i
theorem word_split (b l h : ℕ) (f : ℕ → ℕ) : word b (l+h) f =
    word b l f+b^l*word b h (fun j=> f (l+j)) := by
  simp only [word,Finset.sum_range_add,Finset.mul_sum,pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (hb : 0< b) (val : ∀ i< n,f i< b) :
    word b n f < b^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo:=ih (fun i h=> val i (by omega))
    have up:=Nat.mul_le_mul_right (b^n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word,Finset.sum_range_succ,pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b^n) b]
    omega
theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0< b) (val : ∀ i< n,f i< b) {i : ℕ} (hi : i< n) :
    Nat.mod (word b n f/b^i) b=f i := by
  let k:=n-(i+1)
  have eq : n=i+(1+k) := by dsimp [k]; omega
  have low:=word_bound b i f hb (fun j hj=> val j (by omega))
  have v:=val i hi
  have bp : 0 < b^i := Nat.pow_pos hb
  rw [eq,word_split,Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt low,zero_add,word_split]
  simp only [word,Finset.range_one,Finset.sum_singleton,Nat.add_zero,pow_zero,Nat.mul_one,pow_one]
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt v)
def lane (w i x : ℕ) := Nat.mod (x >>> (w*i)) (2^w)
theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i< n,f i < 2^w) {i : ℕ} (hi : i< n) :
    lane w i (word (2^w) n f) = f i := by
  rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi
def conv (n m : ℕ) (f g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ v ∈ antidiagonal k, (if v.1 < n then f v.1 else 0) * (if v.2 < m then g v.2 else 0)
theorem word_mul_eq_conv (b n m : ℕ) (f g : ℕ → ℕ) :
    word b n f * word b m g = word b (n + m) (conv n m f g) := by
  unfold word conv
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ x ∈ range n ×ˢ range m,
      (f x.1 * b ^ x.1) * (g x.2 * b ^ x.2) = (f x.1 * g x.2) * b ^ (x.1 + x.2) := by
    intro x _; rw [pow_add]; ring
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ x ∈ range n ×ˢ range m, x.1 + x.2 ∈ range (n + m) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hfib : ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
      f x.1 * g x.2 * b ^ (x.1 + x.2) =
      ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
      f x.1 * g x.2 * b ^ k :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [hfib, ← Finset.sum_mul]
  congr 1
  have hsub : (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k) ⊆ antidiagonal k := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
  have hite : ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k), f x.1 * g x.2 =
      ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
        (if x.1 < n then f x.1 else 0) * (if x.2 < m then g x.2 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    simp [hx.1.1, hx.1.2]
  rw [hite]
  apply Finset.sum_subset hsub
  intro x hx hnot
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
  have hk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < n
  · have h2 : ¬ x.2 < m := fun h2 => hnot ⟨⟨h1, h2⟩, hk⟩
    simp [h2]
  · simp [h1]
theorem coefficient_of_product {w n m i : ℕ} (f g : ℕ → ℕ)
    (hi : i < n+m) (fit : ∀ j < n+m, conv n m f g j < 2^w) :
    lane w i (word (2^w) n f * word (2^w) m g) = conv n m f g i := by
  rw [word_mul_eq_conv]
  exact lane_word w (n+m) _ fit hi
theorem conv_total (n m : ℕ) (f g : ℕ → ℕ) :
    ∑ k ∈ range (n+m), conv n m f g k = (∑ i ∈ range n, f i) * (∑ j ∈ range m, g j) := by
  have h := word_mul_eq_conv 1 n m f g
  simp only [word, one_pow, mul_one] at h
  exact h.symm
abbrev packed (w n : ℕ) (f : ℕ → ℕ) := word (2^w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) := ∀ i < n, f i < 2^w
def lowMask (k : ℕ) : ℕ := (1 <<< k) - 1
def ones (w n : ℕ) : ℕ := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)
def mask (w n k : ℕ) : ℕ := ones w n * lowMask k
theorem lowMask_eq (k : ℕ) : lowMask k = 2^k - 1 := by
  rw [lowMask, Nat.one_shiftLeft]
theorem and_lowMask (x k : ℕ) : x &&& lowMask k = Nat.mod x (2^k) := by
  rw [lowMask, Nat.one_shiftLeft]
  exact Nat.and_two_pow_sub_one_eq_mod _ _
theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i*a) := by
  simp only [packed,word,Finset.sum_mul,mul_right_comm (f _) _ a]
theorem scale_pack (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    a * packed w n f = packed w n (fun i => a*f i) := by
  rw [Nat.mul_comm,pack_scale]; simp only [Nat.mul_comm]
theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i+g i) := by
  simp [packed,word,add_mul,Finset.sum_add_distrib]
theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i-g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]
theorem pack_congr (w n : ℕ) {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : packed w n f = packed w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2^w-1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1)*(2^w-1)=(2^w)^j-1 := by
    induction j with
    | zero => simp [packed,word]
    | succ j ih =>
      change (∑ i ∈ range (j+1), 1*(2^w)^i)*(2^w-1) = _
      rw [sum_range_succ,Nat.add_mul,one_mul]
      change packed w j (fun _ => 1)*(2^w-1) + _ = _
      rw [ih,pow_succ,Nat.mul_sub,Nat.mul_one]
      have h : 0 < (2^w)^j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2^w)^j) (Nat.two_pow_pos w)
      omega
  rw [ones,Nat.one_shiftLeft,Nat.one_shiftLeft,pow_mul,← step,Nat.mul_div_cancel _ pos]
theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n*v=packed w n (fun _=>v) := by
  rw [ones_eq w n wp,pack_scale]; simp only [one_mul]
theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k=packed w n (fun _=>2^k-1) := by
  rw [mask,lowMask_eq,constant_eq _ _ _ wp]
theorem packed_lt (w n : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2^(w*n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit
private theorem bit_mod (x j i : ℕ) :
    (Nat.mod x (2^j)).testBit i = (decide (i<j) && x.testBit i) := Nat.testBit_mod_two_pow x j i
theorem word_testBit {w n i j : ℕ} (f : ℕ → ℕ) (hf : ∀ r < n, f r < 2 ^ w)
    (hi : i < n) (hj : j < w) :
    (word (2 ^ w) n f).testBit (w * i + j) = (f i).testBit j := by
  have h := congrArg (fun z : ℕ => z.testBit j) (lane_word w n f hf hi)
  simpa only [lane, bit_mod, Nat.testBit_shiftRight, hj, decide_true,
    Bool.true_and] using h
theorem high_bit {w n t : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) (ht : w * n ≤ t) :
    (word (2 ^ w) n f).testBit t = false := by
  have bound := word_bound (2 ^ w) n f (Nat.two_pow_pos _) hf
  rw [← pow_mul] at bound
  exact Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ht))
theorem word_eq_of_testBit {w n x : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w)
    (hlo : ∀ i < n, ∀ j < w, x.testBit (w * i + j) = (f i).testBit j)
    (hhi : ∀ t, w * n ≤ t → x.testBit t = false) :
    x = word (2 ^ w) n f := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < w * n
  · let i := t / w
    let j := Nat.mod t w
    have hi : i < n := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm])
    have hj : j < w := Nat.mod_lt _ hw
    have eq : w * i + j = t := Nat.div_add_mod t w
    rw [← eq, hlo i hi j hj, word_testBit f hf hi hj]
  · rw [hhi t (by omega), high_bit f hf (by omega)]
theorem word_and {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ w) (hg : ∀ i < n, g i < 2 ^ w) :
    word (2 ^ w) n f &&& word (2 ^ w) n g = word (2 ^ w) n (fun i => f i &&& g i) := by
  have hfg : ∀ i < n, (f i &&& g i) < 2 ^ w := fun i hi =>
    lt_of_le_of_lt Nat.and_le_left (hf i hi)
  apply word_eq_of_testBit hw _ hfg
  · intro i hi j hj
    rw [Nat.testBit_and, word_testBit f hf hi hj, word_testBit g hg hi hj, Nat.testBit_and]
  · intro t ht
    rw [Nat.testBit_and, high_bit f hf ht, Bool.false_and]
def total (f : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, f j
theorem word_mod (w n : ℕ) (f : ℕ → ℕ) :
    packed w n f ≡ total f n [MOD 2^w-1] := by
  have b : 2^w ≡ 1 [MOD 2^w-1] := by
    rcases Nat.eq_zero_or_pos (2^w-1) with h|h
    · rw [h]; exact Nat.modEq_zero_iff.mpr (by have := Nat.two_pow_pos w; omega)
    · exact (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr (dvd_refl _) |>.symm
  induction n with
  | zero => simp only [packed,word,total,Finset.range_zero,Finset.sum_empty]; rfl
  | succ n ih =>
    simp only [packed,word,total,sum_range_succ] at ih ⊢
    have e := (b.pow n).mul_left (f n)
    simpa only [one_pow,mul_one] using ih.add e
theorem word_and_sel {w n : ℕ} (hw : 0 < w) (f : ℕ → ℕ) (hf : Fits w n f) (p : ℕ → Bool) :
    packed w n f &&& packed w n (fun i => if p i then 2^w-1 else 0) =
      packed w n (fun i => if p i then f i else 0) := by
  have hm : Fits w n (fun i => if p i then 2^w-1 else 0) := by
    intro i _
    have := Nat.two_pow_pos w
    dsimp only
    split <;> omega
  rw [word_and hw f _ hf hm]
  apply pack_congr
  intro i hi
  by_cases h : p i
  · rw [if_pos h, if_pos h, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (hf i hi)
  · rw [if_neg h, if_neg h, Nat.and_zero]
theorem packed_extend (w n m : ℕ) (f : ℕ → ℕ) :
    packed w n f = packed w (n+m) (fun i => if i < n then f i else 0) := by
  simp only [packed]
  rw [word_split]
  have h0 : word (2^w) m (fun j => (fun i => if i < n then f i else 0) (n + j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have : ¬ (n + j < n) := by omega
    simp [this]
  rw [h0, Nat.mul_zero, Nat.add_zero]
  unfold word
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]
theorem packed_shift (w n s : ℕ) (f : ℕ → ℕ) :
    packed w n f * 2^(w*s) = packed w (s+n) (fun i => if s ≤ i then f (i-s) else 0) := by
  simp only [packed]
  rw [word_split]
  have h0 : word (2^w) s (fun i => if s ≤ i then f (i-s) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have : ¬ (s ≤ j) := by have := Finset.mem_range.mp hj; omega
    simp [this]
  rw [h0, Nat.zero_add, pow_mul, Nat.mul_comm (word (2^w) n f)]
  congr 1
  unfold word
  apply Finset.sum_congr rfl
  intro j _
  have h1 : s ≤ s + j := by omega
  simp [h1]
theorem packed_premul (w n s : ℕ) (f : ℕ → ℕ) :
    packed w n f * (2^(w*s) + 1) =
      packed w (s+n) (fun i => (if s ≤ i then f (i-s) else 0) + (if i < n then f i else 0)) := by
  rw [Nat.mul_add, Nat.mul_one, packed_shift, packed_extend w n s f, Nat.add_comm n s, pack_add]
def laneE (w i x : ℕ) : ℕ := (x >>> (w*i)) &&& lowMask w
def cut (w n s x : ℕ) : ℕ := (x >>> (w*s)) &&& lowMask (w*n)
theorem laneE_eq (w i x : ℕ) : laneE w i x = lane w i x := by
  rw [laneE, and_lowMask, lane]
theorem laneE_word (w n : ℕ) (f : ℕ → ℕ) (val : Fits w n f) {i : ℕ} (hi : i < n) :
    laneE w i (packed w n f) = f i := by
  rw [laneE_eq]
  exact lane_word w n f val hi
theorem split_word (w l h : ℕ) (f : ℕ → ℕ) (fit : Fits w l f) :
    Nat.mod (packed w (l+h) f) (2^(w*l)) = packed w l f ∧
      packed w (l+h) f >>> (w*l) = packed w h (fun j=>f (l+j)) := by
  have low := word_bound (2^w) l f (Nat.two_pow_pos w) fit
  have pos : 0<(2^w)^l := Nat.pow_pos (Nat.two_pow_pos w)
  refine ⟨?_, ?_⟩
  · simp only [packed]
    rw [word_split, pow_mul]
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt low)
  · simp only [packed]
    rw [word_split, Nat.shiftRight_eq_div_pow, pow_mul, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt low, Nat.zero_add]
theorem cut_eq {w n s len : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) (hi : s+len ≤ n) :
    cut w len s (packed w n f) = packed w len (fun i => f (s+i)) := by
  have h₁ := (split_word w s (n-s) f (fun i h => fit i (by omega))).2
  have h₂ := (split_word w len (n-s-len) (fun i => f (s+i))
    (fun i h => fit (s+i) (by omega))).1
  rw [show s+(n-s)=n by omega] at h₁
  rw [show len+(n-s-len)=n-s by omega] at h₂
  rw [cut,h₁,and_lowMask,h₂]
theorem first_lane {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) (pos : 0<n) :
    Nat.mod (packed w n f) (2^w) = f 0 := by
  have h := (split_word w 1 (n-1) f (fun i hi => fit i (by omega))).1
  rw [show 1+(n-1)=n by omega, Nat.mul_one] at h
  rw [h]
  simp [packed, word]
def strict {α : Type} (x : ℕ) (next : ℕ → α) : α := if x = 0 then next 0 else next x
theorem strict_eq {α : Type} (x : ℕ) (next : ℕ → α) : strict x next = next x := by
  unfold strict
  split
  · subst x; rfl
  · rfl
def laneSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | d+1, x => strict ((x &&& lowMask (w * (1 <<< d))) + (x >>> (w * (1 <<< d)))) fun y =>
      laneSum w d y
theorem laneSum_eq (w d : ℕ) (f : ℕ → ℕ) (small : total f (2^d) < 2^w) :
    laneSum w d (packed w (2^d) f) = total f (2^d) := by
  induction d generalizing f with
  | zero => simp [laneSum, packed, word, total]
  | succ d ih =>
    have hd : 2^(d+1) = 2^d + 2^d := by rw [pow_succ, Nat.mul_two]
    rw [hd] at small ⊢
    have each : ∀ i < 2^d + 2^d, f i ≤ total f (2^d + 2^d) := by
      intro i hi
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr hi)
    have fit : Fits w (2^d) f := fun i hi => lt_of_le_of_lt (each i (by omega)) small
    have hs := split_word w (2^d) (2^d) f fit
    have tnew : total (fun i => f i + f (2^d + i)) (2^d) = total f (2^d + 2^d) := by
      simp only [total]
      rw [Finset.sum_range_add, Finset.sum_add_distrib]
    simp only [laneSum, strict_eq, Nat.one_shiftLeft, and_lowMask]
    rw [hs.1, hs.2, pack_add, ih (fun i => f i + f (2^d + i)) (by rw [tnew]; exact small)]
    exact tnew
def packTree (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d+1, base => packTree w f d base + (packTree w f d (base + (1 <<< d)) <<< (w * (1 <<< d)))
theorem packTree_eq (w : ℕ) (f : ℕ → ℕ) (d base : ℕ) :
    packTree w f d base = packed w (2^d) (fun i => f (base + i)) := by
  induction d generalizing base with
  | zero => simp [packTree, packed, word]
  | succ d ih =>
    have hd : 2^(d+1) = 2^d + 2^d := by rw [pow_succ, Nat.mul_two]
    have hh : packed w (2^d) (fun i => f (base + 2^d + i)) =
        word (2^w) (2^d) (fun j => (fun i => f (base + i)) (2^d + j)) := by
      simp only [packed, Nat.add_assoc]
    simp only [packTree]
    rw [ih base, ih (base + (1 <<< d)), Nat.one_shiftLeft, Nat.shiftLeft_eq, hh, hd]
    simp only [packed]
    rw [word_split, pow_mul, Nat.mul_comm ((2^w)^(2^d))]
end CutSound.Word
end
section
namespace CutSound.Signed
open Finset CutSound.Word
def gword {R : Type*} [CommSemiring R] (b : R) (n : ℕ) (f : ℕ → R) : R := ∑ i ∈ range n, f i * b^i
def gconv {R : Type*} [CommSemiring R] (n m : ℕ) (f g : ℕ → R) (k : ℕ) : R :=
  ∑ v ∈ antidiagonal k, (if v.1 < n then f v.1 else 0) * (if v.2 < m then g v.2 else 0)
theorem gword_mul {R : Type*} [CommSemiring R] (b : R) (n m : ℕ) (f g : ℕ → R) :
    gword b n f * gword b m g = gword b (n + m) (gconv n m f g) := by
  unfold gword gconv
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hterm : ∀ x ∈ range n ×ˢ range m,
      (f x.1 * b ^ x.1) * (g x.2 * b ^ x.2) = (f x.1 * g x.2) * b ^ (x.1 + x.2) := by
    intro x _; rw [pow_add]; ring
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ x ∈ range n ×ˢ range m, x.1 + x.2 ∈ range (n + m) := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  have hfib : ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
      f x.1 * g x.2 * b ^ (x.1 + x.2) =
      ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
      f x.1 * g x.2 * b ^ k :=
    Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])
  rw [hfib, ← Finset.sum_mul]
  congr 1
  have hsub : (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k) ⊆ antidiagonal k := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hx.2
  have hite : ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k), f x.1 * g x.2 =
      ∑ x ∈ (range n ×ˢ range m).filter (fun x => x.1 + x.2 = k),
        (if x.1 < n then f x.1 else 0) * (if x.2 < m then g x.2 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    simp [hx.1.1, hx.1.2]
  rw [hite]
  apply Finset.sum_subset hsub
  intro x hx hnot
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnot
  have hk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : x.1 < n
  · have h2 : ¬ x.2 < m := fun h2 => hnot ⟨⟨h1, h2⟩, hk⟩
    simp [h2]
  · simp [h1]
theorem word_cast (w n : ℕ) (f : ℕ → ℕ) :
    ((packed w n f : ℕ) : ℤ) = gword ((2:ℤ)^w) n (fun i => (f i : ℤ)) := by
  simp [packed, word, gword]
def biased (w : ℕ) (v : ℕ → ℤ) (i : ℕ) : ℕ := (v i + 2^(w-1)).toNat
theorem biased_cast (w : ℕ) (v : ℕ → ℤ) (i : ℕ) (h : -(2:ℤ)^(w-1) ≤ v i) :
    ((biased w v i : ℕ) : ℤ) = v i + 2^(w-1) := by
  unfold biased
  exact Int.toNat_of_nonneg (by linarith)
theorem biased_lt (w : ℕ) (hw : 0 < w) (v : ℕ → ℤ) (i : ℕ)
    (h1 : -(2:ℤ)^(w-1) ≤ v i) (h2 : v i < 2^(w-1)) : biased w v i < 2^w := by
  have hc := biased_cast w v i h1
  have e : (2:ℤ)^w = 2^(w-1) + 2^(w-1) := by
    have hw' : w = (w-1) + 1 := by omega
    conv_lhs => rw [hw', pow_succ]
    ring
  have h3 : ((biased w v i : ℕ) : ℤ) < ((2^w : ℕ) : ℤ) := by
    rw [hc]
    push_cast
    linarith
  exact_mod_cast h3
theorem ones_cast (w n : ℕ) (hw : 0 < w) :
    ((ones w n * 2^(w-1) : ℕ) : ℤ) = gword ((2:ℤ)^w) n (fun _ => (2:ℤ)^(w-1)) := by
  rw [constant_eq w n _ hw]
  simp [packed, word, gword]
theorem ones_le (w n : ℕ) (hw : 0 < w) : ones w n * 2^(w-1) ≤ 2^(w*n) := by
  rw [constant_eq w n _ hw]
  apply le_of_lt
  apply packed_lt
  intro i _
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)
theorem packed_biased (w n : ℕ) (v : ℕ → ℤ) (hv : ∀ i < n, -(2:ℤ)^(w-1) ≤ v i) :
    ((packed w n (biased w v) : ℕ) : ℤ) =
      gword ((2:ℤ)^w) n v + gword ((2:ℤ)^w) n (fun _ => (2:ℤ)^(w-1)) := by
  rw [word_cast]
  unfold gword
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [biased_cast w v i (hv i (Finset.mem_range.mp hi))]
  ring
theorem decode_twos (w n : ℕ) (hw : 0 < w) (v : ℕ → ℤ)
    (hv : ∀ i < n, -(2:ℤ)^(w-1) ≤ v i ∧ v i < 2^(w-1)) (Y : ℕ)
    (hY : (Y : ℤ) ≡ gword ((2:ℤ)^w) n v [ZMOD (2:ℤ)^(w*n)]) :
    Nat.mod (Y + ones w n * 2^(w-1)) (2^(w*n)) = packed w n (biased w v) := by
  have hfit : Fits w n (biased w v) := fun i hi => biased_lt w hw v i (hv i hi).1 (hv i hi).2
  have hlt : packed w n (biased w v) < 2^(w*n) := packed_lt w n (biased w v) hfit
  have hP := packed_biased w n v (fun i hi => (hv i hi).1)
  have hm : ((2^(w*n) : ℕ) : ℤ) = (2:ℤ)^(w*n) := by push_cast; ring
  have hcong : ((Y + ones w n * 2^(w-1) : ℕ) : ℤ) ≡ ((packed w n (biased w v) : ℕ) : ℤ)
      [ZMOD (2:ℤ)^(w*n)] := by
    rw [hP, Nat.cast_add, ones_cast w n hw]
    exact hY.add_right _
  have e1 : (((Nat.mod (Y + ones w n * 2^(w-1)) (2^(w*n))) : ℕ) : ℤ) =
      Int.emod ((Y + ones w n * 2^(w-1) : ℕ) : ℤ) ((2^(w*n) : ℕ) : ℤ) := Int.natCast_mod _ _
  rw [hm] at e1
  have e2 : Int.emod ((Y + ones w n * 2^(w-1) : ℕ) : ℤ) ((2:ℤ)^(w*n)) =
      Int.emod ((packed w n (biased w v) : ℕ) : ℤ) ((2:ℤ)^(w*n)) := hcong
  have h1 : (((Nat.mod (Y + ones w n * 2^(w-1)) (2^(w*n))) : ℕ) : ℤ) =
      ((packed w n (biased w v) : ℕ) : ℤ) := by
    rw [e1, e2]
    apply Int.emod_eq_of_lt
    · positivity
    · rw [← hm]; exact_mod_cast hlt
  exact_mod_cast h1
theorem decode_lane (w n : ℕ) (hw : 0 < w) (v : ℕ → ℤ)
    (hv : ∀ i < n, -(2:ℤ)^(w-1) ≤ v i ∧ v i < 2^(w-1)) (Y : ℕ)
    (hY : (Y : ℤ) ≡ gword ((2:ℤ)^w) n v [ZMOD (2:ℤ)^(w*n)]) {i : ℕ} (hi : i < n) :
    ((laneE w i (Nat.mod (Y + ones w n * 2^(w-1)) (2^(w*n))) : ℕ) : ℤ) - 2^(w-1) = v i := by
  have hfit : Fits w n (biased w v) := fun j hj => biased_lt w hw v j (hv j hj).1 (hv j hj).2
  rw [decode_twos w n hw v hv Y hY, laneE_word w n _ hfit hi, biased_cast w v i (hv i hi).1]
  ring
theorem encode_twos (w n : ℕ) (hw : 0 < w) (v : ℕ → ℤ) (hv : ∀ i < n, -(2:ℤ)^(w-1) ≤ v i) :
    (((packed w n (biased w v) + (2^(w*n) - ones w n * 2^(w-1)) : ℕ)) : ℤ) ≡
      gword ((2:ℤ)^w) n v [ZMOD (2:ℤ)^(w*n)] := by
  rw [Nat.cast_add, Nat.cast_sub (ones_le w n hw), packed_biased w n v hv, ones_cast w n hw]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-1, ?_⟩
  push_cast
  ring
theorem signed_product (w n m : ℕ) (hw : 0 < w) (v u : ℕ → ℤ) (A B : ℕ)
    (hA : (A : ℤ) ≡ gword ((2:ℤ)^w) n v [ZMOD (2:ℤ)^(w*(n+m))])
    (hB : (B : ℤ) ≡ gword ((2:ℤ)^w) m u [ZMOD (2:ℤ)^(w*(n+m))])
    (hc : ∀ k < n+m, -(2:ℤ)^(w-1) ≤ gconv n m v u k ∧ gconv n m v u k < 2^(w-1)) :
    Nat.mod (A * B + ones w (n+m) * 2^(w-1)) (2^(w*(n+m))) =
      packed w (n+m) (biased w (gconv n m v u)) := by
  apply decode_twos w (n+m) hw _ hc (A*B)
  push_cast
  rw [← gword_mul]
  exact hA.mul hB
theorem us_split (a b : ℤ) : ((a + b) + (a - b)) / 2 = a ∧ ((a + b) - (a - b)) / 2 = b := by
  constructor <;> omega
end CutSound.Signed
end
section
namespace CutSound.Carry
open Finset CutSound.Word
theorem nmod_add_mul (a b n : ℕ) : Nat.mod (a + b * n) b = Nat.mod a b := Nat.add_mul_mod_self_left a b n
theorem nmod_of_lt {a b : ℕ} (h : a < b) : Nat.mod a b = a := Nat.mod_eq_of_lt h
theorem nmod_add_div (a b : ℕ) : Nat.mod a b + b * (a / b) = a := Nat.mod_add_div a b
theorem nmod_lt (a : ℕ) {b : ℕ} (h : 0 < b) : Nat.mod a b < b := Nat.mod_lt a h
def dsum (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n+1, x => Nat.mod x b + dsum b n (x / b)
theorem dsum_succ (b n x : ℕ) : dsum b (n+1) x = Nat.mod x b + dsum b n (x / b) := rfl
theorem word_succ (b n : ℕ) (c : ℕ → ℕ) :
    word b (n+1) c = c 0 + b * word b n (fun j => c (j+1)) := by
  simp only [word]
  rw [Finset.sum_range_succ', Finset.mul_sum, Nat.add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
theorem total_succ (n : ℕ) (c : ℕ → ℕ) : total c (n+1) = c 0 + total (fun j => c (j+1)) n := by
  simp only [total]
  rw [Finset.sum_range_succ', Nat.add_comm]
theorem mod_add_div_le (y b : ℕ) (hb : 0 < b) : Nat.mod y b + y / b ≤ y := by
  have e := nmod_add_div y b
  have h : y / b ≤ b * (y / b) := Nat.le_mul_of_pos_left (y / b) hb
  omega
theorem lt_of_mod_add_div (y b : ℕ) (hb : 2 ≤ b) (h : y ≤ Nat.mod y b + y / b) : y < b := by
  have e := nmod_add_div y b
  have hq : y / b = 0 := by
    by_contra hne
    have h1 : 2 * (y / b) ≤ b * (y / b) := Nat.mul_le_mul_right _ hb
    omega
  have hr := nmod_lt y (show 0 < b by omega)
  rw [hq] at e
  omega
theorem dsum_le (b : ℕ) (hb : 0 < b) :
    ∀ (n e : ℕ) (c : ℕ → ℕ), dsum b n (e + word b n c) ≤ e + total c n := by
  intro n
  induction n with
  | zero => intro e c; simp [dsum, word, total]
  | succ n ih =>
    intro e c
    rw [word_succ, total_succ, dsum_succ]
    have key : e + (c 0 + b * word b n (fun j => c (j+1))) =
        (e + c 0) + b * word b n (fun j => c (j+1)) := by ring
    rw [key, nmod_add_mul, Nat.add_mul_div_left _ _ hb]
    have h1 := ih ((e + c 0) / b) (fun j => c (j+1))
    have h2 := mod_add_div_le (e + c 0) b hb
    omega
theorem dsum_word (b : ℕ) (hb : 0 < b) :
    ∀ (n : ℕ) (c : ℕ → ℕ), (∀ i < n, c i < b) → dsum b n (word b n c) = total c n := by
  intro n
  induction n with
  | zero => intro c _; simp [dsum, word, total]
  | succ n ih =>
    intro c hc
    have h0 : c 0 < b := hc 0 (Nat.succ_pos n)
    rw [word_succ, total_succ, dsum_succ, nmod_add_mul, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt h0, Nat.zero_add, nmod_of_lt h0,
      ih (fun j => c (j+1)) (fun i hi => hc (i+1) (by omega))]
theorem dsum_tight (b : ℕ) (hb : 2 ≤ b) :
    ∀ (n e : ℕ) (c : ℕ → ℕ), dsum b n (e + word b n c) = e + total c n →
      ∀ i < n, c i + (if i = 0 then e else 0) < b := by
  intro n
  induction n with
  | zero => intro e c _ i hi; omega
  | succ n ih =>
    intro e c heq
    have hb0 : 0 < b := by omega
    rw [word_succ, total_succ, dsum_succ] at heq
    have key : e + (c 0 + b * word b n (fun j => c (j+1))) =
        (e + c 0) + b * word b n (fun j => c (j+1)) := by ring
    rw [key, nmod_add_mul, Nat.add_mul_div_left _ _ hb0] at heq
    have h1 := dsum_le b hb0 n ((e + c 0) / b) (fun j => c (j+1))
    have h2 := mod_add_div_le (e + c 0) b hb0
    have hy : e + c 0 < b := lt_of_mod_add_div (e + c 0) b hb (by omega)
    have hq : (e + c 0) / b = 0 := Nat.div_eq_of_lt hy
    rw [hq, nmod_of_lt hy] at heq
    have heq' : dsum b n (0 + word b n (fun j => c (j+1))) = 0 + total (fun j => c (j+1)) n := by
      omega
    have hrest := ih 0 (fun j => c (j+1)) heq'
    intro i hi
    rcases i with _ | j
    · simp
      omega
    · have := hrest j (by omega)
      simp at this ⊢
      omega
theorem product_exact {w n m : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (ok : dsum (2^w) (n+m) (packed w n f * packed w m g) = total f n * total g m) :
    ∀ k < n+m, lane w k (packed w n f * packed w m g) = conv n m f g k := by
  have hb : 2 ≤ 2^w := by
    have := Nat.one_lt_two_pow_iff.mpr hw.ne'
    omega
  have hprod : packed w n f * packed w m g = packed w (n+m) (conv n m f g) := word_mul_eq_conv _ n m f g
  have htot : total (conv n m f g) (n+m) = total f n * total g m := conv_total n m f g
  rw [hprod] at ok ⊢
  rw [← htot] at ok
  have ok0 : dsum (2^w) (n+m) (0 + packed w (n+m) (conv n m f g)) = 0 + total (conv n m f g) (n+m) := by
    rw [Nat.zero_add, Nat.zero_add]; exact ok
  have fit := dsum_tight (2^w) hb (n+m) 0 (conv n m f g) ok0
  have fit' : Fits w (n+m) (conv n m f g) := by
    intro i hi
    have := fit i hi
    split at this <;> omega
  intro k hk
  exact lane_word w (n+m) _ fit' hk
theorem conv_le (n m N : ℕ) (f g : ℕ → ℕ) (M : ℕ) (hg : ∀ j < N, g j ≤ M) {k : ℕ} (hk : k < N) :
    conv n m f g k ≤ total f N * M := by
  unfold conv total
  calc ∑ v ∈ Finset.antidiagonal k, (if v.1 < n then f v.1 else 0) * (if v.2 < m then g v.2 else 0)
      ≤ ∑ v ∈ Finset.antidiagonal k, f v.1 * M := by
        apply Finset.sum_le_sum
        intro v hv
        have hv' : v.1 + v.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
        apply Nat.mul_le_mul
        · split <;> omega
        · split
          · exact hg v.2 (by omega)
          · exact Nat.zero_le _
    _ = (∑ i ∈ range (k+1), f i) * M := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    _ ≤ (∑ i ∈ range N, f i) * M := by
        apply Nat.mul_le_mul_right
        apply Finset.sum_le_sum_of_subset
        intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
theorem dsum_eq_lanes (w : ℕ) : ∀ (n x : ℕ),
    dsum (2^w) n x = total (fun i => lane w i x) n + x / 2^(w*n) := by
  intro n
  induction n with
  | zero => intro x; simp [dsum, total]
  | succ n ih =>
    intro x
    rw [dsum_succ, ih, total_succ, Nat.div_div_eq_div_mul, ← pow_add]
    have hl0 : lane w 0 x = Nat.mod x (2^w) := by simp [lane]
    have hls : (fun j => lane w j (x / 2^w)) = (fun j => lane w (j+1) x) := by
      funext j
      have hj : w + w * j = w * (j + 1) := by ring
      simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, hj]
    rw [hl0, hls]
    have he : w * (n+1) = w + w * n := by ring
    rw [he]
    ring
end CutSound.Carry
end
section
namespace CutSound.HistCount
open Finset
def cntI (A : ℕ → Prop) [DecidablePred A] (a b : ℕ) : ℕ := ((Finset.Ico a b).filter A).card
theorem cntI_add (A : ℕ → Prop) [DecidablePred A] {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cntI A a c = cntI A a b + cntI A b c := by
  unfold cntI
  have hd : Disjoint ((Ico a b).filter A) ((Ico b c).filter A) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)
  have h2 := Finset.card_union_add_card_inter ((Ico a b).filter A) ((Ico b c).filter A)
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, Nat.add_zero] at h2
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, h2]
theorem cntI_self (A : ℕ → Prop) [DecidablePred A] (a : ℕ) : cntI A a a = 0 := by
  simp [cntI]
theorem cntI_le_len (A : ℕ → Prop) [DecidablePred A] (a b : ℕ) : cntI A a b ≤ b - a := by
  unfold cntI
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem bin_count (A : ℕ → Prop) [DecidablePred A] {b0 E0 b1 E1 : ℕ}
    (h0 : b0 ≤ E0) (hE : E0 ≤ E1) (hb : b0 ≤ b1) (h1 : b1 ≤ E1) :
    cntI A E0 E1 = (cntI A b0 b1 + cntI A b1 E1) - cntI A b0 E0 := by
  have e1 := cntI_add A hb h1
  have e2 := cntI_add A h0 hE
  omega
theorem bin_count_le (A : ℕ → Prop) [DecidablePred A] {b0 E0 b1 E1 : ℕ}
    (h0 : b0 ≤ E0) (hE : E0 ≤ E1) (hb : b0 ≤ b1) (h1 : b1 ≤ E1) :
    cntI A b0 E0 ≤ cntI A b0 b1 + cntI A b1 E1 := by
  have e1 := cntI_add A hb h1
  have e2 := cntI_add A h0 hE
  omega
end CutSound.HistCount
end
section
namespace Pilot.LinTTestA
open Pilot Pilot.LinT
def orth15 : orthK t15 = true := by decide +kernel
def orth21 : orthK t21 = true := by decide +kernel
def orth25 : orthK t25 = true := by decide +kernel
def orth27 : orthK t27 = true := by decide +kernel
def orth33 : orthK t33 = true := by decide +kernel
def orth35 : orthK t35 = true := by decide +kernel
end Pilot.LinTTestA
namespace Pilot.LinTTestB
open Pilot Pilot.LinT
def orth39 : orthK t39 = true := by decide +kernel
def orth45 : orthK t45 = true := by decide +kernel
def orth49 : orthK t49 = true := by decide +kernel
def orth51 : orthK t51 = true := by decide +kernel
def orth55 : orthK t55 = true := by decide +kernel
def orth57 : orthK t57 = true := by decide +kernel
end Pilot.LinTTestB
namespace Pilot.LinTTestC
open Pilot Pilot.LinT
def orth63 : orthK t63 = true := by decide +kernel
def orth65 : orthK t65 = true := by decide +kernel
def orth69 : orthK t69 = true := by decide +kernel
def orth75 : orthK t75 = true := by decide +kernel
def orth77 : orthK t77 = true := by decide +kernel
def orth81 : orthK t81 = true := by decide +kernel
end Pilot.LinTTestC
namespace Pilot.LinTTestD
open Pilot Pilot.LinT
def orth85 : orthK t85 = true := by decide +kernel
def orth87 : orthK t87 = true := by decide +kernel
def orth91 : orthK t91 = true := by decide +kernel
def orth93 : orthK t93 = true := by decide +kernel
def orth95 : orthK t95 = true := by decide +kernel
def orth99 : orthK t99 = true := by decide +kernel
end Pilot.LinTTestD
end
