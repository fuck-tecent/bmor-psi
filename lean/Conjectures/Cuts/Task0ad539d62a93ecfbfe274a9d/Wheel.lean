import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Mathlib

-- Rough Linnik identities and tuple bounds adapted from lzauony and
-- Conjectures.Cuts.Taskce118ba595c8acdefcfb4802.
noncomputable section
namespace PrimePowerAP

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

def wheel : ℕ := 95838833011071150

theorem modulus_dvd_wheel {q : ℕ} (hm : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49) : q ∣ wheel := by
  rcases hm with rfl | rfl | rfl | rfl <;> decide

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

/-- the number of short terms used for x below 43^8 -/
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
  have h := Conjectures.Goldbach.FiniteFixedNonunitMangoldt wheel x (by decide) h1
  rw [wheel_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg],by linarith only [split,sup,h]⟩

end

end WheelCertificate

end PrimePowerAP
end
