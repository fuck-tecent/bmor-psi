import Mathlib

theorem O08DWheelCertificate.nonunit_bound :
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

section
-- Adapted from lzauony, verified module Taskc76ab08e32ccf356d2990596.
noncomputable section
namespace O08DLogSplit
open Finset
abbrev AF := ArithmeticFunction ℝ
noncomputable section

def D (f : AF) : AF := f.pmul ArithmeticFunction.log

theorem deriv_sub (f g : AF) : D (f-g) = D f - D g := by
  ext n
  simp [D,ArithmeticFunction.pmul_apply,sub_mul]

theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n=1 <;> simp [D,ArithmeticFunction.pmul_apply,hn]

theorem deriv_mul (f g : AF) : D (f*g) = D f*g + f*D g := by
  ext n
  simp only [D,ArithmeticFunction.pmul_apply,add_apply,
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
  · rw [ite_eq_left hn]
    apply sum_congr rfl
    rintro ⟨a,b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a*b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [ite_eq_left ha,ite_eq_left hb]
  · rw [ite_eq_right hn]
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
end O08DLogSplit
end

noncomputable section
namespace O08DLogShort
open O08DLogSplit Finset
open scoped ArithmeticFunction.zeta
noncomputable section

def wheel : ℕ := 223092870
def atoms (B : ℕ) : AF := shortFactors (rough wheel ζ) B - 1

theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 29 := by
  have small : ∀ k : Fin 29, k.val.Coprime wheel → k.val = 1 := by decide +kernel
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel then (ζ : AF) n else 0) else 0) - (1:AF) n = 0
  by_cases hc : n.Coprime wheel
  · have eq : n=1 := small ⟨n,hn⟩ hc
    simp [eq, hB,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h]

private theorem above_pow {A : AF} (ha : above A 29) (k : ℕ) :
    above (A^k) (29^k) := by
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
    | succ j ih => rw [succ_nsmul, add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A^(k+1)) n * Real.log n = ((k+1:ℕ):ℝ) * (D A * A^k) n at h
  push_cast at h
  field_simp
  linarith only [h]

theorem short_expansion (B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough wheel ζ) B * V = 1) (n : ℕ) (hn : n < 29^8) :
    (D (shortFactors (rough wheel ζ) B) * V) n =
      ∑ k ∈ range 7, (-1:ℝ)^k / ((k:ℝ)+1) * Real.log n * (atoms B^(k+1)) n := by
  let A := atoms B
  let G : AF := 1-A+A^2-A^3+A^4-A^5+A^6
  have ha : above A 29 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel ζ) B) := by
    dsimp [A,atoms]; rw [deriv_sub,deriv_one,sub_zero]
  have hAV : (1 + A)*V = 1 := by simpa [A,atoms] using hV
  have hpoly : G*(1+A) = 1 + A^7 := by dsimp [G]; ring
  have diff : D A * V - D A * G = -(D A * A^7 * V) := by
    calc
      _ = D A * V - D A * G * ((1+A)*V) := by rw [hAV,mul_one]
      _ = D A * (1-G*(1+A))*V := by ring
      _ = _ := by rw [hpoly]; ring
  have hz : above (D A * A^7 * V) (29^8) := by
    simpa only [Nat.mul_one, show 29*29^7 = (29:ℕ)^8 by decide] using
      above_mul (above_mul (above_D ha) (above_pow ha 7)) (above_one V)
  have hz' := hz n (by omega)
  have point := congrArg (fun f : AF => f n) diff
  change (D A * V) n - (D A * G) n = -((D A * A^7 * V) n) at point
  rw [hz',neg_zero,sub_eq_zero] at point
  rw [← hD,point]
  calc
    _ = ∑ k ∈ range 7, (-1:ℝ)^k * (D A * A^k) n := by
      simp only [G, mul_add, mul_sub, mul_one, add_apply,
        sub_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        pow_zero, one_mul]
      ring_nf
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coefficient]
      dsimp [A]
      ring

end
end O08DLogShort
end

namespace O08DWheelCertificate
open O08DLogSplit O08DLogShort Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

def short (B n : ℕ) : ℝ :=
  ∑ k ∈ range 7, (-1:ℝ)^k / ((k:ℝ)+1) * Real.log n * (atoms B^(k+1)) n

def long (B : ℕ) : AF := D (rough wheel μ * largeFactors (rough wheel ζ) B)

def mass (B q a x : ℕ) :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), (short B n + long B n)

theorem mass_eq (B q a x : ℕ) (hB : 1 ≤ B) (ht : x < (B+1)*(B+1)) (hx : x < 29^8) :
    mass B q a x = ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q),
      if n.Coprime wheel then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V,hV,hs⟩ := rough_vonMangoldt_split wheel B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion B hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm

theorem wheel_prime_factors : wheel.primeFactors.card = 9 := by decide +kernel

theorem full_mass_bounds (B q a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B+1)*(B+1)) (hx : x < 29^8) :
    let ψ := ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n
    mass B q a x ≤ ψ ∧ ψ ≤ mass B q a x + 9 * Real.log x := by
  intro ψ
  let F := (range (x+1)).filter (fun n => n % q = a % q)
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
  have h := O08DWheelCertificate.nonunit_bound wheel x (by decide) h1
  rw [wheel_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split,nonneg],by linarith only [split,sup,h]⟩

end
end O08DWheelCertificate
end


section
-- Product tuple and polynomial identities adapted from lzauony, Taskc76ab08e32ccf356d2990596.
noncomputable section
namespace O08DAtomTuples
open Finset O08DLogSplit O08DLogShort
open scoped ArithmeticFunction.zeta
noncomputable section

abbrev Atom (B : ℕ) := {a : Fin (B+1) // 1 < a.val ∧ a.val.Coprime wheel}
def value {B : ℕ} (a : Atom B) : ℕ := a.val.val
theorem value_pos {B : ℕ} (a : Atom B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
abbrev Tuple (B k : ℕ) := Fin k → Atom B
def product {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, value (t i)
def index {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (value (t i))

def point (m : ℕ+) : AF :=
  ⟨fun n ↦ if (m:ℕ)=n then 1 else 0, by simp⟩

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
  · rw [ite_eq_right h]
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
  | insert i S hi ih => simp [hi,ih]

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
    · simp [a,value,hn.2.1,hn.2.2,ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply,show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb
      apply ite_eq_right
      intro he
      exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n=0
      · simp [h0]
      by_cases h1 : n=1
      · simp [h1,hB,ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all
      omega
    · intro a _
      apply ite_eq_right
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
    (∑ n ∈ (Finset.range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (atoms B^k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ product t % q=c % q then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

end
end O08DAtomTuples
end

noncomputable section
namespace O08DBinTransfer
open Finset O08DAtomTuples
open scoped Polynomial
noncomputable section

abbrev Lanes (q : ℕ) := MonoidAlgebra ℕ (ZMod q)

def binPoly (q B : ℕ) (bin : ℕ → ℕ) : (Lanes q)[X] :=
  ∑ a : Atom B, Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) *
    Polynomial.X ^ bin (value a)

def count (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  (((binPoly q B bin ^ k).coeff i).coeff) c

theorem count_tuples (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q B bin k c i = ∑ t : Tuple B k,
      if index bin t=i ∧ product t % q = c % q then 1 else 0 := by
  classical
  unfold count binPoly
  have expand := Fintype.sum_pow (fun a : Atom B ↦
    (Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) * Polynomial.X ^ bin (value a)
      : (Lanes q)[X])) k
  rw [expand, Polynomial.finsetSum_coeff, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Polynomial.coeff_C_mul_X_pow, ← map_prod]
  have heq : (∏ j, (value (t j) : ZMod q)) = (product t : ZMod q) := by
    simp [product]
  rw [heq]
  by_cases hi : i=index bin t
  · simp only [show i = ∑ j, bin (value (t j)) from hi, index, true_and]
    simp [MonoidAlgebra.of_apply, Finsupp.single_apply, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq,eq_comm]
  · have hn : i ≠ ∑ j, bin (value (t j)) := hi
    simp [hn, Ne.symm hn, index]

theorem weighted_counts (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count q B bin k c i : ℝ) =
      ∑ t : Tuple B k,
        if index bin t ∈ S ∧ product t % q=c % q then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hc : product t % q = c % q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]


end
end O08DBinTransfer
end
end
section
-- General form of the periodic wheel-count argument of haor, Taskd62a771143b1a1050296f08b.
namespace O08DDensity
open Finset

noncomputable def points (q w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)

noncomputable def count (q w a : ℕ) (t : ℝ) := (points q w a t).card

private theorem mem_points {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ n % q = a := by
  simp only [points,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto

private theorem split {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : (p*b) % q = a) {t : ℝ} (ht : 0 ≤ t) :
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
    have e : (p*m) % q = a ↔ m % q = b := by
      have h : (p*m ≡ p*b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change (p*m) % q = (p*b) % q ↔ m % q = b % q at h
      simpa only [hab,Nat.mod_eq_of_lt hb] using h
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
  ∃ b : Fin q, b.val.Coprime q ∧ (p*b.val) % q = a.val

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

private def hit (q P a n : ℕ) : ℕ := if n % q = a ∧ n.Coprime P then 1 else 0
private def before (q P a n : ℕ) := ∑ i ∈ range n, hit q P a i

private theorem periodic (q P a n : ℕ) (hd : q ∣ P) :
    before q P a (P+n) = before q P a P + before q P a n := by
  have eq (j : ℕ) : hit q P a (P+j) = hit q P a j := by
    have e : (P+j) % q = j % q := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]
    have c : (P+j).Coprime P ↔ j.Coprime P := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm P j,Nat.gcd_add_self_left]
    simp only [hit,e,c]
  simp only [before,sum_range_add,eq]

private theorem cycles (q P a k r : ℕ) (hd : q ∣ P) :
    before q P a (k*P+r) = k*before q P a P + before q P a r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k+1)*P+r = P+(k*P+r) by ring,periodic q P a _ hd,ih]; ring

private theorem count_eq (q P a : ℕ) (hP : 1 < P) (t : ℝ) :
    count q P a t = before q P a (⌊t⌋₊+1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ n % q = a) =
      (range (⌊t⌋₊+1)).filter (fun n => n % q = a ∧ n.Coprime P) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_,h⟩,c,r⟩; exact ⟨by omega,r,c⟩
      · rintro ⟨h,r,c⟩; exact ⟨⟨by omega,by omega⟩,c,r⟩
  simp only [count,points,eq,card_filter,before,hit]

private def bounds (P T E n v : ℕ) : Prop := P*v ≤ T*n+E ∧ T*(n+1) ≤ P*v+E
private instance (P T E n v : ℕ) : Decidable (bounds P T E n v) := by unfold bounds; infer_instance

private def walk (q P a T E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => decide (v = T)
  | k+1, i, v =>
    let v' := v + hit q P a i
    decide (bounds P T E i v') && walk q P a T E k (i+1) v'

private theorem walk_sound (q P a T E k i : ℕ) (h : walk q P a T E k i (before q P a i)) :
    before q P a (i+k) = T ∧ ∀ j, i ≤ j → j < i+k → bounds P T E j (before q P a (j+1)) := by
  induction k generalizing i with
  | zero => exact ⟨by simpa [walk] using h,by intro j hl hu; omega⟩
  | succ k ih =>
    have step : before q P a (i+1) = before q P a i + hit q P a i := by simp [before,sum_range_succ]
    simp only [walk, Bool.and_eq_true_iff, decide_eq_true_eq, ← step] at h
    obtain ⟨last,all⟩ := ih (i+1) h.2
    refine ⟨by simpa [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using last,?_⟩
    intro j hl hu
    by_cases e : j=i
    · simpa [e] using h.1
    · exact all j (by omega) (by omega)

def baseCheck (q P T E : ℕ) : Bool := (List.range q).all (fun a =>
  !decide (a.Coprime q) || walk q P a T E P 0 0)

theorem base_sound {q P T E : ℕ} (hP : 1 < P) (hd : q ∣ P) (ok : baseCheck q P T E) :
    ErrorBound q P ((T:ℝ)/P) ((E:ℝ)/P) := by
  intro a ha hc t ht
  have chk := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || _) = true at chk
  simp [hc] at chk
  have h := walk_sound q P a T E P 0 (by simpa [before] using chk)
  simp only [zero_add] at h
  let m := ⌊t⌋₊
  let k := m/P
  let r := m % P
  have hm : k*P+r=m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt _ (by omega)
  have ff := h.2 r (Nat.zero_le _) hr
  have he : before q P a (m+1) = k*T+before q P a (r+1) := by
    rw [← hm,Nat.add_assoc,cycles _ _ _ _ _ hd,h.1]
  have bb : P*before q P a (m+1) ≤ T*m+E ∧ T*(m+1) ≤ P*before q P a (m+1)+E := by
    rw [he,← hm]
    obtain ⟨low,high⟩ := ff
    constructor <;> nlinarith only [low,high]
  have hp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have b1 : (P:ℝ)*(before q P a (m+1):ℝ) ≤ (T:ℝ)*m+E := by exact_mod_cast bb.1
  have b2 : (T:ℝ)*((m:ℝ)+1) ≤ (P:ℝ)*(before q P a (m+1):ℝ)+E := by exact_mod_cast bb.2
  have tm : (m:ℝ) ≤ t := Nat.floor_le ht
  have mt : t ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
  rw [count_eq _ _ _ hP]
  change |(before q P a (m+1):ℝ) - _*t| ≤ _
  rw [abs_le]
  constructor <;> (field_simp [hp.ne']; first | nlinarith only [b2,mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)] | nlinarith only [b1,mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)])

end O08DDensity
end
section
-- Abel summation and finite rearrangement follow lzauony, c76ab08e, and haor, d62a7711.
noncomputable section
namespace O08DLogAbel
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
end O08DLogAbel
end

noncomputable section
namespace O08DLong
open Finset O08DWheelCertificate O08DLogShort O08DLogSplit O08DDensity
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

def mults (q B x d a : ℕ) := (Ioc B (x/d)).filter (fun m => m.Coprime wheel ∧ (d*m) % q=a)

theorem sum_eq (q B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x+1)).filter (fun n => n % q=a), long B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ) := by
  classical
  let rows := (range (x+1)).filter (fun n => n % q=a)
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


private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  let : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u:ZMod q).val, ZMod.val_lt _⟩,ZMod.val_coe_unit_coprime u,?_⟩
  change (d*(u:ZMod q).val) % q = a.val
  rw [← ZMod.val_natCast, Nat.cast_mul,ZMod.natCast_zmod_val]
  have eu : (d:ZMod q)*(u:ZMod q) = (a.val:ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc,← ZMod.coe_unitOfCoprime a.val ha,← Units.val_mul]
    simp [u]
  rw [eu,ZMod.val_natCast_of_lt a.isLt]

private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ m % q = a then 1 else 0

private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    O08DLogAbel.count (indicator q w a) t = (count q w a t:ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ n % q = a) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    by_cases z : n=0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold O08DLogAbel.count indicator count points
  rw [Finset.sum_boole,sets]

theorem weight_bound {q w a : ℕ} {ρ E b u L : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (hb : 0 < b) (hu : b ≤ u)
    (hL : 0 ≤ L + Real.log b) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊,(L+Real.log k)*indicator q w a k) -
        ρ*(u*(L+Real.log u-1)-b*(L+Real.log b-1))| ≤ 2*E*(L+Real.log u) := by
  have up : 0 < u := hb.trans_le hu
  have hmu := Real.log_le_log hb hu
  have estimate := O08DLogAbel.weighted (indicator q w a) hb hu
    (show 0 ≤ L+Real.log u by linarith only [hL,hmu]) (ρ:=ρ) (E:=E) (fun t ht => by
      rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw,Real.log_div up.ne' hb.ne'] at estimate
  have eh := abs_le.mp (den a ha hc b hb.le)
  obtain ⟨el,er⟩ := abs_le.mp estimate
  exact abs_le.mpr ⟨by linarith only [el,mul_le_mul_of_nonneg_left eh.2 hL],
    by linarith only [er,mul_le_mul_of_nonneg_left eh.1 hL]⟩

def mainTerm (B x d : ℕ) : ℝ := (x:ℝ)/d*(Real.log x-1) - B*(Real.log ((d:ℝ)*B)-1)

theorem row_bound {q B x d a : ℕ} {ρ E : ℝ} (hq : 0 < q) (dc : d.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) - ρ*mainTerm B x d| ≤ 2*E*Real.log x := by
  obtain ⟨hI,_⟩ := mem_filter.mp hd
  obtain ⟨hdp,hdX⟩ := mem_Icc.mp hI
  have dp : (0:ℝ) < d := by exact_mod_cast hdp
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have bound : (B:ℝ) ≤ (x:ℝ)/d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B*d ≤ x)
  obtain ⟨r,hr,hmod⟩ := inverse q d hq dc ⟨a,ha⟩ hc
  have congruence (m : ℕ) : (d*m) % q = a ↔ m % q = r.val := by
    have h : (d*m ≡ d*r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm,fun h => h.mul_left d⟩
    change (d*m) % q = (d*r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod,Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B:ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight_bound (w:=wheel) (by decide) r.isLt hr den bp bound (add_nonneg logd logB)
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
  by_cases hgood : m.Coprime wheel ∧ m % q = r.val <;> simp [indicator,congruence m,hgood]



def unitDivs (q B x : ℕ) := (divs B x).filter (fun d => d.Coprime q)

theorem unit_sum (q B a x : ℕ) (hB : 0 < B) (ha : a < q) (hc : a.Coprime q) :
    (∑ n ∈ (range (x+1)).filter (fun n => n % q=a), long B n) =
      ∑ d ∈ unitDivs q B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d*m : ℕ) := by
  rw [sum_eq q B a x hB]
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hout
  have hn : ¬ d.Coprime q := fun h => hout (mem_filter.mpr ⟨hd,h⟩)
  have empty : mults q B x d a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    have eq : d*m ≡ a [MOD q] := by
      change (d*m) % q = a % q
      rw [Nat.mod_eq_of_lt ha]
      exact (mem_filter.mp hm).2.2
    exact hn (Nat.coprime_mul_iff_left.mp (eq.gcd_eq.trans hc)).1
  simp [empty]

def nonzeroDivs (q B x : ℕ) := (unitDivs q B x).filter fun d => μ d ≠ 0

theorem long_estimate {q B x a : ℕ} {ρ E : ℝ} (hq : 0 < q) 
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) :
    |(∑ n ∈ (range (x+1)).filter (fun n => n % q = a), long B n) -
      ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs q B x).card:ℝ) * (2*E*Real.log x) := by
  rw [unit_sum q B a x hB ha hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ 2*E*Real.log x := mul_nonneg (mul_nonneg (by norm_num) hE)
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ unitDivs q B x, |(μ d:ℝ) * (∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
        ρ*((μ d:ℝ)*mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ unitDivs q B x, (if μ d ≠ 0 then (2*E*Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row_bound hq (mem_filter.mp hd).2 ha hc den hB (mem_filter.mp hd).1
        rw [ite_eq_left hz,show (μ d:ℝ) * (∑ m ∈ mults q B x d a, Real.log (d*m:ℕ)) -
              ρ*((μ d:ℝ)*mainTerm B x d) = (μ d:ℝ)*((∑ m ∈ mults q B x d a,Real.log (d*m:ℕ)) -
                ρ*mainTerm B x d) by ring, abs_mul]
        have one : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl


def EndpointBound (q w B : ℕ) (ρ E0 : ℝ) : Prop :=
  ∀ a < q, a.Coprime q → |(count q w a (B : ℝ) : ℝ) - ρ * (B : ℝ)| ≤ E0

theorem weight_bound_tight {q w a : ℕ} {ρ E E0 b u L : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E)
    (denB : |(count q w a b : ℝ) - ρ * b| ≤ E0)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicator q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤
      2 * E * (L + Real.log u) - (E - E0) * (L + Real.log b) := by
  have up : 0 < u := hb.trans_le hu
  have hmu := Real.log_le_log hb hu
  have estimate := O08DLogAbel.weighted (indicator q w a) hb hu
    (show 0 ≤ L + Real.log u by linarith only [hL, hmu]) (ρ := ρ) (E := E) (fun t ht => by
      rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw, Real.log_div up.ne' hb.ne'] at estimate
  have eh := abs_le.mp denB
  obtain ⟨el, er⟩ := abs_le.mp estimate
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left eh.2 hL],
    by linarith only [er, mul_le_mul_of_nonneg_left eh.1 hL]⟩

theorem row_bound_tight {q B x d a : ℕ} {ρ E E0 : ℝ} (hq : 0 < q) (dc : d.Coprime q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤
      2 * E * Real.log x - (E - E0) * (Real.log (B : ℝ) + Real.log (d : ℝ)) := by
  obtain ⟨hI, _⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (B : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : (d * m) % q = a ↔ m % q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change (d * m) % q = (d * r.val) % q ↔ m % q = r.val % q at h
    simpa only [hmod, Nat.mod_eq_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight_bound_tight (w := wheel) (by decide) r.isLt hr den (denB r.val r.isLt hr) bp bound (add_nonneg logd logB)
  have hx : (0 : ℝ) < x := by
    have := bp.trans_le bound
    exact (div_pos_iff_of_pos_right dp).mp this
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  have hsum_eq : (∑ m ∈ Finset.Ioc B (x / d), (Real.log (d : ℝ) + Real.log (m : ℝ)) * indicator q wheel r.val m) =
      ∑ m ∈ mults q B x d a, Real.log (d * m : ℕ) := by
    unfold mults
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro m hm
    have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
    rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
    by_cases hgood : m.Coprime wheel ∧ m % q = r.val <;> simp [indicator, congruence m, hgood]
  rw [hsum_eq] at h
  rw [mainTerm, Real.log_mul dp.ne' bp.ne', add_comm (Real.log (B : ℝ)) (Real.log (d : ℝ))]
  exact h

theorem long_estimate_tight {q B x a : ℕ} {ρ E E0 : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a), long B n) -
      ρ * ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs q B x).card : ℝ) * (2 * E * Real.log x) -
      (E - E0) * (((nonzeroDivs q B x).card : ℝ) * Real.log (B : ℝ) +
        ∑ d ∈ nonzeroDivs q B x, Real.log (d : ℝ)) := by
  rw [unit_sum q B a x hB ha hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ unitDivs q B x, |(μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ unitDivs q B x, (if μ d ≠ 0 then
          (2 * E * Real.log x - (E - E0) * (Real.log (B : ℝ) + Real.log (d : ℝ))) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row_bound_tight hq (mem_filter.mp hd).2 ha hc den denB hB (mem_filter.mp hd).1
        rw [ite_eq_left hz, show (μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm B x d) = (μ d : ℝ) * ((∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm B x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = ∑ d ∈ nonzeroDivs q B x, (2 * E * Real.log x - (E - E0) * (Real.log (B : ℝ) + Real.log (d : ℝ))) := by
      rw [← sum_filter]; rfl
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end O08DLong
end
end
noncomputable section
namespace O08DScale16Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192376087301807877144478238603218
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ scale * Real.exp ((j:ℝ)/65536) ∧ scale * Real.exp ((j:ℝ)/65536) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers,one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 65536 by norm_num) 8
  have hi := Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1 / 65536 by norm_num)
    (show (1:ℝ)/65536 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Covers,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h2

def up (v : ℕ) := (v + scale-1)/scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  dsimp only [up,scale]
  omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/65536) ≤ n := by
  have hs : (0:ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)

noncomputable def logBin (n : ℕ) : ℕ := ⌊65536 * Real.log (n:ℝ)⌋₊

theorem bin_le_log {n : ℕ} (hn : 0 < n) :
    (logBin n:ℝ)/65536 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((logBin n:ℝ)+1)/65536 := by
  have nonneg : 0 ≤ 65536 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (65536 * Real.log (n:ℝ))
  unfold logBin
  constructor <;> linarith only [h,hi]

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin n ↔ up p.1 ≤ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ 65536 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0:ℝ) < 65536), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

end O08DScale16Edges
end


section
namespace O08DScale16Boxes
open O08DScale16Edges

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
noncomputable def logarithm (n : ℕ) : Box := ⟨logBin n,(logBin n:ℤ)+1⟩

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

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (65536 * Real.log (n:ℝ)) := by
  have h := bin_le_log hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end O08DScale16Boxes
end

section
noncomputable section
namespace O08DScale16BinTransfer
open Finset O08DBinTransfer O08DAtomTuples
noncomputable section
def binGood (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/65536 ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/65536

def lowWeight (_k i : ℕ) : ℝ := (i:ℝ)/65536
def highWeight (k i : ℕ) : ℝ := ((i:ℝ)+k)/65536

theorem log_bounds {B : ℕ} {bin : ℕ → ℕ} (good : binGood B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> linarith

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : (j:ℝ)/65536 ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/65536) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (O08DLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ product t % q=c % q
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end
end O08DScale16BinTransfer
end
end
section
-- Alternating bounds adapted from lzauony, verified module c76ab08e.
noncomputable section
namespace O08DScale16ShortMass
open O08DScale16BinTransfer O08DBinTransfer Finset
noncomputable section

def lo (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight k i * (count q B bin k c i : ℝ)

def hi (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi q B bin (m+1) c j else lo q B bin (m+1) c j)

theorem short_mass_bounds {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : (j:ℝ)/65536 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/65536) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
    bound false q B bin c j ≤ mass ∧ mass ≤ bound true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % q=c % q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (O08DLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound true q B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo q B bin (m+1) c j ≤ v m ∧ v m ≤ hi q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx (by have := mem_range.mp hm; omega) good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end
end O08DScale16ShortMass
end

namespace O08DScale16Node
open O08DLogShort O08DWheelCertificate O08DLong O08DDensity
open O08DScale16BinTransfer (binGood)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem bounds {q B x a j : ℕ} {ρ E : ℝ} (hq : 0 < q) 
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (hprod : x < (B+1)*(B+1)) (hcap : x < 29^8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/65536 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/65536) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs q B x).card:ℝ)*(2*E*Real.log x)
    O08DScale16ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale16ShortMass.bound true q B bin a j + center + err + 9*Real.log x := by
  intro center err
  have hb := O08DScale16ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate hq ha hc den hB hx hE
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale16ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale16ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩


theorem bounds_tight {q B x a j : ℕ} {ρ E E0 : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B)
    (hx : 1 ≤ x) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 29 ^ 8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j : ℝ) / 65536 ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / 65536) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs q B x).card : ℝ) * (2 * E * Real.log x) -
      (E - E0) * (((nonzeroDivs q B x).card : ℝ) * Real.log (B : ℝ) +
        ∑ d ∈ nonzeroDivs q B x, Real.log (d : ℝ))
    O08DScale16ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale16ShortMass.bound true q B bin a j + center + err + 9 * Real.log x := by
  intro center err
  have hb := O08DScale16ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate_tight (x := x) hq ha hc den denB hB
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale16ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale16ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end O08DScale16Node
end


section
namespace O08DScale16ShortInt
open Finset O08DScale16Boxes O08DBinTransfer O08DScale16BinTransfer O08DScale16ShortMass O08DScale16Edges
noncomputable section

def row (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B logBin k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B logBin k a i : ℕ):ℤ)⟩

private theorem row_endpoints (q B k a j : ℕ) :
    ((row q B k a j).lo:ℝ) = 65536 * lo q B logBin k a j ∧
    ((row q B k a j).hi:ℝ) = 65536 * hi q B logBin k a j := by
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 420 | 1 => -210 | 2 => 140 | 3 => -105 | 4 => 84 | 5 => -70 | 6 => 60 | _ => 0

def shortBox (q B a j : ℕ) := sum (range 7) (fun m => times (coeff m) (row q B (m+1) a j))

private theorem signed_endpoints {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = 65536 * l)
    (hu : (b.hi:ℝ) = 65536 * u) {m : ℕ} (hm : m < 7) :
    ((times (coeff m) b).lo:ℝ) = (420*65536)*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (420*65536)*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (q B a j : ℕ) :
    ((shortBox q B a j).lo:ℝ) = (420*65536)*bound false q B logBin a j ∧
    ((shortBox q B a j).hi:ℝ) = (420*65536)*bound true q B logBin a j := by
  have pt (m : ℕ) (hm : m ∈ range 7) :=
    signed_endpoints (row_endpoints q B (m+1) a j).1 (row_endpoints q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end O08DScale16ShortInt
end

noncomputable section
namespace O08DScale17Edges
open Finset

abbrev scale : ℕ := 5192296858534827628530496329220096
abbrev unitLo : ℕ := 5192336472767200872459022959186194
def one : ℕ × ℕ := (scale, scale)
def unit : ℕ × ℕ := (unitLo, unitLo+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ :=
  (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)

def Covers (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ scale * Real.exp ((j:ℝ)/131072) ∧ scale * Real.exp ((j:ℝ)/131072) ≤ p.2

theorem one_covers : Covers 0 one := by norm_num [Covers,one]

theorem unit_covers : Covers 1 unit := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 131072 by norm_num) 8
  have hi := Real.exp_bound' (n:=8) (show (0:ℝ) ≤ 1 / 131072 by norm_num)
    (show (1:ℝ)/131072 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at lo hi
  norm_num only [Covers,unit,Nat.cast_one,Nat.cast_ofNat,Nat.cast_add,Prod.fst,Prod.snd]
  constructor <;> linarith only [lo,hi]

theorem mul_covers {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers a p) (hr : Covers b r) :
    Covers (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by norm_num
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := by dsimp only [scale]; omega
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)

def atIndex (j : ℕ) : ℕ × ℕ :=
  if j = 0 then one else
    let t := atIndex (j/2)
    let s := mul t t
    if j % 2 = 0 then s else mul s unit
termination_by j
decreasing_by omega

theorem atIndex_covers (j : ℕ) : Covers j (atIndex j) := by
  induction j using Nat.strong_induction_on with
  | ind j prev =>
    rw [atIndex]
    split_ifs with hz hpar
    · subst j; exact one_covers
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := prev (j/2) (by omega)
      have h2 := mul_covers (mul_covers h h) unit_covers
      rwa [show j/2+j/2+1 = j by omega] at h2

def up (v : ℕ) := (v + scale-1)/scale
def exactEdge (p : ℕ × ℕ) : Bool := up p.1 == up p.2

theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  dsimp only [up,scale]
  omega

theorem boundary {j : ℕ} {p : ℕ × ℕ} (h : Covers j p) (eq : exactEdge p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/131072) ≤ n := by
  have hs : (0:ℝ) < scale := by norm_num
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)

noncomputable def logBin (n : ℕ) : ℕ := ⌊131072 * Real.log (n:ℝ)⌋₊

theorem bin_le_log {n : ℕ} (hn : 0 < n) :
    (logBin n:ℝ)/131072 ≤ Real.log (n:ℝ) ∧ Real.log (n:ℝ) < ((logBin n:ℝ)+1)/131072 := by
  have nonneg : 0 ≤ 131072 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  have h := Nat.floor_le nonneg
  have hi := Nat.lt_floor_add_one (131072 * Real.log (n:ℝ))
  unfold logBin
  constructor <;> linarith only [h,hi]

theorem index_le {j n : ℕ} {p : ℕ × ℕ} (hp : Covers j p) (ep : exactEdge p = true) (hn : 0 < n) :
    j ≤ logBin n ↔ up p.1 ≤ n := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nonneg : 0 ≤ 131072 * Real.log (n:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ (by norm_num : (0:ℝ) < 131072), mul_comm (Real.log _)]
  exact Nat.le_floor_iff nonneg

end O08DScale17Edges
end


section
namespace O08DScale17Boxes
open O08DScale17Edges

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
noncomputable def logarithm (n : ℕ) : Box := ⟨logBin n,(logBin n:ℤ)+1⟩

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

theorem log_ok {n : ℕ} (hn : 0 < n) : Contains (logarithm n) (131072 * Real.log (n:ℝ)) := by
  have h := bin_le_log hn
  simp only [Contains,logarithm,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith only [h.1,h.2]

def sum {ι : Type} (s : Finset ι) (b : ι → Box) : Box :=
  ⟨∑ i ∈ s, (b i).lo, ∑ i ∈ s, (b i).hi⟩

theorem sum_ok {ι : Type} (s : Finset ι) {b : ι → Box} {f : ι → ℝ} (h : ∀ i ∈ s, Contains (b i) (f i)) :
    Contains (sum s b) (∑ i ∈ s, f i) := by
  simp only [sum,Contains,Int.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end O08DScale17Boxes
end

section
noncomputable section
namespace O08DScale17BinTransfer
open Finset O08DBinTransfer O08DAtomTuples
noncomputable section
def binGood (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, ((bin (value a):ℝ))/131072 ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a):ℝ)+1)/131072

def lowWeight (_k i : ℕ) : ℝ := (i:ℝ)/131072
def highWeight (k i : ℕ) : ℝ := ((i:ℝ)+k)/131072

theorem log_bounds {B : ℕ} {bin : ℕ → ℕ} (good : binGood B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s:=univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight,highWeight,index,Nat.cast_sum]
  constructor <;> linarith

private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)

theorem weighted_power_bounds {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) (hk : k ≤ 7)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (lo : (j:ℝ)/131072 ≤ Real.log x) (hi : Real.log x < ((j:ℝ)+1)/131072) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q),
      Real.log n * (O08DLogShort.atoms B^k) n
    (∑ i ∈ (range (j+1)).filter (fun i ↦ i+k≤ j), lowWeight k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have transfer (t : Tuple B k) : (index bin t+k≤ j → product t≤ x) ∧
      (product t≤ x → index bin t≤ j) := by
    have hh := log_bounds good t
    have hp : (0:ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0:ℝ)< x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t:ℝ)+k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x := by
        dsimp [highWeight] at hh; linarith [hh.2]
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t:ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j:ℝ)+1 ≤ index bin t := by exact_mod_cast (show j+1 ≤ index bin t by omega)
      have hkr : (k:ℝ) ≤ 7 := by exact_mod_cast hk
      dsimp [lowWeight] at hh
      linarith [hh.1]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t+k≤ j ∧ product t % q=c % q
    · simp [H.1,H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range,Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1,h.2⟩).elim
    · unfold highWeight; positivity
    · rfl

end
end O08DScale17BinTransfer
end
end
section
-- Alternating bounds adapted from lzauony, verified module c76ab08e.
noncomputable section
namespace O08DScale17ShortMass
open O08DScale17BinTransfer O08DBinTransfer Finset
noncomputable section

def lo (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j+1)).filter (fun i ↦ i+k ≤ j),
    lowWeight k i * (count q B bin k c i : ℝ)

def hi (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j+1), highWeight k i * (count q B bin k c i : ℝ)

def shortWeight (m : ℕ) : ℝ := (-1:ℝ)^m / (m+1:ℝ)

def bound (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range 7, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi q B bin (m+1) c j else lo q B bin (m+1) c j)

theorem short_mass_bounds {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood B bin)
    (jl : (j:ℝ)/131072 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/131072) :
    let mass := ∑ n ∈ (range (x+1)).filter (fun n ↦ n % q=c % q), ∑ m ∈ range 7,
      (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
    bound false q B bin c j ≤ mass ∧ mass ≤ bound true q B bin c j := by
  dsimp only
  let f := (range (x+1)).filter (fun n ↦ n % q=c % q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (O08DLogShort.atoms B^(m+1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range 7,
    (-1:ℝ)^m/((m:ℝ)+1) * Real.log n * (O08DLogShort.atoms B^(m+1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range 7, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound true q B bin c j
  rw [eq]
  have H (m : ℕ) (hm : m ∈ range 7) : lo q B bin (m+1) c j ≤ v m ∧ v m ≤ hi q B bin (m+1) c j :=
    weighted_power_bounds (q:=q) (c:=c) hB hx (by have := mem_range.mp hm; omega) good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)

end
end O08DScale17ShortMass
end

namespace O08DScale17Node
open O08DLogShort O08DWheelCertificate O08DLong O08DDensity
open O08DScale17BinTransfer (binGood)
open Finset
open scoped ArithmeticFunction.Moebius

noncomputable def psi (q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x+1)).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

theorem bounds {q B x a j : ℕ} {ρ E : ℝ} (hq : 0 < q) 
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (hprod : x < (B+1)*(B+1)) (hcap : x < 29^8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j:ℝ)/131072 ≤ Real.log x) (jh : Real.log x < ((j:ℝ)+1)/131072) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d:ℝ)*mainTerm B x d
    let err := ((nonzeroDivs q B x).card:ℝ)*(2*E*Real.log x)
    O08DScale17ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale17ShortMass.bound true q B bin a j + center + err + 9*Real.log x := by
  intro center err
  have hb := O08DScale17ShortMass.short_mass_bounds (q:=q) (c:=a) hB hx good jl jh
  let f := (range (x+1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate hq ha hc den hB hx hE
  have heq : mass B q a x = (∑ n ∈ f,short B n)+(∑ n ∈ f,long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha,Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale17ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale17ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f,long B n)-center| ≤ err at hmu
  obtain ⟨le1,le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1,hb.1,le1],by linarith only [hm.2,hb.2,le2]⟩


theorem bounds_tight {q B x a j : ℕ} {ρ E E0 : ℝ} (hq : 0 < q)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel ρ E)
    (denB : EndpointBound q wheel B ρ E0) (hB : 0 < B)
    (hx : 1 ≤ x) (hprod : x < (B + 1) * (B + 1)) (hcap : x < 29 ^ 8)
    {bin : ℕ → ℕ} (good : binGood B bin)
    (jl : (j : ℝ) / 131072 ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / 131072) :
    let center := ρ * ∑ d ∈ unitDivs q B x, (μ d : ℝ) * mainTerm B x d
    let err := ((nonzeroDivs q B x).card : ℝ) * (2 * E * Real.log x) -
      (E - E0) * (((nonzeroDivs q B x).card : ℝ) * Real.log (B : ℝ) +
        ∑ d ∈ nonzeroDivs q B x, Real.log (d : ℝ))
    O08DScale17ShortMass.bound false q B bin a j + center - err ≤ psi q a x ∧
      psi q a x ≤ O08DScale17ShortMass.bound true q B bin a j + center + err + 9 * Real.log x := by
  intro center err
  have hb := O08DScale17ShortMass.short_mass_bounds (q := q) (c := a) hB hx good jl jh
  let f := (range (x + 1)).filter (fun n => n % q = a)
  have hm := full_mass_bounds B q a x hB hx hprod hcap
  have hmu := long_estimate_tight (x := x) hq ha hc den denB hB
  have heq : mass B q a x = (∑ n ∈ f, short B n) + (∑ n ∈ f, long B n) := by
    unfold mass f
    rw [Nat.mod_eq_of_lt ha, Finset.sum_add_distrib]
  change mass B q a x ≤ psi q a x ∧ psi q a x ≤ mass B q a x + _ at hm
  rw [heq] at hm
  rw [Nat.mod_eq_of_lt ha] at hb
  change O08DScale17ShortMass.bound false q B bin a j ≤ ∑ n ∈ f, short B n ∧
    (∑ n ∈ f, short B n) ≤ O08DScale17ShortMass.bound true q B bin a j at hb
  change |(∑ n ∈ f, long B n) - center| ≤ err at hmu
  obtain ⟨le1, le2⟩ := abs_le.mp hmu
  exact ⟨by linarith only [hm.1, hb.1, le1], by linarith only [hm.2, hb.2, le2]⟩

end O08DScale17Node
end


section
namespace O08DScale17ShortInt
open Finset O08DScale17Boxes O08DBinTransfer O08DScale17BinTransfer O08DScale17ShortMass O08DScale17Edges
noncomputable section

def row (q B k a j : ℕ) : Box :=
  ⟨((∑ i ∈ (range (j+1)).filter (fun i => i+k ≤ j), i*count q B logBin k a i : ℕ):ℤ),
    ((∑ i ∈ range (j+1), (i+k)*count q B logBin k a i : ℕ):ℤ)⟩

private theorem row_endpoints (q B k a j : ℕ) :
    ((row q B k a j).lo:ℝ) = 131072 * lo q B logBin k a j ∧
    ((row q B k a j).hi:ℝ) = 131072 * hi q B logBin k a j := by
  constructor <;> simp only [row,lo,hi,lowWeight,highWeight,Int.cast_natCast,Nat.cast_sum,
    Nat.cast_mul,Nat.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_add,Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i h <;> ring

def coeff (m : ℕ) : ℤ :=
  match m with
  | 0 => 420 | 1 => -210 | 2 => 140 | 3 => -105 | 4 => 84 | 5 => -70 | 6 => 60 | _ => 0

def shortBox (q B a j : ℕ) := sum (range 7) (fun m => times (coeff m) (row q B (m+1) a j))

private theorem signed_endpoints {b : Box} {l u : ℝ} (hl : (b.lo:ℝ) = 131072 * l)
    (hu : (b.hi:ℝ) = 131072 * u) {m : ℕ} (hm : m < 7) :
    ((times (coeff m) b).lo:ℝ) = (420*131072)*(shortWeight m *
      (if false = decide (0 ≤ shortWeight m) then u else l)) ∧
    ((times (coeff m) b).hi:ℝ) = (420*131072)*(shortWeight m *
      (if true = decide (0 ≤ shortWeight m) then u else l)) := by
  interval_cases m <;> norm_num [coeff,shortWeight,times,hl,hu] <;> constructor <;> ring

theorem endpoints (q B a j : ℕ) :
    ((shortBox q B a j).lo:ℝ) = (420*131072)*bound false q B logBin a j ∧
    ((shortBox q B a j).hi:ℝ) = (420*131072)*bound true q B logBin a j := by
  have pt (m : ℕ) (hm : m ∈ range 7) :=
    signed_endpoints (row_endpoints q B (m+1) a j).1 (row_endpoints q B (m+1) a j).2 (mem_range.mp hm)
  simp only [shortBox,sum,Int.cast_sum,bound,Finset.mul_sum]
  exact ⟨sum_congr rfl (fun m hm => (pt m hm).1),sum_congr rfl (fun m hm => (pt m hm).2)⟩

end
end O08DScale17ShortInt
end
