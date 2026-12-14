import Mathlib

namespace Low43
theorem mod_of_lt {a k : ℕ} (h : a < k) : Nat.mod a k = a := Nat.mod_eq_of_lt h
theorem mod_of_dvd {a k : ℕ} (h : k ∣ a) : Nat.mod a k = 0 := Nat.mod_eq_zero_of_dvd h
theorem mod_add (a b k : ℕ) : Nat.mod (a + b) k = Nat.mod (Nat.mod a k + Nat.mod b k) k :=
  Nat.add_mod a b k
theorem mod_mod (a k : ℕ) : Nat.mod (Nat.mod a k) k = Nat.mod a k := Nat.mod_mod a k
theorem val_mod (k a : ℕ) : (a : ZMod k).val = Nat.mod a k := ZMod.val_natCast k a
theorem nonunit_mangoldt_le (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ Nat.Coprime k q),
      ArithmeticFunction.vonMangoldt k) ≤ (q.primeFactors.card : ℝ) * Real.log n := by
  let K := (Finset.range (n + 1)).filter (fun k => ¬ k.Coprime q)
  let T := K.filter IsPrimePow
  let E (p : ℕ) := Finset.Icc 1 (Nat.log p n)
  have repr {k : ℕ} (hk : k ∈ T) :
      k.minFac ∈ q.primeFactors ∧ ∃ a ∈ E k.minFac, k.minFac ^ a = k := by
    obtain ⟨hkK, hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkN, hbad⟩ := Finset.mem_filter.mp hkK
    obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff k).1 hpp
    rw [Nat.pow_minFac ha.ne', hp.minFac_eq]
    have hd : p ∣ q := by
      by_contra h
      exact hbad ((hp.coprime_iff_not_dvd.2 h).pow_left a)
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, a, Finset.mem_Icc.mpr ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by have := Finset.mem_range.mp hkN; omega)
  have fiber (p : ℕ) (hp : p ∈ q.primeFactors) :
      (∑ k ∈ T.filter (fun k => k.minFac = p), ArithmeticFunction.vonMangoldt k) ≤ Real.log n := by
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hsub : T.filter (fun k => k.minFac = p) ⊆ (E p).image (fun a => p ^ a) := by
      intro k hk
      obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
      have hrep := (repr hkT).2
      rw [hbase] at hrep
      exact Finset.mem_image.mpr hrep
    have hc : (T.filter (fun k => k.minFac = p)).card ≤ Nat.log p n := by
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      simpa [E, Nat.card_Icc] using this
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpprime.one_le)
    calc
      _ = ∑ _k ∈ T.filter (fun k => k.minFac = p), Real.log (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨hkT, hbase⟩ := Finset.mem_filter.mp hk
        rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left (Finset.mem_filter.mp hkT).2, hbase]
      _ ≤ (Nat.log p n : ℝ) * Real.log p := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog
      _ = Real.log ((p : ℝ) ^ (Nat.log p n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log n := Real.log_le_log (by exact_mod_cast pow_pos hpprime.pos _)
        (by exact_mod_cast Nat.pow_log_le_self p (by omega))
  change (∑ k ∈ K, ArithmeticFunction.vonMangoldt k) ≤ _
  calc
    _ = ∑ k ∈ T, ArithmeticFunction.vonMangoldt k := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun k hk hout =>
        ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (fun h => hout (Finset.mem_filter.mpr ⟨hk, h⟩)))
    _ = ∑ p ∈ q.primeFactors, ∑ k ∈ T.filter (fun k => k.minFac = p),
        ArithmeticFunction.vonMangoldt k :=
      (Finset.sum_fiberwise_of_maps_to (fun k hk => (repr hk).1) _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log n := Finset.sum_le_sum fiber
    _ = _ := by simp
namespace LogSplit
open Finset
abbrev AF := ArithmeticFunction ℝ
noncomputable section
def D (f : AF) : AF := f.pmul ArithmeticFunction.log
theorem deriv_sub (f g : AF) : D (f - g) = D f - D g := by
  ext n
  simp [D, ArithmeticFunction.pmul_apply, sub_mul]
theorem deriv_one : D 1 = 0 := by
  ext n
  by_cases hn : n = 1 <;> simp [D, ArithmeticFunction.pmul_apply, ArithmeticFunction.one_apply, hn]
theorem deriv_mul (f g : AF) : D (f * g) = D f * g + f * D g := by
  ext n
  simp only [D, ArithmeticFunction.pmul_apply, ArithmeticFunction.add_apply,
    ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b⟩ hab
  have ha := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hab
  have hb := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hab
  have eq := (Nat.mem_divisorsAntidiagonal.mp hab).1
  dsimp at ha hb eq ⊢
  rw [← eq, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]
  ring
def above (f : AF) (cut : ℕ) : Prop := ∀ n < cut, f n = 0
theorem above_mul {f g : AF} {a b : ℕ} (hf : above f a) (hg : above g b) :
    above (f * g) (a * b) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply sum_eq_zero
  rintro ⟨i, j⟩ h
  have eq := (Nat.mem_divisorsAntidiagonal.mp h).1
  dsimp at eq ⊢
  by_cases hi : i < a
  · rw [hf i hi, zero_mul]
  · have hj : j < b := by
      by_contra! hj
      exact (not_le.mpr hn) (eq ▸ Nat.mul_le_mul (Nat.le_of_not_gt hi) hj)
    rw [hg j hj, mul_zero]
theorem above_one (f : AF) : above f 1 := by
  intro n hn
  have : n = 0 := by omega
  simp [this]
theorem above_D {f : AF} {a : ℕ} (h : above f a) : above (D f) a := by
  intro n hn
  simp [D, ArithmeticFunction.pmul_apply, h _ hn]
def shortFactors (f : AF) (B : ℕ) : AF :=
  ⟨fun n => if n ≤ B then f n else 0, by simp⟩
def largeFactors (f : AF) (B : ℕ) : AF := f - shortFactors f B
private theorem above_large (f : AF) (B : ℕ) : above (largeFactors f B) (B + 1) := by
  intro n hn
  have h : n ≤ B := by omega
  change f n - (if n ≤ B then f n else 0) = 0
  simp [h]
theorem logarithm_split {F U V : AF} {B : ℕ}
    (hF : F * U = 1) (hS : shortFactors F B * V = 1) {n : ℕ} (hn : n < (B + 1) * (B + 1)) :
    (D F * U) n = (D (shortFactors F B) * V) n + D (U * largeFactors F B) n := by
  let S := shortFactors F B
  let T := largeFactors F B
  let Q := U * T
  have hs : S = F - T := by dsimp [S, T, largeFactors]; abel
  have diff := deriv_mul F U
  rw [hF, deriv_one] at diff
  have cancel : D U * F = -(D F * U) := by linear_combination -diff
  have dQ : D Q * F = D T - (D F * U) * T := by
    calc
      _ = (D U * F) * T + (F * U) * D T := by dsimp [Q]; rw [deriv_mul]; ring
      _ = _ := by rw [cancel, hF]; ring
  have fact : (D F * U - D Q) * S - D S = D Q * T := by
    rw [hs, deriv_sub]
    calc
      _ = (D F) * (F * U) - (D F * U) * T - D Q * F + D Q * T - D F + D T := by ring
      _ = _ := by rw [hF, dQ]; ring
  have identity : D F * U - D Q - D S * V = D Q * T * V := by
    calc
      _ = (D F * U - D Q) * (S * V) - D S * V := by
        change _ = _ * (shortFactors F B * V) - _; rw [hS]; ring
      _ = ((D F * U - D Q) * S - D S) * V := by ring
      _ = _ := by rw [fact]
  have hT : above T (B + 1) := above_large F B
  have hQ : above Q (B + 1) := by simpa using above_mul (above_one U) hT
  have hzero : above (D Q * T * V) ((B + 1) * (B + 1)) := by
    simpa using above_mul (above_mul (above_D hQ) hT) (above_one V)
  have e := congrArg (fun g : AF => g n) identity
  change (D F * U) n - D Q n - (D S * V) n = (D Q * T * V) n at e
  rw [hzero n hn] at e
  change (D F * U) n = (D S * V) n + D Q n
  linarith only [e]
def rough (W : ℕ) (f : AF) : AF :=
  ⟨fun n => if n.Coprime W then f n else 0, by simp⟩
private theorem rough_mul (W : ℕ) (f g : AF) : rough W (f * g) = rough W f * rough W g := by
  ext n
  change (if n.Coprime W then (f * g) n else 0) = _
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  by_cases hn : n.Coprime W
  · rw [if_pos hn]
    apply sum_congr rfl
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    obtain ⟨ha, hb⟩ := Nat.coprime_mul_iff_left.mp (e.symm ▸ hn : (a * b).Coprime W)
    change f a * g b = (if a.Coprime W then f a else 0) * (if b.Coprime W then g b else 0)
    rw [if_pos ha, if_pos hb]
  · rw [if_neg hn]
    symm
    apply sum_eq_zero
    rintro ⟨a, b⟩ hab
    have e := (Nat.mem_divisorsAntidiagonal.mp hab).1
    dsimp at e ⊢
    by_cases ha : a.Coprime W
    · have hb : ¬ b.Coprime W := fun hb => hn (e ▸ Nat.coprime_mul_iff_left.mpr ⟨ha, hb⟩)
      simp [rough, hb]
    · simp [rough, ha]
private theorem rough_one (W : ℕ) : rough W 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [rough, ArithmeticFunction.one_apply, hn]
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
private theorem rough_zeta_derivative (W : ℕ) : D (rough W ζ) = rough W ArithmeticFunction.log := by
  ext n
  change (if n.Coprime W then ((ζ n : ℕ) : ℝ) else 0) * Real.log n =
    (if n.Coprime W then Real.log n else 0)
  rw [ArithmeticFunction.zeta_apply]
  by_cases h : n.Coprime W <;> by_cases hn : n = 0 <;> simp [h, hn]
theorem rough_vonMangoldt_split (W B : ℕ) (hB : 1 ≤ B) :
    ∃ V : AF, shortFactors (rough W ζ) B * V = 1 ∧
      ∀ n < (B + 1) * (B + 1), rough W ArithmeticFunction.vonMangoldt n =
        (D (shortFactors (rough W ζ) B) * V) n + D (rough W μ * largeFactors (rough W ζ) B) n := by
  have hF : rough W ζ * rough W μ = 1 := by
    rw [← rough_mul, ArithmeticFunction.coe_zeta_mul_coe_moebius, rough_one]
  have at_one : shortFactors (rough W ζ) B 1 = 1 := by
    simp [shortFactors, rough, hB, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have unit : IsUnit (shortFactors (rough W ζ) B) := by
    apply ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr
    rw [at_one]
    exact isUnit_one
  obtain ⟨u, hu⟩ := unit
  have inv : shortFactors (rough W ζ) B * (↑u⁻¹ : AF) = 1 := by rw [← hu, Units.mul_inv]
  refine ⟨_, inv, ?_⟩
  intro n hn
  have eq := logarithm_split hF inv hn
  rwa [rough_zeta_derivative, ← rough_mul, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt] at eq
end
end LogSplit
namespace LogShort
noncomputable section
open LogSplit Finset
open scoped ArithmeticFunction.zeta
def ps43 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
def wheel43 : ℕ := 2 * 3^4 * 5^2 * 7^2 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43
abbrev terms : ℕ := 7
theorem wheel43_pos : 0 < wheel43 := by decide
theorem wheel43_gt_one : 1 < wheel43 := by decide
theorem ps43_primes : ∀ p ∈ ps43, Nat.Prime p := by
  intro p hp
  simp only [ps43, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num
theorem ps43_prod_dvd_wheel43 : ps43.prod ∣ wheel43 := by decide
theorem wheel43_dvd_ps43_prod_pow4 : wheel43 ∣ ps43.prod ^ 4 := by decide
theorem coprime_wheel43_iff_prim43 (n : ℕ) : n.Coprime wheel43 ↔ n.Coprime ps43.prod :=
  ⟨fun h => h.coprime_dvd_right ps43_prod_dvd_wheel43,
   fun h => (h.pow_right 4).coprime_dvd_right wheel43_dvd_ps43_prod_pow4⟩
private theorem dvd_list_prod_prime {p : ℕ} (hp : p.Prime) :
    ∀ {l : List ℕ}, (∀ q ∈ l, q.Prime) → p ∣ l.prod → p ∈ l
  | [], _, hd => absurd (Nat.dvd_one.mp hd) hp.ne_one
  | q :: qs, hall, hd => by
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have hq := hall q List.mem_cons_self
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem q (dvd_list_prod_prime hp (fun r hr => hall r (List.mem_cons_of_mem _ hr)) h2)
theorem wheel43_primeFactors_eq : wheel43.primeFactors = ps43.toFinset := by
  ext p
  simp only [Nat.mem_primeFactors, List.mem_toFinset]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact dvd_list_prod_prime hp ps43_primes (hp.dvd_of_dvd_pow (hd.trans wheel43_dvd_ps43_prod_pow4))
  · intro hp
    exact ⟨ps43_primes p hp, (List.dvd_prod hp).trans ps43_prod_dvd_wheel43, by decide⟩
theorem wheel43_prime_factors : wheel43.primeFactors.card = 14 := by
  rw [wheel43_primeFactors_eq]
  decide
def atoms (B : ℕ) : AF := shortFactors (rough wheel43 ζ) B - 1
theorem small_coprime_wheel43 : ∀ k : Fin 47, k.val.Coprime wheel43 → k.val = 1 := by
  decide +kernel
theorem atoms_above (B : ℕ) (hB : 1 ≤ B) : above (atoms B) 47 := by
  intro n hn
  change (if n ≤ B then (if n.Coprime wheel43 then (ζ : AF) n else 0) else 0) - (1 : AF) n = 0
  by_cases hc : n.Coprime wheel43
  · have eq : n = 1 := small_coprime_wheel43 ⟨n, hn⟩ hc
    simp [eq, hB, ArithmeticFunction.one_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  · have hn1 : n ≠ 1 := by intro e; simp [e] at hc
    by_cases h : n ≤ B <;> simp [hc, hn1, h, ArithmeticFunction.one_apply]
private theorem above_pow {A : AF} (ha : above A 47) (k : ℕ) :
    above (A ^ k) (47 ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using above_one (1 : AF)
  | succ k ih => simpa only [pow_succ] using above_mul ih ha
private theorem power_rule (A : AF) (k : ℕ) :
    D (A ^ (k + 1)) = (k + 1 : ℕ) • (D A * A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ A (k + 1), deriv_mul, ih, pow_succ A k]
    simp only [nsmul_eq_mul, Nat.cast_succ]
    ring
private theorem coefficient (A : AF) (n k : ℕ) :
    (D A * A ^ k) n = 1 / ((k : ℝ) + 1) * Real.log n * (A ^ (k + 1)) n := by
  have h := congrArg (fun f : AF => f n) (power_rule A k)
  have eval_smul (j : ℕ) (f : AF) : (j • f) n = (j : ℝ) * f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih, Nat.cast_succ]; ring
  rw [eval_smul] at h
  change (A ^ (k + 1)) n * Real.log n = ((k + 1 : ℕ) : ℝ) * (D A * A ^ k) n at h
  push_cast at h
  field_simp
  linarith only [h]
theorem remainder_identity (A V : AF) (hAV : (1 + A) * V = 1) (K n : ℕ) :
    (D A * V) n = (∑ k ∈ range K, (-1 : ℝ) ^ k * (D A * A ^ k) n) +
      (-1 : ℝ) ^ K * (D A * A ^ K * V) n := by
  induction K with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero, one_mul, mul_one, zero_add]
  | succ K ih =>
    have hV : V = 1 - A * V := by
      have h : V + A * V = 1 := by rw [← hAV]; ring
      linear_combination h
    have split : D A * A ^ K * V = D A * A ^ K - D A * A ^ (K + 1) * V := by
      calc
        _ = D A * A ^ K * (1 - A * V) := by rw [← hV]
        _ = _ := by ring
    have e := congrArg (fun f : AF => f n) split
    change (D A * A ^ K * V) n = (D A * A ^ K - D A * A ^ (K + 1) * V) n at e
    rw [sub_apply] at e
    rw [ih, Finset.sum_range_succ, e, pow_succ]
    ring
theorem short_expansion (K B : ℕ) (hB : 1 ≤ B) (V : AF)
    (hV : shortFactors (rough wheel43 ζ) B * V = 1) (n : ℕ) (hn : n < 47 ^ (K + 1)) :
    (D (shortFactors (rough wheel43 ζ) B) * V) n =
      ∑ k ∈ range K, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B ^ (k + 1)) n := by
  let A := atoms B
  have ha : above A 47 := atoms_above B hB
  have hD : D A = D (shortFactors (rough wheel43 ζ) B) := by
    dsimp [A, atoms]; rw [deriv_sub, deriv_one, sub_zero]
  have hAV : (1 + A) * V = 1 := by simpa [A, atoms] using hV
  have hz : above (D A * A ^ K * V) (47 ^ (K + 1)) := by
    have h := above_mul (above_mul (above_D ha) (above_pow ha K)) (above_one V)
    rwa [Nat.mul_one, ← pow_succ'] at h
  have point := remainder_identity A V hAV K n
  rw [hz n hn, mul_zero, add_zero] at point
  rw [← hD, point]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coefficient]
  dsimp [A]
  ring
end
end LogShort
namespace WheelCert
noncomputable section
open LogSplit LogShort Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
def short (B n : ℕ) : ℝ :=
  ∑ k ∈ range terms, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log n * (atoms B ^ (k + 1)) n
def long (B : ℕ) : AF := D (rough wheel43 μ * largeFactors (rough wheel43 ζ) B)
def mass (B q a x : ℕ) : ℝ :=
  ∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q), (short B n + long B n)
theorem mass_eq (B q a x : ℕ) (hB : 1 ≤ B) (ht : x < (B + 1) * (B + 1)) (hx : x < 47 ^ (terms + 1)) :
    mass B q a x = ∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
      if n.Coprime wheel43 then ArithmeticFunction.vonMangoldt n else 0 := by
  obtain ⟨V, hV, hs⟩ := rough_vonMangoldt_split wheel43 B hB
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ x := by have := mem_range.mp (mem_filter.mp hn).1; omega
  have h := hs n (lt_of_le_of_lt hn' ht)
  rw [short_expansion terms B hB V hV n (hn'.trans_lt hx)] at h
  exact h.symm
theorem full_mass_bounds (B q a x : ℕ) (hB : 1 ≤ B) (h1 : 1 ≤ x)
    (ht : x < (B + 1) * (B + 1)) (hx : x < 47 ^ (terms + 1)) :
    let ψ := ∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
      ArithmeticFunction.vonMangoldt n
    mass B q a x ≤ ψ ∧ ψ ≤ mass B q a x + 14 * Real.log x := by
  intro ψ
  let F := (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q)
  let bad := F.filter (fun n => ¬ n.Coprime wheel43)
  have split : ψ = mass B q a x + ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n := by
    have hbad : (∑ n ∈ bad, ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ F, if ¬ n.Coprime wheel43 then ArithmeticFunction.vonMangoldt n else 0 :=
      Finset.sum_filter _ _
    rw [mass_eq B q a x hB ht hx, hbad]
    change _ = (∑ n ∈ F, if n.Coprime wheel43 then _ else _) + ∑ n ∈ F, _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Coprime wheel43 <;> simp [h])
  have nonneg : 0 ≤ ∑ n ∈ bad, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have sub : bad ⊆ (range (x + 1)).filter (fun n => ¬ n.Coprime wheel43) := by
    intro n hn
    obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, hc⟩
  have sup := Finset.sum_le_sum_of_subset_of_nonneg (f := ArithmeticFunction.vonMangoldt) sub
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h := nonunit_mangoldt_le wheel43 x (by decide) h1
  rw [wheel43_prime_factors] at h
  push_cast at h
  exact ⟨by linarith only [split, nonneg], by linarith only [split, sup, h]⟩
end
end WheelCert
namespace AtomTuples
noncomputable section
open Finset LogSplit LogShort
open scoped ArithmeticFunction.zeta
abbrev Atom (B : ℕ) := {a : Fin (B + 1) // 1 < a.val ∧ a.val.Coprime wheel43}
def value {B : ℕ} (a : Atom B) : ℕ := a.val.val
theorem value_pos {B : ℕ} (a : Atom B) : 0 < value a := Nat.zero_lt_one.trans a.prop.1
theorem value_ge_47 {B : ℕ} (a : Atom B) : 47 ≤ value a := by
  by_contra! h
  have eq := small_coprime_wheel43 ⟨value a, h⟩ a.prop.2
  have gt1 : 1 < value a := a.prop.1
  dsimp only at eq
  omega
abbrev Tuple (B k : ℕ) := Fin k → Atom B
def product {B k : ℕ} (t : Tuple B k) : ℕ := ∏ i, value (t i)
def index {B k : ℕ} (bin : ℕ → ℕ) (t : Tuple B k) : ℕ := ∑ i, bin (value (t i))
theorem product_coprime {B k : ℕ} (t : Tuple B k) : (product t).Coprime wheel43 := by
  unfold product
  exact Nat.Coprime.prod_left fun i _ => (t i).prop.2
def point (m : ℕ+) : AF :=
  ⟨fun n ↦ if (m : ℕ) = n then 1 else 0, by simp [m.property.ne']⟩
private theorem point_mul (m n : ℕ+) : point (m * n) = point m * point n := by
  ext x
  rw [ArithmeticFunction.mul_apply]
  change (if (m : ℕ) * n = x then (1 : ℝ) else 0) =
    ∑ p ∈ x.divisorsAntidiagonal, (if (m : ℕ) = p.1 then 1 else 0) * (if (n : ℕ) = p.2 then 1 else 0)
  by_cases h : (m : ℕ) * n = x
  · subst x
    have hm : ((m : ℕ), (n : ℕ)) ∈ ((m : ℕ) * n).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.mul_ne_zero m.property.ne' n.property.ne'⟩
    rw [Finset.sum_eq_single_of_mem _ hm]
    · simp
    · rintro ⟨u, v⟩ _ hne
      by_cases hu : (m : ℕ) = u
      · have hv : (n : ℕ) ≠ v := by rintro rfl; exact hne (by simp [hu])
        simp [hv]
      · simp [hu]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    rintro ⟨u, v⟩ huv
    have hprod : u * v = x := (Nat.mem_divisorsAntidiagonal.mp huv).1
    by_cases hu : (m : ℕ) = u
    · have hv : (n : ℕ) ≠ v := fun hv ↦ h (by simpa [hu, hv] using hprod)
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
  | insert i S hi ih => simp [hi, ArithmeticFunction.add_apply, ih]
private theorem atoms_eq (B : ℕ) (hB : 1 ≤ B) :
    atoms B = ∑ a : Atom B, pointHom (atomPos a) := by
  classical
  ext n
  rw [sum_at]
  change (if n ≤ B then if n.Coprime wheel43 then (ζ : AF) n else 0 else 0) - (1 : AF) n =
    ∑ a : Atom B, if value a = n then (1 : ℝ) else 0
  by_cases hn : 1 < n ∧ n ≤ B ∧ n.Coprime wheel43
  · let a : Atom B := ⟨⟨n, by omega⟩, hn.1, hn.2.2⟩
    rw [Finset.sum_eq_single a]
    · simp [a, value, hn.2.1, hn.2.2, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, show n ≠ 1 by omega, show n ≠ 0 by omega]
    · intro b _ hb
      apply if_neg
      intro he
      exact hb (Subtype.ext (Fin.ext he))
    · simp
  · rw [Finset.sum_eq_zero]
    · by_cases h0 : n = 0
      · simp [h0]
      by_cases h1 : n = 1
      · simp [h1, hB, ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply]
      split_ifs <;> simp_all [ArithmeticFunction.one_apply] <;> omega
    · intro a _
      apply if_neg
      rintro rfl
      exact hn ⟨a.prop.1, by have h := a.val.isLt; unfold value; omega, a.prop.2⟩
theorem power_as_tuples (B k n : ℕ) (hB : 1 ≤ B) :
    (atoms B ^ k) n = ∑ t : Tuple B k, if product t = n then (1 : ℝ) else 0 := by
  rw [atoms_eq B hB, Fintype.sum_pow, sum_at]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← map_prod]
  change (if ((∏ i, atomPos (t i) : ℕ+) : ℕ) = n then (1 : ℝ) else 0) = _
  change (if PNat.coeMonoidHom (∏ i, atomPos (t i)) = n then (1 : ℝ) else 0) = _
  rw [map_prod]
  rfl
theorem weighted_power_as_tuples (q B k x c : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ (Finset.range (x + 1)).filter (fun n ↦ Nat.mod n q = Nat.mod c q),
      Real.log n * (atoms B ^ k) n) =
    ∑ t : Tuple B k, if product t ≤ x ∧ Nat.mod (product t) q = Nat.mod c q
      then Real.log (product t) else 0 := by
  classical
  simp_rw [power_as_tuples _ _ _ hB, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
end
end AtomTuples
namespace BinTransfer
noncomputable section
open Finset AtomTuples
open scoped Polynomial
abbrev Lanes (q : ℕ) := MonoidAlgebra ℕ (ZMod q)
def binPoly (q B : ℕ) (bin : ℕ → ℕ) : (Lanes q)[X] :=
  ∑ a : Atom B, Polynomial.C (MonoidAlgebra.of ℕ (ZMod q) (value a)) *
    Polynomial.X ^ bin (value a)
def count (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) : ℕ :=
  (((binPoly q B bin ^ k).coeff i).coeff) c
theorem count_tuples (q B : ℕ) (bin : ℕ → ℕ) (k c i : ℕ) :
    count q B bin k c i = ∑ t : Tuple B k,
      if index bin t = i ∧ Nat.mod (product t) q = Nat.mod c q then 1 else 0 := by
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
  by_cases hi : i = index bin t
  · simp only [show i = ∑ j, bin (value (t j)) from hi, if_pos rfl, index, true_and]
    simp [MonoidAlgebra.of_apply, Finsupp.single_apply, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, eq_comm] <;> rfl
  · have hn : i ≠ ∑ j, bin (value (t j)) := hi
    simp [hn, Ne.symm hn, index]
theorem count_one_eq_card (q B : ℕ) (bin : ℕ → ℕ) (c i : ℕ) :
    count q B bin 1 c i =
      ((Icc 2 B).filter (fun m => m.Coprime LogShort.wheel43 ∧ bin m = i ∧
        Nat.mod m q = Nat.mod c q)).card := by
  classical
  rw [count_tuples]
  let S := (univ : Finset (Tuple B 1)).filter
    (fun t => index bin t = i ∧ Nat.mod (product t) q = Nat.mod c q)
  rw [← Finset.card_filter]
  change S.card = _
  apply Finset.card_bij (fun t _ => value (t 0))
  · intro t ht
    obtain ⟨_, hi, hmod⟩ := Finset.mem_filter.mp ht
    have h1 : 1 < value (t 0) := (t 0).prop.1
    have h2 : value (t 0) < B + 1 := (t 0).val.isLt
    have hc := (t 0).prop.2
    have hind : index bin t = bin (value (t 0)) := by simp [index]
    have hprod : product t = value (t 0) := by simp [product]
    rw [hind] at hi
    rw [hprod] at hmod
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc, hi, hmod⟩
  · intro t1 _ t2 _ heq
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact Subtype.ext (Fin.ext heq)
  · intro m hm
    obtain ⟨hI, hc, hi, hmod⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm2, hmB⟩ := Finset.mem_Icc.mp hI
    let a : Atom B := ⟨⟨m, by omega⟩, by show 1 < m; omega, hc⟩
    refine ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
    · simpa [index, a, value] using hi
    · simpa [product, a, value] using hmod
theorem prim_weighted_count_eq {f q B : ℕ} (hq : 0 < q) (hf : 0 < f)
    (hfq : f ∣ q) (hqw : q ∣ LogShort.wheel43) (bin : ℕ → ℕ) (k i : ℕ) (w : ℕ → ℤ)
    (hw : ∀ x y, x % f = y % f → w x = w y) :
    ∑ c ∈ (range q).filter (fun c => c.Coprime q), w c * (count q B bin k c i : ℤ) =
    ∑ c ∈ (range f).filter (fun c => c.Coprime f), w c * (count f B bin k c i : ℤ) := by
  classical
  have step (m : ℕ) (hm : 0 < m) (hmw : m ∣ LogShort.wheel43) :
      ∑ c ∈ (range m).filter (fun c => c.Coprime m), w c * (count m B bin k c i : ℤ) =
        ∑ t : Tuple B k, if index bin t = i then w (product t % m) else 0 := by
    simp_rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hcop : (product t % m).Coprime m := by
      have h1 : (product t).Coprime m := (product_coprime t).coprime_dvd_right hmw
      change (product t % m).gcd m = 1
      rw [← Nat.gcd_rec]
      exact h1.symm
    have hmem : product t % m ∈ (range m).filter (fun c => c.Coprime m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), hcop⟩
    by_cases hi : index bin t = i
    · rw [ite_eq_left hi]
      rw [Finset.sum_eq_single_of_mem _ hmem]
      · have hmm : Nat.mod (product t % m) m = Nat.mod (product t) m := by
          change product t % m % m = product t % m
          exact Nat.mod_mod _ _
        simp [hi, hmm]
      · intro c hc hne
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
        have hcm : Nat.mod c m = c := Nat.mod_eq_of_lt hlt
        have htm : Nat.mod (product t) m = product t % m := rfl
        rw [hcm, htm]
        simp [hi, Ne.symm hne]
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun c _ => by simp [hi]
  rw [step q hq hqw, step f hf (hfq.trans hqw)]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hi : index bin t = i
  · simp only [ite_eq_left hi]
    exact hw _ _ (by rw [Nat.mod_mod_of_dvd (product t) hfq, Nat.mod_mod])
  · simp only [ite_eq_right hi]
theorem weighted_counts (q B : ℕ) (bin : ℕ → ℕ) (k c : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ S, w i * (count q B bin k c i : ℝ) =
      ∑ t : Tuple B k,
        if index bin t ∈ S ∧ Nat.mod (product t) q = Nat.mod c q then w (index bin t) else 0 := by
  classical
  simp_rw [count_tuples, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hc : Nat.mod (product t) q = Nat.mod c q
  · simp [hc, Finset.sum_ite_eq]
  · simp [hc]
def binGood (R : ℕ+) (B : ℕ) (bin : ℕ → ℕ) : Prop :=
  ∀ a : Atom B, (bin (value a) : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log (value a) ∧
    Real.log (value a) ≤ ((bin (value a) : ℝ) + 1) / ((R : ℕ) : ℝ)
def lowWeight (R : ℕ+) (_k i : ℕ) : ℝ := (i : ℝ) / ((R : ℕ) : ℝ)
def highWeight (R : ℕ+) (k i : ℕ) : ℝ := ((i : ℝ) + k) / ((R : ℕ) : ℝ)
theorem log_bounds {R : ℕ+} {B : ℕ} {bin : ℕ → ℕ} (good : binGood R B bin) {k : ℕ} (t : Tuple B k) :
    lowWeight R k (index bin t) ≤ Real.log (product t) ∧
      Real.log (product t) ≤ highWeight R k (index bin t) := by
  have hlog : Real.log (product t) = ∑ i, Real.log (value (t i)) := by
    simp only [product, Nat.cast_prod]
    rw [Real.log_prod (fun j _ ↦ Nat.cast_ne_zero.mpr (value_pos (t j)).ne')]
  have lo := Finset.sum_le_sum (s := univ) (fun i _ ↦ (good (t i)).1)
  have hi := Finset.sum_le_sum (s := univ) (fun i _ ↦ (good (t i)).2)
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lo hi
  rw [hlog]
  simp only [lowWeight, highWeight, index, Nat.cast_sum]
  constructor <;> first | simpa using lo | simpa using hi
private theorem product_pos {B k : ℕ} (t : Tuple B k) : 0 < product t :=
  Finset.prod_pos fun i _ ↦ value_pos (t i)
theorem weighted_power_bounds {R : ℕ+} {q B k c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x)
    {bin : ℕ → ℕ} (good : binGood R B bin)
    (lo : (j : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log x) (hi : Real.log x < ((j : ℝ) + 1) / ((R : ℕ) : ℝ)) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n ↦ Nat.mod n q = Nat.mod c q),
      Real.log n * (LogShort.atoms B ^ k) n
    (∑ i ∈ (range (j + 1)).filter (fun i ↦ i + k ≤ j), lowWeight R k i * (count q B bin k c i : ℝ)) ≤ mass ∧
    mass ≤ ∑ i ∈ range (j + 1), highWeight R k i * (count q B bin k c i : ℝ) := by
  classical
  dsimp only
  rw [weighted_power_as_tuples q B k x c hB, weighted_counts, weighted_counts]
  have hs : 0 < ((R : ℕ) : ℝ) := by exact_mod_cast R.2
  have transfer (t : Tuple B k) : (index bin t + k ≤ j → product t ≤ x) ∧
      (product t ≤ x → index bin t ≤ j) := by
    have hh := log_bounds good t
    have hp : (0 : ℝ) < product t := by exact_mod_cast product_pos t
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    constructor
    · intro H
      have hr : (index bin t : ℝ) + k ≤ j := by exact_mod_cast H
      have HL : Real.log (product t) ≤ Real.log x :=
        hh.2.trans ((div_le_div_of_nonneg_right hr hs.le).trans lo)
      exact_mod_cast (Real.log_le_log_iff hp hx').1 HL
    · intro H
      have HL := Real.log_le_log hp (show (product t : ℝ) ≤ x by exact_mod_cast H)
      by_contra! HH
      have hr : (j : ℝ) + 1 ≤ index bin t := by exact_mod_cast (show j + 1 ≤ index bin t by omega)
      exact (not_lt_of_ge ((div_le_div_of_nonneg_right hr hs.le).trans (hh.1.trans HL))) hi
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    by_cases H : index bin t + k ≤ j ∧ Nat.mod (product t) q = Nat.mod c q
    · simp [H.1, H.2, show index bin t ≤ j by omega, (transfer t).1 H.1, (log_bounds good t).1]
    · split_ifs <;> first | omega | exact Real.log_nonneg (by exact_mod_cast product_pos t) | simp_all
  · simp only [Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with h h' h'
    · exact (log_bounds good t).2
    · exact (h' ⟨(transfer t).2 h.1, h.2⟩).elim
    · unfold highWeight; positivity
    · rfl
def logBin (R : ℕ+) (n : ℕ) : ℕ := ⌊((R : ℕ) : ℝ) * Real.log (n : ℝ)⌋₊
theorem logBin_bounds (R : ℕ+) {n : ℕ} (hn : 0 < n) :
    (logBin R n : ℝ) / (R : ℕ) ≤ Real.log n ∧
      Real.log n < ((logBin R n : ℝ) + 1) / (R : ℕ) := by
  have hr : 0 < ((R : ℕ) : ℝ) := by exact_mod_cast R.2
  have hz := mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ)))
  unfold logBin
  rw [div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm (Real.log _)]
  exact ⟨Nat.floor_le hz, Nat.lt_floor_add_one _⟩
theorem logBin_good (R : ℕ+) (B : ℕ) : binGood R B (logBin R) := by
  intro a
  obtain ⟨h₁, h₂⟩ := logBin_bounds R (AtomTuples.value_pos a)
  exact ⟨h₁, h₂.le⟩
end
end BinTransfer
namespace ShortMass
noncomputable section
open BinTransfer Finset
def lo (R : ℕ+) (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ (range (j + 1)).filter (fun i ↦ i + k ≤ j),
    lowWeight R k i * (count q B bin k c i : ℝ)
def hi (R : ℕ+) (q B : ℕ) (bin : ℕ → ℕ) (k c j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), highWeight R k i * (count q B bin k c i : ℝ)
def shortWeight (m : ℕ) : ℝ := (-1 : ℝ) ^ m / (m + 1 : ℝ)
def bound (R : ℕ+) (upper : Bool) (q B : ℕ) (bin : ℕ → ℕ) (c j : ℕ) : ℝ :=
  ∑ m ∈ range LogShort.terms, shortWeight m *
    (if upper = decide (0 ≤ shortWeight m) then hi R q B bin (m + 1) c j else lo R q B bin (m + 1) c j)
theorem short_mass_bounds {R : ℕ+} {q B c x j : ℕ} (hB : 1 ≤ B) (hx : 0 < x) {bin : ℕ → ℕ}
    (good : binGood R B bin)
    (jl : (j : ℝ) / ((R : ℕ) : ℝ) ≤ Real.log x) (jh : Real.log x < ((j : ℝ) + 1) / ((R : ℕ) : ℝ)) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n ↦ Nat.mod n q = Nat.mod c q),
      ∑ m ∈ range LogShort.terms, (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (LogShort.atoms B ^ (m + 1)) n
    bound R false q B bin c j ≤ mass ∧ mass ≤ bound R true q B bin c j := by
  dsimp only
  let f := (range (x + 1)).filter (fun n ↦ Nat.mod n q = Nat.mod c q)
  let v := fun m ↦ ∑ n ∈ f, Real.log n * (LogShort.atoms B ^ (m + 1)) n
  let sm := fun n : ℕ ↦ ∑ m ∈ range LogShort.terms,
    (-1 : ℝ) ^ m / ((m : ℝ) + 1) * Real.log n * (LogShort.atoms B ^ (m + 1)) n
  have eq : (∑ n ∈ f, sm n) = ∑ m ∈ range LogShort.terms, shortWeight m * v m := by
    simp only [sm, shortWeight, v, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change bound R false q B bin c j ≤ (∑ n ∈ f, sm n) ∧
    (∑ n ∈ f, sm n) ≤ bound R true q B bin c j
  rw [eq]
  have H (m : ℕ) (_hm : m ∈ range LogShort.terms) :
      lo R q B bin (m + 1) c j ≤ v m ∧ v m ≤ hi R q B bin (m + 1) c j :=
    weighted_power_bounds (q := q) (c := c) hB hx good jl jh
  constructor <;> apply Finset.sum_le_sum <;> intro m hm
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).1 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).2 (le_of_not_ge h)
  · by_cases h : 0 ≤ shortWeight m
    · simpa [h] using mul_le_mul_of_nonneg_left (H m hm).2 h
    · simpa [h] using mul_le_mul_of_nonpos_left (H m hm).1 (le_of_not_ge h)
end
end ShortMass
namespace Density
open Finset
noncomputable def points (q w a : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ Nat.mod n q = a)
noncomputable def count (q w a : ℕ) (t : ℝ) : ℕ := (points q w a t).card
private theorem mem_points {q w a n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    n ∈ points q w a t ↔ 0 < n ∧ (n : ℝ) ≤ t ∧ n.Coprime w ∧ Nat.mod n q = a := by
  simp only [points, mem_filter, mem_Icc, Nat.le_floor_iff ht]
  tauto
theorem split {q w p a b : ℕ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hb : b < q) (hab : Nat.mod (p * b) q = a) {t : ℝ} (ht : 0 ≤ t) :
    count q w a t = count q (w * p) a t + count q w b (t / p) := by
  classical
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have ht' : 0 ≤ t / p := div_nonneg ht pp.le
  have kept : (points q w a t).filter (fun n => ¬ p ∣ n) = points q (w * p) a t := by
    ext n
    simp only [mem_filter, mem_points ht, Nat.coprime_mul_iff_right]
    have e : n.Coprime p ↔ ¬ p ∣ n := Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    tauto
  have product (m : ℕ) : p * m ∈ points q w a t ↔ m ∈ points q w b (t / p) := by
    have e : Nat.mod (p * m) q = a ↔ Nat.mod m q = b := by
      have h : (p * m ≡ p * b [MOD q]) ↔ (m ≡ b [MOD q]) :=
        ⟨Nat.ModEq.cancel_left_of_coprime hq.symm, fun z => z.mul_left p⟩
      change Nat.mod (p * m) q = Nat.mod (p * b) q ↔ Nat.mod m q = Nat.mod b q at h
      simpa only [hab, mod_of_lt hb] using h
    rw [mem_points ht, mem_points ht', Nat.cast_mul, Nat.coprime_mul_iff_left,
      le_div_iff₀ pp, mul_comm (m : ℝ) (p : ℝ), e]
    simp [hp.pos]
    exact fun _ _ _ _ => hw
  have removed : (points q w b (t / p)).card = ((points q w a t).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; exact mem_filter.mpr ⟨(product m).mpr hm, dvd_mul_right _ _⟩
    · intro m _ n _ e; exact Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro n hn
      obtain ⟨hh, m, rfl⟩ := mem_filter.mp hn
      exact ⟨m, (product m).mp hh, rfl⟩
  unfold count
  rw [← kept, removed, add_comm]
  exact (card_filter_add_card_filter_not (fun n => p ∣ n)).symm
def ErrorBound (q w : ℕ) (ρ E : ℝ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ t : ℝ, 0 ≤ t → |(count q w a t : ℝ) - ρ * t| ≤ E
def Invertible (q p : ℕ) : Prop :=
  ∀ a : Fin q, a.val.Coprime q → ∃ b : Fin q, b.val.Coprime q ∧ Nat.mod (p * b.val) q = a.val
instance (q p : ℕ) : Decidable (Invertible q p) := by unfold Invertible; infer_instance
theorem lift {q w p : ℕ} {ρ E : ℝ} (hp : p.Prime) (hw : p.Coprime w) (hq : p.Coprime q)
    (hi : Invertible q p) (prev : ErrorBound q w ρ E) :
    ErrorBound q (w * p) (ρ * (1 - 1 / (p : ℝ))) (2 * E) := by
  intro a ha hc t ht
  obtain ⟨b, hb, hab⟩ := hi ⟨a, ha⟩ hc
  have lhs := abs_le.mp (prev a ha hc t ht)
  have rhs := abs_le.mp (prev b.val b.isLt hb (t / p) (div_nonneg ht (Nat.cast_nonneg _)))
  have eq : (count q w a t : ℝ) = (count q (w * p) a t : ℝ) + (count q w b.val (t / p) : ℝ) := by
    exact_mod_cast split hp hw hq b.isLt hab ht
  rw [show ρ * (1 - 1 / (p : ℝ)) * t = ρ * t - ρ * (t / p) by ring]
  exact abs_le.mpr ⟨by linarith only [eq, lhs.1, rhs.2], by linarith only [eq, lhs.2, rhs.1]⟩
def hit (q P a n : ℕ) : ℕ := if Nat.mod n q = a ∧ n.Coprime P then 1 else 0
def before (q P a n : ℕ) : ℕ := ∑ i ∈ range n, hit q P a i
private theorem periodic (q P a n : ℕ) (hd : q ∣ P) :
    before q P a (P + n) = before q P a P + before q P a n := by
  have eq (j : ℕ) : hit q P a (P + j) = hit q P a j := by
    have e : Nat.mod (P + j) q = Nat.mod j q := by rw [mod_add, mod_of_dvd hd, zero_add, mod_mod]
    have c : (P + j).Coprime P ↔ j.Coprime P := by
      simp [Nat.coprime_iff_gcd_eq_one, Nat.add_comm P j, Nat.gcd_add_self_left]
    simp only [hit, e, c]
  simp only [before, sum_range_add, eq]
private theorem cycles (q P a k r : ℕ) (hd : q ∣ P) :
    before q P a (k * P + r) = k * before q P a P + before q P a r := by
  induction k with
  | zero => simp
  | succ k ih => rw [show (k + 1) * P + r = P + (k * P + r) by ring, periodic q P a _ hd, ih]; ring
private theorem count_eq (q P a : ℕ) (hP : 1 < P) (t : ℝ) :
    count q P a t = before q P a (⌊t⌋₊ + 1) := by
  have eq : (Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime P ∧ Nat.mod n q = a) =
      (range (⌊t⌋₊ + 1)).filter (fun n => Nat.mod n q = a ∧ n.Coprime P) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    by_cases h0 : n = 0
    · subst n; simp [Nat.ne_of_gt hP]
    · constructor
      · rintro ⟨⟨_, h⟩, c, r⟩; exact ⟨by omega, r, c⟩
      · rintro ⟨h, r, c⟩; exact ⟨⟨by omega, by omega⟩, c, r⟩
  simp only [count, points, eq, card_filter, before, hit]
def bounds (P T E n v : ℕ) : Prop := P * v ≤ T * n + E ∧ T * (n + 1) ≤ P * v + E
private instance (P T E n v : ℕ) : Decidable (bounds P T E n v) := by unfold bounds; infer_instance
private def walk (q P a T E : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, v => decide (v = T)
  | k + 1, i, v =>
    let v' := v + hit q P a i
    decide (bounds P T E i v') && walk q P a T E k (i + 1) v'
private theorem walk_sound (q P a T E k i : ℕ) (h : walk q P a T E k i (before q P a i)) :
    before q P a (i + k) = T ∧ ∀ j, i ≤ j → j < i + k → bounds P T E j (before q P a (j + 1)) := by
  induction k generalizing i with
  | zero => exact ⟨by simpa [walk] using h, by intro j hl hu; omega⟩
  | succ k ih =>
    have step : before q P a (i + 1) = before q P a i + hit q P a i := by simp [before, sum_range_succ]
    simp only [walk, Bool.and_eq_true_iff, decide_eq_true_eq, ← step] at h
    obtain ⟨last, all⟩ := ih (i + 1) h.2
    refine ⟨by simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using last, ?_⟩
    intro j hl hu
    by_cases e : j = i
    · simpa [e] using h.1
    · exact all j (by omega) (by omega)
def baseCheck (q P T E : ℕ) : Bool := (List.range q).all (fun a =>
  !decide (a.Coprime q) || walk q P a T E P 0 0)
theorem base_sound {q P T E : ℕ} (hP : 1 < P) (hd : q ∣ P) (ok : baseCheck q P T E) :
    ErrorBound q P ((T : ℝ) / P) ((E : ℝ) / P) := by
  intro a ha hc t ht
  have chk := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || _) = true at chk
  simp [hc] at chk
  have h := walk_sound q P a T E P 0 (by simpa [before] using chk)
  simp only [zero_add] at h
  let m := ⌊t⌋₊
  let k := m / P
  let r := Nat.mod m P
  have hm : k * P + r = m := Nat.div_add_mod' m P
  have hr : r < P := Nat.mod_lt _ (by omega)
  have ff := h.2 r (Nat.zero_le _) hr
  have he : before q P a (m + 1) = k * T + before q P a (r + 1) := by
    rw [← hm, Nat.add_assoc, cycles _ _ _ _ _ hd, h.1]
  have bb : P * before q P a (m + 1) ≤ T * m + E ∧ T * (m + 1) ≤ P * before q P a (m + 1) + E := by
    rw [he, ← hm]
    obtain ⟨low, high⟩ := ff
    constructor <;> nlinarith only [low, high]
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have b1 : (P : ℝ) * (before q P a (m + 1) : ℝ) ≤ (T : ℝ) * m + E := by exact_mod_cast bb.1
  have b2 : (T : ℝ) * ((m : ℝ) + 1) ≤ (P : ℝ) * (before q P a (m + 1) : ℝ) + E := by exact_mod_cast bb.2
  have tm : (m : ℝ) ≤ t := Nat.floor_le ht
  have mt : t ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  rw [count_eq _ _ _ hP]
  change |(before q P a (m + 1) : ℝ) - _ * t| ≤ _
  rw [abs_le]
  constructor
  · field_simp [hp.ne']
    nlinarith only [b2, mul_le_mul_of_nonneg_left mt (Nat.cast_nonneg T)]
  · field_simp [hp.ne']
    nlinarith only [b1, mul_le_mul_of_nonneg_left tm (Nat.cast_nonneg T)]
end Density
namespace LogAbel
noncomputable section
open MeasureTheory Finset intervalIntegral
open scoped Interval
def count (c : ℕ → ℝ) (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
theorem weighted (c : ℕ → ℝ) {b u ρ E L : ℝ} (hb : 0 < b) (hu : b ≤ u)
    (hlog : 0 ≤ L + Real.log u)
    (h : ∀ t ∈ Set.Icc b u, |count c t - ρ * t| ≤ E) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * c k) -
      ((L + Real.log u) * ρ * u - (L + Real.log b) * count c b - ρ * (u - b))| ≤
      E * (L + Real.log u + Real.log (u / b)) := by
  have hup : 0 < u := hb.trans_le hu
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc b u) :=
    continuousOn_id.inv₀ fun t ht => (hb.trans_le ht.1).ne'
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc b u) volume := hc.integrableOn_Icc
  have hd : deriv (fun t : ℝ => L + Real.log t) = fun t => t⁻¹ := by
    ext t
    simp [Real.deriv_log]
  have abel := sum_mul_eq_sub_sub_integral_mul (f := fun t : ℝ => L + Real.log t) c hb.le hu
    (fun t ht => ((Real.hasDerivAt_log (hb.trans_le ht.1).ne').const_add L).differentiableAt) (hd ▸ hi)
  rw [hd, ← intervalIntegral.integral_of_le hu] at abel
  change _ = (L + Real.log u) * count c u - (L + Real.log b) * count c b -
    ∫ t in b..u, t⁻¹ * count c t at abel
  have intR : IntervalIntegrable (fun t : ℝ => t⁻¹ * count c t) volume b u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 (integrableOn_mul_sum_Icc c hb.le hi)
  have intE : IntervalIntegrable (fun t : ℝ => E * t⁻¹) volume b u :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 hi).const_mul E
  have con : IntervalIntegrable (fun _ : ℝ => ρ) volume b u := intervalIntegrable_const
  have estimates (t : ℝ) (ht : t ∈ Set.Icc b u) :
      ρ - E * t⁻¹ ≤ t⁻¹ * count c t ∧ t⁻¹ * count c t ≤ ρ + E * t⁻¹ := by
    rcases abs_le.mp (h t ht) with ⟨low, high⟩
    have pos := hb.trans_le ht.1
    have hcanc : t * t⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    have hid : ρ * (t * t⁻¹) = ρ := by rw [hcanc, mul_one]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right low (inv_nonneg.mpr pos.le), hid]
    · nlinarith only [mul_le_mul_of_nonneg_right high (inv_nonneg.mpr pos.le), hid]
  have ilo := integral_mono_on hu (con.sub intE) intR (fun t ht => (estimates t ht).1)
  have ihi := integral_mono_on hu intR (con.add intE) (fun t ht => (estimates t ht).2)
  have eval : (∫ t in b..u, E * t⁻¹) = E * Real.log (u / b) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hb hup]
  simp only [intervalIntegral.integral_sub con intE, intervalIntegral.integral_add con intE,
    intervalIntegral.integral_const, smul_eq_mul, eval] at ilo ihi
  rcases abs_le.mp (h u ⟨hu, le_rfl⟩) with ⟨low, high⟩
  rw [abel]
  exact abs_le.mpr ⟨by linarith only [mul_le_mul_of_nonneg_left low hlog, ihi],
    by linarith only [mul_le_mul_of_nonneg_left high hlog, ilo]⟩
end
end LogAbel
namespace Long
open Finset WheelCert LogShort LogSplit Density
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
def divs (B x : ℕ) : Finset ℕ := (Icc 1 (x / B)).filter (fun d => d.Coprime wheel43)
def factors (B n : ℕ) : Finset (ℕ × ℕ) := n.divisorsAntidiagonal.filter (fun dm =>
  B < dm.2 ∧ dm.1.Coprime wheel43 ∧ dm.2.Coprime wheel43)
theorem mass_eq (B n : ℕ) : long B n = ∑ dm ∈ factors B n,
    (μ dm.1 : ℝ) * Real.log (dm.1 * dm.2 : ℕ) := by
  change ((rough wheel43 μ * largeFactors (rough wheel43 ζ) B) n) * Real.log n = _
  rw [ArithmeticFunction.mul_apply, Finset.sum_mul, factors, sum_filter]
  apply sum_congr rfl
  rintro ⟨d, m⟩ h
  obtain ⟨eq, hn⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change d * m = n at eq
  have hm : m ≠ 0 := by intro z; simp [z] at eq; omega
  change (if d.Coprime wheel43 then (μ d : ℝ) else 0) *
      ((if m.Coprime wheel43 then ((ζ m : ℕ) : ℝ) else 0) -
       (if m ≤ B then (if m.Coprime wheel43 then ((ζ m : ℕ) : ℝ) else 0) else 0)) * Real.log n =
    (if B < m ∧ d.Coprime wheel43 ∧ m.Coprime wheel43 then (μ d : ℝ) * Real.log (d * m : ℕ) else 0)
  have hz : (ζ m : ℕ) = 1 := by simp [ArithmeticFunction.zeta_apply, hm]
  by_cases hB : m ≤ B
  · simp [hB, Nat.not_lt.mpr hB]
  · by_cases hd : d.Coprime wheel43 <;> by_cases hc : m.Coprime wheel43 <;>
      simp [hB, Nat.lt_of_not_ge hB, hd, hc, hz, eq]
    rw [ite_eq_left hc, ite_eq_left hd, ite_eq_left ⟨hd, hc⟩]
def mults (q B x d a : ℕ) : Finset ℕ :=
  (Ioc B (x / d)).filter (fun m => m.Coprime wheel43 ∧ Nat.mod (d * m) q = a)
theorem sum_eq (q B a x : ℕ) (hB : 0 < B) :
    (∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long B n) =
      ∑ d ∈ divs B x, (μ d : ℝ) * ∑ m ∈ mults q B x d a, Real.log (d * m : ℕ) := by
  classical
  let rows := (range (x + 1)).filter (fun n => Nat.mod n q = a)
  let pairs := rows.biUnion (factors B)
  let weight := fun dm : ℕ × ℕ => (μ dm.1 : ℝ) * Real.log (dm.1 * dm.2 : ℕ)
  have unique : (↑rows : Set ℕ).PairwiseDisjoint (factors B) := by
    intro n _ k _ hnk
    apply Finset.disjoint_left.mpr
    intro dm hn hk
    exact hnk ((Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hn).1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hk).1).1)
  have fibers (dm : ℕ × ℕ) : dm ∈ pairs ↔ dm.1 ∈ divs B x ∧ dm.2 ∈ mults q B x dm.1 a := by
    obtain ⟨d, m⟩ := dm
    change (d, m) ∈ rows.biUnion (factors B) ↔ _
    simp only [mem_biUnion, rows, mem_filter, mem_range, factors, Nat.mem_divisorsAntidiagonal,
      divs, mults, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨n, ⟨hx, hr⟩, ⟨prod, hn⟩, hm, hd, hc⟩
      subst n
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun z => hn (by simp [z]))
      have hdx : d * B ≤ x := (Nat.mul_le_mul_left d hm.le).trans (by omega)
      have hmx : m * d ≤ x := by rw [Nat.mul_comm]; omega
      exact ⟨⟨⟨hdpos, (Nat.le_div_iff_mul_le hB).mpr hdx⟩, hd⟩,
        ⟨⟨hm, (Nat.le_div_iff_mul_le hdpos).mpr hmx⟩, hc, hr⟩⟩
    · rintro ⟨⟨⟨hdp, hdx⟩, hd⟩, ⟨⟨hm, hmx⟩, hc, hr⟩⟩
      have pos : 0 < d * m := Nat.mul_pos hdp (by omega)
      have lim := (Nat.le_div_iff_mul_le (show 0 < d from hdp)).mp hmx
      rw [Nat.mul_comm] at lim
      exact ⟨d * m, ⟨by omega, hr⟩, ⟨rfl, pos.ne'⟩, hm, hd, hc⟩
  calc
    _ = ∑ n ∈ rows, ∑ dm ∈ factors B n, weight dm := by simp_rw [mass_eq]; rfl
    _ = ∑ dm ∈ pairs, weight dm := (sum_biUnion unique).symm
    _ = ∑ d ∈ divs B x, ∑ m ∈ mults q B x d a, weight (d, m) :=
      sum_finset_product pairs (divs B x) (fun d => mults q B x d a) fibers
    _ = _ := by simp only [mul_sum]; rfl
noncomputable def mainTerm (B x d : ℕ) : ℝ :=
  (x : ℝ) / d * (Real.log x - 1) - B * (Real.log ((d : ℝ) * B) - 1)
def nonzeroDivs (B x : ℕ) : Finset ℕ := (divs B x).filter fun d => μ d ≠ 0
end Long
namespace SharpLong
open Finset WheelCert LogShort LogSplit Density Long
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
def AtEndpoint (q w : ℕ) (ρ b e : ℝ) : Prop :=
  ∀ a < q, a.Coprime q → |(count q w a b : ℝ) - ρ * b| ≤ e
private theorem inverse (q d : ℕ) (hq : 0 < q) (hc : d.Coprime q) : Invertible q d := by
  letI : NeZero q := ⟨hq.ne'⟩
  intro a ha
  let u := (ZMod.unitOfCoprime d hc)⁻¹ * ZMod.unitOfCoprime a.val ha
  refine ⟨⟨(u : ZMod q).val, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, ?_⟩
  change Nat.mod (d * (u : ZMod q).val) q = a.val
  rw [← val_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  have eu : (d : ZMod q) * (u : ZMod q) = (a.val : ZMod q) := by
    rw [← ZMod.coe_unitOfCoprime d hc, ← ZMod.coe_unitOfCoprime a.val ha, ← Units.val_mul]
    simp [u]
  rw [eu, ZMod.val_natCast_of_lt a.isLt]
private def indicator (q w a m : ℕ) : ℝ := if m.Coprime w ∧ Nat.mod m q = a then 1 else 0
private theorem count_indicator {q w a : ℕ} (hw : 1 < w) (t : ℝ) :
    LogAbel.count (indicator q w a) t = (count q w a t : ℝ) := by
  have sets : ((Finset.Icc 0 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ Nat.mod n q = a)) =
      (Finset.Icc 1 ⌊t⌋₊).filter (fun n => n.Coprime w ∧ Nat.mod n q = a) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    by_cases z : n = 0
    · subst n; simp [Nat.ne_of_gt hw]
    · omega
  unfold LogAbel.count indicator count points
  rw [Finset.sum_boole, sets]
theorem weight_general {q w a : ℕ} {ρ E b u L E₀ D r s : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hr : 0 < r) (hD : (r + s) * E + r * E₀ ≤ r * D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b)
    (ratio : r * Real.log (u / b) ≤ s * (L + Real.log u)) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicator q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤ D * (L + Real.log u) := by
  have hmu := Real.log_le_log hb hu
  have lu : 0 ≤ L + Real.log u := by linarith only [hmu, hL]
  have h := LogAbel.weighted (indicator q w a) hb hu lu (ρ := ρ) (E := E) (fun t ht => by
    rw [count_indicator hw]; exact den a ha hc t (hb.le.trans ht.1))
  rw [count_indicator hw] at h
  obtain ⟨el, er⟩ := abs_le.mp h
  obtain ⟨bl, br⟩ := abs_le.mp (ep a ha hc)
  have rlog : Real.log (u / b) ≤ (s / r) * (L + Real.log u) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith only [ratio]
  have hD' : (1 + s / r) * E + E₀ ≤ D := by
    have h1 : (1 + s / r) * E + E₀ = ((r + s) * E + r * E₀) / r := by field_simp
    rw [h1, div_le_iff₀ hr]
    linarith only [hD]
  have budget : E * (L + Real.log u + Real.log (u / b)) + E₀ * (L + Real.log b) ≤
      D * (L + Real.log u) := by
    nlinarith only [mul_le_mul_of_nonneg_left rlog hE, mul_le_mul_of_nonneg_left hmu he,
      mul_le_mul_of_nonneg_right hD' lu]
  exact abs_le.mpr ⟨by linarith only [el, mul_le_mul_of_nonneg_left br hL, budget],
    by linarith only [er, mul_le_mul_of_nonneg_left bl hL, budget]⟩
theorem weight {q w a : ℕ} {ρ E b u L E₀ D : ℝ} (hw : 1 < w) (ha : a < q)
    (hc : a.Coprime q) (den : ErrorBound q w ρ E) (ep : AtEndpoint q w ρ b E₀)
    (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (hb : 0 < b) (hu : b ≤ u) (hL : 0 ≤ L + Real.log b)
    (ratio : 3 * Real.log (u / b) ≤ L + Real.log u) :
    |(∑ k ∈ Finset.Ioc ⌊b⌋₊ ⌊u⌋₊, (L + Real.log k) * indicator q w a k) -
        ρ * (u * (L + Real.log u - 1) - b * (L + Real.log b - 1))| ≤ D * (L + Real.log u) :=
  weight_general hw ha hc den ep hE he (r := 3) (s := 1) (by norm_num) (by linarith only [hD])
    hb hu hL (by linarith only [ratio])
theorem ratio_small {B x d : ℕ} (bp : 0 < B) (dp : 0 < d) (xp : 0 < x) (power : x ^ 2 ≤ B ^ 3) :
    3 * Real.log (((x : ℝ) / d) / B) ≤ Real.log d + Real.log ((x : ℝ) / d) := by
  have hpow : (x : ℝ) ^ 2 ≤ (B : ℝ) ^ 3 := by exact_mod_cast power
  have xr := (Nat.cast_pos.mpr xp : (0 : ℝ) < x)
  have dr := (Nat.cast_pos.mpr dp : (0 : ℝ) < d)
  have br := (Nat.cast_pos.mpr bp : (0 : ℝ) < B)
  have logPow := Real.log_le_log (pow_pos xr 2) hpow
  have ld : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast dp)
  rw [Real.log_pow, Real.log_pow] at logPow
  rw [Real.log_div (div_pos xr dr).ne' br.ne', Real.log_div xr.ne' dr.ne']
  norm_num at logPow
  linarith only [ld, logPow]
theorem row {q B x d a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel43)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel43 ρ E) (hB : 0 < B)
    (ep : AtEndpoint q wheel43 ρ B E₀) (hE : 0 ≤ E) (he : 0 ≤ E₀) (hD : 4 * E + 3 * E₀ ≤ 3 * D)
    (xp : 0 < x) (power : x ^ 2 ≤ B ^ 3) (hd : d ∈ divs B x) :
    |(∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) - ρ * mainTerm B x d| ≤ D * Real.log x := by
  obtain ⟨hI, hcW⟩ := mem_filter.mp hd
  obtain ⟨hdp, hdX⟩ := mem_Icc.mp hI
  have dp : (0 : ℝ) < d := by exact_mod_cast hdp
  have bp : (0 : ℝ) < B := by exact_mod_cast hB
  have bound : (B : ℝ) ≤ (x : ℝ) / d := by
    apply (le_div_iff₀ dp).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hdX : B * d ≤ x)
  have dc := Nat.Coprime.of_dvd_right hdiv hcW
  obtain ⟨r, hr, hmod⟩ := inverse q d hq dc ⟨a, ha⟩ hc
  have congruence (m : ℕ) : Nat.mod (d * m) q = a ↔ Nat.mod m q = r.val := by
    have h : (d * m ≡ d * r.val [MOD q]) ↔ (m ≡ r.val [MOD q]) :=
      ⟨Nat.ModEq.cancel_left_of_coprime dc.symm, fun h => h.mul_left d⟩
    change Nat.mod (d * m) q = Nat.mod (d * r.val) q ↔ Nat.mod m q = Nat.mod r.val q at h
    simpa only [hmod, mod_of_lt r.isLt] using h
  have logd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdp)
  have logB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have h := weight (w := wheel43) wheel43_gt_one r.isLt hr den ep hE he hD bp bound
    (add_nonneg logd logB) (ratio_small hB hdp xp power)
  have hx : (0 : ℝ) < x := (div_pos_iff_of_pos_right dp).mp (bp.trans_le bound)
  have logX : Real.log (d : ℝ) + Real.log ((x : ℝ) / d) = Real.log (x : ℝ) := by
    rw [Real.log_div hx.ne' dp.ne']; ring
  rw [logX, ← Real.log_mul dp.ne' bp.ne'] at h
  have floorEq : ⌊(x : ℝ) / d⌋₊ = x / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  rw [Nat.floor_natCast, floorEq] at h
  convert h using 2
  apply congrArg (fun z : ℝ => z - ρ * mainTerm B x d)
  unfold mults
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro m hm
  have hmp : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have mp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  rw [Nat.cast_mul, Real.log_mul dp.ne' mp.ne']
  by_cases hgood : m.Coprime wheel43 ∧ Nat.mod m q = r.val <;> simp [indicator, congruence m, hgood]
theorem total {q B x a : ℕ} {ρ E E₀ D : ℝ} (hq : 0 < q) (hdiv : q ∣ wheel43)
    (ha : a < q) (hc : a.Coprime q) (den : ErrorBound q wheel43 ρ E) (hB : 0 < B)
    (hx : 1 ≤ x) (hE : 0 ≤ E) (ep : AtEndpoint q wheel43 ρ B E₀) (he : 0 ≤ E₀)
    (hD : 4 * E + 3 * E₀ ≤ 3 * D) (power : x ^ 2 ≤ B ^ 3) :
    |(∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = a), long B n) -
      ρ * ∑ d ∈ divs B x, (μ d : ℝ) * mainTerm B x d| ≤
      ((nonzeroDivs B x).card : ℝ) * (D * Real.log x) := by
  rw [sum_eq q B a x hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have pos : 0 ≤ D * Real.log x := mul_nonneg (by linarith only [he, hE, hD])
    (Real.log_nonneg (by exact_mod_cast hx))
  calc
    _ ≤ ∑ d ∈ divs B x, |(μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
        ρ * ((μ d : ℝ) * mainTerm B x d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ divs B x, (if μ d ≠ 0 then (D * Real.log x) else 0) := by
      apply sum_le_sum
      intro d hd
      by_cases hz : μ d = 0
      · simp [hz]
      · have hr := row hq hdiv ha hc den hB ep hE he hD hx power hd
        rw [if_pos hz, show (μ d : ℝ) * (∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
              ρ * ((μ d : ℝ) * mainTerm B x d) =
              (μ d : ℝ) * ((∑ m ∈ mults q B x d a, Real.log (d * m : ℕ)) -
                ρ * mainTerm B x d) by ring, abs_mul]
        have one : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (abs_nonneg _) one).trans hr
    _ = _ := by rw [← sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
end SharpLong
namespace Words
open Finset
def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b ^ i
theorem split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have lo := ih (fun i h => val i (by omega))
    have up := Nat.mul_le_mul_right (b ^ n) (Nat.succ_le_of_lt (val n (by omega)))
    simp only [word, Finset.sum_range_succ, pow_succ] at *
    rw [Nat.succ_mul] at up
    rw [Nat.mul_comm (b ^ n) b]
    omega
private theorem digit_word (b n : ℕ) (f : ℕ → ℕ) (hb : 0 < b)
    (val : ∀ i < n, f i < b) {i : ℕ} (hi : i < n) :
    ((word b n f / b ^ i) % b) = f i := by
  let k := n - (i + 1)
  have eq : n = i + (1 + k) := by dsimp [k]; omega
  have low := word_bound b i f hb (fun j hj => val j (by omega))
  have v := val i hi
  have bp : 0 < b ^ i := Nat.pow_pos hb
  rw [eq, split, Nat.add_mul_div_left _ _ bp, Nat.div_eq_of_lt low, zero_add, split]
  simp only [word, Finset.range_one, Finset.sum_singleton, Nat.add_zero, pow_zero, Nat.mul_one, pow_one]
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt v)
def lane (w i x : ℕ) : ℕ := ((x >>> (w * i)) % (2 ^ w))
theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  exact digit_word _ _ _ (Nat.two_pow_pos _) val hi
theorem lane_shift_mask {w k s i x mask : ℕ} (hs : k + s ≤ w) (hm : lane w i mask = 2 ^ k - 1) :
    lane w i ((x >>> s) &&& mask) = (((lane w i x) >>> s) % (2 ^ k)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have bit := congrArg (fun z : ℕ => z.testBit j) hm
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at bit
  simp only [lane, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hj : j < k
  · have jw : j < w := by omega
    have jsw : s + j < w := by omega
    simp [hj, jw, jsw] at bit ⊢
    rw [bit]
    simp [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]
  · by_cases jw : j < w
    · simp [hj, jw] at bit ⊢
      simp [bit]
    · simp [hj, jw]
theorem affine (w n x s : ℕ) (f : ℕ → ℕ) :
    word (2 ^ w) n f * x + word (2 ^ w) n (fun _ => s) =
      word (2 ^ w) n (fun i => x * f i + s) := by
  simp only [word, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring
theorem word_testBit {w n i j : ℕ} (f : ℕ → ℕ) (hf : ∀ r < n, f r < 2 ^ w)
    (hi : i < n) (hj : j < w) :
    (word (2 ^ w) n f).testBit (w * i + j) = (f i).testBit j := by
  have h := congrArg (fun z : ℕ => z.testBit j) (lane_word w n f hf hi)
  simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hj, decide_true,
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
    let j := (t % w)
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
end Words
namespace HistLanes
open Finset Words
abbrev packed (w n : ℕ) (f : ℕ → ℕ) : ℕ := word (2 ^ w) n f
abbrev Fits (w n : ℕ) (f : ℕ → ℕ) : Prop := ∀ i < n, f i < 2 ^ w
def ones (w n : ℕ) : ℕ := ((1 <<< (w * n)) - 1) / ((1 <<< w) - 1)
def mask (w n k : ℕ) : ℕ := ones w n * ((1 <<< k) - 1)
def slice (w n s k x : ℕ) : ℕ := (x >>> s) &&& mask w n k
theorem pack_scale (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    packed w n f * a = packed w n (fun i => f i * a) := by
  simp only [packed, word, Finset.sum_mul, mul_right_comm (f _) _ a]
theorem scale_pack (w n : ℕ) (f : ℕ → ℕ) (a : ℕ) :
    a * packed w n f = packed w n (fun i => a * f i) := by
  rw [Nat.mul_comm, pack_scale]; simp only [Nat.mul_comm]
theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    packed w n f + packed w n g = packed w n (fun i => f i + g i) := by
  simp [packed, word, add_mul, Finset.sum_add_distrib]
theorem pack_sub (w n : ℕ) (f g : ℕ → ℕ) (le : ∀ i < n, g i ≤ f i) :
    packed w n f - packed w n g = packed w n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  exact sum_congr rfl fun i hi => by simp only [Nat.sub_add_cancel (le i (mem_range.mp hi))]
theorem same_pack {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    packed w n f = packed w n g :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
theorem ones_eq (w n : ℕ) (wp : 0 < w) : ones w n = packed w n (fun _ => 1) := by
  have pos : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  have step (j : ℕ) : packed w j (fun _ => 1) * (2 ^ w - 1) = (2 ^ w) ^ j - 1 := by
    induction j with
    | zero => simp [packed, word]
    | succ j ih =>
      change (∑ i ∈ range (j + 1), 1 * (2 ^ w) ^ i) * (2 ^ w - 1) = _
      rw [sum_range_succ, Nat.add_mul, one_mul]
      change packed w j (fun _ => 1) * (2 ^ w - 1) + _ = _
      rw [ih, pow_succ, Nat.mul_sub, Nat.mul_one]
      have h : 0 < (2 ^ w) ^ j := Nat.pow_pos (Nat.two_pow_pos w)
      have b := Nat.le_mul_of_pos_right ((2 ^ w) ^ j) (Nat.two_pow_pos w)
      omega
  rw [ones, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← step, Nat.mul_div_cancel _ pos]
theorem constant_eq (w n v : ℕ) (wp : 0 < w) : ones w n * v = packed w n (fun _ => v) := by
  rw [ones_eq w n wp, pack_scale]; simp only [one_mul]
theorem mask_eq (w n k : ℕ) (wp : 0 < w) : mask w n k = packed w n (fun _ => 2 ^ k - 1) := by
  rw [mask, Nat.one_shiftLeft, constant_eq _ _ _ wp]
theorem packed_bound {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) : packed w n f < 2 ^ (w * n) := by
  rw [pow_mul]; exact word_bound _ _ _ (Nat.two_pow_pos w) fit
theorem extWord {w n x : ℕ} {f : ℕ → ℕ} (wp : 0 < w) (whole : x < (2 ^ w) ^ n)
    (fit : Fits w n f) (he : ∀ i < n, lane w i x = f i) : x = packed w n f := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases live : j / w < n
  · have bit := congrArg (fun z : ℕ => z.testBit ((j % w)))
      ((he _ live).trans (lane_word w n f fit live).symm)
    have hb : (j % w) < w := Nat.mod_lt _ wp
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hb, decide_true,
      Bool.true_and, Nat.div_add_mod] using bit
  · have jb : w * n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (Nat.le_of_not_lt live)
    have cap : (2 ^ w) ^ n ≤ 2 ^ j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) jb
    rw [Nat.testBit_lt_two_pow (whole.trans_le cap),
      Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le cap)]
theorem slice_eq {w n : ℕ} (wp : 0 < w) (s k : ℕ) (f : ℕ → ℕ) (fit : Fits w n f) (hks : k + s ≤ w) :
    slice w n s k (packed w n f) = packed w n (fun i => (((f i) >>> s) % (2 ^ k))) := by
  have subrad : 2 ^ k ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have mf (i : ℕ) (_ : i < n) : 2 ^ k - 1 < 2 ^ w := by have := Nat.two_pow_pos k; omega
  apply extWord wp
  · unfold slice
    exact Nat.lt_of_le_of_lt Nat.and_le_right
      (by rw [mask_eq _ _ _ wp]; exact word_bound _ _ _ (Nat.two_pow_pos w) mf)
  · intro i _; exact (Nat.mod_lt _ (Nat.two_pow_pos k)).trans_le subrad
  · intro i hi
    rw [slice, lane_shift_mask hks (by rw [mask_eq _ _ _ wp]; exact lane_word w n _ mf hi),
      lane_word w n _ fit hi]
theorem bitwise_eq {w n : ℕ} (wp : 0 < w) (op : Bool → Bool → Bool) (zero : op false false = false)
    (f g : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g) :
    Nat.bitwise op (packed w n f) (packed w n g) = packed w n (fun i => Nat.bitwise op (f i) (g i)) := by
  have bounded (r : ℕ → ℕ) (hr : Fits w n r) : packed w n r < 2 ^ (w * n) := packed_bound r hr
  apply extWord wp
  · rw [← pow_mul]; exact Nat.bitwise_lt_two_pow (bounded f hf) (bounded g hg)
  · intro i hi; exact Nat.bitwise_lt_two_pow (hf _ hi) (hg _ hi)
  · intro i hi
    have dist (x y : ℕ) : lane w i (Nat.bitwise op x y) = Nat.bitwise op (lane w i x) (lane w i y) := by
      simp only [lane, Nat.shiftRight_eq_div_pow, Nat.bitwise_mod_two_pow zero,
        Nat.bitwise_div_two_pow zero]
    rw [dist, lane_word w n f hf hi, lane_word w n g hg hi]
theorem packed_or {w n : ℕ} (wp : 0 < w) {f g : ℕ → ℕ} (ff : Fits w n f) (fg : Fits w n g) :
    packed w n f ||| packed w n g = packed w n (fun i => f i ||| g i) :=
  bitwise_eq wp Bool.or rfl f g ff fg
theorem packed_xor {w n : ℕ} (wp : 0 < w) {f g : ℕ → ℕ} (ff : Fits w n f) (fg : Fits w n g) :
    packed w n f ^^^ packed w n g = packed w n (fun i => f i ^^^ g i) :=
  bitwise_eq wp Bool.xor rfl f g ff fg
def select (w n x y selector : ℕ) : ℕ :=
  x ^^^ ((x ^^^ y) &&& (selector * ((1 <<< w) - 1)))
theorem select_eq {w n : ℕ} (wp : 0 < w) (f g s : ℕ → ℕ) (hf : Fits w n f) (hg : Fits w n g)
    (hs : ∀ i < n, s i = 0 ∨ s i = 1) :
    select w n (packed w n f) (packed w n g) (packed w n s) =
      packed w n (fun i => if s i = 0 then f i else g i) := by
  have hX (i : ℕ) (hi : i < n) : f i ^^^ g i < 2 ^ w := Nat.bitwise_lt_two_pow (hf i hi) (hg i hi)
  have hS (i : ℕ) (hi : i < n) : s i * (2 ^ w - 1) < 2 ^ w := by
    rcases hs i hi with h | h <;> rw [h] <;> simp
  have band := bitwise_eq wp Bool.and rfl (fun i => f i ^^^ g i) (fun i => s i * (2 ^ w - 1)) hX hS
  have out := bitwise_eq wp Bool.xor rfl f (fun i => (f i ^^^ g i) &&& (s i * (2 ^ w - 1))) hf
    (fun i hi => Nat.and_le_left.trans_lt (hX i hi))
  change _ ^^^ ((_ ^^^ _) &&& (_ * ((1 <<< w) - 1))) = _
  have hx : packed w n f ^^^ packed w n g = packed w n (fun i => f i ^^^ g i) :=
    bitwise_eq wp Bool.xor rfl f g hf hg
  have hand : (packed w n (fun i => f i ^^^ g i) &&& packed w n (fun i => s i * (2 ^ w - 1))) =
      packed w n (fun i => (f i ^^^ g i) &&& (s i * (2 ^ w - 1))) := band
  have hout : (packed w n f ^^^ packed w n (fun i => (f i ^^^ g i) &&& (s i * (2 ^ w - 1)))) =
      packed w n (fun i => f i ^^^ ((f i ^^^ g i) &&& (s i * (2 ^ w - 1)))) := out
  rw [Nat.one_shiftLeft, pack_scale, hx, hand, hout]
  apply sum_congr rfl
  intro i hi
  have inR := mem_range.mp hi
  rcases hs i inR with z | z
  · simp [z]
  · simp [z, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hX i inR), ← Nat.xor_assoc]
theorem pairs (w m : ℕ) (f : ℕ → ℕ) :
    packed w (2 * m) f = packed (2 * w) m (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) := by
  induction m with
  | zero => simp [packed, word]
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [packed, word, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    have sq : (2 ^ w) ^ (2 * m) = (2 ^ (2 * w)) ^ m := by simp only [← pow_mul]; congr 1; ring
    rw [pow_succ, sq]; ring
theorem pair_bound {h w : ℕ} (hw : h ≤ w) {x y : ℕ} (hx : x < 2 ^ h) (hy : y < 2 ^ h) :
    x + y * 2 ^ w < 2 ^ (2 * w) := by
  have he : 2 ^ h ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have low := hx.trans_le he
  have high := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (hy.trans_le he))
  rw [Nat.succ_mul] at high
  rw [two_mul, pow_add]; omega
theorem read_pair {h w x y : ℕ} (hw : h ≤ w) (hx : x < 2 ^ h) (hy : y < 2 ^ h) :
    (((x + y * 2 ^ w) >>> 0) % (2 ^ h)) = x ∧
    (((x + y * 2 ^ w) >>> w) % (2 ^ h)) = y := by
  have hi : x < 2 ^ w := hx.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have dvd := pow_dvd_pow (2 : ℕ) hw
  have m : ((x + y * 2 ^ w) % (2 ^ h)) = x := by
    calc
      _ = ((((x + y * 2 ^ w) % (2 ^ w))) % (2 ^ h)) := (Nat.mod_mod_of_dvd _ dvd).symm
      _ = x := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hx]
  simp only [Nat.shiftRight_eq_div_pow, pow_zero, Nat.div_one,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.mod_eq_of_lt hy, m, true_and]
def one (w h m x : ℕ) : ℕ := slice (2 * w) m 0 h x + slice (2 * w) m w h x * (1 <<< h)
theorem one_eq {w h m : ℕ} (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2 * m) f) :
    one w h m (packed w (2 * m) f) = packed (2 * w) m (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ h) := by
  let paired := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
  have lo (i : ℕ) (hi : i < m) := fit (2 * i) (by omega)
  have up (i : ℕ) (hi : i < m) := fit (2 * i + 1) (by omega)
  have cap : Fits (2 * w) m paired := fun i hi => pair_bound hw (lo i hi) (up i hi)
  rw [one, pairs w m f, Nat.one_shiftLeft]
  rw [slice_eq (by omega) 0 h paired cap (by omega), slice_eq (by omega) w h paired cap (by omega),
    pack_scale, pack_add]
  apply sum_congr rfl
  intro i hi
  obtain ⟨a, b⟩ := read_pair hw (lo i (mem_range.mp hi)) (up i (mem_range.mp hi))
  simp only [paired, a, b]
def pattern (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 =>
    let z := pattern w x k
    z + (z <<< (w * (1 <<< k)))
theorem pattern_eq (w x k : ℕ) : pattern w x k = packed w (2 ^ k) (fun _ => x) := by
  induction k with
  | zero => simp [pattern, packed, word]
  | succ k ih =>
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, Nat.mul_two]
    rw [pattern, ih, Nat.one_shiftLeft, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ (2 ^ k)), e]
    exact (Words.split (2 ^ w) (2 ^ k) (2 ^ k) (fun _ => x)).symm
private def compactStep (w h d x : ℕ) : ℕ :=
  if w = 0 then one w h (2 ^ d) x else
    let b := pattern (2 * w) ((1 <<< h) - 1) d
    (x &&& b) + (((x >>> w) &&& b) <<< h)
private theorem compactStep_eq (w h d x : ℕ) : compactStep w h d x = one w h (2 ^ d) x := by
  by_cases z : w = 0
  · simp only [compactStep, z, ite_true]
  · have b : pattern (2 * w) ((1 <<< h) - 1) d = mask (2 * w) (2 ^ d) h := by
      rw [pattern_eq, mask_eq _ _ _ (by omega), Nat.one_shiftLeft]
    rw [Nat.one_shiftLeft] at b
    simp only [compactStep, z, ite_false, one, slice, Nat.shiftRight_zero, Nat.shiftLeft_eq, one_mul, b]
def compact : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x => compact d (2 * w) (2 * h) (compactStep w h d x)
theorem compact_eq (d w h : ℕ) (wp : 0 < w) (hw : h ≤ w) (f : ℕ → ℕ) (fit : Fits h (2 ^ d) f) :
    compact d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  induction d generalizing w h f with
  | zero => simp [compact, packed, word]
  | succ d ih =>
    rw [pow_succ'] at fit ⊢
    rw [compact, compactStep_eq, one_eq wp hw f fit, pairs h (2 ^ d) f]
    apply ih (2 * w) (2 * h) (by omega) (by omega)
    intro i hi
    exact pair_bound (le_rfl (a := h)) (fit (2 * i) (by omega)) (fit (2 * i + 1) (by omega))
def spread : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x =>
    let m := 1 <<< d
    let r := spread d (2 * w) (2 * h) x
    slice (2 * h) m 0 w r + ((slice (2 * h) m w w r) <<< h)
theorem widen (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2 ^ d) f) :
    spread d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  induction d generalizing w h f with
  | zero => simp [spread, packed, word]
  | succ d ih =>
    let n := 2 ^ d
    let pair := fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w
    have sz : 2 ^ (d + 1) = 2 * n := pow_succ' ..
    have lo (i : ℕ) (hi : i < n) : f (2 * i) < 2 ^ w := fit _ (sz ▸ (by omega : 2 * i < 2 * n))
    have up (i : ℕ) (hi : i < n) : f (2 * i + 1) < 2 ^ w := fit _ (sz ▸ (by omega : 2 * i + 1 < 2 * n))
    have pairsFit : Fits (2 * w) n pair := fun i hi => pair_bound le_rfl (lo i hi) (up i hi)
    have inH : Fits (2 * h) n pair := fun i hi =>
      (pairsFit i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have lowest (i : ℕ) (hi : i < n) : ((pair i >>> 0) % (2 ^ w)) = f (2 * i) :=
      (read_pair le_rfl (lo i hi) (up i hi)).1
    have highest (i : ℕ) (hi : i < n) : ((pair i >>> w) % (2 ^ w)) = f (2 * i + 1) :=
      (read_pair le_rfl (lo i hi) (up i hi)).2
    rw [sz, pairs w n f, spread, Nat.one_shiftLeft]
    rw [ih (2 * w) (2 * h) (by omega) (by omega) pair pairsFit]
    rw [slice_eq (by omega) _ _ pair inH (by omega), slice_eq (by omega) _ _ pair inH (by omega)]
    rw [Nat.shiftLeft_eq, pack_scale, pack_add, pairs h n f]
    apply sum_congr rfl
    intro i hi
    dsimp only
    rw [lowest i (mem_range.mp hi), highest i (mem_range.mp hi)]
def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => repeatSlots d (2 * w) (v + (v <<< w))
theorem repeat_ok (d w v : ℕ) : repeatSlots d w v = packed w (2 ^ d) (fun _ => v) := by
  induction d generalizing w v with
  | zero => simp [repeatSlots, packed, word]
  | succ d ih =>
    rw [repeatSlots, ih, pow_succ', pairs]
    simp only [Nat.shiftLeft_eq]
def blockMask (d w k : ℕ) : ℕ := repeatSlots d w ((1 <<< k) - 1)
theorem mask_ok {w : ℕ} (wp : 0 < w) (d k : ℕ) : blockMask d w k = mask w (2 ^ d) k := by
  rw [blockMask, repeat_ok, mask_eq _ _ _ wp, Nat.one_shiftLeft]
def expand : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, x => x
  | d + 1, w, h, x =>
    let r := expand d (2 * w) (2 * h) x
    let m := blockMask d (2 * h) w
    Nat.add (Nat.land r m) (Nat.shiftLeft (Nat.land (Nat.shiftRight r w) m) h)
theorem expand_agrees (d w h x : ℕ) (hp : 0 < h) : expand d w h x = spread d w h x := by
  induction d generalizing w h x with
  | zero => rfl
  | succ d ih =>
    rw [expand, spread, ih _ _ _ (by omega), mask_ok (by omega : 0 < 2 * h)]
    simp only [slice, Nat.shiftRight_zero, Nat.one_shiftLeft]
    rfl
theorem expand_eq (d w h : ℕ) (hp : 0 < h) (hw : w ≤ h) (f : ℕ → ℕ) (fit : Fits w (2 ^ d) f) :
    expand d w h (packed w (2 ^ d) f) = packed h (2 ^ d) f := by
  rw [expand_agrees _ _ _ _ hp]; exact widen d w h hp hw f fit
theorem bit_packed {w n : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (fit : Fits w n f) (j : ℕ) :
    (packed w n f).testBit j = (decide (j / w < n) && (f (j / w)).testBit ((j % w))) := by
  by_cases live : j / w < n
  · have atLane := congrArg (fun x : ℕ => x.testBit ((j % w))) (lane_word w n f fit live)
    simpa only [lane, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mod_lt _ wp,
      decide_true, Bool.true_and, live, Nat.div_add_mod] using atLane
  · have le : w * n ≤ j := Nat.mul_comm n w ▸ (Nat.le_div_iff_mul_le wp).mp (by omega)
    have upper : (2 ^ w) ^ n ≤ 2 ^ j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) le
    simp [live, Nat.testBit_lt_two_pow ((word_bound _ n f (Nat.two_pow_pos w) fit).trans_le upper)]
theorem bit_ones {w n : ℕ} (hw : 0 < w) (j : ℕ) :
    (ones w n).testBit j = decide (j / w < n ∧ (j % w) = 0) := by
  have fit : Fits w n (fun _ => 1) := fun _ _ => Nat.one_lt_two_pow_iff.mpr hw.ne'
  rw [ones_eq w n hw, bit_packed hw _ fit]
  have single (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
    change (2 ^ 0 : ℕ).testBit k = _
    rw [Nat.testBit_two_pow]; simp [eq_comm]
  simp only [single, Bool.decide_and]
def join (w n x y : ℕ) : ℕ := x + (y <<< (w * n))
theorem join_eq (w l h : ℕ) (f : ℕ → ℕ) :
    join w l (packed w l f) (packed w h (fun j => f (l + j))) = packed w (l + h) f := by
  rw [join, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ l)]
  exact (Words.split _ _ _ _).symm
theorem splitWord (w l h : ℕ) (f : ℕ → ℕ) (fit : Fits w l f) :
    let v := packed w (l + h) f
    (v % (1 <<< (w * l))) = packed w l f ∧
    v >>> (w * l) = packed w h (fun j => f (l + j)) := by
  intro v
  have low := word_bound (2 ^ w) l f (Nat.two_pow_pos w) fit
  have divpos : 0 < (2 ^ w) ^ l := Nat.pow_pos (Nat.two_pow_pos w)
  simp only [v, packed, Words.split (2 ^ w) l h, Nat.one_shiftLeft,
    Nat.shiftRight_eq_div_pow, pow_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low,
    Nat.add_mul_div_left _ _ divpos, Nat.div_eq_of_lt low, Nat.zero_add, and_self]
theorem firstLane {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) (pos : 0 < n) :
    ((packed w n f) % (1 <<< w)) = f 0 := by
  simpa only [lane, Nat.mul_zero, Nat.shiftRight_zero, Nat.one_shiftLeft] using lane_word w n f fit pos
theorem padded (w n l : ℕ) (f : ℕ → ℕ) (hn : n ≤ l) :
    packed w l (fun i => if i < n then f i else 0) = packed w n f := by
  let z := fun i => if i < n then f i else 0
  have low : packed w n z = packed w n f := by
    apply sum_congr rfl
    intro i hi
    simp only [z, mem_range.mp hi, ite_true]
  have high : packed w (l - n) (fun j => z (n + j)) = 0 := by
    apply sum_eq_zero
    intro j _
    simp only [z, show ¬ n + j < n by omega, ite_false, zero_mul]
  change word (2 ^ w) n z = _ at low
  change word (2 ^ w) (l - n) (fun j => z (n + j)) = 0 at high
  calc
    packed w l z = packed w (n + (l - n)) z := congrArg (fun k => packed w k z) (by omega)
    _ = _ := (Words.split _ _ _ _).trans (by rw [low, high, Nat.mul_zero, Nat.add_zero])
theorem nest (w m n : ℕ) (f : ℕ → ℕ) :
    packed (w * m) n (fun i => packed w m (fun j => f (m * i + j))) = packed w (m * n) f := by
  induction n with
  | zero => simp [packed, word]
  | succ n ih =>
    have e1 : m * (n + 1) = m * n + m := by ring
    have e2 : (2 ^ (w * m)) ^ n = (2 ^ w) ^ (m * n) := by rw [← pow_mul, ← pow_mul]; ring_nf
    change word (2 ^ (w * m)) (n + 1) _ = word (2 ^ w) (m * (n + 1)) f
    rw [e1, Words.split (2 ^ w) (m * n) m f]
    change word (2 ^ (w * m)) n _ = word (2 ^ w) (m * n) f at ih
    rw [word, Finset.sum_range_succ, ← ih]
    change word (2 ^ (w * m)) n _ + _ = _
    rw [e2, Nat.mul_comm (packed w m fun j => f (m * n + j))]
theorem lane_of_packed {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w n f) {i : ℕ} (hi : i < n) :
    Nat.land (Nat.shiftRight (packed w n f) (w * i)) (Nat.sub (Nat.shiftLeft 1 w) 1) = f i := by
  have h := lane_word w n f fit hi
  change (packed w n f >>> (w * i)) &&& ((1 <<< w) - 1) = f i
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h
def total (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, f j
def cumulative (f : ℕ → ℕ) (i : ℕ) : ℕ := total f (i + 1)
theorem word_mod (w n : ℕ) (f : ℕ → ℕ) : packed w n f ≡ total f n [MOD 2 ^ w - 1] := by
  have b : 2 ^ w ≡ 1 [MOD 2 ^ w - 1] := by
    rcases Nat.eq_zero_or_pos (2 ^ w - 1) with h | h
    · rw [h]; exact Nat.modEq_zero_iff.mpr (by have := Nat.two_pow_pos w; omega)
    · exact ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr (dvd_refl _)).symm
  induction n with
  | zero => simp only [packed, word, total, Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    simp only [packed, word, total, sum_range_succ] at ih ⊢
    have e := (b.pow n).mul_left (f n)
    simpa only [one_pow, mul_one] using ih.add e
theorem telescope (w n : ℕ) (f : ℕ → ℕ) :
    packed w n (cumulative f) * (2 ^ w - 1) + packed w n f = (2 ^ w) ^ n * total f n := by
  induction n with
  | zero => simp [packed, word, total]
  | succ n ih =>
    have hb : 2 ^ w = (2 ^ w - 1) + 1 := by have := Nat.two_pow_pos w; omega
    have hz : cumulative f n = total f n + f n := by simp [cumulative, total, sum_range_succ]
    simp only [packed, word, sum_range_succ, Nat.add_mul] at ih ⊢
    change _ = (2 ^ w) ^ (n + 1) * cumulative f n
    rw [pow_succ]
    calc
      _ = (∑ j ∈ range n, cumulative f j * (2 ^ w) ^ j) * (2 ^ w - 1) +
          (∑ j ∈ range n, f j * (2 ^ w) ^ j) + cumulative f n * (2 ^ w) ^ n * (2 ^ w - 1) +
          f n * (2 ^ w) ^ n := by ring
      _ = (2 ^ w) ^ n * cumulative f n + cumulative f n * (2 ^ w) ^ n * (2 ^ w - 1) := by
        rw [ih, hz]; ring
      _ = (2 ^ w) ^ n * 2 ^ w * cumulative f n := by
        obtain ⟨m, hm⟩ : ∃ m, 2 ^ w = m + 1 := ⟨2 ^ w - 1, hb⟩
        rw [hm, Nat.add_sub_cancel]; ring
def prefixW (w n x : ℕ) : ℕ :=
  ((((x % ((1 <<< w) - 1))) <<< (w * n)) - x) / ((1 <<< w) - 1)
theorem prefix_eq {w : ℕ} (wp : 0 < w) (f : ℕ → ℕ) (n : ℕ) (small : total f n < 2 ^ w - 1) :
    prefixW w n (packed w n f) = packed w n (cumulative f) := by
  have mod := word_mod w n f
  change (_ % _) = (_ % _) at mod
  rw [Nat.mod_eq_of_lt small] at mod
  have pos : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow_iff.mpr wp.ne'; omega
  rw [prefixW, Nat.one_shiftLeft, mod, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (total f n),
    ← telescope, Nat.add_sub_cancel, Nat.mul_div_cancel _ pos]
theorem total_cap {f : ℕ → ℕ} {n L : ℕ} (h : ∀ i < n, f i ≤ L) : total f n ≤ n * L :=
  (sum_le_sum (g := fun _ => L) fun i hi => h i (mem_range.mp hi)).trans_eq (by simp)
theorem tagged_le {w n : ℕ} (hw : 0 < w) (f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ (w - 1)) (hg : ∀ i < n, g i < 2 ^ (w - 1))
    (ok : ((ones w n * 2 ^ (w - 1) + packed w n g - packed w n f) &&& (ones w n * 2 ^ (w - 1))) =
      ones w n * 2 ^ (w - 1)) {i : ℕ} (hi : i < n) : f i ≤ g i := by
  have pow2 : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    conv_lhs => rw [show w = w - 1 + 1 by omega, pow_succ, Nat.mul_two]
  have large (j : ℕ) (hj : j < n) : f j ≤ 2 ^ (w - 1) + g j := by have := hf j hj; omega
  let diff := fun j => 2 ^ (w - 1) + g j - f j
  have fit : Fits w n diff := by intro j hj; dsimp [diff]; have := hg j hj; omega
  have mid : 2 ^ (w - 1) < 2 ^ w := by have := Nat.two_pow_pos (w - 1); omega
  rw [constant_eq _ _ _ hw, pack_add, pack_sub _ _ _ _ large] at ok
  change (packed w n diff &&& packed w n (fun _ => 2 ^ (w - 1))) =
    packed w n (fun _ => 2 ^ (w - 1)) at ok
  have bit := congrArg (fun v : ℕ => v.testBit (w * i + (w - 1))) ok
  have hj : w - 1 < w := by omega
  rw [Nat.testBit_and, word_testBit diff fit hi hj,
    word_testBit (fun _ => 2 ^ (w - 1)) (fun _ _ => mid) hi hj] at bit
  simp only [Nat.testBit_two_pow, decide_true, eq_self, Bool.and_true] at bit
  by_contra! bad
  have small : diff i < 2 ^ (w - 1) := by dsimp [diff]; omega
  rw [Nat.testBit_lt_two_pow small] at bit
  contradiction
def wideMask (z k : ℕ) : ℕ := (z <<< k) - z
theorem wideMask_eq (z k : ℕ) : wideMask z k = z * (2 ^ k - 1) := by
  rw [wideMask, Nat.shiftLeft_eq, Nat.mul_sub, Nat.mul_one]
def raiseStage (w p m r x : ℕ) : ℕ :=
  let lo := x &&& pattern (2 * p * m) ((1 <<< (w * m)) - 1) r
  lo + ((x - lo) <<< ((p - w) * m))
def spreadStage (d w p x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => spreadStage d w p (raiseStage w p (1 <<< k) (d - (k + 1)) x) k
def bunch (w k : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ := packed w (2 ^ k) (fun i => f (2 ^ k * j + i))
private theorem bunch_pair (w k : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    bunch w (k + 1) f j = bunch w k f (2 * j) + bunch w k f (2 * j + 1) * 2 ^ (w * 2 ^ k) := by
  let n := 2 ^ k
  have du : 2 ^ (k + 1) = n + n := by dsimp [n]; rw [pow_succ, Nat.mul_two]
  have l (i : ℕ) : (n + n) * j + i = n * (2 * j) + i := by ring
  have h (i : ℕ) : (n + n) * j + (n + i) = n * (2 * j + 1) + i := by ring
  rw [bunch, du]
  have sp := Words.split (2 ^ w) n n (fun i => f ((n + n) * j + i))
  change word (2 ^ w) (n + n) (fun i => f ((n + n) * j + i)) = _
  rw [sp, pow_mul, Nat.mul_comm _ ((2 ^ w) ^ (2 ^ k))]
  simp only [h, l]; rfl
private theorem raise_eq {w p k r : ℕ} (wp : 0 < w) (le : w ≤ p) (f : ℕ → ℕ)
    (fit : Fits w (2 ^ (r + (k + 1))) f) :
    raiseStage w p (2 ^ k) r (packed (p * 2 ^ (k + 1)) (2 ^ r) (bunch w (k + 1) f)) =
      packed (p * 2 ^ k) (2 ^ (r + 1)) (bunch w k f) := by
  let m := 2 ^ k
  let n := 2 ^ r
  let W := w * m
  let P := p * m
  have hw : W ≤ P := Nat.mul_le_mul_right m le
  have hp : 0 < P := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have size : 2 ^ (r + (k + 1)) = m * (2 * n) := by dsimp [m, n]; rw [pow_add, pow_succ]; ring
  have fitB (j : ℕ) (hj : j < 2 * n) : bunch w k f j < 2 ^ W := by
    apply packed_bound
    intro i hi
    apply fit
    rw [size]
    have z := Nat.mul_le_mul_left m (show j + 1 ≤ 2 * n by omega)
    rw [Nat.mul_succ] at z
    change m * j + i < m * (2 * n)
    change i < m at hi
    omega
  let a := fun j => bunch w k f (2 * j)
  let b := fun j => bunch w k f (2 * j + 1)
  let v := fun j => a j + b j * 2 ^ W
  have af (i : ℕ) (hi : i < n) : a i < 2 ^ W := fitB _ (by omega)
  have bf (i : ℕ) (hi : i < n) : b i < 2 ^ W := fitB _ (by omega)
  have cap : Fits (2 * P) n v := by
    intro i hi
    exact (pair_bound (le_refl W) (af i hi) (bf i hi)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 2 * W ≤ 2 * P))
  have orig : packed (p * 2 ^ (k + 1)) n (bunch w (k + 1) f) = packed (2 * P) n v := by
    rw [show p * 2 ^ (k + 1) = 2 * P by dsimp [P, m]; rw [pow_succ]; ring]
    exact same_pack fun i _ => bunch_pair _ _ _ _
  have msk : pattern (2 * p * m) ((1 <<< W) - 1) r = mask (2 * P) n W := by
    rw [pattern_eq, mask_eq (2 * P) n W (by omega), Nat.one_shiftLeft]
    have sz : 2 * p * m = 2 * P := by dsimp [P]; ring
    rw [sz]
  have low : packed (2 * P) n v &&& mask (2 * P) n W = packed (2 * P) n a := by
    change slice (2 * P) n 0 W (packed (2 * P) n v) = _
    rw [slice_eq (by omega) 0 W v cap (by omega)]
    apply same_pack
    intro i hi
    dsimp only [v, Nat.shiftRight_zero]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (af i hi)]
  have sub : packed (2 * P) n v - packed (2 * P) n a = packed (2 * P) n (fun j => b j * 2 ^ W) := by
    rw [pack_sub _ _ _ _ (fun j _ => Nat.le_add_right _ _)]
    apply same_pack
    intro i _; simp only [Nat.add_sub_cancel_left]
  have expo : W + (p - w) * m = P := by dsimp [W, P]; rw [← Nat.add_mul, Nat.add_sub_of_le le]
  have out : 2 ^ (r + 1) = 2 * n := by dsimp [n]; rw [pow_succ']
  change raiseStage w p m r (packed (p * 2 ^ (k + 1)) n (bunch w (k + 1) f)) = _
  rw [orig, raiseStage, msk, low, sub, Nat.shiftLeft_eq, pack_scale, pack_add, out, pairs P n]
  apply same_pack
  intro i _
  change a i + (b i * 2 ^ W) * 2 ^ ((p - w) * m) = a i + b i * 2 ^ P
  rw [Nat.mul_assoc, ← pow_add, expo]
theorem spreadStage_eq {w p : ℕ} (wp : 0 < w) (le : w ≤ p) (d : ℕ) (f : ℕ → ℕ)
    (fit : Fits w (2 ^ d) f) :
    spreadStage d w p (packed w (2 ^ d) f) d = packed p (2 ^ d) f := by
  have go (k r : ℕ) (size : d = r + k) :
      spreadStage d w p (packed (p * 2 ^ k) (2 ^ r) (bunch w k f)) k = packed p (2 ^ d) f := by
    induction k generalizing r with
    | zero =>
      have h : d = r := by omega
      simp only [spreadStage, pow_zero, Nat.mul_one, h, bunch, packed, word, Finset.sum_range_one,
        Nat.one_mul, Nat.add_zero, mul_one]
    | succ k ih =>
      have eqn : d - (k + 1) = r := by omega
      rw [spreadStage, Nat.one_shiftLeft, eqn, raise_eq wp le f (size ▸ fit)]
      exact ih (r + 1) (by omega)
  have eqn := go d 0 (by omega)
  simpa only [pow_zero, bunch, packed, word, Finset.sum_range_one, Nat.mul_zero, Nat.zero_add,
    mul_one] using eqn
def reach (p op addr : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    let bit := (addr >>> k) &&& op
    let moved := x &&& wideMask bit p
    reach p op addr k (x - moved + (moved <<< (1 <<< k)))
private theorem digit_split (a k : ℕ) :
    (a % (2 ^ (k + 1))) = (a % (2 ^ k)) + 2 ^ k * ((a >>> k) % 2) := by
  rw [Nat.shiftRight_eq_div_pow, pow_succ]
  exact Nat.mod_mul
theorem reach_eq {p n : ℕ} (hp : 0 < p) (a : ℕ → ℕ) (af : Fits p n a)
    (k : ℕ) (hk : k ≤ p) (f : ℕ → ℕ)
    (fit : ∀ i < n, f i * 2 ^ (((a i) % (2 ^ k))) < 2 ^ p) :
    reach p (ones p n) (packed p n a) k (packed p n f) =
      packed p n (fun i => f i * 2 ^ (((a i) % (2 ^ k)))) := by
  induction k generalizing f with
  | zero =>
    have one (x : ℕ) : (x % 1) = 0 := Nat.mod_one x
    simp only [reach, pow_zero, one, mul_one]
  | succ k ih =>
    let b := fun i => ((a i >>> k) % 2)
    have sb (i : ℕ) : b i < 2 := Nat.mod_lt _ (by decide)
    have ff : Fits p n f := fun i hi =>
      (Nat.le_mul_of_pos_right (f i) (Nat.two_pow_pos _)).trans_lt (fit i hi)
    have bit : (packed p n a >>> k) &&& ones p n = packed p n b := by
      have one : ones p n = mask p n 1 := by simp [mask]
      rw [one]; exact slice_eq hp k 1 a af (by omega)
    let g := fun i => if b i = 1 then f i else 0
    have maskFit : Fits p n (fun i => b i * (2 ^ p - 1)) := by
      intro i _
      have h := sb i
      rcases (show b i = 0 ∨ b i = 1 by omega) with z | z <;> simp [z, Nat.two_pow_pos]
    have moving : packed p n f &&& wideMask (packed p n b) p = packed p n g := by
      rw [wideMask_eq, pack_scale, word_and hp _ _ ff maskFit]
      apply same_pack
      intro i hi
      have h := sb i
      rcases (show b i = 0 ∨ b i = 1 by omega) with v | v
      · simp [g, v]
      · simp only [g, v, ite_true, one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt (ff i hi)
    let moved := fun i => f i - g i + g i * 2 ^ (2 ^ k)
    have g_le (i : ℕ) (_ : i < n) : g i ≤ f i := by unfold g; split <;> omega
    have transform (i : ℕ) :
        moved i * 2 ^ (((a i) % (2 ^ k))) = f i * 2 ^ (((a i) % (2 ^ (k + 1)))) := by
      rw [digit_split]
      change _ = f i * 2 ^ (((a i) % (2 ^ k)) + 2 ^ k * b i)
      have h := sb i
      rcases (show b i = 0 ∨ b i = 1 by omega) with z | z <;>
        simp [moved, g, z, pow_add] <;> ring
    rw [reach, bit, moving, pack_sub _ _ _ _ g_le, Nat.one_shiftLeft, Nat.shiftLeft_eq,
      pack_scale, pack_add]
    change reach p _ _ k (packed p n moved) = _
    rw [ih (by omega) moved (fun i hi => (transform i).symm ▸ (fit i hi))]
    apply same_pack
    exact fun i _ => transform i
theorem magic_div {p m b x : ℕ} (hp : 0 < p) (hb : 0 < b) (lo : b ≤ p * m) (hi : p * m ≤ b + p)
    (small : x * p < b) : (x * m) / b = x / p := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    have stop : x < (x / p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    calc
      p * (x * m) = x * (p * m) := by ring
      _ ≤ x * (b + p) := Nat.mul_le_mul_left _ hi
      _ < (x + 1) * b := by rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
      _ ≤ ((x / p + 1) * p) * b := Nat.mul_le_mul_right _ stop
      _ = p * ((x / p + 1) * b) := by ring
  · apply (Nat.le_div_iff_mul_le hb).mpr
    calc
      x / p * b ≤ x / p * (p * m) := Nat.mul_le_mul_left _ lo
      _ = (x / p * p) * m := by ring
      _ ≤ x * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
def remainder (p m op x : ℕ) : ℕ := x - p * (((x * m) >>> 40) &&& wideMask op 32)
theorem remainder_eq {p m n : ℕ} (hp : 0 < p) (pm : 2 ^ 40 ≤ p * m) (mp : p * m ≤ 2 ^ 40 + p)
    (small : 1000000000 * p < 2 ^ 40) (mm : m ≤ 2 ^ 40) (f : ℕ → ℕ)
    (ff : ∀ i < n, f i ≤ 1000000000) :
    remainder p m (ones 96 n) (packed 96 n f) = packed 96 n (fun i => ((f i) % p)) := by
  have mf : Fits 96 n (fun i => f i * m) := fun i hi =>
    (Nat.mul_le_mul (ff i hi) mm).trans_lt (by decide)
  have dd (i : ℕ) (hi : i < n) : (((f i * m) >>> 40) % (2 ^ 32)) = f i / p := by
    rw [Nat.shiftRight_eq_div_pow, magic_div hp (by decide) pm mp
      ((Nat.mul_le_mul_right p (ff i hi)).trans_lt small)]
    exact Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt ((ff i hi).trans_lt (by decide)))
  have h : wideMask (ones 96 n) 32 = mask 96 n 32 := by rw [wideMask_eq, mask, Nat.one_shiftLeft]
  rw [remainder, h, pack_scale]
  change packed 96 n f - p * slice 96 n 40 32 (packed 96 n (fun i => f i * m)) = _
  rw [slice_eq (by decide) _ _ _ mf (by decide), same_pack dd, scale_pack,
    pack_sub _ _ _ _ (fun i _ => Nat.mul_div_le (f i) p)]
  apply same_pack
  intro i _
  have eqn : p * (f i / p) + ((f i) % p) = f i := Nat.div_add_mod _ _
  omega
end HistLanes
namespace Rank
open Finset Density
def rank0 (q a n : ℕ) : ℕ := (n + q - a) / q
def RankCorrect (q w : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ n : ℕ, count q w a n = f a n
theorem initial {q : ℕ} (hq : 1 < q) : RankCorrect q q (rank0 q) := by
  intro a ha hc n
  change ((Icc 1 ⌊(n : ℝ)⌋₊).filter _).card = _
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
    _ = (range ((n + q - a) / q)).card := (card_range _).symm
    _ = _ := by
      apply card_bij (fun j _ => q * j + a)
      · intro j hj
        have jm := mem_range.mp hj
        have le := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp
          (show j + 1 ≤ (n + q - a) / q by omega)
        have sum : q * j + a ≤ n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm j q] at le; omega
        have rem : Nat.mod (q * j + a) q = a := (Nat.mul_add_mod _ _ _).trans (mod_of_lt ha)
        have cop : (q * j + a).Coprime q := by
          change Nat.gcd (q * j + a) q = 1
          have red : Nat.gcd (q * j + a) q = Nat.gcd (Nat.mod (q * j + a) q) q :=
            (Nat.gcd_comm _ _).trans (Nat.gcd_rec q _)
          rw [red, rem]
          exact hc
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, sum⟩, cop, rem⟩
      · intro i _ j _ eq
        have h : q * i = q * j := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
      · intro m hm
        obtain ⟨⟨_, h⟩, _, r⟩ := (by simpa only [mem_filter, mem_Icc] using hm :
          (1 ≤ m ∧ m ≤ n) ∧ m.Coprime q ∧ Nat.mod m q = a)
        have e : q * (m / q) + Nat.mod m q = m := Nat.div_add_mod m q
        rw [r] at e
        refine ⟨m / q, mem_range.mpr ?_, e⟩
        apply Nat.lt_of_succ_le
        apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
        rw [Nat.succ_mul, Nat.mul_comm (m / q) q]
        omega
def step (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) : ℕ :=
  f a n - f (Nat.mod (a * z) q) (n / p)
def UnitInv (q p z : ℕ) : Prop :=
  ∀ a : Fin q, a.val.Coprime q →
    (Nat.mod (a.val * z) q).Coprime q ∧ Nat.mod (p * (Nat.mod (a.val * z) q)) q = a.val
instance (q p z : ℕ) : Decidable (UnitInv q p z) := by unfold UnitInv; infer_instance
theorem extend {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w * p) (step q p z f) := by
  intro a ha hc n
  obtain ⟨c, r⟩ := hz ⟨a, ha⟩ hc
  change (Nat.mod (a * z) q).Coprime q at c
  change Nat.mod (p * (Nat.mod (a * z) q)) q = a at r
  have b : Nat.mod (a * z) q < q := Nat.mod_lt (a * z) hq
  have eq := Density.split hp cw cq b r (t := (n : ℝ)) (by positivity)
  have floors : count q w (Nat.mod (a * z) q) ((n : ℝ) / p) =
      count q w (Nat.mod (a * z) q) ((n / p : ℕ) : ℝ) := by
    unfold count points
    rw [Nat.floor_div_natCast, Nat.floor_natCast, Nat.floor_natCast]
  rw [floors, hf a ha hc n, hf _ b c] at eq
  unfold step
  omega
def endpointCheck (q B num den err : ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  (List.range q).all fun a => !decide (a.Coprime q) ||
    decide (den * f a B ≤ num * B + err ∧ num * B ≤ den * f a B + err)
theorem endpoint_of_rank {q w k B num den err : ℕ} {f : ℕ → ℕ → ℕ}
    (hf : RankCorrect q w f) (hw : w ∣ LogShort.wheel43) (hW : LogShort.wheel43 ∣ w ^ k)
    (hd : 0 < den) (ok : endpointCheck q B num den err f = true) :
    SharpLong.AtEndpoint q LogShort.wheel43 ((num : ℝ) / den) B ((err : ℝ) / den) := by
  intro a ha hc
  have hcopy (n : ℕ) : n.Coprime LogShort.wheel43 ↔ n.Coprime w :=
    ⟨fun h => h.coprime_dvd_right hw, fun h => (h.pow_right k).coprime_dvd_right hW⟩
  have rank : count q LogShort.wheel43 a B = f a B := by
    have eqn : points q LogShort.wheel43 a B = points q w a B := by
      ext n
      simp only [points, mem_filter, hcopy]
    exact (congrArg Finset.card eqn).trans (hf a ha hc B)
  have claim := List.all_eq_true.mp ok a (List.mem_range.mpr ha)
  change (!decide (a.Coprime q) || decide (_ ∧ _)) = true at claim
  have bound := of_decide_eq_true ((Bool.or_eq_true_iff.mp claim).resolve_left (by simp [hc]))
  have l : (den : ℝ) * (f a B : ℝ) ≤ num * B + (err : ℝ) := by exact_mod_cast bound.1
  have u : (num : ℝ) * B ≤ (den : ℝ) * (f a B : ℝ) + (err : ℝ) := by exact_mod_cast bound.2
  have pos : (0 : ℝ) < den := by exact_mod_cast hd
  rw [rank, abs_le]
  constructor <;> field_simp <;> linarith only [l, u]
end Rank
end Low43
