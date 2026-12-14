import Mathlib
import Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber
import Conjectures.Goldbach.TgfqtMobius
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg

/-!
# Local quadratic averages and derivative fibers

A local factor records at most two marked residues, including zeros of even powers.
The complete product is small at primes of odd multiplicity. The derivative counting
argument bounds its total contribution while keeping the two divisor weights separate.
-/

noncomputable section
open Finset Polynomial
open scoped Classical

namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def shortBox (K : Type) [Field K] [Fintype K] [DecidableEq K] (t : ℕ) :
    Finset (Polynomial K) :=
  univ.image (fun c : Fin t → K => ∑ i : Fin t, C (c i) * X ^ i.val)

def avg (t : ℕ) (f : Polynomial K → ℝ) : ℝ :=
  (Fintype.card K : ℝ) ^ (-(t : ℤ)) * ∑ v ∈ shortBox K t, f v

def err (t : ℕ) (S : Finset (Polynomial K)) (u : Polynomial K → Polynomial K → ℝ) : ℝ :=
  |avg t (fun v => ∏ P ∈ S, u P v) - ∏ P ∈ S, avg P.natDegree (u P)|

theorem err_zero {S : Finset (Polynomial K)} {u : Polynomial K → Polynomial K → ℝ}
    {t : ℕ} (hP : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hu : ∀ P ∈ S, ∀ f g, P ∣ f - g → u P f = u P g)
    (ht : ∑ P ∈ S, P.natDegree ≤ t) :
    err t S u = 0 := by
  exact abs_eq_zero.mpr (sub_eq_zero.mpr
    (Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound.2.1 K S u t hP hu ht))

theorem tail_to_power {x : ℝ} {M t p : ℕ} (hx : 1 < x)
    (hs : (600 * Real.exp 1 * (p : ℝ)) ^ 2 < x)
    (ht : 1 ≤ t) (hM : 1 ≤ M) (hp : 0 < p) (hmt : M ≤ 600 * p * t) :
    2 * (∑ i ∈ Icc (t - 1) M, (Nat.choose M i : ℝ) * x ^ (-(i : ℝ) / 2)) ≤
    2 * Real.sqrt x * x ^ (-(Real.log (Real.sqrt x / (600 * Real.exp 1 * p)) /
      Real.log x) * (t : ℝ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hmq : (M : ℝ) ≤ 600 * p * (t : ℝ) := by exact_mod_cast hmt
  have hs' : 600 * Real.exp 1 * (p : ℝ) < Real.sqrt x :=
    (Real.lt_sqrt (by positivity)).2 hs
  have hb : Real.exp 1 * M ≤ (t : ℝ) * (600 * Real.exp 1 * p) := by
    calc
      _ ≤ Real.exp 1 * (600 * p * (t : ℝ)) := mul_le_mul_of_nonneg_left hmq (by positivity)
      _ = _ := by ring
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hs'.le ht0.le)
  refine (Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound.2.2 t M x ht hM hx0 hb').trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_mul hx0.le, Real.rpow_natCast, Real.rpow_neg hx0.le,
    Real.rpow_def_of_pos hx0, mul_div_cancel₀ _ (Real.log_pos hx).ne',
    Real.exp_log (by positivity), inv_div]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg x) using 1
  ring

theorem tail_width {n d p M : ℕ} (hn : n < 200*d) (hp : 0 < p) (hm : M < 3*n) :
    1 ≤ (d+p-1)/p ∧ M ≤ 600 * p * ((d+p-1)/p) := by
  have hr := Nat.mod_lt (d+p-1) hp
  have hd := Nat.mod_add_div (d+p-1) p
  have hb : d ≤ p * ((d+p-1)/p) := by omega
  rw [mul_assoc]
  constructor
  · rw [Nat.le_div_iff_mul_le hp, one_mul]
    omega
  · omega

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def perP (P : K[X]) (u : K[X] → ℝ) := ∀ x y : K[X], P ∣ x-y → u x = u y

end TgfqtLongProof
end

noncomputable section
open Finset
open scoped Classical

namespace TgfqtLongProof

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

def chi (a : L) : ℝ := (quadraticChar L a : ℝ)

theorem chi_corr (ho : Odd (Fintype.card L)) (a b : L) :
    (∑ x : L, chi (x - a) * chi (x - b)) =
      (if a = b then (Fintype.card L : ℝ) else 0) - 1 := by
  by_cases h : a = b
  · subst b
    have he (x : L) : chi (x - a) * chi (x - a) =
        1 - if x = a then 1 else 0 := by
      by_cases hx : x = a
      · simp [chi, hx]
      rw [ite_eq_right hx, sub_zero]
      unfold chi
      rw [← Int.cast_mul, ← map_mul, ← sq, quadraticChar_sq_one' (sub_ne_zero.mpr hx)]
      norm_num
    simp_rw [he]
    simp [sum_sub_distrib]
  · have hc := (Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound.1 L ho).2.1 a b h
    simp_rw [map_mul] at hc
    rw [ite_eq_right h, zero_sub]
    unfold chi
    exact_mod_cast hc

end TgfqtLongProof
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem charNotTwo (ho : Odd (Fintype.card L)) : ringChar L ≠ 2 := by
  intro h
  have he := FiniteField.even_card_of_char_two h
  exact Nat.not_even_iff_odd.mpr ho (Nat.even_iff.mpr he)

theorem chi_mul (x y : L) : chi (x*y) = chi x * chi y := by
  unfold chi
  rw [map_mul, Int.cast_mul]

theorem chi_abs_le_one (x : L) : |chi x| ≤ 1 := by
  by_cases h : x = 0
  · simp [h, chi]
  rcases quadraticChar_dichotomy h with e|e <;> norm_num [chi,e]

theorem chi_sq_one {x : L} (hx : x ≠ 0) : chi x ^ 2 = 1 := by
  rcases quadraticChar_dichotomy hx with e|e <;> norm_num [chi,e]

def twoVal (a b x : L) : ℝ := chi (x-a) * chi (x-b)

end TgfqtLongProof
end

noncomputable section
open Finset
open scoped Classical
namespace TgfqtLongProof

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

def cutVal (a b x : L) : ℝ := if x = b then 0 else chi (x-a)

def omitSet (C : Finset L) (x : L) : ℝ := if x ∈ C then 0 else 1

inductive Shape (w : ℕ) : ℕ → (L → ℝ) → Prop
  | omitPoints (C : Finset L) (hc : C.card ≤ w) (ht : C.card ≤ 2) :
    Shape w 0 (omitSet C)
  | cut (a b : L) (hw : 1 ≤ w) (ha : a ≠ b → 2 ≤ w) :
    Shape w 2 (cutVal a b)
  | both (a b : L) (hw : 2 ≤ w) (ha : a ≠ b) :
    Shape w 3 (twoVal a b)

def grade (e f : ℕ) := if Odd e then (if Odd f then 3 else 2) else if Odd f then 2 else 0

def place (e : ℕ) := if e = 0 then 0 else 1

theorem pow_odd (x : L) {e : ℕ} (he : Odd e) : chi x ^ e = chi x := by
  by_cases hx : x = 0
  · have hh : e ≠ 0 := by obtain ⟨m,rfl⟩ := he; omega
    simp [chi,hx,zero_pow hh]
  obtain ⟨m,rfl⟩ := he
  rw [pow_succ, pow_mul, chi_sq_one hx, one_pow, one_mul]

theorem pow_even (x : L) {e : ℕ} (he : ¬ Odd e) (hne : e ≠ 0) :
    chi x ^ e = if x = 0 then 0 else 1 := by
  by_cases hx : x = 0
  · simp [chi,hx,zero_pow hne]
  obtain ⟨m,rfl⟩ := Nat.not_odd_iff_even.mp he
  rw [← two_mul, pow_mul, chi_sq_one hx, one_pow, ite_eq_right hx]

theorem shape_one (a : L) (w : ℕ) (hw : 1 ≤ w) :
    Shape w 2 (fun x => chi (x-a)) := by
  have he : (fun x => chi (x-a)) = cutVal a a := by
    funext x
    by_cases h : x = a
    · simp [cutVal,h,chi]
    · simp [cutVal,h]
  rw [he]
  exact .cut _ _ hw (by simp)

theorem shape_pair (a b : L) {w e f : ℕ} (hw : place e + place f ≤ w)
    (hab : e ≠ 0 → f ≠ 0 → a ≠ b) :
    Shape w (grade e f) (fun x => chi (x-a)^e * chi (x-b)^f) := by
  by_cases h : Odd e
  · have en : e ≠ 0 := by obtain ⟨m,rfl⟩ := h; omega
    simp only [grade, h, ite_true, pow_odd _ h]
    by_cases k : Odd f
    · have fnn : f ≠ 0 := by obtain ⟨m,rfl⟩ := k; omega
      rw [ite_eq_left k]
      simp only [pow_odd _ k]
      exact .both a b (by simpa [place, en, fnn] using hw) (hab en fnn)
    rw [ite_eq_right k]
    by_cases fz : f = 0
    · simp only [fz, pow_zero, mul_one]
      exact shape_one _ _ (by simpa [place,en,fz] using hw)
    have he : (fun x => chi (x-a) * chi (x-b)^f) = cutVal a b := by
      funext x
      simp only [pow_even _ k fz, sub_eq_zero]
      by_cases hx : x = b <;> simp [cutVal, hx]
    have hw2 : 2 ≤ w := by simpa [place, en, fz] using hw
    rw [he]
    exact .cut _ _ (by omega) (fun _ => hw2)
  simp only [grade, h, ite_false]
  by_cases k : Odd f
  · have fnn : f ≠ 0 := by obtain ⟨m,rfl⟩ := k; omega
    simp only [k, ite_true, pow_odd _ k]
    by_cases ez : e = 0
    · simp only [ez, pow_zero, one_mul]
      exact shape_one _ _ (by simpa [place,ez,fnn] using hw)
    have he : (fun x => chi (x-a)^e * chi (x-b)) = cutVal b a := by
      funext x
      simp only [pow_even _ h ez, sub_eq_zero]
      by_cases hx : x = a <;> simp [cutVal, hx]
    have hw2 : 2 ≤ w := by simpa [place, ez, fnn] using hw
    rw [he]
    exact .cut _ _ (by omega) (fun _ => hw2)
  rw [ite_eq_right k]
  by_cases ez : e = 0
  · by_cases fz : f = 0
    · simp only [ez, fz, pow_zero, one_mul]
      rw [show (fun _ : L => (1 : ℝ)) = omitSet ∅ by funext x; simp [omitSet]]
      exact .omitPoints _ (by simp) (by simp)
    have he : (fun x => chi (x-a)^e * chi (x-b)^f) = omitSet {b} := by
      funext x
      simp only [ez, pow_zero, one_mul, pow_even _ k fz, sub_eq_zero, omitSet, mem_singleton]
    rw [he]
    exact .omitPoints _ (by simpa [place,ez,fz] using hw) (by simp)
  by_cases fz : f = 0
  · have he : (fun x => chi (x-a)^e * chi (x-b)^f) = omitSet {a} := by
      funext x
      simp only [fz, pow_zero, mul_one, pow_even _ h ez, sub_eq_zero, omitSet, mem_singleton]
    rw [he]
    exact .omitPoints _ (by simpa [place,ez,fz] using hw) (by simp)
  have he : (fun x => chi (x-a)^e * chi (x-b)^f) = omitSet {a,b} := by
    funext x
    rw [pow_even _ h ez, pow_even _ k fz]
    by_cases hx : x = a <;> by_cases hy : x = b <;>
      simp only [omitSet, mem_insert, mem_singleton, sub_eq_zero, hx, hy] <;> simp_all
  rw [he]
  exact .omitPoints _ (card_le_two.trans (by simpa [place,ez,fz] using hw)) card_le_two

theorem shape_abs {w s : ℕ} {u : L → ℝ} (h : Shape w s u) (x : L) :
    |u x| ≤ 1 := by
  cases h with
  | omitPoints C _ _ => by_cases hx : x ∈ C <;> simp [omitSet, hx]
  | cut a b _ _ =>
    unfold cutVal
    split
    · simp
    · exact chi_abs_le_one _
  | both a b _ _ =>
    rw [twoVal, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (chi_abs_le_one _)).trans (chi_abs_le_one _)

theorem shape_total (ho : Odd (Fintype.card L)) {w s : ℕ} {u : L → ℝ}
    (h : Shape w s u) (hs : s ≠ 0) : |∑ x : L, u x| ≤ 1 := by
  cases h with
  | omitPoints _ _ _ => contradiction
  | cut a b _ _ =>
    have he (x : L) : cutVal a b x = chi (x-a) - if x = b then chi (x-a) else 0 := by
      by_cases hx : x = b <;> simp [cutVal,hx]
    have hz : ∑ x : L, chi (x-a) = 0 := by
      unfold chi
      exact_mod_cast (Conjectures.TwinPrimes.FqtLocalCharacterSumsAndTailBound.1 L ho).1 a
    simp_rw [he, sum_sub_distrib, hz]
    simpa using chi_abs_le_one (b-a)
  | both a b hw hab => simp only [twoVal, chi_corr ho, ite_eq_right hab]; norm_num

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def mob (f : K[X]) : ℝ :=
  if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ f}
  else 0

def mobZ (f : K[X]) : ℤ :=
  if Squarefree f then (-1 : ℤ) ^ (primes f).card else 0

def mang (f : K[X]) : ℝ :=
  ∑ᶠ P : K[X], if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then
    (P.natDegree : ℝ) else 0

def units (j : ℕ) (h : K[X]) := sel (mon j) (fun f => IsCoprime f h)

theorem mem_units {j : ℕ} {f h : K[X]} :
    f ∈ units j h ↔ (f.Monic ∧ f.natDegree = j) ∧ IsCoprime f h :=
  mem_sel.trans (and_congr_left' mem_mon_iff)

theorem eq_mobZ (f : K[X]) : mob f = (mobZ f : ℝ) := by
  by_cases hs : Squarefree f
  · have he : {P : K[X] | P.Monic ∧ Irreducible P ∧ P ∣ f} = ↑(primes f) := by
      ext P
      exact (mem_primes_iff hs.ne_zero).symm
    simp only [mob, mobZ, ite_eq_left hs, he, Set.ncard_coe_finset, Int.cast_pow,
      Int.cast_neg, Int.cast_one]
  · simp [mob, mobZ, hs]

omit [Fintype K] [DecidableEq K] in
theorem abs_mob_le (f : K[X]) : |mob f| ≤ 1 := by
  unfold mob
  split <;> simp [abs_pow]

theorem eq_mang {f : K[X]} (hf : f ≠ 0) : mang f = Λ f := by
  unfold mang
  rw [finsum_eq_sum_of_support_subset _ (s := primes f)]
  · apply sum_congr rfl
    intro P hP
    obtain ⟨hm, hi, _⟩ := (mem_primes_iff hf).mp hP
    simp only [hm, hi, true_and, Nat.succ_le_iff]
  · intro P h
    by_contra hn
    apply h
    apply ite_eq_right
    rintro ⟨hm, hi, a, ha, he⟩
    apply hn
    exact (mem_primes_iff hf).mpr ⟨hm, hi, he.symm ▸ dvd_pow_self P ha.ne'⟩

theorem finsum_units (j : ℕ) (h : K[X]) (f : K[X] → ℝ) :
    (∑ᶠ g : K[X], if (g.Monic ∧ g.natDegree = j) ∧ IsCoprime g h then f g else 0) =
      ∑ g ∈ units j h, f g := by
  rw [finsum_eq_sum_of_support_subset _ (s := units j h)]
  · exact sum_congr rfl fun _ hg => ite_eq_left (mem_units.mp hg)
  · intro g hg
    exact mem_units.mpr (by by_contra hn; exact hg (ite_eq_right hn))

theorem long_Ioc (J n : ℕ) : Ioc J n = Icc (J + 1) n :=
  (Finset.Icc_succ_left_eq_Ioc J n).symm

def term (n : ℕ) (h : K[X]) (j : ℕ) : ℝ :=
  (j : ℝ) * ∑ᶠ C : K[X], if (C.Monic ∧ C.natDegree = j) ∧ IsCoprime C h then
    mob C * (∑ᶠ b : K[X], if (b.Monic ∧ b.natDegree = n-j) ∧ IsCoprime b h then
      mang (h + C*b) else 0)
  else 0

theorem term_units (n : ℕ) (h : K[X]) (j : ℕ) :
    term n h j = (j : ℝ) * ∑ C ∈ units j h, mob C *
        ∑ B ∈ units (n-j) h, mang (h+C*B) := by
  unfold term
  simp_rw [finsum_units]

theorem mon_add_prod {n j : ℕ} {h C B : K[X]} (hh : h.natDegree < n) (hj : j ≤ n)
    (hc : C ∈ mon j) (hb : B ∈ mon (n-j)) : h + C*B ∈ mon n := by
  obtain ⟨cm, cd⟩ := mem_mon_iff.mp hc
  obtain ⟨bm, bd⟩ := mem_mon_iff.mp hb
  have hd : (C*B).natDegree = n := by
    rw [natDegree_mul cm.ne_zero bm.ne_zero, cd, bd, Nat.add_sub_of_le hj]
  have hlt := degree_lt_degree (show h.natDegree < (C*B).natDegree by omega)
  rw [add_comm]
  exact mem_mon_iff.mpr ⟨(cm.mul bm).add_of_left hlt,
    (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩

theorem assembly_long {n : ℕ} {h : K[X]} (hh : h.natDegree < n) :
    (∑ j ∈ Ioc (101*n/200) n, term n h j) =
    ∑ j ∈ Icc (101*n/200+1) n, (j : ℝ) *
      ∑ C ∈ units j h, (mobZ C : ℝ) * ∑ B ∈ units (n-j) h, Λ (h+C*B) := by
  rw [long_Ioc]
  refine sum_congr rfl fun j hj => ?_
  rw [term_units]
  congr 1
  apply sum_congr rfl
  intro C hc
  rw [eq_mobZ]
  congr 1
  apply sum_congr rfl
  intro B hb
  exact eq_mang (mem_mon_iff.mp
    (mon_add_prod hh (mem_Icc.mp hj).2 (mem_sel.mp hc).1 (mem_sel.mp hb).1)).1.ne_zero

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def width (K : Type) [Field K] (d : ℕ) := (d + ringChar K - 1) / ringChar K

theorem small_iff {d : ℕ} {s : K[X]} :
    s ∈ low (width K d) ↔ s ^ ringChar K ∈ low d := by
  have hp := (CharP.char_is_prime K (ringChar K)).pos
  rw [mem_low_iff_degree_lt, mem_low_iff_degree_lt]
  by_cases hs : s = 0
  · simp [hs, zero_pow hp.ne']
  rw [degree_eq_natDegree hs, degree_eq_natDegree (pow_ne_zero _ hs), natDegree_pow]
  norm_cast
  unfold width
  rw [Nat.lt_div_iff_mul_lt hp, mul_comm]
  have hx : d + ringChar K - 1 - (ringChar K - 1) = d := by omega
  rw [hx]

omit [DecidableEq K] in
theorem is_power {f : K[X]} (hf : f.derivative = 0) :
    ∃ s : K[X], s ^ ringChar K = f := by
  let : ExpChar K (ringChar K) := ExpChar.prime (CharP.char_is_prime K _)
  have hfrob : Function.Surjective (frobenius K (ringChar K)) :=
    (Finite.surjective_of_injective (frobenius_inj K (ringChar K)))
  obtain ⟨s, hs⟩ := Polynomial.map_surjective _ hfrob (contract (ringChar K) f)
  exact ⟨s, by rw [← map_frobenius_expand, map_expand, hs, expand_contract' _ hf]⟩

theorem low_add_mon {d : ℕ} {r v : K[X]} (hr : r ∈ mon d) (hv : v ∈ low d) :
    r + v ∈ mon d := by
  obtain ⟨hm, hd⟩ := mem_mon_iff.mp hr
  have he : v.degree < r.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact mem_low_iff_degree_lt.mp hv
  exact mem_mon_iff.mpr ⟨hm.add_of_left he, (natDegree_add_eq_left_of_degree_lt he).trans hd⟩

theorem sub_mem_low {d : ℕ} {W r : K[X]} (hW : W ∈ mon d) (hr : r ∈ mon d) :
    W - r ∈ low d := by
  obtain ⟨wm, wd⟩ := mem_mon_iff.mp hW
  obtain ⟨rm, rd⟩ := mem_mon_iff.mp hr
  have he : W.degree = r.degree := by
    rw [degree_eq_natDegree wm.ne_zero, degree_eq_natDegree rm.ne_zero, wd, rd]
  have hl := degree_sub_lt_left he wm.ne_zero (wm.leadingCoeff.trans rm.leadingCoeff.symm)
  rw [degree_eq_natDegree wm.ne_zero, wd] at hl
  exact mem_low_iff_degree_lt.mpr hl

theorem fiber_mem {d : ℕ} {r s : K[X]} (hr : r ∈ mon d) (hs : s ∈ low (width K d)) :
    r + s ^ ringChar K ∈ sel (mon d) (fun W => W.derivative = r.derivative) := by
  refine mem_sel.mpr ⟨low_add_mon hr (small_iff.mp hs), ?_⟩
  rw [derivative_add, derivative_pow, CharP.cast_eq_zero K (ringChar K), map_zero,
    zero_mul, zero_mul, add_zero]

theorem fiber_exists_unique {d : ℕ} {W r : K[X]} (hr : r ∈ mon d) (hW : W ∈ mon d)
    (hy : W.derivative = r.derivative) :
    ∃! s : K[X], s ∈ low (width K d) ∧ r + s ^ ringChar K = W := by
  have hd : (W-r).derivative = 0 := by rw [derivative_sub, hy, sub_self]
  obtain ⟨s,hs⟩ := is_power hd
  have he : r + s ^ ringChar K = W := by rw [hs, add_sub_cancel]
  refine ⟨s, ⟨small_iff.mpr (by rw [hs]; exact sub_mem_low hW hr), he⟩, ?_⟩
  intro t ht
  let : ExpChar K[X] (ringChar K) := ExpChar.prime (CharP.char_is_prime K _)
  exact frobenius_inj K[X] (ringChar K) (add_left_cancel (ht.2.trans he.symm))

theorem fiber_sum {d : ℕ} {r : K[X]} (hr : r ∈ mon d) (U : K[X] → ℝ) :
    (∑ W ∈ sel (mon d) (fun W => W.derivative = r.derivative), U W) =
    ∑ s ∈ low (width K d), U (r + s ^ ringChar K) := by
  let : ExpChar K[X] (ringChar K) := ExpChar.prime (CharP.char_is_prime K _)
  symm
  apply sum_bij (fun s _ => r + s ^ ringChar K)
  · exact fun _ hs => fiber_mem hr hs
  · exact fun _ _ _ _ e => frobenius_inj K[X] (ringChar K) (add_left_cancel e)
  · intro W hW
    obtain ⟨hw, he⟩ := mem_sel.mp hW
    obtain ⟨s,hs,hsw⟩ := (fiber_exists_unique hr hw he).exists
    exact ⟨s, hs, hsw⟩
  · intros; rfl

theorem fiber_card {d : ℕ} {r : K[X]} (hr : r ∈ mon d) :
    (sel (mon d) (fun W => W.derivative = r.derivative)).card =
    (Fintype.card K) ^ width K d := by
  have e := fiber_sum hr (fun _ => 1)
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_low, Nat.cast_inj] using e

end TgfqtLongProof
end

section

/- Adapted under Apache-2.0 from the Goldbach project,
   Conjectures.TwinPrimes.FqtDerivativeAveragingAndProp2
   at 4f9143d9277b7bdb9322f76f25fd0b4c1c3843d4.
   The polynomial enumeration now uses the original definitions by susuqqim
   from FqtBezoutUnitsAndProgressionAvg. The duplicate definitions and
   final wrappers have been dropped and the remaining names scoped here. -/

namespace TgfqtLongProof

noncomputable section
namespace DerSigns
open scoped Classical
open Finset Polynomial UniqueFactorizationMonoid FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def ord (P D : F[X]) : ℕ :=
  (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)).card

omit [Fintype F] in
lemma ord_count {P D : F[X]} (hm : P.Monic) (hi : Irreducible P) (hd : D ≠ 0) :
    ord P D = (normalizedFactors D).count P := by
  have hn := (normalize_eq_self_iff_monic hm.ne_zero).mpr hm
  have he : (normalizedFactors D).count P = vp P D := by
    apply count_normalizedFactors_eq hi hn ((pow_dvd_iff_le_vp hm hi hd _).mpr le_rfl)
    rw [pow_dvd_iff_le_vp hm hi hd]; omega
  have hle : vp P D ≤ D.natDegree := Nat.findGreatest_le _
  rw [he,ord]
  have eq : (@Finset.filter ℕ (fun k => P ^ k ∣ D) (fun _ => Classical.propDecidable _) (Finset.Icc 1 D.natDegree)) =
      Finset.Icc 1 (vp P D) := by
    ext k
    rw [mem_filter, mem_Icc, mem_Icc, pow_dvd_iff_le_vp hm hi hd]; omega
  rw [eq, Nat.card_Icc]; omega

omit [Fintype F] in
lemma ord_spec {P D : F[X]} (hm : P.Monic) (hi : Irreducible P) (hd : D ≠ 0) (k : ℕ) :
    P^k ∣ D ↔ k ≤ ord P D := by
  rw [ord_count hm hi hd, pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hd,
    (normalize_eq_self_iff_monic hm.ne_zero).mpr hm, ENat.natCast_le_natCast]

omit [Fintype F] in
lemma half_pow {P a b : F[X]} {e : ℕ} (hp : Prime P) (he : 1 ≤ e)
    (h : P^(2*e-1) ∣ a*b) : P^e ∣ a ∨ P^e ∣ b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [pow_dvd_iff_le_emultiplicity,emultiplicity_mul hp,
      emultiplicity_eq_count_normalizedFactors hp.irreducible ha,
      emultiplicity_eq_count_normalizedFactors hp.irreducible hb,← Nat.cast_add, ENat.natCast_le_natCast] at h
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
      emultiplicity_eq_count_normalizedFactors hp.irreducible ha,
      emultiplicity_eq_count_normalizedFactors hp.irreducible hb,ENat.natCast_le_natCast,ENat.natCast_le_natCast]
  omega

lemma signs {Q A G R : F[X]} {a : F} (hq : Q.Monic) (hs : Squarefree (A * G)) (ha : a ≠ 0)
    {Y₀ Y : F[X]} (h₀ : Q ^ 2 ∣ C a * A * G * Y₀ ^ 2 - R)
    (hY : Q ^ 2 ∣ C a * A * G * Y ^ 2 - R) {P : F[X]} (hP : P ∈ primes Q) :
    P ^ ord P Q ∣ Y - Y₀ ∨ P ^ ord P Q ∣ Y + Y₀ := by
  obtain ⟨hm,hi,hD⟩ := (mem_primes_iff hq.ne_zero).mp hP
  have he : 1 ≤ ord P Q := (ord_spec hm hi hq.ne_zero 1).mp (by simpa using hD)
  apply half_pow hi.prime he
  have hs' : Q^2 ∣ (A*G)*((Y-Y₀)*(Y+Y₀)) := by
    have ht : Q^2 ∣ C a * ((A*G)*((Y-Y₀)*(Y+Y₀))) := by
      convert dvd_sub hY h₀ using 1
      ring
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd_mul_left.mp ht
  apply hs.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right hi.prime
  rw [show 2*ord P Q-1+1=ord P Q*2 by omega,pow_mul]
  exact (pow_dvd_pow_of_dvd ((ord_spec hm hi hq.ne_zero _).mpr le_rfl) 2).trans hs'

lemma lift_powers {Q Z : F[X]} (hq : Q.Monic)
    (h : ∀ P ∈ primes Q, P^ord P Q ∣ Z) : Q ∣ Z := by
  by_cases hz : Z=0
  · simp [hz]
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hq.ne_zero hz, Multiset.le_iff_count]
  intro P
  by_cases hP : P ∈ normalizedFactors Q
  · obtain ⟨hi,hm,hD⟩ := (Polynomial.mem_normalizedFactors_iff hq.ne_zero).mp hP
    have he := (ord_spec hm hi hz _).mp (h P ((mem_primes_iff hq.ne_zero).mpr ⟨hm,hi,hD⟩))
    simpa only [ord_count hm hi hz,ord_count hm hi hq.ne_zero] using he
  · simp [Multiset.count_eq_zero_of_notMem hP]

omit [Fintype F] [DecidableEq F] in
lemma quotient_eq {Q Y Z : F[X]} (hq : Q.Monic) (hh : Y /ₘ Q = Z /ₘ Q) (hd : Q ∣ Y-Z) :
    Y = Z := by
  by_contra he
  have hdeg := degree_le_of_dvd hd (sub_ne_zero.mpr he)
  have hs : Y-Z = Y %ₘ Q - Z %ₘ Q := by
    have hY := modByMonic_add_div Y Q
    rw [hh] at hY
    linear_combination (modByMonic_add_div Z Q) - hY
  rw [hs] at hdeg
  exact (not_lt_of_ge hdeg) (lt_of_le_of_lt (degree_sub_le _ _)
    (max_lt (degree_modByMonic_lt _ hq) (degree_modByMonic_lt _ hq)))

lemma short_quotient {Q Y : F[X]} (hq : Q.Monic) (L : ℕ)
    (hY : Y ∈ low (Q.natDegree+L+1)) : Y /ₘ Q ∈ low (L+1) := by
  apply mem_low_iff.mpr
  intro j hj
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_divByMonic Y hq]
  have he : Y.natDegree < Q.natDegree+L+1 := by
    by_cases hz : Y=0
    · simp [hz]
    · have hd := mem_low_iff_degree_lt.mp hY
      rw [degree_eq_natDegree hz] at hd
      exact_mod_cast hd
  omega

lemma signed_card {Q A G R : F[X]} {a : F} (hq : Q.Monic) (hs : Squarefree (A * G))
    (ha : a ≠ 0) (L : ℕ) :
    (sel (low (Q.natDegree+L+1)) (fun y => Q^2 ∣ C a*A*G*y^2-R)).card ≤
      2^(primes Q).card * (Fintype.card F)^(L+1) := by
  let S := sel (low (Q.natDegree+L+1)) (fun y => Q^2 ∣ C a*A*G*y^2-R)
  by_cases hx : S.Nonempty
  · obtain ⟨y₀,h₀⟩ := hx
    let bits := fun y : F[X] => sel (primes Q) (fun P => P^ord P Q ∣ y-y₀)
    let T := (primes Q).powerset ×ˢ low (F:=F) (L+1)
    have hcard : T.card = 2^(primes Q).card * (Fintype.card F)^(L+1) := by
      unfold T
      rw [card_product, card_powerset, card_low]
    rw [← hcard]
    apply Finset.card_le_card_of_injOn (fun y => (bits y,y /ₘ Q))
    · intro y hy
      rw [Finset.mem_coe,mem_product,mem_powerset]
      exact ⟨fun _ hp => (mem_sel.mp hp).1,short_quotient hq L (mem_sel.mp hy).1⟩
    · intro y hy z hz he
      have hv : bits y = bits z := congrArg Prod.fst he
      apply quotient_eq hq (congrArg Prod.snd he)
      apply lift_powers hq
      intro P hP
      have heq : P^ord P Q ∣ y-y₀ ↔ P^ord P Q ∣ z-y₀ := by
        have hs' : P ∈ bits y ↔ P ∈ bits z := by rw [hv]
        simpa only [bits, mem_sel, hP,true_and] using hs'
      by_cases h : P^ord P Q ∣ y-y₀
      · simpa using dvd_sub h (heq.mp h)
      · have h₀' := (mem_sel.mp h₀).2
        have hy' := (signs hq hs ha h₀' (mem_sel.mp hy).2 hP).resolve_left h
        have hz' := (signs hq hs ha h₀' (mem_sel.mp hz).2 hP).resolve_left (mt heq.mpr h)
        simpa using dvd_sub hy' hz'
  · change S.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hx,card_empty]
    exact Nat.zero_le _

theorem signs_part {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (Q A G R : F[X]) (a : F) (L : ℕ) (hq : Q.Monic) (hs : Squarefree (A*G)) (ha : a ≠ 0) :
    let sol := fun Y : F[X] => Q ^ 2 ∣ C a * A * G * Y ^ 2 - R
    (∀ Y₀ Y, sol Y₀ → sol Y → ∀ P ∈ primes Q,
      P ^ ord P Q ∣ Y - Y₀ ∨ P ^ ord P Q ∣ Y + Y₀) ∧
    (sel (low (Q.natDegree + L + 1)) sol).card ≤ 2 ^ (primes Q).card * (Fintype.card F) ^ (L + 1) :=
  ⟨fun _ _ h0 hy _ hp => signs hq hs ha h0 hy hp, signed_card hq hs ha L⟩

end DerSigns
end

noncomputable section
namespace DerSigns
open scoped Classical
open Finset Polynomial UniqueFactorizationMonoid FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def radP (T S : F[X]) : F[X] :=
  (sel (primes T) (fun P => ¬ P ∣ S ∧ Odd (ord P T))).prod id

def D (Q u y : F[X]) : F[X] := Q^2 * y + Q * u.derivative - Q.derivative * u
def rad (Q u h y : F[X]) := radP (D Q u y) (Q*h)
def mass (Q u h y : F[X]) := (Fintype.card F : ℝ) ^ (-((rad Q u h y).natDegree : ℤ))
def loss (Q h : F[X]) := (2 : ℝ) ^ ((primes (Q*h)).card + (primes Q).card)
def budget (Q h : F[X]) (d : ℕ) :=
  let x := (Fintype.card F : ℝ)
  ((2 : ℝ) * ((Q.natDegree : ℝ)+d)+1)*(x-1)*x*loss Q h*x^((d:ℝ)/2)

lemma odd_part {T S Y A : F[X]} (ht : T ≠ 0) (hs : S ≠ 0)
    (he : Y^2*A=T) (ha : Squarefree A) :
    ∃ U ∈ (primes S).powerset,
      C A.leadingCoeff * (radP T S * U.prod id) = A := by
  have hn : Y^2*A ≠ 0 := by rwa [he]
  have hy := left_ne_zero_of_mul hn
  have h0 := right_ne_zero_of_mul hn
  have hnd := (squarefree_iff_nodup_normalizedFactors h0).mp ha
  let V := (normalizedFactors A).toFinset
  let p := fun P : F[X] => ¬ P ∣ S
  have hh : sel (primes T) (fun P => ¬ P ∣ S ∧ Odd (ord P T)) = V.filter p := by
    ext P
    rw [mem_sel, mem_filter, mem_primes_iff ht]
    have hv : P ∈ V ↔ P ∈ normalizedFactors A := Multiset.mem_toFinset
    have he' : P ∈ normalizedFactors A ↔ Irreducible P ∧ P.Monic ∧ P ∣ A :=
      Polynomial.mem_normalizedFactors_iff h0
    have hodd (hm : P.Monic) (hi : Irreducible P) :
        Odd (ord P T) ↔ P ∈ normalizedFactors A := by
      rw [ord_count hm hi ht, ← he, normalizedFactors_mul hy h0, normalizedFactors_pow,
        Multiset.count_add,Multiset.count_nsmul]
      by_cases hp : P ∈ normalizedFactors A
      · rw [Multiset.count_eq_one_of_mem hnd hp,iff_true_intro hp,iff_true]
        exact ⟨_,rfl⟩
      · rw [Multiset.count_eq_zero_of_notMem hp,iff_false_intro hp]
        simp
    rw [hv]
    constructor
    · rintro ⟨⟨hm,hi,_⟩,hp,ho⟩
      exact ⟨(hodd hm hi).mp ho,hp⟩
    · rintro ⟨hP,hp⟩
      obtain ⟨hi,hm,hd⟩ := he'.mp hP
      exact ⟨⟨hm,hi,hd.trans (he ▸ dvd_mul_left _ _)⟩,hp,(hodd hm hi).mpr hP⟩
  refine ⟨V.filter (fun P => ¬ p P),mem_powerset.mpr ?_,?_⟩
  · intro P hP
    obtain ⟨hv,hp⟩ := mem_filter.mp hP
    obtain ⟨hi,hm,_⟩ := (Polynomial.mem_normalizedFactors_iff h0).mp (Multiset.mem_toFinset.mp hv)
    exact (mem_primes_iff hs).mpr ⟨hm,hi,not_not.mp hp⟩
  · rw [radP, hh, prod_filter_mul_prod_filter_not, prod_eq_multiset_prod, Multiset.map_id]
    unfold V
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnd,leadingCoeff_mul_prod_normalizedFactors]

lemma split_square {T S : F[X]} (ht : T ≠ 0) (hs : S ≠ 0) :
    ∃ a : F, a ≠ 0 ∧ ∃ U ∈ (primes S).powerset, ∃ Y : F[X],
    Squarefree (radP T S * U.prod id) ∧ C a * radP T S * U.prod id * Y^2 = T := by
  obtain ⟨Y,A,he,ha⟩ := exists_sq_mul_squarefree T
  have ha0 : A ≠ 0 := right_ne_zero_of_mul (by rwa [he] : Y^2*A ≠ 0)
  obtain ⟨U,hU,hu⟩ := odd_part ht hs he ha
  refine ⟨A.leadingCoeff,leadingCoeff_ne_zero.mpr ha0,U,hU,Y,?_,?_⟩
  · exact ha.squarefree_of_dvd ⟨_,hu.symm.trans (mul_comm _ _)⟩
  · rw [mul_assoc (C A.leadingCoeff),hu,mul_comm,he]

lemma radP_monic {T : F[X]} (ht : T ≠ 0) (S : F[X]) : (radP T S).Monic := by
  apply monic_prod_of_monic
  intro P hP
  exact ((mem_primes_iff ht).mp (mem_sel.mp hP).1).1

lemma deg_bound {Q u y : F[X]} {d : ℕ} (hu : u=0 ∨ u.natDegree < Q.natDegree)
    (hy : y ∈ low d) : (D Q u y).natDegree ≤ 2*Q.natDegree+d := by
  have hu' : u.natDegree ≤ Q.natDegree := by
    rcases hu with rfl|hu
    · simp
    · omega
  have hy' : y.natDegree ≤ d := by
    by_cases hz : y=0
    · simp [hz]
    · have hd := mem_low_iff_degree_lt.mp hy
      rw [degree_eq_natDegree hz] at hd
      exact le_of_lt (by exact_mod_cast hd)
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_))
  · rw [natDegree_pow]; omega
  · have := natDegree_derivative_le u; omega
  · have := natDegree_derivative_le Q; omega

lemma deg_halves {A Y T : F[X]} {n d : ℕ} (ht : T ≠ 0) (he : A*Y^2=T)
    (hd : T.natDegree ≤ 2*n+d) : Y ∈ low (n+d/2+1) := by
  have h0 : A*Y^2 ≠ 0 := by rwa [he]
  rw [← he, natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), natDegree_pow] at hd
  apply mem_low_iff.mpr
  intro j hj
  apply coeff_eq_zero_of_natDegree_lt
  omega

lemma deg_rad {Q u h y : F[X]} {d : ℕ} (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u=0 ∨ u.natDegree < Q.natDegree) (hy : y ∈ low d) (ht : D Q u y ≠ 0) :
    (rad Q u h y).natDegree ≤ 2*(Q.natDegree+d) := by
  obtain ⟨a,_,U,_,Y,_,he⟩ := split_square ht (mul_ne_zero hq.ne_zero hh)
  have hd : rad Q u h y ∣ D Q u y := he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  exact (natDegree_le_of_dvd hd ht).trans ((deg_bound hu hy).trans (by omega))

omit [Fintype F] [DecidableEq F] in
lemma d_inj {Q u : F[X]} (hq : Q.Monic) : Function.Injective (D Q u) := by
  intro y z he
  exact mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) (add_right_cancel (sub_left_inj.mp he))

lemma count_A {Q u h : F[X]} {d : ℕ} (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u=0 ∨ u.natDegree < Q.natDegree) (A : F[X]) :
    ((sel (low d) (fun y => D Q u y ≠ 0)).filter (fun y => rad Q u h y = A)).card ≤
    (Fintype.card F-1) * 2^(primes (Q*h)).card * (2^(primes Q).card * (Fintype.card F)^(d/2+1)) := by
  let S := (sel (low d) (fun y => D Q u y ≠ 0)).filter (fun y => rad Q u h y = A)
  let T := ((Finset.univ : Finset F).erase 0) ×ˢ (primes (Q*h)).powerset
  let r := Q * u.derivative - Q.derivative * u
  let sol := fun z : F × Finset F[X] =>
    if Squarefree (A * z.2.prod id) then (sel (low (Q.natDegree+d/2+1))
      (fun Y => Q^2 ∣ C z.1 * A * z.2.prod id * Y^2 - r)).image
        (fun Y => C z.1 * A * z.2.prod id * Y^2) else ∅
  have hc : T.card = (Fintype.card F-1) * 2^(primes (Q*h)).card := by
    simp [T,card_erase_of_mem]
  rw [← hc]
  refine le_trans (le_of_eq (card_image_of_injective S (d_inj (u:=u) hq)).symm)
    ((card_le_card (t:=T.biUnion sol) ?_).trans ((card_biUnion_le).trans ?_))
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hA⟩ := mem_filter.mp hy
    obtain ⟨hl,hne⟩ := mem_sel.mp hs
    obtain ⟨a,ha,U,hU,Y,hsq,he⟩ := split_square hne (mul_ne_zero hq.ne_zero hh)
    change radP (D Q u y) (Q*h) = A at hA
    rw [hA] at hsq he
    refine mem_biUnion.mpr ⟨(a,U),mem_product.mpr ⟨mem_erase.mpr ⟨ha,mem_univ _⟩,hU⟩,?_⟩
    dsimp only [sol]
    rw [ite_eq_left hsq]
    refine mem_image.mpr ⟨Y,mem_sel.mpr ⟨deg_halves hne he (deg_bound hu hl),?_⟩,he⟩
    rw [he]
    refine ⟨y,?_⟩
    unfold D r
    ring
  · rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨ha,_⟩ := mem_erase.mp (mem_product.mp hz).1
    dsimp only [sol]
    split
    · exact card_image_le.trans (signed_card hq ‹Squarefree _› ha (d/2))
    · simp

lemma mass_bound {Q u h : F[X]} (d : ℕ) (hq : Q.Monic) (hh : h ≠ 0)
    (hu : u=0 ∨ u.natDegree < Q.natDegree) :
    (sel (low d) (fun y => D Q u y ≠ 0)).sum (mass Q u h) ≤ budget Q h d := by
  let q := Fintype.card F
  let x : ℝ := q
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hq1
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  let S := sel (low d) (fun y => D Q u y ≠ 0)
  let m := 2*(Q.natDegree+d)+1
  let T := (range m).biUnion (mon (F:=F))
  let N := (q-1)*2^(primes (Q*h)).card*(2^(primes Q).card*q^(d/2+1))
  have hmap : ∀ y ∈ S, rad Q u h y ∈ T := by
    intro y hy
    obtain ⟨hl,hn⟩ := mem_sel.mp hy
    refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (deg_rad (h:=h) hq hh hu hl hn)),?_⟩
    exact mem_mon_iff.mpr ⟨radP_monic hn _,rfl⟩
  have hb : ∀ A ∈ T, (∑ y ∈ S with rad Q u h y=A, mass Q u h y) ≤
      N * x^(-(A.natDegree:ℤ)) := by
    intro A _
    trans ∑ _y ∈ S with rad Q u h _y=A, x^(-(A.natDegree:ℤ))
    · apply le_of_eq
      refine sum_congr rfl fun y hy => ?_
      rw [mass,(mem_filter.mp hy).2]
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_A (d:=d) hq hh hu A)) (by positivity)
  have hpair : Set.PairwiseDisjoint (↑(range m)) (mon (F:=F)) := by
    intro i _ j _ hne
    exact disjoint_left.mpr fun a hi hj =>
      hne ((mem_mon_iff.mp hi).2.symm.trans (mem_mon_iff.mp hj).2)
  rw [← sum_fiberwise_of_maps_to hmap]
  refine (sum_le_sum hb).trans ?_
  unfold T
  rw [sum_biUnion hpair]
  trans ∑ _i ∈ range m, (N:ℝ)
  · refine sum_le_sum fun i _ => ?_
    trans ∑ _a ∈ mon (F:=F) i, (N:ℝ)*x^(-(i:ℤ))
    · exact le_of_eq (sum_congr rfl fun a ha => by rw [(mem_mon_iff.mp ha).2])
    · rw [sum_const, nsmul_eq_mul, card_mon, Nat.cast_pow]
      change x^i * ((N:ℝ)*x^(-(i:ℤ))) ≤ (N:ℝ)
      rw [zpow_neg,zpow_natCast]
      exact le_of_eq (by field_simp)
  · rw [sum_const,nsmul_eq_mul,card_range]
    have hpow : x^(d/2) ≤ x^((d:ℝ)/2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
        exact_mod_cast (Nat.div_mul_le_self d 2))
    have hloss : 0 ≤ loss Q h := by unfold loss; positivity
    trans (m:ℝ) * (x-1) * x * loss Q h * x^(d/2)
    · apply le_of_eq
      dsimp only [N,loss]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1]
      push_cast
      rw [pow_succ, pow_add]
      change _ = (m:ℝ) * ((q:ℝ)-1) * (q:ℝ) * _ * (q:ℝ)^(d/2)
      ring
    · have hsub : 0 ≤ x-1 := sub_nonneg.mpr hx1
      have hm : (m:ℝ) = 2*((Q.natDegree:ℝ)+d)+1 := by dsimp [m]; push_cast; ring
      rw [hm]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)

end DerSigns
end

/-! Counting derivative fibres by retaining precisely the exponents
not divisible by the characteristic. The source coefficient lemma is
adapted from FqtBezoutUnitsAndProgressionAvgAux.polyOfVec_coeff. -/
namespace FqtGauss
open Finset Polynomial
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open FqtBezoutUnitsAndProgressionAvgAux

def active (p d : ℕ) := (range d).filter fun i => ¬ p ∣ i

theorem card_active {p : ℕ} (hp : 0 < p) (d : ℕ) :
    (active p d).card = d - (d+p-1)/p := by
  have hcount : ((range d).filter fun i => p ∣ i).card = (d+p-1)/p := by
    cases d with
    | zero =>
      rw [zero_add, Nat.div_eq_of_lt (by omega : p-1 < p)]
      simp
    | succ n =>
      have he : ((range n.succ).filter fun i => p ∣ i) =
          insert 0 ((range n.succ).filter fun i => i ≠ 0 ∧ p ∣ i) := by
        ext i
        by_cases hi : i = 0
        · simp [hi]
        · simp [hi]
      rw [he, card_insert_of_notMem (by simp), Nat.card_multiples',
        show n.succ+p-1 = n+p by omega, Nat.add_div_right _ hp]
  have h := card_filter_add_card_filter_not (s:=range d) (fun i => p ∣ i)
  rw [hcount, card_range] at h
  unfold active
  omega

omit [Fintype F] [DecidableEq F] in
theorem vector_coeff {d : ℕ} (c : Fin d → F) (j : ℕ) :
    (Finset.univ.sum fun i : Fin d => Polynomial.C (c i) * Polynomial.X ^ i.val).coeff j =
      if h : j < d then c ⟨j, h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < d
  · simp only [hj, dite_true]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hj, dite_false]
    apply Finset.sum_eq_zero
    intro b _
    have : j ≠ b.val := fun h => hj (h ▸ b.isLt)
    simp [this]

def derivVec {d : ℕ} (c : Fin d → F) : Polynomial F :=
  derivative (X^d + ∑ i : Fin d, C (c i) * X ^ i.val)

def restrict {d : ℕ} (c : Fin d → F) (i : ↥(active (ringChar F) d)) : F :=
  c ⟨i.val, mem_range.mp (mem_filter.mp i.property).1⟩

omit [Fintype F] [DecidableEq F] in
theorem derivVec_eq_iff {d : ℕ} (a b : Fin d → F) :
    derivVec a = derivVec b ↔ restrict a = restrict b := by
  have hc (c : Fin d → F) (n : ℕ) :
      (derivVec c).coeff n =
       ((X^d : Polynomial F).coeff (n+1) +
       (if h : n+1 < d then c ⟨n+1,h⟩ else 0)) * ((n+1:ℕ):F) := by
    rw [derivVec, coeff_derivative, coeff_add, vector_coeff, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    funext i
    obtain ⟨j,hj⟩ := i
    obtain ⟨hjd,hp⟩ := mem_filter.mp hj
    have ht := mem_range.mp hjd
    have hne : (j : F) ≠ 0 := fun hz => hp ((CharP.cast_eq_zero_iff F (ringChar F) j).mp hz)
    cases j with
    | zero => exact (hne (Nat.cast_zero)).elim
    | succ n =>
      have hh := congrArg (fun f : Polynomial F => f.coeff n) h
      simp only [hc, ht, dite_true] at hh
      exact add_left_cancel (mul_right_cancel₀ hne hh)
  · intro h
    ext n
    rw [hc, hc]
    by_cases hp : ringChar F ∣ n+1
    · rw [(CharP.cast_eq_zero_iff F (ringChar F) (n+1)).mpr hp, mul_zero, mul_zero]
    by_cases ht : n+1 < d
    · have hh := congrFun h ⟨n+1, mem_filter.mpr ⟨mem_range.mpr ht, hp⟩⟩
      have he : a ⟨n+1,ht⟩ = b ⟨n+1,ht⟩ := hh
      simp only [ht, dite_true, he]
    · simp only [ht, dite_false]

variable (F) in
theorem card_fibers (d : ℕ) :
    ((mon (F := F) d).image Polynomial.derivative).card =
      Fintype.card F ^ (d - (d + ringChar F - 1) / ringChar F) := by
  let S := active (ringChar F) d
  let fill : (↥S → F) → Fin d → F :=
    fun f i => if h : i.val ∈ S then f ⟨i.val,h⟩ else 0
  have inv (f : ↥S → F) : restrict (fill f) = f := by
    funext i
    change (if h : i.val ∈ S then f ⟨i.val,h⟩ else 0) = f i
    rw [dite_eq_left i.property]
  have eq : ((mon (F:=F) d).image Polynomial.derivative) =
      (univ : Finset (↥S → F)).image (fun f => derivVec (fill f)) := by
    ext y
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      obtain ⟨c,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨restrict c, mem_univ _, (derivVec_eq_iff _ _).mpr (inv _)⟩
    · intro h
      obtain ⟨f,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨_, mem_image.mpr ⟨_, mem_image.mpr ⟨fill f, mem_univ _, rfl⟩, rfl⟩, rfl⟩
  have inj : Function.Injective (fun f : ↥S → F => derivVec (fill f)) := by
    intro a b h
    exact (inv a).symm.trans (((derivVec_eq_iff _ _).mp h).trans (inv b))
  have hp : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  rw [eq, card_image_of_injective _ inj, card_univ, Fintype.card_fun, Fintype.card_coe]
  unfold S
  rw [card_active hp]

theorem fibers_subset_low (d : ℕ) :
    ((mon (F:=F) d).image Polynomial.derivative) ⊆ low d := by
  intro y hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨fun i => (derivVec c).coeff i.val, mem_univ _, ?_⟩
  ext j
  rw [vector_coeff]
  by_cases hj : j < d
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj, coeff_derivative, coeff_add, vector_coeff, coeff_X_pow]
    have hn : j+1 ≠ d := by omega
    have hnd : ¬ j+1 < d := by omega
    simp [hn, hnd]

theorem width_le {p : ℕ} (hp : 0 < p) (d : ℕ) : (d+p-1)/p ≤ d := by
  rw [Nat.div_le_iff_le_mul_add_pred hp]
  have h : d ≤ p*d := Nat.le_mul_of_pos_left d hp
  omega

end
end FqtGauss

namespace FqtGauss
open Finset Polynomial
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

open FqtBezoutUnitsAndProgressionAvgAux

omit [Fintype F] [DecidableEq F] in
theorem sel_eq (s : Finset (Polynomial F)) (p : Polynomial F → Prop) [DecidablePred p] :
    sel s p = s.filter p := by
  unfold sel
  exact congrArg (fun D : DecidablePred p => @Finset.filter _ p D s) (Subsingleton.elim _ _)

variable (F) in
theorem sum_fibers (d : ℕ) (D : Polynomial F → Polynomial F) (mass : Polynomial F → ℝ)
    (budget ε : ℝ) (hmass_nonneg : ∀ y, 0 ≤ mass y)
    (hmass : (sel (low d) (fun y => D y ≠ 0)).sum mass ≤ budget) :
    ∀ (U : Polynomial F → ℝ) (E : ℝ), 0 ≤ E →
      let x := (Fintype.card F : ℝ)
      let t := (d + ringChar F - 1) / ringChar F
      let fibers := (mon d).image Polynomial.derivative
      let total := fun y : Polynomial F => (sel (mon d) (fun W => W.derivative = y)).sum U
      (∀ y ∈ fibers, D y = 0 → total y = 0) →
      (∀ y ∈ fibers, D y ≠ 0 →
        |total y| ≤ x ^ t * (mass y + E * x ^ (-ε * (t : ℝ)))) →
      |(mon d).sum U| ≤ x ^ t * budget + E * x ^ ((d : ℝ) - ε * (t : ℝ)) := by
  intro U E hE x t fibers total hzero hbound
  have hx : 0 < x := Nat.cast_pos.mpr Fintype.card_pos
  have ht : t ≤ d := width_le (CharP.char_is_prime F (ringChar F)).pos d
  have hc : (fibers.card : ℝ) = x^(d-t) := by
    unfold fibers
    rw [card_fibers]
    exact Nat.cast_pow _ _
  have eqsum : (mon d).sum U = fibers.sum total := by
    have hmap (W : Polynomial F) (hW : W ∈ mon d) : W.derivative ∈ fibers :=
      mem_image_of_mem Polynomial.derivative hW
    have hh := sum_fiberwise_of_maps_to (g:=Polynomial.derivative) hmap U
    simp only [total, sel_eq]
    exact hh.symm
  let M (y : Polynomial F) : ℝ := if D y ≠ 0 then mass y else 0
  have hM : fibers.sum M ≤ budget := by
    have he : fibers.sum M = (sel fibers (fun y => D y ≠ 0)).sum mass := by
      rw [sel_eq, sum_filter]
    rw [he, sel_eq]
    rw [sel_eq] at hmass
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) hmass
    · intro y hy
      obtain ⟨hyf,hy0⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨fibers_subset_low d hyf, hy0⟩
    · intro y _ _
      exact hmass_nonneg y
  have single (y : Polynomial F) (hy : y ∈ fibers) :
      |total y| ≤ x^t * (M y + E * x^(-ε * (t:ℝ))) := by
    by_cases h : D y = 0
    · rw [hzero y hy h, abs_zero]
      simp only [M, h, ne_eq, not_true_eq_false, ite_false, zero_add]
      positivity
    · simpa only [M, ite_eq_left h] using hbound y hy h
  have err : x^t * ((fibers.card:ℝ) * (E * x^(-ε * (t:ℝ)))) =
      E * x^((d:ℝ)-ε*(t:ℝ)) := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_natCast, Nat.cast_sub ht]
    calc
      _ = E * ((x^(t:ℝ) * x^((d:ℝ)-(t:ℝ))) * x^(-ε*(t:ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx,
          show (t:ℝ) + ((d:ℝ)-(t:ℝ)) + -ε*(t:ℝ) = (d:ℝ)-ε*(t:ℝ) by ring]
  rw [eqsum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum single).trans ?_)
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add, err]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hM (pow_nonneg hx.le _)) _

end
end FqtGauss

/-! An explicit uniform small-factor cutoff. Only distinct factors
appear; multiplicities can only increase the sum of the degrees. -/
namespace FqtGauss
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open UniqueFactorizationMonoid
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem degree_sum_le {f : F[X]} (hf : f ≠ 0) :
    (∑ P ∈ primes f, P.natDegree) ≤ f.natDegree := by
  have h : (primes f).val ≤ normalizedFactors f := by
    rw [Multiset.le_iff_subset (primes f).nodup]
    intro P hP
    obtain ⟨hm,hi,hd⟩ := (mem_primes_iff hf).mp hP
    exact (Polynomial.mem_normalizedFactors_iff hf).mpr ⟨hi,hm,hd⟩
  obtain ⟨t,ht⟩ := Multiset.le_iff_exists_add.mp h
  rw [← Polynomial.sum_natDegree_normalizedFactors f, ht, Multiset.map_add, Multiset.sum_add]
  exact Nat.le_add_right _ _

theorem omega_split {f : F[X]} (hf : f ≠ 0) (T : ℕ) :
    T * (primes f).card ≤ T * (Fintype.card F)^T + f.natDegree := by
  let A := (primes f).filter (fun P => P.natDegree < T)
  let B := (primes f).filter (fun P => ¬ P.natDegree < T)
  have hA : A ⊆ FqtBezoutUnitsAndProgressionAvgAux.low T := by
    intro P hP
    have hp := (mem_filter.mp hP).2
    rw [mem_low_iff_degree_lt]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hp)
  have ha := card_le_card hA
  rw [card_low] at ha
  have hb : T * B.card ≤ f.natDegree := by
    calc
      T * B.card = ∑ _P ∈ B, T := by simp [Nat.mul_comm]
      _ ≤ ∑ P ∈ B, P.natDegree := sum_le_sum fun P hp =>
          le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∑ P ∈ primes f, P.natDegree := sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ f.natDegree := degree_sum_le hf
  have he : A.card + B.card = (primes f).card :=
    card_filter_add_card_filter_not (s:=primes f) (fun P => P.natDegree < T)
  rw [← he, Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb

theorem omega_bound {Q h : F[X]} {n : ℕ} (hQ : Q ≠ 0) (hh : h ≠ 0)
    (hk : Q.natDegree ≤ n / 2) (hn : h.natDegree < n) :
    (((primes (Q*h)).card + (primes Q).card : ℕ) : ℝ) ≤
      ((2 * (Fintype.card F)^5000 : ℕ) : ℝ) + (n:ℝ)/2500 := by
  have h₁ := omega_split (mul_ne_zero hQ hh) 5000
  have h₂ := omega_split hQ 5000
  rw [Polynomial.natDegree_mul hQ hh] at h₁
  have hnat :
      2500 * ((primes (Q*h)).card + (primes Q).card) ≤
      2500 * (2 * (Fintype.card F)^5000) + n := by omega
  have hreal :
      2500 * (((primes (Q*h)).card + (primes Q).card : ℕ) : ℝ) ≤
      2500 * ((2 * (Fintype.card F)^5000 : ℕ) : ℝ) + (n:ℝ) := by exact_mod_cast hnat
  linarith only [hreal]

theorem loss_bound {Q h : F[X]} {n : ℕ} (hQ : Q ≠ 0) (hh : h ≠ 0)
    (hk : Q.natDegree ≤ n / 2) (hn : h.natDegree < n) :
    (2:ℝ)^((primes (Q*h)).card + (primes Q).card) ≤
      (2:ℝ)^(2 * (Fintype.card F)^5000) * (Fintype.card F : ℝ)^((n:ℝ)/2500) := by
  have hf : (2:ℝ) ≤ (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  have he := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (omega_bound hQ hh hk hn)
  rw [Real.rpow_natCast, Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by norm_num) hf (by positivity)) (by positivity))

end
end FqtGauss

namespace FqtGauss
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem hlo (n k : ℕ) (_hn : 1 ≤ n) (hk : k ≤ n/2) (h : F[X])
    (hh : h ≠ 0 ∧ h.natDegree < n) (Q : F[X])
    (hQ : Q ∈ FqtBezoutUnitsAndProgressionAvgAux.mon k) :
    (((primes (Q*h)).card + (primes Q).card : ℕ) : ℝ) ≤
      ((2 * (Fintype.card F)^5000 : ℕ) : ℝ) + (n:ℝ)/2400 := by
  have hm := mem_mon_iff.mp hQ
  refine (omega_bound hm.1.ne_zero hh.1 (hm.2.le.trans hk) hh.2).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))

end FqtGauss

namespace FqtDerivativeTail
open Real

def width (d p : ℕ) : ℕ := (d+p-1)/p

theorem width_bounds (d p : ℕ) (hp : 3 ≤ p) :
    (d : ℝ) / (p : ℝ) ≤ (width d p : ℝ) ∧
    (width d p : ℝ) ≤ (d : ℝ) / 3 + 1 := by
  have hp0 : 0 < p := by omega
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
  have h₁ : width d p * p ≤ d+p-1 := Nat.div_mul_le_self _ _
  have heq : (d+p-1) % p + width d p * p = d+p-1 := by
    simpa [width, Nat.mul_comm] using Nat.mod_add_div (d+p-1) p
  have hmod : (d+p-1) % p < p := Nat.mod_lt _ hp0
  have h₃ : d ≤ width d p * p := by omega
  have h₄ : width d p * p ≤ d+p := h₁.trans (Nat.sub_le _ _)
  have h₅ : (width d p : ℝ) * (p : ℝ) ≤ (d : ℝ)+(p : ℝ) := by exact_mod_cast h₄
  constructor
  · apply (div_le_iff₀ hpR).2
    exact_mod_cast h₃
  · have h₆ : (width d p : ℝ) ≤ (d : ℝ)/(p : ℝ)+1 := by
      have ht := (le_div_iff₀ hpR).2 h₅
      simpa [add_div, div_self hpR.ne'] using ht
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have hcomp : (d : ℝ) / p ≤ (d : ℝ) / 3 := div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by norm_num) hp3
    linarith

theorem long_gap {n j k : ℕ} (hj : 101*n/200 < j) (hk : k ≤ n/2) :
    (n : ℝ)/200 ≤ ((j-k : ℕ) : ℝ) := by
  have hj' : 101*n < j*200 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 200)).1 hj
  have hk' : k*2 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hk
  have hkj : k ≤ j := by omega
  have hn : 0 ≤ (n : ℝ) := by positivity
  have h₁ : (101 * n : ℝ) < j * 200 := by exact_mod_cast hj'
  have h₂ : (k * 2 : ℝ) ≤ n := by exact_mod_cast hk'
  rw [Nat.cast_sub hkj]
  linarith

theorem exponent_bounds {n d p : ℕ} {ε : ℝ} (hp : 3 ≤ p) (he : 0 < ε)
    (hd : (n : ℝ)/200 ≤ d) :
    (d : ℝ)/2 + width d p ≤ d - (n : ℝ)/1200 + 1 ∧
    (d : ℝ)-ε*(width d p : ℝ) ≤ d-(ε/(200*(p : ℝ)))*n := by
  constructor
  · have w := (width_bounds d p hp).2
    linarith
  · have hpR : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have h := (div_le_div_iff_of_pos_right hpR).2 hd
    have h' := h.trans (width_bounds d p hp).1
    have hi : (ε/(200*(p : ℝ)))*n ≤ ε*(width d p : ℝ) := by
      have h'' := mul_le_mul_of_nonneg_left h' he.le
      calc
        (ε/(200*(p : ℝ)))*n = ε * (((n : ℝ)/200)/(p : ℝ)) := by
          field_simp
        _ ≤ ε * (width d p : ℝ) := h''
    linarith

theorem absorb_linear (x δ : ℝ) (hx : 1 < x) (hδ : 0 < δ) (n : ℕ) :
    (n : ℝ) ≤ (δ * Real.log x)⁻¹ * x ^ (δ * (n : ℝ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have h := Real.log_pos hx
  have hk : 0 < δ * Real.log x := mul_pos hδ h
  have he := Real.add_one_le_exp (δ * Real.log x * (n : ℝ))
  rw [Real.rpow_def_of_pos hx0]
  have he' : δ * Real.log x * (n : ℝ) ≤ Real.exp (Real.log x * (δ * (n : ℝ))) := by
    convert (show δ * Real.log x * (n : ℝ) ≤ Real.exp (δ * Real.log x * (n : ℝ)) by linarith [he]) using 2; ring
  calc
    (n : ℝ) = (δ * Real.log x)⁻¹ * (δ * Real.log x * (n : ℝ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left he' (inv_nonneg.mpr hk.le)

end FqtDerivativeTail

namespace FqtDerivativeTail
open Real

theorem scaled_bound {x H E ε M c : ℝ} {n d p om : ℕ}
    (hx : 2 ≤ x) (hH : 0 < H) (hE : 0 < E) (he : 0 < ε)
    (hn : 1 ≤ n) (hp : 3 ≤ p) (hd : (n : ℝ)/200 ≤ d)
    (hc₁ : 2*c ≤ 1/2400) (hc₂ : 2*c ≤ ε/(200*(p : ℝ)))
    (hm : (om : ℝ) ≤ M+(n : ℝ)/2400) :
      x ^ ((n : ℝ)-d) *
        (H * (2*(n : ℝ)+1) * (2 : ℝ)^om * x ^ ((d : ℝ)/2 + width d p) +
          E * x ^ ((d : ℝ) - ε * (width d p : ℝ))) ≤
        (3*H*x^(M+1)+E)*(n : ℝ)*x^((1-2*c)*(n : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := exponent_bounds hp he hd
  have hc₁n := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ (n : ℝ))
  have hc₂n := mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ (n : ℝ))
  have hpow : (2 : ℝ)^om ≤ x^(om : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx om
  have hab : x ^ ((n : ℝ)-d) * ((2 : ℝ)^om * x ^ ((d : ℝ)/2 + width d p)) ≤
      x^(M+1)*x^((1-2*c)*(n : ℝ)) := by
    calc
      _ ≤ x ^ ((n : ℝ)-d) * (x^(om : ℝ) * x ^ ((d : ℝ)/2 + width d p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ ≤ _ := by
        simp_rw [← Real.rpow_add hx0]
        apply Real.rpow_le_rpow_of_exponent_le hx1
        linarith [hb.1]
  have hac : x ^ ((n : ℝ)-d) * x ^ ((d : ℝ) - ε * (width d p : ℝ)) ≤
      x^((1-2*c)*(n : ℝ)) := by
    rw [← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith [hb.2]
  have hHn : H * (2*(n : ℝ)+1) ≤ 3*H*n := by
    calc
      _ ≤ H * (3*(n : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hH.le
      _ = _ := by ring
  calc
    _ = H*(2*(n : ℝ)+1)*(x ^ ((n : ℝ)-d) * ((2 : ℝ)^om * x ^ ((d : ℝ)/2 + width d p))) +
          E*(x ^ ((n : ℝ)-d) * x ^ ((d : ℝ) - ε * (width d p : ℝ))) := by ring
    _ ≤ H*(2*(n : ℝ)+1)*(x^(M+1)*x^((1-2*c)*(n : ℝ))) +
          E*x^((1-2*c)*(n : ℝ)) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hab (by positivity)) (mul_le_mul_of_nonneg_left hac hE.le)
    _ ≤ (3*H*n)*(x^(M+1)*x^((1-2*c)*(n : ℝ))) +
          (E*n)*x^((1-2*c)*(n : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right hHn (by positivity)
      · exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hnR hE.le) (by positivity)
    _ = _ := by ring

theorem absorbed_bound (x c C : ℝ) (hx : 1 < x) (hc : 0 < c) (hC : 0 ≤ C) (n : ℕ) :
    C*(n : ℝ)*x^((1-2*c)*(n : ℝ)) ≤ (C*(c*Real.log x)⁻¹)*x^((1-c)*(n : ℝ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  calc
    _ ≤ C*((c*Real.log x)⁻¹*x^(c*(n : ℝ)))*x^((1-2*c)*(n : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absorb_linear x c hx hc n) hC) (by positivity)
    _ = (C*(c*Real.log x)⁻¹)*(x^(c*(n : ℝ))*x^((1-2*c)*(n : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hx0]; congr 1; ring_nf

end FqtDerivativeTail

namespace FqtDerivativeTail
open Finset
open scoped BigOperators

theorem long_sum_bound {α : Type*} (S : ℕ → Finset α) (q p : ℕ) (om : α → α → ℕ) (ok : ℕ → α → Prop)
    (hq : 2 ≤ q) (hp : 3 ≤ p) (M : ℝ)
    (hcS : ∀ k, (S k).card=q^k)
    (hlo : ∀ (n k : ℕ), 1 ≤ n → k ≤ n/2 → ∀ h : α, ok n h → ∀ Q ∈ S k, (om Q h : ℝ) ≤ M+(n : ℝ)/2400)
    (ε H E : ℝ) (he : 0 < ε) (hH : 0 < H) (hE : 0 < E) :
    let x := (q : ℝ)
    let bound := fun (n d : ℕ) (Q h : α) =>
      H * (2*(n : ℝ)+1) * (2:ℝ)^om Q h * x^((d:ℝ)/2+(width d p : ℝ)) +
        E*x^((d:ℝ)-ε*(width d p : ℝ))
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ h : α, ok n h →
      let long := Icc (101*n/200+1) n
      let small := Icc 0 (n/2)
      (∑ j ∈ long, ∑ k ∈ small, ∑ _B ∈ S (n-j), ∑ Q ∈ S k, (j : ℝ) * n * bound n (j-k) Q h)
        ≤ C*(n:ℝ)^4*x^((1-c)*(n:ℝ)) := by
  dsimp only
  let x := (q:ℝ)
  let c := min (1/4800 : ℝ) (ε/(400*(p:ℝ)))
  let A := 3*H*x^(M+1)+E
  let D := A*(c*Real.log x)⁻¹
  have hx : (2:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : 0 < c := lt_min (by norm_num) (div_pos he (by positivity))
  have hA : 0 < A := by positivity
  have hD : 0 < D := mul_pos hA (inv_pos.mpr (mul_pos hc (Real.log_pos hx1)))
  have hc₁ : 2*c ≤ 1/2400 := by
    have hh : c ≤ 1/4800 := min_le_left _ _
    linarith
  have hc₂ : 2*c ≤ ε/(200*(p:ℝ)) := by
    have hh : c ≤ ε/(400*(p:ℝ)) := min_le_right _ _
    calc
      _ ≤ 2*(ε/(400*(p:ℝ))) := by linarith
      _ = _ := by ring
  refine ⟨c,4*D,hc,by positivity,?_⟩
  intro n hn h hok
  let J := Icc (101*n/200+1) n
  let K := Icc 0 (n/2)
  let bound := fun (d : ℕ) (Q : α) =>
    H*(2*(n:ℝ)+1)*(2:ℝ)^om Q h*x^((d:ℝ)/2+(width d p:ℝ)) +
      E*x^((d:ℝ)-ε*(width d p:ℝ))
  change (∑ j ∈ J, ∑ k ∈ K, ∑ B ∈ S (n-j), ∑ Q ∈ S k, (j:ℝ)*n*bound (j-k) Q)
    ≤ 4*D*(n:ℝ)^4*x^((1-c)*(n:ℝ))
  let T := D*x^((1-c)*(n:ℝ))
  have hT : 0 ≤ T := by positivity
  have hJK (j : ℕ) (hj : j ∈ J) (k : ℕ) (hk : k ∈ K) :
      (∑ B ∈ S (n-j), ∑ Q ∈ S k, (j:ℝ)*n*bound (j-k) Q) ≤ (n:ℝ)^2*T := by
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hjl : 101*n/200 < j := by have := (mem_Icc.mp hj).1; omega
    have hkn : k ≤ n/2 := (mem_Icc.mp hk).2
    have hkj : k ≤ j := by
      have hxj : 101*n < j*200 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 200)).1 hjl
      have hxk : k*2 ≤ n := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 hkn
      omega
    let d := j-k
    let z := x^((n:ℝ)-d)
    have hz : 0 < z := by positivity
    have hN : ((S (n-j)).card : ℝ)*((S k).card : ℝ) = z := by
      simp_rw [hcS, Nat.cast_pow, ← pow_add]
      change x^(n-j+k) = x^((n:ℝ)-d)
      rw [← Real.rpow_natCast]
      congr 1
      dsimp [d]
      rw [Nat.cast_add, Nat.cast_sub hjn, Nat.cast_sub hkj]
      ring
    have hB (Q : α) (hQ : Q ∈ S k) : bound d Q ≤ T/z := by
      have hh := scaled_bound hx hH hE he hn hp (long_gap hjl hkn) hc₁ hc₂
        (hlo n k hn hkn h hok Q hQ)
      have hs : z*bound d Q ≤ A*(n:ℝ)*x^((1-2*c)*(n:ℝ)) := by simpa [z,d,bound,A] using hh
      have hab := absorbed_bound x c A hx1 hc hA.le n
      have hfinal : z*bound d Q ≤ T := hs.trans hab
      exact (le_div_iff₀ hz).2 (by simpa only [mul_comm] using hfinal)
    have hJ : (j:ℝ)*n ≤ (n:ℝ)^2 := by
      have hn' : (j:ℝ) ≤ n := by exact_mod_cast hjn
      simpa [pow_two] using mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ n)
    calc
      _ ≤ ∑ _B ∈ S (n-j), ∑ _Q ∈ S k, (n:ℝ)^2*(T/z) := by
        refine sum_le_sum fun B hB' => sum_le_sum fun Q hQ => ?_
        exact mul_le_mul hJ (hB Q hQ) (by positivity) (by positivity)
      _ = ((S (n-j)).card : ℝ)*((S k).card : ℝ) * ((n:ℝ)^2*(T/z)) := by
        simp [nsmul_eq_mul]
        ring
      _ = _ := by rw [hN]; field_simp [hz.ne']
  have hJc : (J.card : ℝ) ≤ 2*(n:ℝ) := by
    have h : J ⊆ range (n+1) := fun j hj => by
      rw [mem_range]; exact Nat.lt_succ_of_le (mem_Icc.mp hj).2
    have hh : J.card ≤ n+1 := by simpa using card_le_card h
    exact_mod_cast (show J.card ≤ 2*n by omega)
  have hKc : (K.card : ℝ) ≤ 2*(n:ℝ) := by
    have h : K ⊆ range (n+1) := fun k hk => by
      rw [mem_range]; have hh := (mem_Icc.mp hk).2; omega
    have hh : K.card ≤ n+1 := by simpa using card_le_card h
    exact_mod_cast (show K.card ≤ 2*n by omega)
  have hN : ((n:ℝ)^2*T) ≥ 0 := by positivity
  calc
    _ ≤ ∑ _j ∈ J, ∑ _k ∈ K, (n:ℝ)^2*T := sum_le_sum fun j hj => sum_le_sum fun k hk => hJK j hj k hk
    _ = (J.card:ℝ)*(K.card:ℝ)*((n:ℝ)^2*T) := by simp [nsmul_eq_mul]; ring
    _ ≤ (2*(n:ℝ))*(2*(n:ℝ))*((n:ℝ)^2*T) := by gcongr
    _ = _ := by dsimp [T]; ring

end FqtDerivativeTail

end TgfqtLongProof

end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def factor (P a : K[X]) (e : ℕ) (x : K[X]) : ℝ :=
  (FqtPellet.eta P (x+a) : ℝ)^e

def Marked (P : K[X]) (w s : ℕ) (u : K[X] → ℝ) : Prop :=
  ∃ (a b : K[X]) (e f : ℕ),
    (e ≠ 0 → f ≠ 0 → ¬ P ∣ a-b) ∧ place e + place f ≤ w ∧ grade e f = s ∧
    u = fun x => factor P a e x * factor P b f x

omit [Fintype K] [DecidableEq K] in
theorem factor_eq {P a b : K[X]} (h : P ∣ a-b) (e : ℕ) (x : K[X]) :
    factor P a e x = factor P b e x := by
  have he : P ∣ x+a-(x+b) := by rwa [add_sub_add_left_eq_sub]
  have hm : Ideal.Quotient.mk (Ideal.span {P}) (x+a) =
      Ideal.Quotient.mk (Ideal.span {P}) (x+b) := AdjoinRoot.mk_eq_mk.mpr he
  unfold factor FqtPellet.eta
  rw [hm]

omit [Fintype K] [DecidableEq K] in
theorem factor_per (P a : K[X]) (e : ℕ) : perP P (factor P a e) := by
  intro x y h
  have he : P ∣ x+a-(y+a) := by rwa [add_sub_add_right_eq_sub]
  have hm : Ideal.Quotient.mk (Ideal.span {P}) (x+a) =
      Ideal.Quotient.mk (Ideal.span {P}) (y+a) := AdjoinRoot.mk_eq_mk.mpr he
  unfold factor FqtPellet.eta
  rw [hm]

omit [Fintype K] [DecidableEq K] in
theorem Marked.periodic {P : K[X]} {w s : ℕ} {u : K[X] → ℝ}
    (h : Marked P w s u) : perP P u := by
  obtain ⟨a,b,e,f,_,_,_,rfl⟩ := h
  intro x y hxy
  exact congrArg₂ (· * ·) (factor_per P a e x y hxy) (factor_per P b f x y hxy)

omit [DecidableEq K] in
theorem root_card {P : K[X]} (hm : P.Monic) [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = Fintype.card K ^ P.natDegree := by
  simpa only [Fintype.card_fin, AdjoinRoot.powerBasis'_dim] using
    Module.card_fintype (AdjoinRoot.powerBasis' hm).basis

theorem root_sum {P : K[X]} (hm : P.Monic) [Fintype (AdjoinRoot P)]
    (u : K[X] → ℝ) (v : AdjoinRoot P → ℝ) (he : ∀ x, u x = v (AdjoinRoot.mk P x)) :
    ∑ x ∈ low P.natDegree, u x = ∑ y, v y := by
  apply sum_bij (fun x _ => AdjoinRoot.mk P x)
  · intros; exact mem_univ _
  · intro x hx y hy hh
    have hd : P ∣ x-y := AdjoinRoot.mk_eq_mk.mp hh
    have hlo := (degree_sub_le x y).trans_lt
      (max_lt (mem_low_iff_degree_lt.mp hx) (mem_low_iff_degree_lt.mp hy))
    apply sub_eq_zero.mp
    by_contra hne
    have h := degree_le_of_dvd hd hne
    rw [degree_eq_natDegree hm.ne_zero] at h
    exact hlo.not_ge h
  · intro y _
    obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨x % P, mod_mem_low hm x, AdjoinRoot.mk_eq_mk.mpr ?_⟩
    rw [dvd_sub_comm]
    exact (dvd_sub_iff_mod_eq hm (mod_mem_low hm x)).mpr rfl
  · exact fun x _ => he x

omit [Fintype K] [DecidableEq K] in
theorem eta_root {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] (f : K[X]) :
    (FqtPellet.eta P f : ℝ) = chi (AdjoinRoot.mk P f) := by
  unfold chi
  rw [quadraticChar_apply]
  unfold FqtPellet.eta quadraticCharFun
  congr 3

omit [Fintype K] [DecidableEq K] in
theorem Marked.root {P : K[X]} [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] {w s : ℕ} {u : K[X] → ℝ} (h : Marked P w s u) :
    ∃ v : AdjoinRoot P → ℝ, Shape w s v ∧ ∀ x, u x = v (AdjoinRoot.mk P x) := by
  obtain ⟨a,b,e,f,hd,hw,rfl,rfl⟩ := h
  have hh : e ≠ 0 → f ≠ 0 → -AdjoinRoot.mk P a ≠ -AdjoinRoot.mk P b := by
    intro he hf heq
    exact hd he hf (AdjoinRoot.mk_eq_mk.mp (neg_injective heq))
  refine ⟨_, shape_pair _ _ hw hh, ?_⟩
  intro x
  simp only [factor, eta_root, map_add, sub_neg_eq_add]

theorem Marked.estimates (ho : Odd (Fintype.card K)) {P : K[X]} (hm : P.Monic)
    (hi : Irreducible P) {w s : ℕ} {u : K[X] → ℝ} (h : Marked P w s u) :
    |avg P.natDegree u| ≤ 1 ∧
    (s ≠ 0 → |avg P.natDegree u| ≤ (Fintype.card K : ℝ) ^ (-(P.natDegree:ℤ))) := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  have ho' : Odd (Fintype.card (AdjoinRoot P)) := by rw [root_card hm]; exact ho.pow
  obtain ⟨v,hv,he⟩ := h.root
  have eq : |avg P.natDegree u| =
      (Fintype.card K : ℝ)^(-(P.natDegree:ℤ)) * |∑ y, v y| := by
    change |(Fintype.card K : ℝ)^(-(P.natDegree:ℤ)) * ∑ x ∈ low P.natDegree, u x| = _
    rw [abs_mul, root_sum hm u v he, abs_of_nonneg (by positivity :
       0 ≤ (Fintype.card K : ℝ)^(-(P.natDegree:ℤ)))]
  rw [eq]
  refine ⟨?_, fun hs => ?_⟩
  · have hl : |∑ y, v y| ≤ (Fintype.card K : ℝ)^P.natDegree := by
      apply (abs_sum_le_sum_abs _ _).trans
      refine (sum_le_sum (fun y _ => shape_abs hv y)).trans ?_
      simp [root_card hm]
    rw [zpow_neg, zpow_natCast]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (inv_mul_cancel₀ (by positivity)).le
  · exact mul_le_of_le_one_right (by positivity) (shape_total ho' hv hs)
def weighted (S : Finset K[X]) (s : K[X] → ℕ) := ∑ P ∈ S, P.natDegree * s P

theorem complete_bound (ho : Odd (Fintype.card K)) {S T : Finset K[X]}
    {w s : K[X] → ℕ} {u : K[X] → K[X] → ℝ}
    (hP : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hu : ∀ P ∈ S, Marked P (w P) (s P) (u P))
    (ht : T ⊆ S) (ha : ∀ P ∈ T, s P ≠ 0) :
    |∏ P ∈ S, avg P.natDegree (u P)| ≤
      (Fintype.card K : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ):ℤ)) := by
  have h (P : K[X]) (hp : P ∈ S) := (hu P hp).estimates ho (hP P hp).1 (hP P hp).2
  rw [abs_prod]
  calc
    _ ≤ ∏ P ∈ T, |avg P.natDegree (u P)| :=
      prod_le_prod_of_subset_of_le_one₀ ht (fun _ _ => abs_nonneg _) (fun P hp _ => (h P hp).1)
    _ ≤ ∏ P ∈ T, (Fintype.card K : ℝ) ^ (-(P.natDegree:ℤ)) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) fun P hp => (h P (ht hp)).2 (ha P hp)
    _ = _ := by
      simp only [zpow_neg, zpow_natCast, prod_inv_distrib, prod_pow_eq_pow_sum]

end TgfqtLongProof
end
