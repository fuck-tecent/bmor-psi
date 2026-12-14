import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit

/- TwoTagDefs -/
section

/-! Two-factor divisor profiles. A row stores the empty label, translated
single labels and pair labels in successive twenty-bit fields. -/

namespace Lin2.Tag

open Finset

def D : ℕ := 2 ^ 16
def B : ℕ := 2 ^ 22
def Q : ℕ := 2 ^ 40
def Z : ℕ := 2 ^ 320

structure Row where
  K : ℕ
  A : ℕ
  data : ℕ

def form {ι : Type} {h : ℕ} (a : ι → ℤ) (b : ι → ι → ℤ)
    (c : ℤ) (x : Fin h → ι) : ℤ :=
  c + (∑ j, a (x j)) +
    ∑ j, ∑ k, if j = k then 0 else b (x j) (x k)

namespace Row

variable (R : Row)

def Valid : Prop := 0 < R.A ∧ 3 * R.A ≤ R.K ∧ R.K ≤ 12 * R.A ∧ (R.K + R.A) % 2 = 0

def T : ℕ := (R.K + R.A) / 2

def H : ℕ := (R.K - 1) / R.A

def width : ℕ := R.K - 2 * R.A + 1

def field (i : ℕ) : ℕ := (R.data >>> (20 * i)) % (2 ^ 20)

def g0 : ℕ := min D (R.field 0)

def a1 (i : ℕ) : ℕ :=
  if i < R.T - R.A then min (4 * D) (R.field (1+i)) else 2 * D

def b (i : ℕ) : ℕ :=
  if i < R.T - 2 * R.A - 1 then min (2 * D) (R.field (1 + (R.T - R.A) + i)) else 0

def w (i : ℕ) : ℕ := (B + R.A + i - 1) / (R.A + i)

def tag (r i : ℕ) : ℤ :=
  if r = 0 then R.g0 else if r = 1 then (R.a1 i : ℤ) - 2 * D
  else if r = 2 then R.b i else 0

def Y {h : ℕ} (x : Fin h → ℕ) : ℤ :=
  form (fun i => 2 * (R.a1 i : ℤ)) (fun i j => (R.b (i+j) : ℤ))
    (2 * (R.g0 : ℤ) - 4 * h * D) x

def inBin (N i p : ℕ) : Prop :=
  N ^ (R.A+i) ≤ p ^ R.K ∧ p ^ R.K < N ^ (R.A+i+1)

noncomputable section

def alpha : ℝ := (R.A : ℝ) / R.K

def theta : ℝ := (R.T : ℝ) / R.K

def bin (N p : ℕ) : ℕ := ⌊(R.K : ℝ) * Real.log p / Real.log N⌋₊

def coeff (N d : ℕ) : ℝ :=
  if Squarefree d ∧ ∀ p ∈ d.primeFactors, (N : ℝ) ^ R.alpha ≤ p then
    (R.tag d.primeFactors.card (∑ p ∈ d.primeFactors, (R.bin N p - R.A)) : ℝ) / D
  else 0

def g (N n : ℕ) : ℝ := ∑ d ∈ n.divisors, R.coeff N d

end
end Row
end Lin2.Tag

end

/- TwoTagBins -/
section

/-! Matching logarithmic bins to integral powers. -/

namespace Lin2.Tag.Row
open Finset
variable {R : Row} {N p i d : ℕ}

theorem K_pos (hR : R.Valid) : 0 < R.K := by
  obtain ⟨h1,h2,-⟩ := hR
  omega

theorem alpha_pos (hR : R.Valid) : 0 < R.alpha :=
  div_pos (Nat.cast_pos.mpr hR.1) (Nat.cast_pos.mpr (K_pos hR))

theorem alpha_bounds (hR : R.Valid) :
    1 / 12 ≤ R.alpha ∧ R.alpha ≤ 1 / 3 := by
  unfold alpha
  have h := Nat.cast_pos (α := ℝ) |>.mpr (K_pos hR)
  constructor
  · rw [le_div_iff₀ h]
    have : (R.K : ℝ) ≤ 12 * R.A := by exact_mod_cast hR.2.2.1
    linarith
  · rw [div_le_iff₀ h]
    have : 3 * (R.A : ℝ) ≤ R.K := by exact_mod_cast hR.2.1
    linarith

private theorem rpow_le_iff (hR : R.Valid) (hN : 2 ≤ N) (hp : 0 < p) (a : ℕ) :
    (N : ℝ) ^ ((a : ℝ) / R.K) ≤ p ↔ a ≤ R.bin N p := by
  have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  have hK : 0 < (R.K : ℝ) := by exact_mod_cast K_pos hR
  have hn : 0 < (N : ℝ) := by positivity
  have hl := Real.log_natCast_nonneg p
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_rpow hn, bin,
    Nat.le_floor_iff (by positivity), le_div_iff₀ hL, div_mul_eq_mul_div, div_le_iff₀ hK,
    mul_comm (Real.log p)]

theorem inBin_iff (hR : R.Valid) (hN : 2 ≤ N) (hp : 0 < p) :
    R.inBin N i p ↔ (N : ℝ) ^ R.alpha ≤ p ∧ R.bin N p = R.A + i := by
  have hn (k : ℕ) :
      N^k ≤ p^R.K ↔ k ≤ R.bin N p := by
    have hL := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
    have hl := Real.log_natCast_nonneg p
    have hc : N^k ≤ p^R.K ↔ (N : ℝ)^k ≤ (p : ℝ)^R.K := by norm_cast
    rw [hc, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_pow, bin, Nat.le_floor_iff (by positivity), le_div_iff₀ hL]
  rw [inBin, ← not_le, hn, hn, alpha, rpow_le_iff hR hN hp]
  omega

theorem coeff_rough (hc : R.coeff N d ≠ 0) :
    Squarefree d ∧ ∀ p ∈ d.primeFactors, (N : ℝ) ^ R.alpha ≤ p := by
  by_contra hn
  exact hc (ite_eq_right hn)

private theorem tag_size {r : ℕ} (hn : R.tag r i ≠ 0) :
    r * R.A + i + r ≤ R.T ∨ r = 0 := by
  by_cases h0 : r = 0
  · exact Or.inr h0
  left
  by_cases h1 : r = 1
  · subst r
    by_contra! h
    rw [one_mul] at h
    have h' : ¬i < R.T - R.A := by omega
    simp [tag, a1, h'] at hn
  by_cases h2 : r = 2
  · subst r
    by_contra! h
    have h' : ¬i < R.T - 2 * R.A - 1 := by omega
    simp [tag, b, h'] at hn
  simp [tag, h0, h1, h2] at hn

theorem coeff_support (hR : R.Valid) (hN : 2 ≤ N) (hc : R.coeff N d ≠ 0) :
    (d : ℝ) ≤ (N : ℝ)^R.theta := by
  have hh := coeff_rough hc
  have hp (p) (h : p ∈ d.primeFactors) := (Nat.prime_of_mem_primeFactors h).pos
  have hlo (p) (h : p ∈ d.primeFactors) : R.A ≤ R.bin N p :=
    (rpow_le_iff hR hN (hp p h) _).mp (hh.2 p h)
  have ht : R.tag d.primeFactors.card (∑ p ∈ d.primeFactors, (R.bin N p - R.A)) ≠ 0 := by
    intro he
    exact hc (by simp [coeff, hh, he])
  have hsum : ∑ p ∈ d.primeFactors, (R.bin N p + 1) ≤ R.T := by
    rcases tag_size ht with h | h
    · calc
        _ = ∑ p ∈ d.primeFactors, (R.A + (R.bin N p - R.A) + 1) :=
          sum_congr rfl fun i hi => by rw [Nat.add_sub_of_le (hlo i hi)]
        _ ≤ R.T := by simpa [sum_add_distrib] using h
    · simp [card_eq_zero.mp h]
  calc
    (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hh.1]
    _ ≤ ∏ p ∈ d.primeFactors, (N : ℝ)^(((R.bin N p + 1 : ℕ) : ℝ) / R.K) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p h
      exact (lt_of_not_ge fun he => Nat.not_succ_le_self _ ((rpow_le_iff hR hN (hp p h) _).mp he)).le
    _ ≤ (N : ℝ)^R.theta := by
      rw [← Real.rpow_sum_of_pos (by positivity), ← sum_div, ← Nat.cast_sum]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsum) (by positivity))

end Lin2.Tag.Row

end

/- TwoTagArithmetic -/
section

/-! The two-factor divisor profile as a quadratic form on ordered prime slots. -/
namespace Lin2.Tag.Row

open Finset

private theorem small_sum {ι : Type} [DecidableEq ι] (F : Finset ι → ℤ)
    (s : Finset ι) (hz : ∀ t ⊆ s, 1 < t.card → F t = 0) :
    (∑ t ∈ s.powerset, F t) = F ∅ + ∑ i ∈ s, F {i} := by
  rw [← sum_filter_add_sum_filter_not s.powerset (fun t => t.card = 0)]
  have h0 : s.powerset.filter (fun t => t.card = 0) = {∅} := by
    ext
    simp
    rintro rfl; exact empty_subset _
  rw [h0, sum_singleton]
  congr 1
  calc
    _ = ∑ t ∈ powersetCard 1 s, F t := by
      symm
      apply sum_subset
      · intro t ht
        exact mem_filter.mpr ⟨mem_powerset.mpr (mem_powersetCard.mp ht).1,
          by rw [(mem_powersetCard.mp ht).2]; decide⟩
      · intro t ht hh
        obtain ⟨ht,hc⟩ := mem_filter.mp ht
        apply hz t (mem_powerset.mp ht)
        have : t.card ≠ 1 := fun he => hh (mem_powersetCard.mpr ⟨mem_powerset.mp ht,he⟩)
        omega
    _ = _ := by rw [powersetCard_one, sum_map]; rfl

private theorem quad_sum {ι : Type} [DecidableEq ι] (F : Finset ι → ℤ)
    (hz : ∀ t, 2 < t.card → F t = 0) (s : Finset ι) :
    2 * (∑ t ∈ s.powerset, F t) = 2 * F ∅ + (∑ i ∈ s, 2 * F {i}) +
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else F {i,j} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he : (∑ t ∈ s.powerset, F (insert i t)) = F {i} + ∑ j ∈ s, F {i,j} := by
      apply small_sum (fun t => F (insert i t))
      intro t ht ht'
      refine hz _ ?_
      rw [card_insert_of_notMem (show i ∉ t from fun h => hi (ht h))]
      omega
    have ho : (∑ j ∈ insert i s, if i = j then 0 else F {i,j}) = ∑ j ∈ s, F {i,j} := by
      rw [sum_insert hi, ite_eq_left rfl, zero_add]
      refine sum_congr rfl fun j hj => ?_
      exact ite_eq_right (show i ≠ j by rintro rfl; contradiction)
    have hs : (∑ j ∈ s, ∑ k ∈ insert i s, if j = k then 0 else F {j,k}) =
        (∑ j ∈ s, F {i,j}) + ∑ j ∈ s, ∑ k ∈ s, if j = k then 0 else F {j,k} := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_insert hi, ite_eq_right (show j ≠ i by rintro rfl; contradiction), pair_comm]
    rw [sum_powerset_insert hi, he, mul_add, ih, sum_insert hi, sum_insert hi, ho, hs]
    ring

variable {R : Row} {h N : ℕ}

theorem H_le (hR : R.Valid) : R.H ≤ 11 := by
  unfold H
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hR.1]
  have := hR.2.2.1
  have := hR.1
  omega

private theorem value_eq (R : Row) (x : Fin h → ℕ) :
    2 * (∑ s ∈ (univ : Finset (Fin h)).powerset, R.tag s.card (∑ j ∈ s, x j)) =
      R.Y x := by
  let F := fun s : Finset (Fin h) => R.tag s.card (∑ j ∈ s, x j)
  have hz (s) (hs : 2 < (s : Finset (Fin h)).card) : F s = 0 := by
    simp only [F, tag, show s.card ≠ 0 by omega, show s.card ≠ 1 by omega, hs.ne', ↓reduceIte]
  rw [quad_sum F hz]
  have hb (i j : Fin h) :
      (if i = j then 0 else F {i,j}) =
      (if i = j then 0 else (R.b (x i + x j) : ℤ)) := by
    by_cases hij : i = j
    · simp [hij]
    simp [F, tag, hij]
  simp_rw [hb]
  rw [Y, form]
  congr 1
  have ha (i : Fin h) : 2 * F {i} = 2 * (R.a1 (x i) : ℤ) - 4 * D := by
    simp [F, tag]
    ring
  simp_rw [ha]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    show F ∅ = R.g0 by simp [F, tag]]
  ring

theorem g_eq {p x : Fin h → ℕ} (hR : R.Valid) (hN : 2 ≤ N)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hb : ∀ i, R.inBin N (x i) (p i)) :
    R.g N (∏ i, p i) = (R.Y x : ℝ) / (2 * D) := by
  let V (s : Finset (Fin h)) := ∏ i ∈ s, p i
  have he (s) : (V s).primeFactors = s.image p := by
    have hd : V s = ∏ q ∈ s.image p, q := by rw [prod_image hi.injOn]
    rw [hd, Nat.primeFactors_prod]
    intro q hq
    obtain ⟨i, -, rfl⟩ := mem_image.mp hq
    exact hp i
  have sq (s) : Squarefree (V s) := by
    have hf := Nat.squarefree_prod_primeFactors (V s)
    rw [he, prod_image hi.injOn] at hf
    exact hf
  have hf (i) := (inBin_iff hR hN (hp i).pos).mp (hb i)
  have hs (s : Finset (Fin h)) :
      R.coeff N (V s) = (R.tag s.card (∑ i ∈ s, x i) : ℝ) / D := by
    have hrough (q) (h : q ∈ (V s).primeFactors) : (N : ℝ)^R.alpha ≤ q := by
      rw [he] at h
      obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact (hf i).1
    rw [coeff, ite_eq_left ⟨sq s, hrough⟩, he, card_image_of_injective _ hi,
      sum_image hi.injOn, sum_congr rfl (show ∀ i ∈ s, R.bin N (p i) - R.A = x i from
        fun i _ => by rw [(hf i).2, Nat.add_sub_cancel_left])]
  calc
    _ = ∑ s ∈ (univ : Finset (Fin h)).powerset, R.coeff N (V s) := by
      symm
      refine sum_bij (fun s _ => V s) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro s h
        exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset s univ p (subset_univ _),
          (sq univ).ne_zero⟩
      · intro s _ t _ h
        apply image_injective hi
        rw [← he, ← he, h]
      · intro d hd
        obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
        have h : d.primeFactors ∈ (V univ).primeFactors.powerset :=
          mem_powerset.mpr (Nat.primeFactors_mono hd hn)
        rw [he, powerset_image] at h
        obtain ⟨s, hs', hs''⟩ := mem_image.mp h
        refine ⟨s, hs', ?_⟩
        rw [← Nat.prod_primeFactors_of_squarefree (sq s), he, hs'',
          Nat.prod_primeFactors_of_squarefree ((sq univ).squarefree_of_dvd hd)]
    _ = _ := by
      simp_rw [hs]
      rw [← sum_div, ← value_eq, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
      ring

end Lin2.Tag.Row

end

/- TwoTagSums -/
section

/-! Finite quadratic moments and the four possible numbers of marked slots. -/
namespace Lin2.Tag

open Finset

structure Stats where
  weight : ℤ
  a : ℤ
  aa : ℤ
  b : ℤ
  bb : ℤ
  ab : ℤ
  cross : ℤ

def stats {ι : Type} [Fintype ι] (u a : ι → ℤ) (b : ι → ι → ℤ) : Stats :=
  let t := fun i => ∑ j, u j * b i j
  ⟨∑ i, u i, ∑ i, u i * a i, ∑ i, u i * a i ^ 2,
   ∑ i, u i * t i, ∑ i, u i * ∑ j, u j * b i j ^ 2,
   ∑ i, u i * a i * t i, ∑ i, u i * t i ^ 2⟩

def moment (M : Stats) (c : ℤ) (h : ℕ) : ℤ :=
  let x := (h : ℤ)
  let w := M.weight
  c^2 * w^h +
    x * (2*c*M.a + M.aa) * w^(h-1) +
    x*(x-1) * (M.a^2 + 4*M.ab + 2*M.bb + 2*c*M.b) * w^(h-2) +
    x*(x-1)*(x-2) * (2*M.a*M.b + 4*M.cross) * w^(h-3) +
    x*(x-1)*(x-2)*(x-3) * M.b^2 * w^(h-4)

namespace Row

variable (R : Row)

def packed : Stats :=
  stats (ι := Fin R.width) (fun i => (R.w i : ℤ) * (Z : ℤ)^i.val)
    (fun i => 2 * (R.a1 i : ℤ)) (fun i j => (R.b (i.val+j.val) : ℤ))

def digit (h k : ℕ) : ℕ :=
  (moment R.packed (2 * (R.g0 : ℤ) - 4 * h * D) h).toNat / Z^k % Z

end Row
end Lin2.Tag

end

/- TwoTagDigit -/
section

/-! Digit extraction for packed quadratic moments of two-factor divisor profiles,
using `GBLin.Alias.Carry.digit_sum` from
`Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.TailOrbit`. -/

namespace Lin2.Tag.Row

open Finset

theorem Y_bound (R : Row) {h : ℕ} (hh : h ≤ 11) (x : Fin h → ℕ) :
    (R.Y x).natAbs ≤ 512 * D := by
  have hg : R.g0 ≤ D := min_le_left _ _
  have ha (i : ℕ) : R.a1 i ≤ 4 * D := by
    unfold a1
    split <;> omega
  have hb (i : ℕ) : R.b i ≤ 2 * D := by
    unfold b
    split <;> omega
  have h1 : 0 ≤ ∑ j : Fin h, 2 * (R.a1 (x j) : ℤ) :=
    sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ ∑ j : Fin h, ∑ k : Fin h,
      if j = k then (0 : ℤ) else (R.b (x j + x k) : ℤ) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  have h3 : (∑ j : Fin h, 2 * (R.a1 (x j) : ℤ)) ≤ (h : ℤ) * (8 * (D : ℤ)) := by
    calc
      _ ≤ ∑ _j : Fin h, (8 * (D : ℤ)) :=
        sum_le_sum fun j _ => by
          have := ha (x j)
          omega
      _ = (h : ℤ) * (8 * (D : ℤ)) := by simp
  have h4 : (∑ j : Fin h, ∑ k : Fin h,
      if j = k then (0 : ℤ) else (R.b (x j + x k) : ℤ)) ≤
      (h : ℤ) * ((h : ℤ) * (2 * (D : ℤ))) := by
    calc
      _ ≤ ∑ _j : Fin h, ∑ _k : Fin h, (2 * (D : ℤ)) :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => by
          split
          · positivity
          · have := hb (x j + x k)
            omega
      _ = (h : ℤ) * ((h : ℤ) * (2 * (D : ℤ))) := by simp
  have hh' : (h : ℤ) ≤ 11 := by exact_mod_cast hh
  have hD : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have h5 : (h : ℤ) * (8 * (D : ℤ)) ≤ 11 * (8 * (D : ℤ)) :=
    mul_le_mul_of_nonneg_right hh' (by positivity)
  have h6 : (h : ℤ) * ((h : ℤ) * (2 * (D : ℤ))) ≤ 11 * (11 * (2 * (D : ℤ))) := by
    have h6a : (h : ℤ) * (2 * (D : ℤ)) ≤ 11 * (2 * (D : ℤ)) :=
      mul_le_mul_of_nonneg_right hh' (by positivity)
    exact (mul_le_mul_of_nonneg_left h6a (Nat.cast_nonneg h)).trans
      (mul_le_mul_of_nonneg_right hh' (by positivity))
  have hlow : -((512 * D : ℕ) : ℤ) ≤ R.Y x := by
    unfold Y form
    have : (h : ℤ) * (D : ℤ) ≤ 11 * (D : ℤ) := mul_le_mul_of_nonneg_right hh' hD
    push_cast
    linarith
  have hhigh : R.Y x ≤ ((512 * D : ℕ) : ℤ) := by
    unfold Y form
    have hg' : (R.g0 : ℤ) ≤ D := by exact_mod_cast hg
    have hhD : (0 : ℤ) ≤ (h : ℤ) * (D : ℤ) := by positivity
    push_cast
    linarith
  exact Int.ofNat_le.mp (by rw [Int.natCast_natAbs, abs_le]; exact ⟨hlow, hhigh⟩)

theorem digit_eq_of_moment (R : Row) (h k : ℕ) (hh : h ≤ 11)
    (hw : (∑ i : Fin R.width, R.w i.val) ≤ 4 * B)
    (he : moment R.packed (2 * (R.g0 : ℤ) - 4 * h * D) h =
      ∑ x : Fin h → Fin R.width,
        (∏ j, (R.w (x j).val : ℤ) * (Z : ℤ)^(x j).val) *
          R.Y (fun j => (x j).val) ^ 2) :
    R.digit h k =
      ∑ x : Fin h → Fin R.width, if (∑ j, (x j).val) = k then
        (∏ j, R.w (x j).val) * (R.Y (fun j => (x j).val)).natAbs ^ 2 else 0 := by
  let f : (Fin h → Fin R.width) → ℕ :=
    fun x => (∏ j, R.w (x j).val) * (R.Y (fun j => (x j).val)).natAbs ^ 2
  let e : (Fin h → Fin R.width) → ℕ := fun x => ∑ j, (x j).val
  have hcast : moment R.packed (2 * (R.g0 : ℤ) - 4 * h * D) h =
      ((∑ x : Fin h → Fin R.width, f x * Z ^ e x : ℕ) : ℤ) := by
    rw [he, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [f, e, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Int.natAbs_sq]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_right_comm]
  have hsum_lt : (∑ x : Fin h → Fin R.width, f x) < Z := by
    have hprod : (∑ x : Fin h → Fin R.width, ∏ j, R.w (x j).val) =
        (∑ i : Fin R.width, R.w i.val) ^ h := by
      rw [← Fintype.prod_sum (fun (_ : Fin h) (i : Fin R.width) => R.w i.val)]
      simp
    have hBpos : 0 < 4 * B := by unfold B; positivity
    have hZ : (4 * B) ^ 11 * (512 * D) ^ 2 < Z := by
      unfold B D Z
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, show (512 : ℕ) = 2 ^ 9 by rfl,
        ← pow_add, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (by decide)
    calc
      ∑ x : Fin h → Fin R.width, f x
        ≤ ∑ x : Fin h → Fin R.width, (∏ j, R.w (x j).val) * (512 * D) ^ 2 :=
          sum_le_sum fun x _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Y_bound R hh (fun j => (x j).val)) 2)
      _ = (∑ x : Fin h → Fin R.width, ∏ j, R.w (x j).val) * (512 * D) ^ 2 := (sum_mul ..).symm
      _ = (∑ i : Fin R.width, R.w i.val) ^ h * (512 * D) ^ 2 := by rw [hprod]
      _ ≤ (4 * B) ^ h * (512 * D) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw h)
      _ ≤ (4 * B) ^ 11 * (512 * D) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hBpos hh)
      _ < Z := hZ
  unfold digit
  rw [hcast, Int.toNat_natCast]
  exact GBLin.Alias.Carry.digit_sum univ f e hsum_lt k

end Lin2.Tag.Row

end
