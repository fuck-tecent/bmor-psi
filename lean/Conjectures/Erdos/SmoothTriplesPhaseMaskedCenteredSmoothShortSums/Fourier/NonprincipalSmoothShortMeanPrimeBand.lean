import Mathlib
import Conjectures.Erdos.EpsMrtL2ShortVariance
import Conjectures.Erdos.EpsMrtHalaszBound
import Conjectures.Erdos.EpsColemanVkPrimeSum
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

open Filter MeasureTheory Real
open scoped Interval
noncomputable section
namespace NPBand

def Variance (B : ℝ) : Prop := letI := Classical.propDecidable;
∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
  f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
  ∃ t₀ : ℝ, |t₀| ≤ X ∧
    (intervalIntegral (fun x : ℝ =>
      ‖((1 / H : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊) f -
        (((1 / H : ℝ) : ℂ) * intervalIntegral (fun u : ℝ =>
            Complex.exp (((t₀ * Real.log u : ℝ) : ℂ) * Complex.I)) x (x + H) MeasureTheory.volume) *
        (((1 / X : ℝ) : ℂ) * Finset.sum (Finset.Icc (max 1 ⌈X⌉₊) ⌊2 * X⌋₊) (fun n : ℕ =>
            f n * Complex.exp (((-t₀ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)))‖ ^ 2)
      X (2 * X) MeasureTheory.volume) ≤
    B * X * ((Real.log (Real.log H) / Real.log H) ^ 2 + 1 / (Real.log X) ^ (1 / 50 : ℝ))

def Halasz (B : ℝ) : Prop := letI := Classical.propDecidable;
∀ X : ℝ, 10 ≤ X → ∀ f : ℕ → ℂ,
  f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
  let M₁ : ℝ := sInf {v : ℝ | ∃ t : ℝ, |t| ≤ X ∧
    v = Finset.sum (Nat.primesLE ⌊X⌋₊) (fun p : ℕ =>
      (1 - (f p * star (Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I))).re) / (p : ℝ))}
  ‖Finset.sum (Finset.Icc 1 ⌊X⌋₊) f‖ ≤
    B * X * (Real.exp (-M₁ / 4) + 1 / (Real.log X) ^ (1 / 4 : ℝ))

def Coleman (B X : ℝ) : Prop := letI := Classical.propDecidable;
∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) →
  ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
  χ ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
  ‖Finset.sum ((Nat.primesLE ⌊X / 2⌋₊).filter
      (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) ≤ (p : ℝ)))
    (fun p : ℕ => (χ (p : ZMod q) *
      Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ))‖ ≤ B

def Mertens : Prop := letI := Classical.propDecidable;
∃ M γ C : ℝ, 0 < C ∧
  Filter.Tendsto
    (fun K : ℕ => (Finset.sum (Finset.Icc 1 K) (fun k : ℕ => (1 : ℝ) / (k : ℝ))) - Real.log (K : ℝ))
    Filter.atTop (nhds γ) ∧
  ∀ N : ℕ, 3 ≤ N →
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))) -
      Real.log (N : ℝ)| ≤ C ∧
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) / (p : ℝ))) -
      (Real.log (Real.log (N : ℝ)) + M)| ≤ C / Real.log (N : ℝ) ∧
    |(Finset.prod ((Finset.Icc 2 N).filter Nat.Prime) (fun p : ℕ => (1 : ℝ) - 1 / (p : ℝ))) -
      Real.exp (-γ) / Real.log (N : ℝ)| ≤ C / (Real.log (N : ℝ)) ^ 2

def phase (t x : ℝ) := Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I)

lemma phase_norm (t x : ℝ) : ‖phase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_star (t x : ℝ) : star (phase t x) = phase (-t) x := by
  simp [phase, ← Complex.exp_conj]

lemma phase_add (t u x : ℝ) : phase t x * phase u x = phase (t+u) x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

structure Good (f : ℕ → ℂ) : Prop where
  one : f 1 = 1
  bound : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1
  mult : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b

def twist (f : ℕ → ℂ) (t : ℝ) (n : ℕ) := f n * phase t n

lemma Good.twistGood {f : ℕ → ℂ} (h : Good f) (t : ℝ) : Good (twist f t) := by
  constructor
  · simp [twist, phase, h.one]
  · intro n hn
    simpa [twist, norm_mul, phase_norm] using h.bound n hn
  · intro a b ha hb hc
    unfold twist phase
    rw [h.mult a b ha hb hc, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring

def charSeq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ (n : ZMod q)

lemma charGood {q : ℕ} (χ : DirichletCharacter ℂ q) : Good (charSeq χ) := by
  constructor
  · simp [charSeq]
  · exact fun n _ => χ.norm_le_one _
  · intro a b _ _ _
    simp [charSeq]

open scoped Classical in
def smooth (X : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0

def cut (X : ℝ) (f : ℕ → ℂ) (n : ℕ) := (smooth X n : ℂ) * f n

lemma cutGood {f : ℕ → ℂ} (h : Good f) (X : ℝ) : Good (cut X f) := by
  classical
  constructor
  · have ho : 1 ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) := by simp [Nat.mem_smoothNumbers]
    simp [cut, smooth, ho, h.one]
  · intro n hn
    unfold cut smooth
    split
    · simpa using h.bound n hn
    · simp
  · intro a b ha hb hc
    have hm : a*b ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) ↔
        a ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) ∧
        b ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) :=
      ⟨fun h' => ⟨Nat.mem_smoothNumbers_of_dvd h' (dvd_mul_right _ _),
        Nat.mem_smoothNumbers_of_dvd h' (dvd_mul_left _ _)⟩,
        fun h' => Nat.mul_mem_smoothNumbers h'.1 h'.2⟩
    simp only [cut, smooth, hm, h.mult a b ha hb hc]
    split_ifs <;> simp_all

def primes (Y : ℝ) := Nat.primesLE ⌊Y⌋₊
def mass (Y : ℝ) := ∑ p ∈ primes Y, (1 : ℝ) / p

lemma primes_mono {Y W : ℝ} (h : Y ≤ W) : primes Y ⊆ primes W := by
  intro p hp
  rw [primes, Nat.mem_primesLE] at *
  exact ⟨hp.1.trans (Nat.floor_mono h), hp.2⟩

lemma mass_bound (hm : Mertens) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 10 ≤ Y →
      |mass Y - log (log Y)| ≤ K := by
  let _ := Classical.propDecidable
  obtain ⟨M, γ, C, hC, _, hm⟩ := hm
  refine ⟨C + |M| + 1, by positivity, ?_⟩
  intro Y hY
  let N := ⌊Y⌋₊
  have hN : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have he : 1 ≤ log N := by
    have h := Real.log_le_log (Real.exp_pos 1) (show exp 1 ≤ N by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h1 := (hm N hN).2.1
  have hp : (Finset.Icc 2 N).filter Nat.Prime = primes Y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, primes, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
  rw [hp] at h1
  have h2 : |mass Y - (log (log (N : ℝ)) + M)| ≤ C :=
    h1.trans (div_le_self hC.le he)
  have hy : (N : ℝ) ≤ Y := Nat.floor_le (by linarith)
  have hy' : Y ≤ (N:ℝ)^2 := by
    have h : Y < (N:ℝ) + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hlo := Real.log_le_log (by linarith : 0 < (N:ℝ)) hy
  have hhi := Real.log_le_log (by linarith : 0 < Y) hy'
  rw [Real.log_pow, Nat.cast_ofNat] at hhi
  have hll := Real.log_le_log (by linarith : 0 < log N) hlo
  have hlu := Real.log_le_log (by linarith : 0 < log Y) hhi
  rw [Real.log_mul (by norm_num) (by linarith)] at hlu
  rw [abs_le] at h2 ⊢
  constructor <;> linarith [Real.log_two_lt_d9, le_abs_self M, neg_le_abs M]


def bottom (X : ℝ) := exp ((log (X^2)) ^ (3/4 : ℝ))

def coeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :=
  (charSeq χ p * phase t p).re / (p : ℝ)

lemma coeff_abs {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    |coeff χ t p| ≤ 1 / (p : ℝ) := by
  unfold coeff
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, phase_norm, mul_one]
  exact χ.norm_le_one _

lemma coleman_sum {X A : ℝ} (h : Coleman A (X^2)) {q : ℕ} (hq : 0 < q)
    (hq' : (q : ℝ) ≤ (log (2 * (X^2)^2)) ^ (1 / 125 : ℝ))
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {t : ℝ} (ht : |t| ≤ (X^2)^2) :
    (∑ p ∈ primes (X^2/2), coeff χ t p) ≤ A + mass (bottom X) := by
  let P := primes (X^2/2)
  let F := fun p : ℕ => bottom X ≤ (p:ℝ)
  let g := fun p : ℕ => (charSeq χ p * phase t p) / (p : ℂ)
  have hc : ‖∑ p ∈ P.filter F, g p‖ ≤ A := h q hq hq' χ t ht (.inl hχ)
  have hmain : ∑ p ∈ P.filter F, coeff χ t p ≤ A := by
    refine le_trans (le_of_eq ?_) ((Complex.re_le_norm _).trans hc)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [g, coeff, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
  have hs : P.filter (fun p => ¬F p) ⊆ primes (bottom X) := by
    intro p hp
    obtain ⟨hp, hn⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_ge hn), (Nat.mem_primesLE.mp hp).2⟩
  have hsmall : ∑ p ∈ P with ¬F p, coeff χ t p ≤ mass (bottom X) := by
    refine le_trans (Finset.sum_le_sum (fun p _ =>
      (le_abs_self _).trans (coeff_abs χ t p))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)
  exact (Finset.sum_filter_add_sum_filter_not P F (coeff χ t)) ▸ add_le_add hmain hsmall

def distance (f : ℕ → ℂ) (t Y : ℝ) :=
  ∑ p ∈ primes Y, (1 - (f p * star (phase t p)).re) / (p : ℝ)

lemma distance_lower {f : ℕ → ℂ} (hf : Good f) {X Y t u : ℝ}
    {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hag : ∀ p ∈ primes (√X), f p = charSeq χ p)
    (hY : √X ≤ Y) (hX : √X ≤ X^2/2) {A : ℝ}
    (hc : (∑ p ∈ primes (X^2/2), coeff χ (u + -t) p) ≤ A + mass (bottom X)) :
    2 * mass (√X) - mass (X^2/2) - mass (bottom X) - A ≤ distance (twist f u) t Y := by
  have hsub : (∑ p ∈ primes (√X), (1 / (p:ℝ) + coeff χ (u + -t) p)) ≤
      ∑ p ∈ primes (X^2/2), (1 / (p:ℝ) + coeff χ (u + -t) p) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (primes_mono hX) ?_
    intro p _ _
    linarith [(abs_le.mp (coeff_abs χ (u + -t) p)).1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsub
  change mass (√X) + _ ≤ mass (X^2/2) + _ at hsub
  have heq : distance (twist f u) t (√X) =
      mass (√X) - ∑ p ∈ primes (√X), coeff χ (u + -t) p := by
    unfold distance mass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro p hp
    rw [twist, hag p hp, phase_star, mul_assoc, phase_add, sub_div]
    rfl
  have hmono : distance (twist f u) t (√X) ≤ distance (twist f u) t Y := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (primes_mono hY) ?_
    intro p hp _
    apply div_nonneg _ (Nat.cast_nonneg p)
    apply sub_nonneg.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_star, phase_norm, mul_one]
    exact (hf.twistGood u).bound p (Nat.mem_primesLE.mp hp).2.pos
  linarith


lemma mass_gap {X K A R : ℝ} (hk : 0 < K) (ha : 0 < A)
    (hm : ∀ Y : ℝ, 10 ≤ Y → |mass Y - log (log Y)| ≤ K)
    (hx : 100 ≤ X) (hl : 100 ≤ log X) (hll : 100*(K+A+1) ≤ log (log X))
    (hb : 10 ≤ bottom X) (hr : log R ≤ log (log X) / 1000) :
    4 * log R ≤ 2 * mass (√X) - mass (X^2/2) - mass (bottom X) - A := by
  have hs : 10 ≤ √X := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hu : 10 ≤ X^2/2 := by nlinarith
  have hm1 := (abs_le.mp (hm _ hs)).1
  have hm2 := (abs_le.mp (hm _ hu)).2
  have hm3 := (abs_le.mp (hm _ hb)).2
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hpow : log (X^2) = 2 * log X := by rw [Real.log_pow]; norm_num
  have hdouble : log (log (X^2)) = log 2 + log (log X) := by
    rw [hpow, Real.log_mul (by norm_num) hl0.ne']
  rw [Real.log_sqrt hx0.le, Real.log_div hl0.ne' (by norm_num)] at hm1
  have hupper := Real.log_le_log (Real.log_pos (by linarith : 1 < X^2/2))
    (Real.log_le_log (by linarith) (show X^2/2 ≤ X^2 by nlinarith))
  rw [hdouble] at hupper
  rw [bottom, Real.log_exp, Real.log_rpow (by linarith : 0 < log (X^2)), hdouble] at hm3
  unfold bottom
  linarith [Real.log_two_lt_d9]

structure Scale (X Z H R : ℝ) : Prop where
  big : 100 ≤ X
  z : 0 < Z
  h : 100 ≤ H
  hz : H ≤ Z
  low : √X ≤ Z
  high : 3 * Z ≤ (X^2)^2
  top : √X ≤ X^2 / 2
  q : log H ≤ (log (2 * (X^2)^2)) ^ (1/125 : ℝ)
  r : 1 ≤ R
  rh : R ≤ H
  power : R^2 ≤ (log Z) ^ (1/50 : ℝ)
  pref : ∀ Y : ℝ, Z ≤ Y → R ≤ (log Y) ^ (1/4 : ℝ)
  rate : log (log H) / log H * R ≤ 5
  logH : 1 ≤ log H
  small : log R ≤ log (log X) / 1000

set_option maxHeartbeats 800000 in
lemma scale_of {X Z H : ℝ} (hx : 100 ≤ X) (hl : 100 ≤ log X) (hll : 10 ≤ log (log X))
    (hz : 0 < Z) (hnear : |log (Z/X)| ≤ (log X) ^ (1/3 : ℝ))
    (hh : 100 ≤ H) (hshort : log H ≤ (log X) ^ (1/1000 : ℝ)) :
    Scale X Z H ((log H) ^ (4/5 : ℝ)) := by
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hl1 : 1 ≤ log X := by linarith
  have hh0 : 0 < H := by linarith
  have hh1 : 1 ≤ log H := by
    have h := Real.log_le_log (Real.exp_pos 1) (show exp 1 ≤ H by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have hhp : 0 < log H := by linarith
  have hthird : (log X) ^ (1/3 : ℝ) ≤ log X / 2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hl0, Real.log_div hl0.ne' (by norm_num)]
    linarith [Real.log_two_lt_d9]
  rw [Real.log_div hz.ne' hx0.ne', abs_le] at hnear
  have hzl : log X / 2 ≤ log Z := by linarith [hnear.1]
  have hzu : log Z ≤ 2 * log X := by linarith [hnear.2]
  have hzp : 0 < log Z := by linarith
  have hllz := Real.log_le_log (by positivity) hzl
  rw [Real.log_div hl0.ne' (by norm_num)] at hllz
  have hzu' : Z ≤ X^2 := by
    apply (Real.log_le_log_iff hz (by positivity)).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    exact hzu
  have hzlower : H ≤ Z := by
    apply (Real.log_le_log_iff hh0 hz).mp
    exact hshort.trans ((Real.rpow_le_rpow_of_exponent_le hl1
      (show (1/1000:ℝ) ≤ 1/3 by norm_num)).trans (hthird.trans hzl))
  let R := (log H) ^ (4/5 : ℝ)
  have hr : 0 < R := by unfold R; positivity
  have hrle : R ≤ log H :=
    (Real.rpow_le_rpow_of_exponent_le hh1 (show (4/5:ℝ) ≤ 1 by norm_num)).trans
      (Real.rpow_one _).le
  have hrlog := Real.log_le_log hr (hrle.trans hshort)
  rw [Real.log_rpow hl0] at hrlog
  refine ⟨hx, hz, hh, hzlower, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh1, by linarith⟩
  · apply (Real.log_le_log_iff (Real.sqrt_pos.mpr hx0) hz).mp
    rwa [Real.log_sqrt hx0.le]
  · have h3 : 3 ≤ X^2 := by nlinarith
    calc 3*Z ≤ 3*X^2 := by gcongr
         _ ≤ (X^2)^2 := by rw [sq (X^2)]; gcongr
  · have hsq := Real.sq_sqrt hx0.le
    have hs : √X ≤ X := by nlinarith [Real.sqrt_nonneg X]
    nlinarith
  · apply hshort.trans
    refine (Real.rpow_le_rpow_of_exponent_le hl1 (show (1/1000:ℝ) ≤ 1/125 by norm_num)).trans ?_
    have h1 : X ≤ X^2 := by nlinarith
    have h2 : X^2 ≤ (X^2)^2 := by nlinarith
    exact Real.rpow_le_rpow hl0.le (Real.log_le_log hx0 (by linarith)) (by norm_num)
  · exact Real.one_le_rpow hh1 (by norm_num)
  · exact hrle.trans (by linarith [Real.log_le_sub_one_of_pos hh0])
  · change R^2 ≤ _
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_rpow hzp]
    linarith [Real.log_two_lt_d9]
  · intro Y hY
    have hyl := Real.log_le_log hz hY
    have hyp : 0 < log Y := by linarith
    apply (Real.log_le_log_iff hr (by positivity)).mp
    rw [Real.log_rpow hyp]
    linarith [Real.log_le_log hzp hyl, Real.log_two_lt_d9]
  · have h := Real.log_le_rpow_div hhp.le (by norm_num : (0:ℝ) < 1/5)
    rw [div_mul_eq_mul_div, div_le_iff₀ hhp]
    calc
      _ ≤ (log H ^ (1/5 : ℝ) / (1/5)) * R := mul_le_mul_of_nonneg_right h hr.le
      _ = 5 * log H := by
        rw [div_mul_eq_mul_div, show log H ^ (1/5 : ℝ) * R = log H by
          unfold R
          rw [← Real.rpow_add hhp]
          norm_num]
        ring


def Far (Z R : ℝ) (f : ℕ → ℂ) :=
  ∀ u : ℝ, |u| ≤ Z → ∀ Y : ℝ, Z ≤ Y → Y ≤ 2*Z →
    ∀ t : ℝ, |t| ≤ Y → 4 * log R ≤ distance (twist f u) t Y

lemma far_of {X Z H R A : ℝ} (s : Scale X Z H R)
    (hc : Coleman A (X^2))
    (hg : 4 * log R ≤ 2 * mass (√X) - mass (X^2/2) - mass (bottom X) - A)
    {q : ℕ} (hq : 0 < q) (hq' : (q:ℝ) ≤ log H)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {f : ℕ → ℂ} (hf : Good f) (hag : ∀ p ∈ primes (√X), f p = charSeq χ p) :
    Far Z R f := by
  intro u hu Y hy hy' t ht
  have ht' : |u + -t| ≤ (X^2)^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [s.high]
  exact hg.trans (distance_lower hf hag (s.low.trans hy) s.top
    (coleman_sum hc hq (hq'.trans s.q) hχ ht'))

def closed (f : ℕ → ℂ) (H x : ℝ) :=
  ∑ n ∈ Finset.Icc (max 1 ⌈x⌉₊) ⌊x+H⌋₊, f n

def window (f : ℕ → ℂ) (H x : ℝ) :=
  ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊, f n

lemma ends {f : ℕ → ℂ} (hf : Good f) {x H : ℝ} (hH : 0 ≤ H) :
    ‖closed f H x - window f H x‖ ≤ 1 := by
  have hle := Nat.ceil_le_floor_add_one x
  have hlo := Nat.floor_le_ceil x
  unfold closed window
  by_cases h : max 1 ⌈x⌉₊ = ⌊x⌋₊ + 1
  · have e : Finset.Icc (max 1 ⌈x⌉₊) ⌊x+H⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    simp [e]
  · have h' := Nat.floor_mono (show x ≤ x + H by linarith)
    have e : Finset.Icc (max 1 ⌈x⌉₊) ⌊x+H⌋₊ =
        insert ⌊x⌋₊ (Finset.Ioc ⌊x⌋₊ ⌊x+H⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [e, Finset.sum_insert (by simp), add_sub_cancel_right]
    exact hf.bound _ (by omega)

lemma prefix_bound {X Z H R B : ℝ} (s : Scale X Z H R) (hb : 0 < B) (hhal : Halasz B)
    {f : ℕ → ℂ} (hf : Good f) (hd : Far Z R f)
    {u Y : ℝ} (hu : |u| ≤ Z) (hy : Z ≤ Y) (hy' : Y ≤ 2*Z) :
    ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, twist f u n‖ ≤ B * Y * (2 / R) := by
  let g := twist f u
  let D := {v : ℝ | ∃ t : ℝ, |t| ≤ Y ∧ v = distance g t Y}
  have hy10 : 10 ≤ Y := by linarith [s.hz, s.h]
  have hne : D.Nonempty := ⟨distance g 0 Y, 0, by rw [abs_zero]; linarith, rfl⟩
  have hmin : 4 * log R ≤ sInf D := by
    refine le_csInf hne ?_
    rintro v ⟨t, ht, rfl⟩
    exact hd u hu Y hy hy' t ht
  have hr : 0 < R := by linarith [s.r]
  have hex : exp (-(sInf D) / 4) ≤ 1 / R := by
    rw [one_div, ← Real.exp_log hr, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h := hf.twistGood u
  have hbnd : ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, g n‖ ≤
      B * Y * (exp (-(sInf D) / 4) + 1 / (log Y) ^ (1/4 : ℝ)) :=
    hhal Y hy10 g h.one h.bound h.mult
  have hl := one_div_le_one_div_of_le hr (s.pref Y hy)
  exact hbnd.trans (mul_le_mul_of_nonneg_left
    ((add_le_add hex hl).trans (by rw [← add_div]; norm_num)) (mul_nonneg hb.le (by linarith)))

lemma long_bound {X Z H R B : ℝ} (s : Scale X Z H R) (hb : 0 < B) (hhal : Halasz B)
    {f : ℕ → ℂ} (hf : Good f) (hd : Far Z R f)
    {u : ℝ} (hu : |u| ≤ Z) :
    ‖((1 / Z : ℝ) : ℂ) * closed (twist f u) Z Z‖ ≤ (6*B+1) / R := by
  let g := twist f u
  have hz := s.z
  have hr : 0 < R := by linarith [s.r]
  have hzr : 1 ≤ Z / R := (one_le_div hr).mpr (s.rh.trans s.hz)
  have hsub : window g Z Z =
      (∑ n ∈ Finset.Icc 1 ⌊2*Z⌋₊, g n) - ∑ n ∈ Finset.Icc 1 ⌊Z⌋₊, g n := by
    have he : Finset.Icc 1 ⌊2*Z⌋₊ =
        Finset.Ioc ⌊Z⌋₊ ⌊2*Z⌋₊ ∪ Finset.Icc 1 ⌊Z⌋₊ := by
      have hm := Nat.floor_mono (show Z ≤ 2*Z by linarith)
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
      omega
    have hdj : Disjoint (Finset.Ioc ⌊Z⌋₊ ⌊2*Z⌋₊) (Finset.Icc 1 ⌊Z⌋₊) := by
      simp only [Finset.disjoint_left, Finset.mem_Ioc, Finset.mem_Icc]
      omega
    rw [he, Finset.sum_union hdj, add_sub_cancel_right, window, ← two_mul]
  have hw : ‖window g Z Z‖ ≤ B * (2*Z) * (2/R) + B * Z * (2/R) := by
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add
      (prefix_bound s hb hhal hf hd hu (by linarith) le_rfl)
      (prefix_bound s hb hhal hf hd hu le_rfl (by linarith)))
  have hc : ‖closed g Z Z‖ ≤ (6*B+1) / R * Z := by
    refine (norm_le_norm_sub_add (closed g Z Z) (window g Z Z)).trans ?_
    have he := ends (hf.twistGood u) (x := Z) hz.le
    change ‖closed g Z Z - window g Z Z‖ ≤ 1 at he
    refine (add_le_add (he.trans hzr) hw).trans (le_of_eq ?_)
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
    inv_mul_le_iff₀ hz, mul_comm Z]
  exact hc


def phaseAvg (H t x : ℝ) := ((1 / H : ℝ) : ℂ) * ∫ y in x..x+H, phase t y

lemma phase_cont (H t : ℝ) : Continuous (phaseAvg H t) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (phase t) volume a b := by
    intro a b
    have hm : Measurable (phase t) := by
      unfold phase
      fun_prop
    refine IntervalIntegrable.mono_fun' (g := fun _ => (1:ℝ))
      intervalIntegrable_const hm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => (phase_norm t x).le
  have hc := intervalIntegral.continuous_primitive hi 0
  have he : phaseAvg H t = fun x =>
      ((1 / H : ℝ) : ℂ) * ((∫ y in (0:ℝ)..x+H, phase t y) - ∫ y in (0:ℝ)..x, phase t y) := by
    funext x
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), phaseAvg]
  rw [he]
  exact continuous_const.mul ((hc.comp (continuous_id.add continuous_const)).sub hc)

lemma phase_bound {H : ℝ} (hh : 0 < H) (t x : ℝ) : ‖phaseAvg H t x‖ ≤ 1 := by
  have h : ‖∫ y in x..x+H, phase t y‖ ≤ 1 * |x+H-x| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun y _ => (phase_norm t y).le)
  rw [add_sub_cancel_left, abs_of_pos hh, one_mul] at h
  rw [phaseAvg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    one_div, inv_mul_le_iff₀ hh, mul_one]
  exact h

def cap (f : ℕ → ℂ) (H Z : ℝ) := ∑ n ∈ Finset.Iic ⌊2*Z+H⌋₊, ‖f n‖

lemma cap_bound {H Z x : ℝ} {S : Finset ℕ} (f : ℕ → ℂ)
    (hx : x ≤ 2*Z) (hs : ∀ n ∈ S, n ≤ ⌊x+H⌋₊) :
    ‖∑ n ∈ S, f n‖ ≤ cap f H Z := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun n _ _ => norm_nonneg _))
  intro n hn
  exact Finset.mem_Iic.mpr ((hs n hn).trans (Nat.floor_mono (add_le_add_left hx H)))

lemma int_bound {g : ℝ → ℝ} {Z C : ℝ} (hz : 0 < Z) (hm : Measurable g)
    (hb : ∀ x ≤ 2*Z, ‖g x‖ ≤ C) : IntervalIntegrable g volume Z (2*Z) := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => C)
    intervalIntegrable_const hm.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le (show Z ≤ 2*Z by linarith)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hb x hx.2

lemma window_int {Z : ℝ} (hz : 0 < Z) (f : ℕ → ℂ) (H : ℝ) :
    IntervalIntegrable (fun x => ‖window f H x‖) volume Z (2*Z) := by
  have hm : Measurable (window f H) := by
    let g := fun a : ℕ × ℕ => ∑ n ∈ Finset.Ioc a.1 a.2, f n
    exact (measurable_of_countable g).comp
      (measurable_id.nat_floor.prodMk (measurable_id.add measurable_const).nat_floor)
  refine int_bound (C := cap f H Z) hz hm.norm ?_
  intro x hx
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact cap_bound f hx (fun n hn => (Finset.mem_Ioc.mp hn).2)

def err (f : ℕ → ℂ) (H t : ℝ) (c : ℂ) (x : ℝ) :=
  ‖((1 / H : ℝ) : ℂ) * closed f H x - phaseAvg H t x * c‖

lemma err_int {Z H : ℝ} (hz : 0 < Z) (hh : 0 < H) (f : ℕ → ℂ) (t : ℝ) (c : ℂ) :
    IntervalIntegrable (fun x => err f H t c x ^ 2) volume Z (2*Z) := by
  have hm : Measurable (closed f H) := by
    let g := fun a : ℕ × ℕ => ∑ n ∈ Finset.Icc (max 1 a.1) a.2, f n
    exact (measurable_of_countable g).comp
      (measurable_id.nat_ceil.prodMk (measurable_id.add measurable_const).nat_floor)
  have he : Measurable (err f H t c) :=
    ((measurable_const.mul hm).sub ((phase_cont H t).measurable.mul measurable_const)).norm
  refine int_bound (C := (1 / H * cap f H Z + ‖c‖)^2) hz (he.pow_const _) ?_
  intro x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcl : ‖closed f H x‖ ≤ cap f H Z :=
    cap_bound f hx (fun n hn => (Finset.mem_Icc.mp hn).2)
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_left hcl (by positivity))
    (mul_le_of_le_one_left (norm_nonneg _) (phase_bound hh _ _))


lemma error_rate {X Z H R : ℝ} (s : Scale X Z H R) :
    (log (log H) / log H) ^ 2 + 1 / (log Z) ^ (1/50 : ℝ) ≤ 26 / R^2 := by
  have hr : 0 < R := by linarith [s.r]
  have h0 : 0 ≤ log (log H) / log H * R :=
    mul_nonneg (div_nonneg (Real.log_nonneg s.logH) (by linarith [s.logH])) hr.le
  have h1 := pow_le_pow_left₀ h0 s.rate 2
  rw [mul_pow] at h1
  have h2 := one_div_le_one_div_of_le (by positivity) s.power
  have h3 := (le_div_iff₀ (by positivity : 0 < R^2)).mpr h1
  exact (add_le_add h3 h2).trans (by rw [← add_div]; norm_num)

lemma window_point {X Z H R B : ℝ} (s : Scale X Z H R)
    {f : ℕ → ℂ} (hf : Good f) (t : ℝ) {c : ℂ} (hc : ‖c‖ ≤ (6*B+1) / R) (x : ℝ) :
    ‖window f H x‖ ≤ H*R * err f H t c x ^ 2 + (6*B+3)*H/R := by
  have hh : 0 < H := by linarith [s.h]
  have hr : 0 < R := by linarith [s.r]
  have h1 := norm_le_norm_sub_add (window f H x) (closed f H x)
  rw [norm_sub_rev] at h1
  have h2 := ends hf (x := x) hh.le
  have h3 := norm_le_norm_sub_add (((1/H : ℝ) : ℂ) * closed f H x) (phaseAvg H t x * c)
  change _ ≤ err f H t c x + _ at h3
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_le_iff₀ hh, norm_mul] at h3
  have h4 := (mul_le_of_le_one_left (norm_nonneg c) (phase_bound hh t x)).trans hc
  have h5 : err f H t c x ≤ R * err f H t c x ^ 2 + 1 / R := by
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [add_mul, div_mul_cancel₀ _ hr.ne']
    nlinarith only [sq_nonneg (R * err f H t c x - 1/2)]
  have h6 := (one_le_div hr).mpr s.rh
  calc
    _ ≤ H/R + H * ((R * err f H t c x ^ 2 + 1/R) + (6*B+1)/R) :=
      h1.trans (add_le_add (h2.trans h6) (h3.trans
        (mul_le_mul_of_nonneg_left (add_le_add h5 h4) hh.le)))
    _ = _ := by ring

def total (f : ℕ → ℂ) (Z H : ℝ) := ∫ x in Z..2*Z, ‖window f H x‖

lemma short_bound {X Z H R B V : ℝ} (s : Scale X Z H R)
    (hb : 0 < B) (hhal : Halasz B) (hv : 0 < V) (hvar : Variance V)
    {f : ℕ → ℂ} (hf : Good f) (hd : Far Z R f) :
    total f Z H ≤ (26*V+6*B+3)*Z*H/R := by
  have hh : 0 < H := by linarith [s.h]
  have hz := s.z
  have hr : 0 < R := by linarith [s.r]
  obtain ⟨t, ht, h⟩ := hvar Z H (by linarith [s.h]) s.hz f hf.one hf.bound hf.mult
  let c := ((1/Z : ℝ) : ℂ) * closed (twist f (-t)) Z Z
  have hc : ‖c‖ ≤ (6*B+1)/R := long_bound s hb hhal hf hd (by rwa [abs_neg])
  let g := fun x => err f H t c x ^ 2
  have hg : (∫ x in Z..2*Z, g x) ≤ V*Z * (26/R^2) := by
    have h' : (∫ x in Z..2*Z, g x) ≤
        V*Z * ((log (log H) / log H)^2 + 1/(log Z)^(1/50 : ℝ)) := by
      simp only [g, err, c, closed, phaseAvg, phase, twist, ← two_mul] at *
      exact h
    exact h'.trans (mul_le_mul_of_nonneg_left (error_rate s) (by positivity))
  have hi : IntervalIntegrable g volume Z (2*Z) := err_int hz hh f t c
  have hj : IntervalIntegrable (fun _ => (6*B+3)*H/R) volume Z (2*Z) := intervalIntegrable_const
  calc
    _ ≤ ∫ x in Z..2*Z, H*R * g x + (6*B+3)*H/R :=
      intervalIntegral.integral_mono_on (by linarith) (window_int hz f H)
        ((hi.const_mul (H*R)).add hj) (fun x _ => window_point s hf t hc x)
    _ = H*R * (∫ x in Z..2*Z, g x) + Z * ((6*B+3)*H/R) := by
      rw [intervalIntegral.integral_add (hi.const_mul _) hj,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, show 2*Z-Z = Z by ring]
    _ ≤ H*R * (V*Z * (26/R^2)) + Z * ((6*B+3)*H/R) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl
    _ = _ := by field_simp; ring


def centered (X : ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  ((smooth X n - (1 - Real.log 2) : ℝ) : ℂ) * f n

lemma center_total {Z : ℝ} (hz : 0 < Z) (X H : ℝ) (f : ℕ → ℂ) :
    total (centered X f) Z H ≤ total (cut X f) Z H + total f Z H := by
  let a := ((1 - Real.log 2 : ℝ) : ℂ)
  have ha : ‖a‖ ≤ 1 := by
    unfold a
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.log_two_lt_d9, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hi := window_int hz (cut X f) H
  have hj := window_int hz f H
  unfold total
  rw [← intervalIntegral.integral_add hi hj]
  refine intervalIntegral.integral_mono_on (by linarith)
    (window_int hz (centered X f) H) (hi.add hj) ?_
  intro x _
  have he : window (centered X f) H x = window (cut X f) H x - a * window f H x := by
    unfold window
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [centered, Complex.ofReal_sub, sub_mul]
    rfl
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

lemma bottom_tendsto : Tendsto bottom atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp
    (Real.tendsto_log_atTop.comp (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))))

theorem main
    (variance : ∃ V : ℝ, 0 < V ∧ Variance V)
    (halasz : ∃ B : ℝ, 0 < B ∧ Halasz B)
    (coleman : ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, Coleman A Y)
    (mertens : Mertens) : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ) * χ (n : ZMod q)
    (∫ t in Z..2*Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  classical
  obtain ⟨V, hv, hvar⟩ := variance
  obtain ⟨B, hb, hhal⟩ := halasz
  obtain ⟨A, ha, hc⟩ := coleman
  obtain ⟨K, hk, hm⟩ := mass_bound mertens
  refine ⟨2*(26*V+6*B+3), by positivity, ?_⟩
  have hs : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (100:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (100*(K+A+1))),
    bottom_tendsto.eventually (eventually_ge_atTop 10), hs.eventually hc]
    with X hx hl hll hbottom hC
  change 100*(K+A+1) ≤ log (log X) at hll
  intro Z H hz hnear hh hshort q hq hq' χ hχ
  let R := (log H) ^ (4/5 : ℝ)
  have s : Scale X Z H R := scale_of hx hl (by linarith) hz hnear hh hshort
  have hg := mass_gap hk ha hm hx hl hll hbottom s.small
  have hf := charGood χ
  have hf' := cutGood hf X
  have h1 := far_of s hC hg hq hq' hχ hf (fun _ _ => rfl)
  have h2 : Far Z R (cut X (charSeq χ)) := by
    apply far_of s hC hg hq hq' hχ hf'
    intro p hp
    obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hp
    have hm' := Nat.mem_smoothNumbers_of_lt hp.pos (Nat.lt_succ_of_le hle)
    simp [cut, smooth, hm']
  have hsum := add_le_add (short_bound s hb hhal hv hvar hf' h2)
    (short_bound s hb hhal hv hvar hf h1)
  refine ((center_total hz X H (charSeq χ)).trans hsum).trans (le_of_eq ?_)
  rw [show (-4/5:ℝ) = -(4/5) by ring, Real.rpow_neg (by linarith [s.logH] : 0 ≤ log H)]
  unfold R
  ring

end NPBand

theorem Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier.NonprincipalSmoothShortMeanPrimeBand : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℂ := fun n => ((f n - s : ℝ) : ℂ) * χ (n : ZMod q)
    (∫ t in Z..2*Z, ‖∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n‖) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  exact NPBand.main
    Conjectures.Erdos.EpsMrtL2ShortVariance
    Conjectures.Erdos.EpsMrtHalaszBound
    Conjectures.Erdos.EpsColemanVkPrimeSum
    Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

