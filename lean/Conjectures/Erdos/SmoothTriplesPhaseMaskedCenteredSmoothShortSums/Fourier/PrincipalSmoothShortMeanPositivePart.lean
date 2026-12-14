import Conjectures.Erdos.EpsMrtL2ShortVariance
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Mathlib
open Finset Real Filter MeasureTheory
noncomputable section
namespace Principal

def mask (q n : ℕ) : ℝ := if n.Coprime q then 1 else 0

def good (q K n : ℕ) : ℝ := by
  classical
  exact if n ∈ Nat.smoothNumbers (K+1) then mask q n else 0

def dens (q : ℕ) : ℝ := (∑ n ∈ Ioc 0 q, mask q n) / q

def win (f : ℕ → ℝ) (a b : ℝ) := ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f n

lemma mask01 (q n : ℕ) : mask q n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mask
  split <;> simp

lemma good01 (q K n : ℕ) : good q K n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold good
  split
  · exact mask01 q n
  · simp

lemma mask_sum (q N : ℕ) :
    (∑ n ∈ Ioc 0 N, mask q n) ∈ Set.Icc (0 : ℝ) N := by
  refine ⟨sum_nonneg (fun n _ => (mask01 q n).1), ?_⟩
  simpa using sum_le_card_nsmul (Ioc 0 N) (mask q) 1 (fun n _ => (mask01 q n).2)

lemma dens01 {q : ℕ} (hq : 0 < q) : dens q ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (mask_sum q q).1 (by positivity),
   (div_le_one (by positivity : 0 < (q : ℝ))).2 (mask_sum q q).2⟩

lemma mask_prefix {q : ℕ} (hq : 0 < q) (N : ℕ) :
    |(∑ n ∈ Ioc 0 N, mask q n) - dens q * N| ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : q ≤ N
    · have hs : ∑ n ∈ Ioc q N, mask q n = ∑ n ∈ Ioc 0 (N-q), mask q n := by
        symm
        apply sum_bij (fun n _ => n+q)
        · intro n hn
          simp only [mem_Ioc] at *
          omega
        · intros
          omega
        · intro n hn
          refine ⟨n-q, ?_, by simp only [mem_Ioc] at hn; omega⟩
          simp only [mem_Ioc] at *
          omega
        · intro n _
          simp [mask, Nat.coprime_add_self_left]
      rw [← sum_Ioc_consecutive (mask q) (Nat.zero_le q) h, hs]
      have he : dens q * q = ∑ n ∈ Ioc 0 q, mask q n :=
        div_mul_cancel₀ _ (by positivity)
      rw [← he, show dens q * q + (∑ n ∈ Ioc 0 (N-q), mask q n) - dens q * N =
          (∑ n ∈ Ioc 0 (N-q), mask q n) - dens q * ↑(N-q) by rw [Nat.cast_sub h]; ring]
      exact ih _ (by omega)
    · have hh : (N : ℝ) ≤ q := by exact_mod_cast le_of_not_ge h
      obtain ⟨ha,hb⟩ := mask_sum q N
      obtain ⟨hc,hd⟩ := dens01 hq
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma mask_floor {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a) :
    |(∑ n ∈ Ioc 0 ⌊a⌋₊, mask q n) - dens q * a| ≤ 2*q := by
  obtain ⟨hl,hu⟩ := abs_le.mp (mask_prefix hq ⌊a⌋₊)
  obtain ⟨hc,hd⟩ := dens01 hq
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hf := Nat.floor_le ha
  have hg := Nat.lt_floor_add_one a
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma mask_win {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |win (mask q) a b - dens q * (b-a)| ≤ 4*q := by
  have he := sum_Ioc_consecutive (mask q) (Nat.zero_le ⌊a⌋₊) (Nat.floor_mono hab)
  obtain ⟨h1,h2⟩ := abs_le.mp (mask_floor hq ha)
  obtain ⟨h3,h4⟩ := abs_le.mp (mask_floor hq (ha.trans hab))
  unfold win
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def primes (K N : ℕ) := N.primesLE \ K.primesLE

lemma prime_mem {p K N : ℕ} :
    p ∈ primes K N ↔ p.Prime ∧ K < p ∧ p ≤ N := by
  simp only [primes, Finset.mem_sdiff, Nat.mem_primesLE]
  grind

def hits (q K N n : ℕ) := ∑ p ∈ primes K N, if p ∣ n then mask q n else 0

lemma hit_bounds {q K J N n : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    (hKJ : K ≤ J) (hJ : N < (J+1)^2) :
    hits q J N n ≤ mask q n - good q K n ∧
    mask q n - good q K n ≤ hits q K N n := by
  classical
  have hnn (p : ℕ) : (0:ℝ) ≤ if p ∣ n then mask q n else 0 :=
    ite_nonneg (mask01 q n).1 le_rfl
  unfold good hits
  split
  next hs =>
    rw [sub_self]
    refine ⟨le_of_eq (sum_eq_zero ?_), sum_nonneg (fun p _ => hnn p)⟩
    intro p hp
    obtain ⟨hpp,hpj,_⟩ := prime_mem.mp hp
    exact ite_eq_right (fun hd => by have := Nat.mem_smoothNumbers'.mp hs p hpp hd; omega)
  next hs =>
    rw [sub_zero]
    rw [Nat.mem_smoothNumbers'] at hs
    push Not at hs
    obtain ⟨p,hp,hd,hpk⟩ := hs
    constructor
    · by_cases he : ∃ r ∈ primes J N, r ∣ n
      · obtain ⟨r,hr,hrd⟩ := he
        rw [sum_eq_single_of_mem r hr, ite_eq_left hrd]
        intro s hs hsr
        apply ite_eq_right
        intro hsd
        obtain ⟨hrp,hrj,_⟩ := prime_mem.mp hr
        obtain ⟨hsp,hsj,_⟩ := prime_mem.mp hs
        have hdiv := ((Nat.coprime_primes hsp hrp).mpr hsr).mul_dvd_of_dvd_of_dvd hsd hrd
        exact (not_le.mpr hJ) (by
          rw [pow_two]
          exact (Nat.mul_le_mul hsj hrj).trans ((Nat.le_of_dvd hn hdiv).trans hnN))
      · rw [sum_eq_zero (fun r hr => ite_eq_right (fun hd => he ⟨r,hr,hd⟩))]
        exact (mask01 q n).1
    · have hm := (prime_mem (K := K)).mpr ⟨hp,hpk,(Nat.le_of_dvd hn hd).trans hnN⟩
      simpa only [ite_eq_left hd] using single_le_sum (s := primes K N) (fun r _ => hnn r) hm

lemma hit_sum {q K : ℕ} {Z : ℝ} (hz : 0 < Z) (hq0 : 0 < q) (hq : q ≤ K) :
    win (hits q K ⌊2*Z⌋₊) Z (2*Z) =
    ∑ p ∈ primes K ⌊2*Z⌋₊, win (mask q) (Z/p) (2*Z/p) := by
  unfold win hits
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpp,hpk,_⟩ := prime_mem.mp hp
  have hpos : (0:ℝ) < p := by exact_mod_cast hpp.pos
  have hcop : p.Coprime q := hpp.coprime_iff_not_dvd.mpr (show ¬ p ∣ q from by
    intro hd
    exact (not_le.mpr hpk) ((Nat.le_of_dvd (by omega) hd).trans hq))
  have hmem (k : ℕ) : k ∈ Ioc ⌊Z/p⌋₊ ⌊2*Z/p⌋₊ ↔
      p*k ∈ Ioc ⌊Z⌋₊ ⌊2*Z⌋₊ := by
    simp only [mem_Ioc, Nat.floor_lt (by positivity : 0 ≤ Z/(p:ℝ)),
      Nat.le_floor_iff (by positivity : 0 ≤ 2*Z/(p:ℝ)), Nat.floor_lt hz.le,
      Nat.le_floor_iff (by positivity : 0 ≤ 2*Z), Nat.cast_mul, div_lt_iff₀ hpos,
      le_div_iff₀ hpos, mul_comm (p:ℝ)]
  rw [← sum_filter]
  symm
  apply sum_bij (fun k _ => p*k)
  · exact fun k hk => mem_filter.mpr ⟨(hmem k).mp hk, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hpp.pos he
  · intro n hn
    obtain ⟨hn,k,rfl⟩ := mem_filter.mp hn
    exact ⟨k,(hmem k).mpr hn,rfl⟩
  · intro k _
    unfold mask
    split <;> split <;> grind [Nat.coprime_mul_iff_left]

def mass (K N : ℕ) : ℝ := ∑ p ∈ primes K N, 1 / (p:ℝ)

lemma mass_est {K N : ℕ} {M C W : ℝ} (hC : 0 < C) (hw : 10 ≤ W)
    (hm : ∀ n : ℕ, 3 ≤ n →
      |(∑ p ∈ n.primesLE, 1 / (p:ℝ)) - (log (log n) + M)| ≤ C / log n)
    (hk : |log K - W^3/2| ≤ 2*W) (hn : |log N - W^3| ≤ 2*W) :
    |mass K N - log 2| ≤ (8*C+32) / W := by
  have hw0 : 0 < W := by linarith
  have h3 : 10*W^2 ≤ W^3 := by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg W)]
  have h2 : 10*W ≤ W^2 := by nlinarith
  obtain ⟨ha,hb⟩ := abs_le.mp hk
  obtain ⟨hc,hd⟩ := abs_le.mp hn
  have hkk : W^2 ≤ log K := by linarith
  have hnn : W^2 ≤ log N := by linarith
  have big (k : ℕ) (h : W^2 ≤ log k) : 3 ≤ k := by
    by_contra! he
    interval_cases k <;> norm_num at h <;> linarith [log_two_lt_d9]
  have hk3 := big K hkk
  have hn3 := big N hnn
  have hK0 : (0:ℝ) < K := by norm_cast; omega
  have hN0 : (0:ℝ) < N := by norm_cast; omega
  have hkn : K ≤ N := by
    have : (K:ℝ) ≤ N := (log_le_log_iff hK0 hN0).mp (by linarith)
    exact_mod_cast this
  have fact {a b : ℝ} (ha' : W^2 ≤ a) (hb' : W^2 ≤ b) (hab : a-b ≤ 6*W) :
      log a - log b ≤ 6/W := by
    have pa : 0 < a := by linarith
    have pb : 0 < b := by linarith
    rw [← log_div pa.ne' pb.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ pb]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hab hw0.le]
  have hlk : 0 < log K := by linarith
  have hln : 0 < log N := by linarith
  have hf := fact hnn (show W^2 ≤ 2 * log K by linarith) (by linarith)
  have hg := fact (show W^2 ≤ 2 * log K by linarith) hnn (by linarith)
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hlk.ne'] at hf hg
  obtain ⟨hm1,hm2⟩ := abs_le.mp ((hm K hk3).trans
    (div_le_div_of_nonneg_left hC.le hw0 (by linarith : W ≤ log K)))
  obtain ⟨hm3,hm4⟩ := abs_le.mp ((hm N hn3).trans
    (div_le_div_of_nonneg_left hC.le hw0 (by linarith : W ≤ log N)))
  have hsum := sum_sdiff (Nat.primesLE_mono hkn) (f := fun p : ℕ => 1/(p:ℝ))
  change mass K N + _ = _ at hsum
  have hpos : 0 < C / W := by positivity
  have hpos' : 0 < 1 / W := by positivity
  simp only [div_eq_mul_inv] at hsum hf hg hm1 hm2 hm3 hm4 hpos hpos' ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma hit_est {q K : ℕ} {Z C W : ℝ} (hz : 0 < Z) (hw : 10 ≤ W)
    (hq : 0 < q) (hqk : q ≤ K) (hqw : (q:ℝ) ≤ W)
    (hp : (Nat.primeCounting ⌊2*Z⌋₊ : ℝ) ≤ 12*Z/W^2)
    (hm : |mass K ⌊2*Z⌋₊ - log 2| ≤ (8*C+32)/W) :
    |win (hits q K ⌊2*Z⌋₊) Z (2*Z) - dens q * Z * log 2| ≤ (8*C+80)*Z/W := by
  have hw0 : 0 < W := by linarith
  let P := primes K ⌊2*Z⌋₊
  have hcard : (P.card : ℝ) ≤ 12*Z/W^2 := by
    apply le_trans _ hp
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast card_le_card (show P ⊆ Nat.primesLE ⌊2*Z⌋₊ from sdiff_subset)
  have hdiff : |win (hits q K ⌊2*Z⌋₊) Z (2*Z) - dens q * Z * mass K ⌊2*Z⌋₊| ≤ 48*Z/W := by
    rw [hit_sum hz hq hqk, mass, mul_sum, ← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (b := ∑ _p ∈ P, 4*W)
    · apply sum_le_sum
      intro p hp
      have hp0 := (prime_mem.mp hp).1.pos
      have h := mask_win hq (by positivity : 0 ≤ Z/(p:ℝ))
        (show Z/(p:ℝ) ≤ 2*Z/p from div_le_div_of_nonneg_right (by linarith) (by positivity))
      rw [show dens q * Z * (1/(p:ℝ)) = dens q * (2*Z/p - Z/p) by ring]
      exact h.trans (by linarith)
    · rw [sum_const, nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 4*W)).trans
      exact le_of_eq (by field_simp; ring)
  have hd := dens01 hq
  have he : |dens q * Z * mass K ⌊2*Z⌋₊ - dens q * Z * log 2| ≤ Z * ((8*C+32)/W) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hd.1 hz.le)]
    exact mul_le_mul (by nlinarith [hd.2]) hm (abs_nonneg _) hz.le
  apply (abs_sub_le _ (dens q * Z * mass K ⌊2*Z⌋₊) _).trans
  exact (add_le_add hdiff he).trans (le_of_eq (by ring))

lemma good_est {q K J : ℕ} {Z C W : ℝ} (hz : 0 < Z) (hw : 10 ≤ W)
    (hq : 0 < q) (hqk : q ≤ K) (hqw : (q:ℝ) ≤ W) (hwz : W^2 ≤ Z)
    (hkj : K ≤ J) (hj : ⌊2*Z⌋₊ < (J+1)^2)
    (hp : (Nat.primeCounting ⌊2*Z⌋₊ : ℝ) ≤ 12*Z/W^2)
    (hm : ∀ i ∈ ({K,J} : Finset ℕ), |mass i ⌊2*Z⌋₊ - log 2| ≤ (8*C+32)/W) :
    |win (good q K) Z (2*Z) - (1-log 2)*dens q * Z| ≤ (8*C+84)*Z/W := by
  have hw0 : 0 < W := by linarith
  have hi (n : ℕ) (hn : n ∈ Ioc ⌊Z⌋₊ ⌊2*Z⌋₊) :=
    hit_bounds (q := q) (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1)
      (mem_Ioc.mp hn).2 hkj hj
  have hl := sum_le_sum (fun n hn => (hi n hn).1)
  have hu := sum_le_sum (fun n hn => (hi n hn).2)
  rw [sum_sub_distrib] at hl hu
  have hs := mask_win hq hz.le (show Z ≤ 2*Z by linarith)
  rw [show 2*Z-Z = Z by ring] at hs
  have hs' := abs_le.mp (hs.trans (show 4*(q:ℝ) ≤ 4*Z/W by
    rw [le_div_iff₀ hw0]; nlinarith))
  have h1 := abs_le.mp (hit_est hz hw hq hqk hqw hp (hm K (by simp)))
  have h2 := abs_le.mp (hit_est hz hw hq (hqk.trans hkj) hqw hp (hm J (by simp)))
  unfold win at *
  rw [show (8*C+84)*Z/W = (8*C+80)*Z/W + 4*Z/W by ring]
  exact abs_le.mpr ⟨by linarith [hs'.1,h1.2], by linarith [hs'.2,h2.1]⟩

def closed (f : ℕ → ℝ) (a b : ℝ) := ∑ n ∈ Icc (max 1 ⌈a⌉₊) ⌊b⌋₊, f n

lemma closed_bounds {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (a b : ℝ) :
    win f a b ≤ closed f a b ∧ closed f a b ≤ win f a b + 1 := by
  constructor
  · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hf i).1)
    intro n hn
    simp only [mem_Icc, mem_Ioc, max_le_iff] at *
    have := Nat.ceil_le_floor_add_one a
    omega
  · have hs : Icc (max 1 ⌈a⌉₊) ⌊b⌋₊ ⊆ insert ⌊a⌋₊ (Ioc ⌊a⌋₊ ⌊b⌋₊) := by
      intro n hn
      simp only [mem_Icc, mem_insert, mem_Ioc, max_le_iff] at *
      have := Nat.floor_le_ceil a
      omega
    apply (sum_le_sum_of_subset_of_nonneg hs (f := f) (fun i _ _ => (hf i).1)).trans
    rw [sum_insert (by simp), add_comm]
    exact add_le_add le_rfl (hf _).2

lemma win_bound {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : win f a b ≤ b-a+1 := by
  apply (sum_le_card_nsmul (Ioc ⌊a⌋₊ ⌊b⌋₊) f 1 (fun n _ => (hf n).2)).trans
  rw [Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.floor_mono hab)]
  linarith [Nat.floor_le (ha.trans hab), Nat.lt_floor_add_one a]

def wave (t u : ℝ) := Complex.exp (((t * log u : ℝ) : ℂ) * Complex.I)

lemma wave_norm (t u : ℝ) : ‖wave t u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def twist (f : ℕ → ℝ) (Z t : ℝ) : ℂ :=
  ((1/Z : ℝ) : ℂ) * ∑ n ∈ Icc (max 1 ⌈Z⌉₊) ⌊2*Z⌋₊, (f n : ℂ) * wave (-t) n

def approxMean (f : ℕ → ℝ) (Z H t x : ℝ) : ℂ :=
  (((1/H : ℝ) : ℂ) * ∫ u in x..x+H, wave t u) * twist f Z t

def err (f : ℕ → ℝ) (Z H t x : ℝ) : ℝ :=
  ‖((1/H : ℝ) : ℂ) * (closed f x (x+H) : ℂ) - approxMean f Z H t x‖

lemma approx_bound {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {Z H : ℝ} (hz : 0 < Z) (hh : 0 < H) (t x : ℝ) :
    ‖approxMean f Z H t x‖ ≤ (win f Z (2*Z)+1)/Z := by
  have h1 : ‖∫ u in x..x+H, wave t u‖ ≤ H := by
    simpa [abs_of_pos hh] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x+H)
        (f := wave t) (C := 1) (fun u _ => (wave_norm t u).le))
  have hi : ‖((1/H : ℝ) : ℂ) * ∫ u in x..x+H, wave t u‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1/H)).trans
      (le_of_eq (one_div_mul_cancel hh.ne'))
  rw [approxMean, norm_mul]
  apply (mul_le_mul_of_nonneg_right hi (norm_nonneg _)).trans
  rw [one_mul, twist, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_eq_inv_mul (win f Z (2*Z)+1), one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hf _).1]
  exact (closed_bounds hf Z (2*Z)).2

lemma closed_norm {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {H : ℝ} (hh : 0 < H) (x : ℝ) :
    ‖((1/H : ℝ) : ℂ) * (closed f x (x+H) : ℂ)‖ = closed f x (x+H) / H := by
  have hc : 0 ≤ closed f x (x+H) := sum_nonneg (fun i _ => (hf i).1)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hc, abs_of_pos (by positivity)]
  ring

lemma short_le {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {Z H : ℝ} (hz : 0 < Z) (hh : 0 < H) (t x : ℝ) :
    win f x (x+H) ≤ H * err f Z H t x + H * ((win f Z (2*Z)+1)/Z) := by
  rw [← mul_add, mul_comm, ← div_le_iff₀ hh]
  apply (div_le_div_of_nonneg_right (closed_bounds hf x (x+H)).1 hh.le).trans
  rw [← closed_norm hf hh]
  exact (norm_le_norm_sub_add _ (approxMean f Z H t x)).trans
    (add_le_add le_rfl (approx_bound hf hz hh t x))

lemma err_int {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {Z H : ℝ} (hz : 0 < Z) (hh : 0 < H) (t : ℝ) :
    IntervalIntegrable (fun x => err f Z H t x ^ 2) volume Z (2*Z) := by
  have hw : ∀ a b, IntervalIntegrable (wave t) volume a b := by
    intro a b
    apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    · apply Measurable.aestronglyMeasurable
      unfold wave
      fun_prop
    · exact Eventually.of_forall (fun u => by simp [wave_norm])
  have hc : Continuous (fun x : ℝ => ∫ u in x..x+H, wave t u) := by
    have hp := intervalIntegral.continuous_primitive hw 0
    convert (hp.comp (continuous_id.add (continuous_const (y := H)))).sub hp using 1
    funext x
    exact (intervalIntegral.integral_interval_sub_left (hw 0 (x+H)) (hw 0 x)).symm
  have hm : Measurable (fun x => closed f x (x+H)) := by
    exact (measurable_of_countable (fun z : ℕ × ℕ => ∑ n ∈ Icc (max 1 z.1) z.2, f n)).comp
      (measurable_id.nat_ceil.prodMk (measurable_id.add (measurable_const (a := H))).nat_floor)
  have he : Measurable (fun x => err f Z H t x ^ 2) := by
    unfold err approxMean
    have hc' := hc.measurable
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : Z ≤ 2*Z)]
  apply IntegrableOn.of_bound measure_Icc_lt_top he.aestronglyMeasurable
    (((H+2)/H + (win f Z (2*Z)+1)/Z)^2)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  apply (norm_sub_le _ _).trans
  rw [closed_norm hf hh]
  apply add_le_add _ (approx_bound hf hz hh t x)
  apply div_le_div_of_nonneg_right _ hh.le
  linarith [(closed_bounds hf x (x+H)).2,
    win_bound hf (hz.le.trans hx.1) (show x ≤ x+H by linarith)]

def pref (f : ℕ → ℝ) (x : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, f n

lemma pref_mono {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) :
    Monotone (pref f) := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => (hf n).1)
  intro n hn
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans (Nat.floor_mono h)⟩

lemma win_pref (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    win f a b = pref f b - pref f a := by
  exact eq_sub_of_add_eq' (sum_Ioc_consecutive f (Nat.zero_le _) (Nat.floor_mono hab))

lemma win_int {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {Z H : ℝ} (hh : 0 < H) :
    IntervalIntegrable (fun x => win f x (x+H)) volume Z (2*Z) := by
  simp_rw [fun x : ℝ => win_pref f (show x ≤ x+H by linarith)]
  exact ((pref_mono hf).comp (monotone_id.add monotone_const)).intervalIntegrable.sub
    (pref_mono hf).intervalIntegrable

lemma conservation {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {Z H : ℝ} (hz : 0 < Z) (hh : 1 ≤ H) :
    H * win f Z (2*Z) - 2*H^2 ≤ ∫ x in Z..2*Z, win f x (x+H) := by
  have pi (a b : ℝ) : IntervalIntegrable (pref f) volume a b :=
    (pref_mono hf).intervalIntegrable
  have pi' : IntervalIntegrable (fun x => pref f (x+H)) volume Z (2*Z) :=
    ((pref_mono hf).comp (monotone_id.add monotone_const)).intervalIntegrable
  simp_rw [fun x : ℝ => win_pref f (show x ≤ x+H by linarith)]
  rw [intervalIntegral.integral_sub pi' (pi Z (2*Z)),
    intervalIntegral.integral_comp_add_right, win_pref f (by linarith : Z ≤ 2*Z)]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (pi Z (Z+H)) (pi (Z+H) (2*Z+H))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (pi Z (2*Z)) (pi (2*Z) (2*Z+H))
  have h3 : (∫ x in Z..Z+H, pref f x) ≤ ∫ _x in Z..Z+H, pref f Z + 2*H := by
    apply intervalIntegral.integral_mono_on (by linarith) (pi _ _) intervalIntegrable_const
    intro x hx
    have h := win_bound hf hz.le hx.1
    rw [win_pref f hx.1] at h
    linarith [hx.2]
  have h4 : (∫ _x in 2*Z..2*Z+H, pref f (2*Z)) ≤ ∫ x in 2*Z..2*Z+H, pref f x := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (pi _ _)
    exact fun _ hx => pref_mono hf hx.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3 h4
  linarith

lemma pointwise {u v m e H R A : ℝ} (hh : 0 < H) (hr : 0 < R)
    (hu : u ≤ H*e + H*m + H*R) (hv : |H*m-v| ≤ A * H * R) :
    |u-v| ≤ (2*H/R)*e^2 + (H*m + (A+4)*H*R) - u := by
  have he : e ≤ e^2/R + R := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hr]
    nlinarith [sq_nonneg (e-R)]
  have hb : 0 ≤ 2*H/R * e^2 := by positivity
  have hu' : 2*u ≤ 2*H/R * e^2 + 2*H*m + 4*H*R := by
    rw [show 2*H/R * e^2 = 2*H * (e^2/R) by ring]
    linarith [mul_le_mul_of_nonneg_left he hh.le]
  obtain ⟨hv1,hv2⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith [mul_pos hh hr], by linarith⟩

lemma transfer {f : ℕ → ℝ} (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {q : ℕ} (hq : 0 < q) {Z H R A B t : ℝ} (hz : 0 < Z) (hh : 1 ≤ H) (hr : 0 < R)
    (hqr : (q:ℝ) ≤ 4*H*R) (hhz : H ≤ Z*R)
    (hm : |win f Z (2*Z) - (1-log 2)*dens q * Z| ≤ A*Z*R)
    (hv : (∫ x in Z..2*Z, err f Z H t x ^ 2) ≤ B*Z*R^2) :
    (∫ x in Z..2*Z, |win f x (x+H) - (1-log 2)*win (mask q) x (x+H)|) ≤
      (2*B + A + 22)*Z*H*R := by
  have hh0 : 0 < H := by linarith
  let m := win f Z (2*Z)/Z
  have hm' : |m - (1-log 2)*dens q| ≤ A*R := by
    dsimp [m]
    rw [show win f Z (2*Z)/Z - (1-log 2)*dens q =
      (win f Z (2*Z) - (1-log 2)*dens q * Z)/Z by field_simp,
      abs_div, abs_of_pos hz, div_le_iff₀ hz]
    exact hm.trans (le_of_eq (by ring))
  have he := err_int hf hz hh0 t
  have hw := win_int (Z := Z) hf hh0
  have hc := (win_int (Z := Z) (mask01 q) hh0).const_mul (1-log 2)
  have hi : IntervalIntegrable
      (fun x => |win f x (x+H) - (1-log 2)*win (mask q) x (x+H)|) volume Z (2*Z) := by
    simpa only [Real.norm_eq_abs] using (hw.sub hc).norm
  have hA := he.const_mul (2*H/R)
  have hB : IntervalIntegrable (fun _ => H*m + (A+16+4)*H*R) volume Z (2*Z) :=
    intervalIntegrable_const
  apply (intervalIntegral.integral_mono_on (by linarith : Z ≤ 2*Z) hi
    ((hA.add hB).sub hw) ?_).trans
  · rw [intervalIntegral.integral_sub (hA.add hB) hw, intervalIntegral.integral_add hA hB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hv' : (2*H/R) * (∫ x in Z..2*Z, err f Z H t x ^ 2) ≤ 2*B*Z*H*R := by
      apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*H/R)).trans
      exact le_of_eq (by field_simp)
    have hmZ : m * Z = win f Z (2*Z) := div_mul_cancel₀ _ hz.ne'
    have hl := conservation hf hz hh
    rw [← hmZ] at hl
    linarith only [hv',hl,mul_le_mul_of_nonneg_left hhz hh0.le]
  · intro x hx
    apply pointwise (e := err f Z H t x) (m := m) (A := A+16) hh0 hr
    · apply (short_le hf hz hh0 t x).trans
      have h1 : 1/Z ≤ R := (div_le_iff₀ hz).mpr (by linarith)
      dsimp [m]
      rw [add_div, mul_add H]
      linarith only [mul_le_mul_of_nonneg_left h1 hh0.le]
    · have h0 := mask_win hq (hz.le.trans hx.1) (show x ≤ x+H by linarith)
      rw [show x+H-x = H by ring] at h0
      have hs : |1-log 2| ≤ 1 := abs_le.mpr ⟨by linarith [log_two_lt_d9], by linarith [log_two_gt_d9]⟩
      rw [show H*m - (1-log 2)*win (mask q) x (x+H) =
        H*(m - (1-log 2)*dens q) - (1-log 2)*(win (mask q) x (x+H) - dens q * H) by ring]
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos hh0]
      have hl := mul_le_mul_of_nonneg_left hm' hh0.le
      have hu := mul_le_mul hs h0 (abs_nonneg _) (by norm_num)
      linarith only [hl,hu,hqr]

lemma rate {H L Z : ℝ} (hh : 100 ≤ H) (hl : 1 ≤ L)
    (ht : log H ≤ L^(1/1000:ℝ)) (hz : L^(1/3:ℝ) ≤ log Z) :
    let R := (log H)^(-4/5:ℝ)
    0 < R ∧ 1 / (L^(1/3:ℝ)) ≤ R ∧ log H ≤ 4*H*R ∧
    (log (log H) / log H)^2 + 1/(log Z)^(1/50:ℝ) ≤ 26*R^2 := by
  intro R
  have hh0 : 0 < H := by linarith
  have ht1 : 1 ≤ log H := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2*2) (by linarith : 2*2 ≤ H)
    rw [log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_gt_d9]
  have ht0 : 0 < log H := by linarith
  have hl0 : 0 < L := by linarith
  have hr : 0 < R := by unfold R; positivity
  have hs : 1/log H ≤ R := by
    rw [one_div, ← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have htw := ht.trans (rpow_le_rpow_of_exponent_le hl (by norm_num : (1/1000:ℝ) ≤ 1/3))
  refine ⟨hr, (div_le_div_of_nonneg_left zero_le_one ht0 htw).trans hs, ?_, ?_⟩
  · have h := log_le_rpow_div hh0.le (by norm_num : (0:ℝ) < 1/2)
    have ha := pow_le_pow_left₀ ht0.le h 2
    rw [div_pow, ← rpow_mul_natCast hh0.le, show (1/2:ℝ)*↑(2:ℕ) = 1 by norm_num, rpow_one] at ha
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*H))
    rw [← mul_div_assoc, le_div_iff₀ ht0]
    convert ha using 1 <;> ring
  · have hfirst : log (log H) / log H ≤ 5*R := by
      apply (div_le_div_of_nonneg_right (log_le_rpow_div ht0.le
        (by norm_num : (0:ℝ) < 1/5)) ht0.le).trans
      rw [div_le_iff₀ ht0, mul_assoc]
      dsimp [R]
      rw [← rpow_add_one ht0.ne', show (-4/5:ℝ)+1 = 1/5 by norm_num]
      exact le_of_eq (by ring)
    have hsecond : (log H)^2 ≤ (log Z)^(1/50:ℝ) := by
      apply (pow_le_pow_left₀ ht0.le ht 2).trans
      apply le_trans _ (rpow_le_rpow (by positivity) hz (by norm_num : (0:ℝ) ≤ 1/50))
      rw [← rpow_mul_natCast hl0.le, ← rpow_mul hl0.le]
      exact rpow_le_rpow_of_exponent_le hl (by norm_num)
    have ha := pow_le_pow_left₀ (div_nonneg (log_nonneg ht1) ht0.le) hfirst 2
    have hb := (div_le_div_of_nonneg_left zero_le_one (by positivity) hsecond).trans
      (show 1/(log H)^2 ≤ R^2 by
        rw [← one_pow 2, ← div_pow]
        exact pow_le_pow_left₀ (by positivity) hs 2)
    linarith

lemma floor_log {x : ℝ} (hx : 0 < x) (h : 2 ≤ log x) :
    log x - 1 ≤ log ⌊x⌋₊ ∧ log (⌊x⌋₊:ℝ) ≤ log x := by
  have hx2 : 2 ≤ x := by linarith [log_le_sub_one_of_pos hx]
  have he : x/2 ≤ (⌊x⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hp : 0 < x/2 := by positivity
  refine ⟨?_, log_le_log (hp.trans_le he) (Nat.floor_le hx.le)⟩
  have hd := log_le_log hp he
  rw [log_div hx.ne' (by norm_num)] at hd
  linarith [log_two_lt_d9]

lemma geometry {X Z W H : ℝ} (hx : 0 < X) (hz : 0 < Z)
    (hw : 10 ≤ W) (hw3 : W^3 = log X) (hlog : |log (Z/X)| ≤ W)
    (hh : 0 < H) (ht : log H ≤ W) :
    let K := ⌊√X⌋₊
    let J := max K ⌊√(2*Z)⌋₊
    W ≤ log Z ∧ W^2 ≤ Z ∧ H*W ≤ Z ∧ W ≤ (K:ℝ) ∧
    ⌊2*Z⌋₊ < (J+1)^2 ∧ W^2 ≤ log (2*Z) ∧
    |log ⌊2*Z⌋₊ - W^3| ≤ 2*W ∧
    ∀ i ∈ ({K,J} : Finset ℕ), |log i - W^3/2| ≤ 2*W := by
  intro K J
  have hw0 : 0 < W := by linarith
  have h3 : 10*W^2 ≤ W^3 := by nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg W)]
  have h2 : 10*W ≤ W^2 := by nlinarith
  rw [log_div hz.ne' hx.ne', ← hw3] at hlog
  obtain ⟨hz1,hz2⟩ := abs_le.mp hlog
  have hl2 := log_two_gt_d9
  have hu2 := log_two_lt_d9
  have h2z : log (2*Z) = log 2 + log Z := log_mul (by norm_num) hz.ne'
  have hsx := log_sqrt hx.le
  have hsz := log_sqrt (show 0 ≤ 2*Z by positivity)
  have hk := floor_log (sqrt_pos_of_pos hx) (by linarith)
  have hj := floor_log (show 0 < √(2*Z) by positivity) (by linarith)
  have hn := floor_log (show 0 < 2*Z by positivity) (by linarith)
  have hk' : |log K - W^3/2| ≤ 2*W :=
    abs_le.mpr ⟨by dsimp [K]; linarith [hk.1], by dsimp [K]; linarith [hk.2]⟩
  refine ⟨by linarith, by linarith [log_le_sub_one_of_pos hz], ?_, ?_, ?_,
    by linarith, abs_le.mpr ⟨by linarith [hn.1], by linarith [hn.2]⟩, ?_⟩
  · apply (log_le_log_iff (mul_pos hh hw0) hz).mp
    rw [log_mul hh.ne' hw0.ne']
    linarith [log_le_sub_one_of_pos hw0]
  · dsimp [K]
    linarith [log_le_sub_one_of_pos (sqrt_pos_of_pos hx), Nat.lt_floor_add_one (√X)]
  · rw [Nat.floor_lt (by positivity : (0:ℝ) ≤ 2*Z)]
    push_cast
    have hle : (⌊√(2*Z)⌋₊:ℝ) ≤ J := by exact_mod_cast (le_max_right K ⌊√(2*Z)⌋₊)
    have hlt := Nat.lt_floor_add_one (√(2*Z))
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2*Z by positivity), sqrt_nonneg (2*Z)]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hk'
    · unfold J
      rcases le_total K ⌊√(2*Z)⌋₊ with h|h
      · rw [max_eq_right h]
        exact abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
      · rw [max_eq_left h]
        exact hk'

lemma count_bound {Z W : ℝ} (hz : 0 < Z) (hw : 10 ≤ W) (hlog : W^2 ≤ log (2*Z))
    (hp : (Nat.primeCounting ⌊2*Z⌋₊ : ℝ) ≤ (log 4 + 1) * (2*Z) / log (2*Z)) :
    (Nat.primeCounting ⌊2*Z⌋₊ : ℝ) ≤ 12*Z/W^2 := by
  have hw0 : 0 < W := by linarith
  have hl : 0 < log (2*Z) := lt_of_lt_of_le (by positivity) hlog
  apply hp.trans
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 12*Z)
    (by positivity) hlog)
  apply div_le_div_of_nonneg_right _ hl.le
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

lemma good_one (q K : ℕ) : (good q K 1 : ℂ) = 1 := by
  have h : 1 ∈ Nat.smoothNumbers (K+1) := by
    rw [Nat.mem_smoothNumbers']
    intro p hp hd
    exact False.elim (hp.not_dvd_one hd)
  simp [good, h, mask]

lemma good_norm (q K n : ℕ) : ‖(good q K n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (good01 q K n).1]
  exact (good01 q K n).2

lemma good_mul (q K a b : ℕ) :
    (good q K (a*b) : ℂ) = (good q K a : ℂ) * (good q K b : ℂ) := by
  have hm : a*b ∈ Nat.smoothNumbers (K+1) ↔
      a ∈ Nat.smoothNumbers (K+1) ∧ b ∈ Nat.smoothNumbers (K+1) := by
    refine ⟨fun h => ?_, fun h => Nat.mul_mem_smoothNumbers h.1 h.2⟩
    rw [Nat.mem_smoothNumbers'] at h
    exact ⟨Nat.mem_smoothNumbers'.mpr (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b)),
      Nat.mem_smoothNumbers'.mpr (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a))⟩
  classical
  by_cases ha : a ∈ Nat.smoothNumbers (K+1) <;>
    by_cases hb : b ∈ Nat.smoothNumbers (K+1) <;>
    simp [good, hm, ha, hb, mask, Nat.coprime_mul_iff_left]
  split <;> split <;> split <;> simp_all

end Principal
open Principal

theorem Conjectures.Erdos.SmoothTriplesPhaseMaskedCenteredSmoothShortSums.Fourier.PrincipalSmoothShortMeanPositivePart : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∀ Z H : ℝ, 0 < Z → |Real.log (Z/X)| ≤ (Real.log X) ^ (1/3 : ℝ) →
    100 ≤ H → Real.log H ≤ (Real.log X) ^ (1/1000 : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.log H →
    let s : ℝ := 1 - Real.log 2
    let f : ℕ → ℝ := fun n =>
      if n ∈ Nat.smoothNumbers (⌊Real.sqrt X⌋₊ + 1) then 1 else 0
    let a : ℕ → ℝ := fun n => if Nat.Coprime n q then f n - s else 0
    (∫ t in Z..2*Z, |∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t+H⌋₊, a n|) ≤
      C * Z * H * (Real.log H) ^ (-4/5 : ℝ)) := by
  have varBound := Conjectures.Erdos.EpsMrtL2ShortVariance
  have mertens := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  classical
  obtain ⟨B,hB,hv⟩ := varBound
  obtain ⟨M,γ,C,hC,_,hmert⟩ := mertens
  have hm : ∀ n : ℕ, 3 ≤ n →
      |(∑ p ∈ n.primesLE, 1 / (p:ℝ)) - (log (log n) + M)| ≤ C / log n := by
    intro n hn
    have he : (@Finset.filter ℕ Nat.Prime (fun _ => Classical.propDecidable _) (Icc 2 n)) = n.primesLE := by
      ext p
      simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
    rw [← he]
    exact (hmert n hn).2.1
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hwlim : Tendsto (fun X : ℝ => (log X)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_log_atTop
  refine ⟨2*(B*26) + (8*C+84) + 22, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    hwlim.eventually (eventually_ge_atTop 10), hwlim.eventually (eventually_ge_atTop Y)]
      with X hx hl hw hy
  intro Z H hz hlog hh ht q hq hqt
  let W := (log X)^(1/3:ℝ)
  let K := ⌊√X⌋₊
  let J := max K ⌊√(2*Z)⌋₊
  let R := (log H)^(-4/5:ℝ)
  change 10 ≤ W at hw
  change Y ≤ W at hy
  change 1 ≤ log X at hl
  have hw0 : 0 < W := by linarith only [hw]
  have hw3 : W^3 = log X := by
    unfold W
    rw [← rpow_mul_natCast (by linarith : 0 ≤ log X),
      show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num, rpow_one]
  have htw : log H ≤ W := ht.trans (rpow_le_rpow_of_exponent_le hl (by norm_num))
  have hh0 : 0 < H := by linarith only [hh]
  obtain ⟨hlz,hwz,hhw,hkw,hj,hl2z,hn,hi⟩ := geometry hx hz hw hw3 hlog hh0 htw
  obtain ⟨hr,hrw,htr,hrate⟩ := rate hh hl ht hlz
  have hhz : H ≤ Z*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hrw hz.le)
    rw [← mul_div_assoc, mul_one]
    exact (le_div_iff₀ hw0).mpr hhw
  have hhz' : H ≤ Z := by nlinarith only [hw,hh0,hhw]
  have hqk : q ≤ K := by exact_mod_cast ((hqt.trans htw).trans hkw)
  have hp := count_bound hz hw hl2z (hY (2*Z) (by nlinarith only [hy,hw,hwz]))
  have hlong := good_est hz hw hq hqk (hqt.trans htw) hwz (le_max_left K ⌊√(2*Z)⌋₊)
    hj hp (C := C) (fun i h => mass_est hC hw hm (hi i h) hn)
  have hlong' : |win (good q K) Z (2*Z) - (1-log 2)*dens q*Z| ≤ (8*C+84)*Z*R := by
    apply hlong.trans
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hrw (by positivity)
  obtain ⟨t,_,hv'⟩ := hv Z H (by linarith only [hh]) hhz' (fun n => (good q K n : ℂ))
    (good_one q K) (fun n _ => good_norm q K n) (fun a b _ _ _ => good_mul q K a b)
  have hv'' : (∫ x in Z..2*Z, err (good q K) Z H t x ^ 2) ≤ (B*26)*Z*R^2 := by
    simp only [err, closed, approxMean, twist, wave, Complex.ofReal_sum]
    apply hv'.trans
    exact (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ B*Z)).trans
      (le_of_eq (by unfold R; ring))
  have bound := transfer (good01 q K) hq hz (by linarith only [hh] : 1 ≤ H) hr
    (hqt.trans htr) hhz hlong' hv''
  intro s f a
  have ha (n : ℕ) : a n = good q K n - (1-log 2)*mask q n := by
    dsimp only [a,f,s,good,mask,K]
    split_ifs <;> ring
  simp_rw [ha, sum_sub_distrib, ← mul_sum]
  exact bound
