import Mathlib
import Main
import Conjectures.Goldbach.DigitSetIntrinsicSquareRoot
import Conjectures.Goldbach.DynShiftSieve

/-!
Karalis-Cleveland Prop. 3AC (multiples of V, one small prime in a short interval).
Route: (1) for n a multiple of V the deviation equals a sum of gW t * w (n -+ t), gW = (w - c0) on
t coprime to V; (2) a Fourier Cauchy-Schwarz over residue classes mod V bounds the square sum by
corr_g(0) corr_f(0) + 2 sum_k corr_g(V k) corr_f(V k); (3) the diagonal is Chebyshev;
(4) the off-diagonal is Cauchy-Schwarz between the Selberg pair sieve (corr_f(d) << L S(d)) and the
class energy sum_k corr_g(V k)^2 << c0 H^3 / (phi(V) Z^2), proved by the circle method under GRH.
-/

-- @@ defs
namespace KcMC

open Finset

noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- product of the primes up to z (as in the statement). -/
noncomputable def Vz (z : ℝ) : ℕ := ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p

/-- product of the primes up to Z; `Vz z = Vn (Nat.floor z)` by rfl. -/
def Vn (Z : ℕ) : ℕ := ∏ p ∈ (Finset.range (Z + 1)).filter (fun p : ℕ => Nat.Prime p), p

noncomputable def c0 (V : ℕ) : ℝ := (V : ℝ) / (Nat.totient V : ℝ)

/-- the centred weight on the integer interval [a,b], supported on t coprime to V. -/
noncomputable def gW (V a b : ℕ) (t : ℕ) : ℝ :=
  if a ≤ t ∧ t ≤ b ∧ Nat.Coprime t V then w t - c0 V else 0

/-- one-sided autocorrelation of u on the finite set M. -/
noncomputable def corrF (u : ℕ → ℝ) (M : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ m ∈ M, if m + d ∈ M then u m * u (m + d) else 0

noncomputable def corrG (V a b d : ℕ) : ℝ := corrF (gW V a b) (Finset.Icc a b) d

/-- twin singular series without the factor 2 C2. -/
noncomputable def Ssing (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- e(x) = exp(2 pi i x), the same as GoldbachMajorArc.phase. -/
noncomputable def ephase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def Gs (V a b : ℕ) (γ : ℝ) : ℂ :=
  ∑ t ∈ Finset.Icc a b, ((gW V a b t : ℝ) : ℂ) * ephase ((t : ℝ) * γ)

/-- class square function: sum over residues r mod V of |sum_{t = r (V)} gW t e(t α)|^2. -/
noncomputable def Qs (V a b : ℕ) (α : ℝ) : ℝ :=
  (1 / (V : ℝ)) * ∑ j ∈ Finset.range V, ‖Gs V a b (α + (j : ℝ) / (V : ℝ))‖ ^ 2

noncomputable def NSet (N : ℝ) (V : ℕ) : Finset ℕ :=
  (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => V ∣ n)

noncomputable def TSet (h lo hi : ℝ) (lc rc : Bool) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
    (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))

noncomputable def Rhs (N h z : ℝ) (V : ℕ) : ℝ :=
  (N / (V : ℝ)) * h ^ 2 * ((V : ℝ) / (Nat.totient V : ℝ)) ^ 2 *
    ((Nat.totient V : ℝ) * Real.log N * Real.log h / h + 1 / z)

end KcMC

-- @@ reduce
namespace KcMC
open Finset

theorem reduce_Vpos (Z : ℕ) : 0 < Vn Z :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.mp hp).2.pos)

theorem reduce_term (N h : ℝ) (Z a b n t : ℕ) (h16 : 16 ≤ h) (hN : h ≤ N / 2)
    (hV : (Vn Z : ℝ) ≤ Real.log h) (hb : b ≤ Nat.floor h) (hn : n ∈ NSet N (Vn Z))
    (ht : t ∈ Finset.Icc a b) (m : ℕ) (hm : m = n - t ∨ m = n + t) :
    w t * w m - c0 (Vn Z) * w m = gW (Vn Z) a b t * w m := by
  have hta := (Finset.mem_Icc.mp ht).1
  have htb := (Finset.mem_Icc.mp ht).2
  unfold gW
  split_ifs with hh
  · ring
  · have hc : ¬ Nat.Coprime t (Vn Z) := fun hc => hh ⟨hta, htb, hc⟩
    have hwm : w m = 0 := by
      unfold w
      split_ifs with hpm
      swap
      · rfl
      exfalso
      have hg : Nat.gcd t (Vn Z) ≠ 1 := hc
      have hpp := Nat.minFac_prime hg
      set p := Nat.minFac (Nat.gcd t (Vn Z)) with hpdef
      have hpg : p ∣ Nat.gcd t (Vn Z) := Nat.minFac_dvd _
      have hpt : p ∣ t := hpg.trans (Nat.gcd_dvd_left _ _)
      have hpV : p ∣ Vn Z := hpg.trans (Nat.gcd_dvd_right _ _)
      obtain ⟨hnI, hVn⟩ := Finset.mem_filter.mp hn
      have hn1 : Nat.floor N + 1 ≤ n := (Finset.mem_Icc.mp hnI).1
      have hpn : p ∣ n := hpV.trans hVn
      have hpleV : p ≤ Vn Z := Nat.le_of_dvd (reduce_Vpos Z) hpV
      have hh0 : 0 < h := by linarith
      have hlog : Real.log h < h := by
        have := Real.log_le_sub_one_of_pos hh0
        linarith
      have hNlt : N < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one N
        have h2 : ((Nat.floor N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        push_cast at h2
        linarith
      have htle : (t : ℝ) ≤ h := by
        have h1 : (t : ℝ) ≤ (Nat.floor h : ℝ) := by exact_mod_cast htb.trans hb
        have h2 := Nat.floor_le hh0.le
        linarith
      have hpr : (p : ℝ) ≤ (Vn Z : ℝ) := by exact_mod_cast hpleV
      have hmlt : p < m := by
        rcases hm with hm | hm
        · have htn : (t : ℝ) ≤ (n : ℝ) := by linarith
          have htn' : t ≤ n := by exact_mod_cast htn
          have : (p : ℝ) < (m : ℝ) := by
            rw [hm, Nat.cast_sub htn']
            linarith
          exact_mod_cast this
        · have : (p : ℝ) < (m : ℝ) := by
            rw [hm]; push_cast
            have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
            linarith
          exact_mod_cast this
      have hpm' : p ∣ m := by
        rcases hm with hm | hm
        · rw [hm]; exact Nat.dvd_sub hpn hpt
        · rw [hm]; exact Nat.dvd_add hpn hpt
      rcases hpm.eq_one_or_self_of_dvd p hpm' with h1 | h1
      · exact hpp.one_lt.ne' h1
      · omega
    rw [hwm]; ring

/-- the integers of a real interval inside [1, floor h] form an integer interval Icc a b. -/
theorem interval_form (h lo hi : ℝ) (lc rc : Bool) :
    ∃ a b : ℕ, 1 ≤ a ∧ b ≤ Nat.floor h ∧ TSet h lo hi lc rc = Finset.Icc a b := by
  rcases (TSet h lo hi lc rc).eq_empty_or_nonempty with he | hne
  · refine ⟨Nat.floor h + 1, Nat.floor h, by omega, le_rfl, ?_⟩
    rw [he]; symm; exact Finset.Icc_eq_empty (by omega)
  · have hmin := Finset.min'_mem _ hne
    have hmax := Finset.max'_mem _ hne
    have hlo : ∀ t ∈ TSet h lo hi lc rc, (TSet h lo hi lc rc).min' hne ≤ t :=
      fun t ht => Finset.min'_le _ _ ht
    have hhi : ∀ t ∈ TSet h lo hi lc rc, t ≤ (TSet h lo hi lc rc).max' hne :=
      fun t ht => Finset.le_max' _ _ ht
    generalize (TSet h lo hi lc rc).min' hne = a at hmin hlo
    generalize (TSet h lo hi lc rc).max' hne = b at hmax hhi
    have hmin' := hmin
    have hmax' := hmax
    unfold TSet at hmin' hmax'
    rw [Finset.mem_filter, Finset.mem_Icc] at hmin' hmax'
    refine ⟨a, b, hmin'.1.1, hmax'.1.2, ?_⟩
    ext t
    constructor
    · intro ht
      exact Finset.mem_Icc.mpr ⟨hlo t ht, hhi t ht⟩
    · intro ht
      rw [Finset.mem_Icc] at ht
      have h1 : (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
      have h2 : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast ht.2
      unfold TSet
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · have hl := hmin'.2.1
        cases lc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; linarith
        · simp only [↓reduceIte] at hl ⊢; linarith
      · have hr := hmax'.2.2
        cases rc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢; linarith
        · simp only [↓reduceIte] at hr ⊢; linarith

/-- for n a multiple of V, n - t is not prime when t shares a prime with V (n - t > h > V). -/
theorem reduce_minus (N h : ℝ) (Z a b n : ℕ) (h16 : 16 ≤ h) (hN : h ≤ N / 2) (hZ : 2 ≤ Z)
    (hV : (Vn Z : ℝ) ≤ Real.log h) (ha : 1 ≤ a) (hb : b ≤ Nat.floor h) (hn : n ∈ NSet N (Vn Z)) :
    (∑ t ∈ Finset.Icc a b, w t * w (n - t)) - c0 (Vn Z) * (∑ t ∈ Finset.Icc a b, w (n - t)) =
      ∑ t ∈ Finset.Icc a b, gW (Vn Z) a b t * w (n - t) := by
  have _hZa : 2 ≤ Z ∧ 1 ≤ a := ⟨hZ, ha⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  exact reduce_term N h Z a b n t h16 hN hV hb hn ht (n - t) (by simp)

theorem reduce_plus (N h : ℝ) (Z a b n : ℕ) (h16 : 16 ≤ h) (hN : h ≤ N / 2) (hZ : 2 ≤ Z)
    (hV : (Vn Z : ℝ) ≤ Real.log h) (ha : 1 ≤ a) (hb : b ≤ Nat.floor h) (hn : n ∈ NSet N (Vn Z)) :
    (∑ t ∈ Finset.Icc a b, w t * w (n + t)) - c0 (Vn Z) * (∑ t ∈ Finset.Icc a b, w (n + t)) =
      ∑ t ∈ Finset.Icc a b, gW (Vn Z) a b t * w (n + t) := by
  have _hZa : 2 ≤ Z ∧ 1 ≤ a := ⟨hZ, ha⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  exact reduce_term N h Z a b n t h16 hN hV hb hn ht (n + t) (by simp)

end KcMC

-- @@ fourier
namespace KcMC
open Finset

theorem fourier_ephase_add (x y : ℝ) : ephase (x + y) = ephase x * ephase y := by
  unfold ephase; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem fourier_ephase_conj (x : ℝ) : (starRingEnd ℂ) (ephase x) = ephase (-x) := by
  unfold ephase; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem fourier_ephase_cont (c : ℝ) : Continuous (fun x : ℝ => ephase (c * x)) := by
  unfold ephase; fun_prop

theorem fourier_ephase_int (k : ℤ) :
    ∫ x in (0:ℝ)..1, ephase ((k:ℝ) * x) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [ephase]
  · have hc : (2 * (Real.pi:ℂ) * (k:ℂ)) * Complex.I ≠ 0 := by
      have := Real.pi_pos
      simp [hk, Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (fun x : ℝ => ephase ((k:ℝ) * x)) =
        fun x : ℝ => Complex.exp (((2 * (Real.pi:ℂ) * (k:ℂ)) * Complex.I) * (x:ℂ)) := by
      funext x; unfold ephase; congr 1; push_cast; ring
    rw [h1, integral_exp_mul_complex hc]
    have h2 : Complex.exp ((2 * (Real.pi:ℂ) * (k:ℂ)) * Complex.I * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
    rw [h2]; simp

theorem fourier_int_sum {ι : Type*} (I : Finset ι) (c : ι → ℂ) (e : ι → ℤ) :
    ∫ x in (0:ℝ)..1, ∑ i ∈ I, c i * ephase ((e i : ℝ) * x) =
      ∑ i ∈ I, if e i = 0 then c i else 0 := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, fourier_ephase_int]
    split_ifs <;> simp
  · intro i _
    exact (continuous_const.mul (fourier_ephase_cont _)).intervalIntegrable 0 1

theorem fourier_rou (V : ℕ) (hV : 0 < V) (d : ℤ) :
    ∑ j ∈ Finset.range V, ephase ((d:ℝ) * ((j:ℝ) / (V:ℝ))) = if (V:ℤ) ∣ d then (V:ℂ) else 0 := by
  have hVr : (V:ℝ) ≠ 0 := by positivity
  have hz : ∀ j : ℕ, ephase ((d:ℝ) * ((j:ℝ) / (V:ℝ))) = (ephase ((d:ℝ) / V)) ^ j := by
    intro j; unfold ephase; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hz]
  split_ifs with hd
  · obtain ⟨k, hk⟩ := hd
    have : ephase ((d:ℝ) / V) = 1 := by
      unfold ephase; rw [Complex.exp_eq_one_iff]; refine ⟨k, ?_⟩
      have hVc : (V:ℂ) ≠ 0 := by exact_mod_cast hVr
      rw [hk]; push_cast; rw [mul_div_cancel_left₀ _ hVc]; ring
    rw [this]; simp
  · have hne : ephase ((d:ℝ) / V) ≠ 1 := by
      intro h1; unfold ephase at h1; rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hd; refine ⟨n, ?_⟩
      have h2 : ((2 * Real.pi * ((d:ℝ) / V) : ℝ) : ℂ) = ((2 * Real.pi * n : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero; rw [hn]; push_cast; ring
      have h3 := Complex.ofReal_injective h2
      have h4 : (d:ℝ) / V = n := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h3
      rw [div_eq_iff hVr] at h4
      exact_mod_cast (by rw [h4]; ring : (d:ℝ) = V * n)
    rw [geom_sum_eq hne]
    have : ephase ((d:ℝ) / V) ^ V = 1 := by
      rw [← hz]; unfold ephase; rw [Complex.exp_eq_one_iff]; refine ⟨d, ?_⟩
      have hVc : (V:ℂ) ≠ 0 := by exact_mod_cast hVr
      push_cast; rw [div_self hVc]; ring
    rw [this]; simp

theorem fourier_normsq (g : ℕ → ℝ) (T : Finset ℕ) (y : ℝ) :
    ((‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t:ℝ) * y)‖ : ℝ) : ℂ) ^ 2 =
      ∑ t ∈ T, ∑ t' ∈ T, ((g t * g t' : ℝ) : ℂ) * ephase ((((t:ℤ) - t' : ℤ) : ℝ) * y) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
  rw [map_mul, Complex.conj_ofReal, fourier_ephase_conj]
  have : ephase ((((t:ℤ) - t' : ℤ) : ℝ) * y) = ephase ((t:ℝ) * y) * ephase (-((t':ℝ) * y)) := by
    rw [← fourier_ephase_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

theorem fourier_Qexp (V : ℕ) (hV : 0 < V) (g : ℕ → ℝ) (T : Finset ℕ) (x : ℝ) :
    (((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ T, ∑ t' ∈ T, ((if (V:ℤ) ∣ ((t:ℤ) - t') then g t * g t' else 0 : ℝ) : ℂ) *
        ephase ((((t:ℤ) - t' : ℤ) : ℝ) * x) := by
  have hVc : (V:ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, fourier_normsq]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  have h1 : ∑ j ∈ Finset.range V, ((g t * g t' : ℝ) : ℂ) *
      ephase ((((t:ℤ) - t' : ℤ) : ℝ) * (x + (j:ℝ) / (V:ℝ))) =
      ((g t * g t' : ℝ) : ℂ) * ephase ((((t:ℤ) - t' : ℤ) : ℝ) * x) *
        ∑ j ∈ Finset.range V, ephase ((((t:ℤ) - t' : ℤ) : ℝ) * ((j:ℝ) / (V:ℝ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_add, fourier_ephase_add]; ring
  rw [h1, fourier_rou V hV]
  push_cast
  split_ifs
  · field_simp; push_cast; ring
  · simp

theorem fourier_corr_eq (u : ℕ → ℝ) (M : Finset ℕ) (d : ℕ) :
    corrF u M d = ∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = d then u m * u m' else 0) := by
  unfold corrF
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have : ∀ m' : ℕ, ((m':ℤ) - m = d) ↔ m' = m + d := fun m' => by omega
  simp_rw [this]
  rw [Finset.sum_ite_eq']

theorem fourier_corr_symm (u : ℕ → ℝ) (M : Finset ℕ) (e : ℤ) :
    ∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = -e then u m * u m' else 0) =
      ∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = e then u m * u m' else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))
  have : ((m:ℤ) - m' = -e) ↔ ((m':ℤ) - m = e) := by omega
  simp only [this]; split_ifs <;> ring

theorem fourier_pair (V K : ℕ) (hV : 0 < V) (e : ℤ) (he1 : e ≤ (V:ℤ) * K) (he2 : -((V:ℤ) * K) ≤ e)
    (c : ℤ → ℝ) (hc : ∀ x, c (-x) = c x) (G : ℝ) :
    (if e = 0 then G * c 0 else 0) + ∑ k ∈ Finset.Icc 1 K,
      ((if e = (V:ℤ) * k then G * c ((V:ℤ) * k) else 0) +
        (if e = -((V:ℤ) * k) then G * c ((V:ℤ) * k) else 0)) =
      if (V:ℤ) ∣ e then G * c e else 0 := by
  have hVz : (0:ℤ) < V := by exact_mod_cast hV
  by_cases hd : (V:ℤ) ∣ e
  · rw [ite_eq_left hd]
    obtain ⟨j, rfl⟩ := hd
    rcases lt_trichotomy j 0 with hj | hj | hj
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : (0:ℤ) ≤ -j)
      have hn1 : 1 ≤ n := by omega
      have hnK : n ≤ K := by
        have : (V:ℤ) * n ≤ (V:ℤ) * K := by rw [← hn]; linarith
        exact_mod_cast le_of_mul_le_mul_left this hVz
      have hj' : j = -(n:ℤ) := by omega
      rw [ite_eq_right (by rw [hj']; intro h; nlinarith), zero_add]
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨hn1, hnK⟩)]
      · rw [ite_eq_right (by rw [hj']; nlinarith), ite_eq_left (by rw [hj']; ring), zero_add, hj',
          show (V:ℤ) * -(n:ℤ) = -((V:ℤ) * n) by ring, hc]
      · intro k hk hkn
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [ite_eq_right (by rw [hj']; nlinarith), ite_eq_right]
        · ring
        · rw [hj']; intro h
          have : (V:ℤ) * n = (V:ℤ) * k := by linarith
          exact hkn (by exact_mod_cast (mul_left_cancel₀ hVz.ne' this).symm)
    · subst hj
      rw [ite_eq_left (by ring), mul_zero, Finset.sum_eq_zero]
      · ring
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      rw [ite_eq_right, ite_eq_right]
      · ring
      · intro h; nlinarith
      · intro h; nlinarith
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hj.le
      have hn1 : 1 ≤ n := by omega
      have hnK : n ≤ K := by
        have : (V:ℤ) * n ≤ (V:ℤ) * K := by rw [← hn]; linarith
        exact_mod_cast le_of_mul_le_mul_left this hVz
      subst hn
      rw [ite_eq_right (by positivity), zero_add]
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_Icc.mpr ⟨hn1, hnK⟩)]
      · rw [ite_eq_left rfl, ite_eq_right (by nlinarith), add_zero]
      · intro k hk hkn
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [ite_eq_right, ite_eq_right (by nlinarith)]
        · ring
        · intro h
          exact hkn (by exact_mod_cast (mul_left_cancel₀ hVz.ne' h).symm)
  · rw [ite_eq_right hd, ite_eq_right (by rintro rfl; exact hd (dvd_zero _)), zero_add]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [ite_eq_right (by rintro rfl; exact hd (dvd_mul_right _ _)),
      ite_eq_right (by rintro rfl; exact hd (dvd_neg.mpr (dvd_mul_right _ _)))]
    ring

theorem fourier_core (V K : ℕ) (hV : 0 < V) (g f : ℕ → ℝ) (T M : Finset ℕ)
    (hK : ∀ t ∈ T, t ≤ V * K) :
    ∑ t ∈ T, ∑ t' ∈ T, ∑ m ∈ M, ∑ m' ∈ M,
      (if ((t:ℤ) - t') + ((m:ℤ) - m') = 0 then
        (if (V:ℤ) ∣ ((t:ℤ) - t') then g t * g t' else 0) *
          (if (V:ℤ) ∣ ((m:ℤ) - m') then f m * f m' else 0) else 0) =
      corrF g T 0 * corrF f M 0 + 2 * ∑ k ∈ Finset.Icc 1 K, corrF g T (V * k) * corrF f M (V * k) := by
  have hA : ∀ t t' : ℕ, ∑ m ∈ M, ∑ m' ∈ M,
      (if ((t:ℤ) - t') + ((m:ℤ) - m') = 0 then
        (if (V:ℤ) ∣ ((t:ℤ) - t') then g t * g t' else 0) *
          (if (V:ℤ) ∣ ((m:ℤ) - m') then f m * f m' else 0) else 0) =
      if (V:ℤ) ∣ ((t:ℤ) - t') then g t * g t' *
        (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = (t:ℤ) - t' then f m * f m' else 0)) else 0 := by
    intro t t'
    by_cases hd : (V:ℤ) ∣ ((t:ℤ) - t')
    · simp only [ite_eq_left hd]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m' _ => ?_)
      by_cases h1 : (m':ℤ) - m = (t:ℤ) - t'
      · have h2 : ((t:ℤ) - t') + ((m:ℤ) - m') = 0 := by omega
        have h3 : (V:ℤ) ∣ ((m:ℤ) - m') := by
          have : (m:ℤ) - m' = -((t:ℤ) - t') := by omega
          rw [this]; exact dvd_neg.mpr hd
        rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left h1]
      · have h2 : ¬ ((t:ℤ) - t') + ((m:ℤ) - m') = 0 := by omega
        rw [ite_eq_right h2, ite_eq_right h1, mul_zero]
    · simp only [ite_eq_right hd, zero_mul, ite_self, Finset.sum_const_zero]
  have hCs : ∀ x : ℤ, (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = -x then f m * f m' else 0)) =
      ∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = x then f m * f m' else 0) :=
    fun x => fourier_corr_symm f M x
  have hB : ∀ t ∈ T, ∀ t' ∈ T,
      (if (V:ℤ) ∣ ((t:ℤ) - t') then g t * g t' *
        (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = (t:ℤ) - t' then f m * f m' else 0)) else 0) =
      (if (t:ℤ) - t' = 0 then g t * g t' *
        (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = 0 then f m * f m' else 0)) else 0) +
      ∑ k ∈ Finset.Icc 1 K,
        ((if (t:ℤ) - t' = (V:ℤ) * k then g t * g t' *
          (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = (V:ℤ) * k then f m * f m' else 0)) else 0) +
        (if (t:ℤ) - t' = -((V:ℤ) * k) then g t * g t' *
          (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = (V:ℤ) * k then f m * f m' else 0)) else 0)) := by
    intro t ht t' ht'
    have h1' : (t:ℤ) ≤ (V:ℤ) * K := by exact_mod_cast hK t ht
    have h2' : (t':ℤ) ≤ (V:ℤ) * K := by exact_mod_cast hK t' ht'
    rw [fourier_pair V K hV ((t:ℤ) - t') (by omega) (by omega)
      (fun e => ∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = e then f m * f m' else 0)) hCs (g t * g t')]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => hA t t'))]
  rw [Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun t' ht' => hB t ht t' ht'))]
  rw [Finset.sum_congr rfl (fun t _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
  congr 1
  · rw [fourier_corr_eq g T 0, fourier_corr_eq f M 0, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    push_cast
    split_ifs <;> first | (exfalso; omega) | ring
  · rw [Finset.sum_congr rfl (fun t _ => Finset.sum_comm)]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [fourier_corr_eq g T (V * k), fourier_corr_eq f M (V * k)]
    push_cast
    have hsym : (∑ t ∈ T, ∑ t' ∈ T, (if (t':ℤ) - t = -((V:ℤ) * k) then g t * g t' else 0)) =
        ∑ t ∈ T, ∑ t' ∈ T, (if (t':ℤ) - t = (V:ℤ) * k then g t * g t' else 0) :=
      fourier_corr_symm g T _
    rw [show (2:ℝ) * ((∑ t ∈ T, ∑ t' ∈ T, (if (t':ℤ) - t = (V:ℤ) * k then g t * g t' else 0)) *
        (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = (V:ℤ) * k then f m * f m' else 0))) =
      ((∑ t ∈ T, ∑ t' ∈ T, (if (t':ℤ) - t = (V:ℤ) * k then g t * g t' else 0)) +
        (∑ t ∈ T, ∑ t' ∈ T, (if (t':ℤ) - t = -((V:ℤ) * k) then g t * g t' else 0))) *
        (∑ m ∈ M, ∑ m' ∈ M, (if (m':ℤ) - m = (V:ℤ) * k then f m * f m' else 0)) by
      rw [hsym]; ring]
    rw [add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    split_ifs <;> first | (exfalso; omega) | ring

theorem fourier_cont1 {ι : Type*} (I : Finset ι) (c : ι → ℂ) (a b : ι → ℝ) :
    Continuous (fun x : ℝ => ∑ i ∈ I, c i * ephase (a i * (x + b i))) := by
  unfold ephase; fun_prop

theorem fourier_int_sum2 {ι κ : Type*} (I : Finset ι) (J : Finset κ) (c : ι → κ → ℂ)
    (e : ι → κ → ℤ) :
    ∫ x in (0:ℝ)..1, ∑ i ∈ I, ∑ j ∈ J, c i j * ephase ((e i j : ℝ) * x) =
      ∑ i ∈ I, ∑ j ∈ J, if e i j = 0 then c i j else 0 := by
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i _ => fourier_int_sum J (c i) (e i))
  · intro i _
    have := fourier_cont1 J (c i) (fun j => (e i j : ℝ)) (fun _ => 0)
    simp only [add_zero] at this
    exact this.intervalIntegrable 0 1

theorem fourier_normsqZ {ι : Type*} (I : Finset ι) (c : ι → ℝ) (e : ι → ℤ) (y : ℝ) :
    ((‖∑ i ∈ I, ((c i : ℝ) : ℂ) * ephase ((e i : ℝ) * y)‖ : ℝ) : ℂ) ^ 2 =
      ∑ i ∈ I, ∑ j ∈ I, ((c i * c j : ℝ) : ℂ) * ephase (((e i - e j : ℤ) : ℝ) * y) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [map_mul, Complex.conj_ofReal, fourier_ephase_conj]
  have : ephase (((e i - e j : ℤ) : ℝ) * y) = ephase ((e i : ℝ) * y) * ephase (-((e j : ℝ) * y)) := by
    rw [← fourier_ephase_add]; congr 1; push_cast; ring
  rw [this]; push_cast; ring

theorem fourier_norm_sigma (g : ℕ → ℝ) (T : Finset ℕ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (y : ℝ) :
    ‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase (((σ * t : ℤ) : ℝ) * y)‖ =
      ‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t : ℝ) * y)‖ := by
  rcases hσ with rfl | rfl
  · simp
  · have hc : (starRingEnd ℂ) (∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t : ℝ) * y)) =
        ∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((((-1:ℤ) * t : ℤ) : ℝ) * y) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [map_mul, Complex.conj_ofReal, fourier_ephase_conj]
      push_cast; ring_nf
    rw [← hc, Complex.norm_conj]

theorem fourier_cs (V : ℕ) (hV : 0 < V) (A B : ℕ → ℂ) :
    ‖(1 / (V:ℂ)) * ∑ j ∈ Finset.range V, A j * B j‖ ^ 2 ≤
      ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V, ‖A j‖ ^ 2) *
        ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V, ‖B j‖ ^ 2) := by
  have hVr : (0:ℝ) < V := by exact_mod_cast hV
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖∑ j ∈ Finset.range V, A j * B j‖ ≤ ∑ j ∈ Finset.range V, ‖A j‖ * ‖B j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun j _ => norm_mul _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range V) (fun j => ‖A j‖) (fun j => ‖B j‖)
  have h0 : 0 ≤ ‖∑ j ∈ Finset.range V, A j * B j‖ := norm_nonneg _
  have h3 : ‖∑ j ∈ Finset.range V, A j * B j‖ ^ 2 ≤
      (∑ j ∈ Finset.range V, ‖A j‖ ^ 2) * ∑ j ∈ Finset.range V, ‖B j‖ ^ 2 :=
    (pow_le_pow_left₀ h0 h1 2).trans h2
  calc (1 / (V:ℝ) * ‖∑ j ∈ Finset.range V, A j * B j‖) ^ 2
      = (1 / (V:ℝ)) ^ 2 * ‖∑ j ∈ Finset.range V, A j * B j‖ ^ 2 := by ring
    _ ≤ (1 / (V:ℝ)) ^ 2 * ((∑ j ∈ Finset.range V, ‖A j‖ ^ 2) * ∑ j ∈ Finset.range V, ‖B j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem fourier_int_sum4 {ι κ : Type*} (I J : Finset ι) (I' J' : Finset κ) (c : ι → ι → κ → κ → ℂ)
    (e : ι → ι → κ → κ → ℤ) :
    ∫ x in (0:ℝ)..1, ∑ a ∈ I, ∑ b ∈ J, ∑ c' ∈ I', ∑ d ∈ J', c a b c' d * ephase ((e a b c' d : ℝ) * x) =
      ∑ a ∈ I, ∑ b ∈ J, ∑ c' ∈ I', ∑ d ∈ J', if e a b c' d = 0 then c a b c' d else 0 := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun b _ => fourier_int_sum2 I' J' (c a b) (e a b))
    · intro b _
      apply Continuous.intervalIntegrable
      unfold ephase; fun_prop
  · intro a _
    apply Continuous.intervalIntegrable
    unfold ephase; fun_prop

theorem fourier_QQ (V K : ℕ) (hV : 0 < V) (g f : ℕ → ℝ) (T M : Finset ℕ)
    (hK : ∀ t ∈ T, t ≤ V * K) :
    ∫ x in (0:ℝ)..1,
      ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2) *
      ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ m ∈ M, ((f m : ℝ) : ℂ) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2) =
      corrF g T 0 * corrF f M 0 + 2 * ∑ k ∈ Finset.Icc 1 K, corrF g T (V * k) * corrF f M (V * k) := by
  rw [← fourier_core V K hV g f T M hK]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h1 : ∀ x : ℝ, ((((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2) *
      ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ m ∈ M, ((f m : ℝ) : ℂ) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2) : ℝ) : ℂ) =
      ∑ t ∈ T, ∑ t' ∈ T, ∑ m ∈ M, ∑ m' ∈ M,
        (((if (V:ℤ) ∣ ((t:ℤ) - t') then g t * g t' else 0) *
          (if (V:ℤ) ∣ ((m:ℤ) - m') then f m * f m' else 0) : ℝ) : ℂ) *
        ephase (((((t:ℤ) - t') + ((m:ℤ) - m') : ℤ) : ℝ) * x) := by
    intro x
    rw [Complex.ofReal_mul, fourier_Qexp V hV g T x, fourier_Qexp V hV f M x]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun t' _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m' _ => ?_)
    have : ephase (((((t:ℤ) - t') + ((m:ℤ) - m') : ℤ) : ℝ) * x) =
        ephase ((((t:ℤ) - t' : ℤ) : ℝ) * x) * ephase ((((m:ℤ) - m' : ℤ) : ℝ) * x) := by
      rw [← fourier_ephase_add]; congr 1; push_cast; ring
    rw [this, Complex.ofReal_mul]; ring
  simp_rw [h1]
  rw [fourier_int_sum4]
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ =>
    Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun m' _ => ?_))))
  split_ifs <;> simp

theorem fourier_gen (V K : ℕ) (hV : 0 < V) (g f : ℕ → ℝ) (T M : Finset ℕ) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hK : ∀ t ∈ T, t ≤ V * K) (U : Finset ℤ) (hU : ∀ n ∈ U, (V:ℤ) ∣ n) :
    ∑ n ∈ U, (∑ t ∈ T, ∑ m ∈ M, (if σ * (t:ℤ) + m = n then g t * f m else 0)) ^ 2 ≤
      corrF g T 0 * corrF f M 0 + 2 * ∑ k ∈ Finset.Icc 1 K, corrF g T (V * k) * corrF f M (V * k) := by
  classical
  have hVc : (V:ℂ) ≠ 0 := by exact_mod_cast hV.ne'
  set Y : ℤ → ℝ := fun n => ∑ t ∈ T, ∑ m ∈ M, (if σ * (t:ℤ) + m = n then g t * f m else 0) with hY
  set U' : Finset ℤ := U ∪ ((T ×ˢ M).image (fun p : ℕ × ℕ => σ * (p.1:ℤ) + p.2)).filter
    (fun n => (V:ℤ) ∣ n) with hU'
  have hmem : ∀ t ∈ T, ∀ m ∈ M, (σ * (t:ℤ) + m ∈ U' ↔ (V:ℤ) ∣ σ * (t:ℤ) + m) := by
    intro t ht m hm; constructor
    · intro h; rcases Finset.mem_union.mp h with h | h
      · exact hU _ h
      · exact (Finset.mem_filter.mp h).2
    · intro h; apply Finset.mem_union_right; apply Finset.mem_filter.mpr; refine ⟨?_, h⟩
      exact Finset.mem_image.mpr ⟨(t, m), Finset.mem_product.mpr ⟨ht, hm⟩, rfl⟩
  have s1 : ∑ n ∈ U, (Y n) ^ 2 ≤ ∑ n ∈ U', (Y n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
  have s2 : ∫ x in (0:ℝ)..1, ‖∑ n ∈ U', ((Y n : ℝ) : ℂ) * ephase ((n:ℝ) * x)‖ ^ 2 =
      ∑ n ∈ U', (Y n) ^ 2 := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal]
    have h1 : ∀ x : ℝ, (((‖∑ n ∈ U', ((Y n : ℝ) : ℂ) * ephase ((n:ℝ) * x)‖ ^ 2 : ℝ)) : ℂ) =
        ∑ n ∈ U', ∑ n' ∈ U', ((Y n * Y n' : ℝ) : ℂ) * ephase (((n - n' : ℤ) : ℝ) * x) := by
      intro x; rw [Complex.ofReal_pow]; exact fourier_normsqZ U' Y (fun n => n) x
    simp_rw [h1]
    rw [fourier_int_sum2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have h2 : ∀ n' : ℤ, (n - n' = 0) ↔ n = n' := fun n' => by omega
    simp_rw [h2]
    rw [Finset.sum_ite_eq, ite_eq_left hn]; push_cast; ring
  -- the pointwise identity
  have hP : ∀ x : ℝ, ∑ n ∈ U', ((Y n : ℝ) : ℂ) * ephase ((n:ℝ) * x) =
      (1 / (V:ℂ)) * ∑ j ∈ Finset.range V,
        (∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase (((σ * t : ℤ) : ℝ) * (x + (j:ℝ) / (V:ℝ)))) *
        (∑ m ∈ M, ((f m : ℝ) : ℂ) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ)))) := by
    intro x
    have eL : ∑ n ∈ U', ((Y n : ℝ) : ℂ) * ephase ((n:ℝ) * x) =
        ∑ t ∈ T, ∑ m ∈ M, ((if (V:ℤ) ∣ σ * (t:ℤ) + m then g t * f m else 0 : ℝ) : ℂ) *
          ephase (((σ * (t:ℤ) + m : ℤ) : ℝ) * x) := by
      simp only [hY, Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      have h3 : ∀ n : ℤ, ((if σ * (t:ℤ) + m = n then g t * f m else 0 : ℝ) : ℂ) * ephase ((n:ℝ) * x) =
          if σ * (t:ℤ) + m = n then ((g t * f m : ℝ) : ℂ) * ephase (((σ * (t:ℤ) + m : ℤ) : ℝ) * x)
          else 0 := by
        intro n; split_ifs with h
        · rw [h]
        · simp
      simp_rw [h3]
      rw [Finset.sum_ite_eq]
      by_cases hd : (V:ℤ) ∣ σ * (t:ℤ) + m
      · rw [ite_eq_left ((hmem t ht m hm).mpr hd), ite_eq_left hd]
      · rw [ite_eq_right (fun h => hd ((hmem t ht m hm).mp h)), ite_eq_right hd]; simp
    rw [eL]; symm
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Finset.mul_sum]
    have h4 : ∑ j ∈ Finset.range V,
        ((g t : ℝ) : ℂ) * ephase (((σ * t : ℤ) : ℝ) * (x + (j:ℝ) / (V:ℝ))) *
          (((f m : ℝ) : ℂ) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ)))) =
        ((g t * f m : ℝ) : ℂ) * ephase (((σ * (t:ℤ) + m : ℤ) : ℝ) * x) *
          ∑ j ∈ Finset.range V, ephase (((σ * (t:ℤ) + m : ℤ) : ℝ) * ((j:ℝ) / (V:ℝ))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
      have : ephase (((σ * (t:ℤ) + m : ℤ) : ℝ) * x) * ephase (((σ * (t:ℤ) + m : ℤ) : ℝ) * ((j:ℝ) / (V:ℝ))) =
          ephase (((σ * t : ℤ) : ℝ) * (x + (j:ℝ) / (V:ℝ))) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ))) := by
        rw [← fourier_ephase_add, ← fourier_ephase_add]; congr 1; push_cast; ring
      rw [mul_assoc _ (ephase _) (ephase _), this]; push_cast; ring
    rw [h4, fourier_rou V hV]
    split_ifs
    · field_simp
    · simp
  have hpt : ∀ x : ℝ, ‖∑ n ∈ U', ((Y n : ℝ) : ℂ) * ephase ((n:ℝ) * x)‖ ^ 2 ≤
      ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase ((t:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2) *
      ((1 / (V:ℝ)) * ∑ j ∈ Finset.range V,
        ‖∑ m ∈ M, ((f m : ℝ) : ℂ) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ)))‖ ^ 2) := by
    intro x
    rw [hP x]
    have := fourier_cs V hV
      (fun j => ∑ t ∈ T, ((g t : ℝ) : ℂ) * ephase (((σ * t : ℤ) : ℝ) * (x + (j:ℝ) / (V:ℝ))))
      (fun j => ∑ m ∈ M, ((f m : ℝ) : ℂ) * ephase ((m:ℝ) * (x + (j:ℝ) / (V:ℝ))))
    simp only [fourier_norm_sigma g T σ hσ] at this
    exact this
  have s3 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (by apply Continuous.intervalIntegrable; unfold ephase; fun_prop)
    (by apply Continuous.intervalIntegrable; unfold ephase; fun_prop)
    (fun x _ => hpt x)
  rw [fourier_QQ V K hV g f T M hK, s2] at s3
  exact s1.trans s3

end KcMC

namespace KcMC
open Finset

/-- Fourier Cauchy-Schwarz over residue classes mod V (valid for arbitrary real g, f). -/
theorem fourier_minus (V K : ℕ) (hV : 0 < V) (g f : ℕ → ℝ) (T M S : Finset ℕ)
    (hS : ∀ n ∈ S, V ∣ n) (hST : ∀ n ∈ S, ∀ t ∈ T, t ≤ n ∧ n - t ∈ M)
    (hK : ∀ t ∈ T, t ≤ V * K) :
    ∑ n ∈ S, (∑ t ∈ T, g t * f (n - t)) ^ 2 ≤
      corrF g T 0 * corrF f M 0 + 2 * ∑ k ∈ Finset.Icc 1 K, corrF g T (V * k) * corrF f M (V * k) := by
  classical
  have h := fourier_gen V K hV g f T M 1 (Or.inl rfl) hK (S.image (fun n : ℕ => (n:ℤ)))
    (fun n hn => by
      obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hn
      exact Int.natCast_dvd_natCast.mpr (hS n0 hn0))
  rw [Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl (fun n hn => ?_)) h
  congr 1
  refine Finset.sum_congr rfl (fun t ht => ?_)
  obtain ⟨htn, hm⟩ := hST n hn t ht
  have h2 : ∀ m : ℕ, ((1:ℤ) * (t:ℤ) + m = (n:ℤ)) ↔ m = n - t := fun m => by omega
  simp_rw [h2]
  rw [Finset.sum_ite_eq', ite_eq_left hm]

theorem fourier_plus (V K : ℕ) (hV : 0 < V) (g f : ℕ → ℝ) (T M S : Finset ℕ)
    (hS : ∀ n ∈ S, V ∣ n) (hST : ∀ n ∈ S, ∀ t ∈ T, n + t ∈ M)
    (hK : ∀ t ∈ T, t ≤ V * K) :
    ∑ n ∈ S, (∑ t ∈ T, g t * f (n + t)) ^ 2 ≤
      corrF g T 0 * corrF f M 0 + 2 * ∑ k ∈ Finset.Icc 1 K, corrF g T (V * k) * corrF f M (V * k) := by
  classical
  have h := fourier_gen V K hV g f T M (-1) (Or.inr rfl) hK (S.image (fun n : ℕ => (n:ℤ)))
    (fun n hn => by
      obtain ⟨n0, hn0, rfl⟩ := Finset.mem_image.mp hn
      exact Int.natCast_dvd_natCast.mpr (hS n0 hn0))
  rw [Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl (fun n hn => ?_)) h
  congr 1
  refine Finset.sum_congr rfl (fun t ht => ?_)
  have hm := hST n hn t ht
  have h2 : ∀ m : ℕ, ((-1:ℤ) * (t:ℤ) + m = (n:ℤ)) ↔ m = n + t := fun m => by omega
  simp_rw [h2]
  rw [Finset.sum_ite_eq', ite_eq_left hm]

/-- Parseval for the class square function (Qs has Fourier coefficients corr(d) 1_{V | d}). -/
theorem parseval_energy (V a b : ℕ) (hV : 0 < V) :
    (corrG V a b 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 b, (corrG V a b (V * k)) ^ 2 =
      ∫ α in (0:ℝ)..1, (Qs V a b α) ^ 2 := by
  have hK : ∀ t ∈ Finset.Icc a b, t ≤ V * b := fun t ht =>
    ((Finset.mem_Icc.mp ht).2).trans (Nat.le_mul_of_pos_left b hV)
  have h := fourier_QQ V b hV (gW V a b) (gW V a b) (Finset.Icc a b) (Finset.Icc a b) hK
  simp only [sq, corrG]
  exact h.symm

theorem parseval_mass (V a b : ℕ) (hV : 0 < V) :
    ∫ α in (0:ℝ)..1, Qs V a b α = corrG V a b 0 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h1 : ∀ x : ℝ, ((Qs V a b x : ℝ) : ℂ) = ∑ t ∈ Finset.Icc a b, ∑ t' ∈ Finset.Icc a b,
      ((if (V:ℤ) ∣ ((t:ℤ) - t') then gW V a b t * gW V a b t' else 0 : ℝ) : ℂ) *
        ephase ((((t:ℤ) - t' : ℤ) : ℝ) * x) :=
    fun x => fourier_Qexp V hV (gW V a b) (Finset.Icc a b) x
  simp_rw [h1]
  rw [fourier_int_sum2, corrG, fourier_corr_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun t' _ => ?_)
  by_cases h0 : (t:ℤ) - t' = 0
  · have h3 : (t':ℤ) - t = ((0:ℕ):ℤ) := by omega
    rw [ite_eq_left h0, ite_eq_left (by rw [h0]; exact dvd_zero _), ite_eq_left h3]
  · have h3 : ¬ (t':ℤ) - t = ((0:ℕ):ℤ) := by omega
    rw [ite_eq_right h0, ite_eq_right h3]; simp

end KcMC

-- @@ diag
namespace KcMC
open Finset

theorem diag_corr0 (u : ℕ → ℝ) (M : Finset ℕ) : corrF u M 0 = ∑ m ∈ M, u m ^ 2 := by
  unfold corrF
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [add_zero]
  simp [hm, sq]

theorem diag_sum_w_le (n : ℕ) : ∑ m ∈ Finset.range (n + 1), w m ≤ Real.log 4 * n := by
  classical
  have e : ∑ m ∈ Finset.range (n + 1), w m = Real.log (primorial n : ℝ) := by
    unfold primorial w
    rw [Nat.cast_prod, Real.log_prod, Finset.sum_filter]
    intro x hx
    exact_mod_cast (Finset.mem_filter.mp hx).2.ne_zero
  rw [e]
  have hp : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hpos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hp
    _ = Real.log 4 * n := by rw [Real.log_pow]; ring

theorem diag_w_nonneg (m : ℕ) : 0 ≤ w m := by
  unfold w
  split_ifs
  · exact Real.log_natCast_nonneg m
  · exact le_rfl

theorem diag_log4 : Real.log 4 < 2 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; norm_num at this ⊢; linarith

theorem diag_count (V k : ℕ) :
    ((Finset.range (V * k)).filter (fun t => Nat.Coprime t V)).card = k * Nat.totient V := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have hU : Finset.range (V * (k + 1)) = Finset.range (V * k) ∪ Finset.Ico (V * k) (V * k + V) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, mul_add, mul_one]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)).symm
    have hD : Disjoint (Finset.range (V * k)) (Finset.Ico (V * k) (V * k + V)) := by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hU, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hD), ih]
    have hI : ((Finset.Ico (V * k) (V * k + V)).filter (fun t => Nat.Coprime t V)).card =
        Nat.totient V := by
      rw [← Nat.filter_coprime_Ico_eq_totient V (V * k)]
      congr 1
      exact Finset.filter_congr (fun x _ => Nat.coprime_comm)
    rw [hI]
    ring

/-- Cauchy-Schwarz: every correlation is at most the diagonal one. -/
theorem corrF_abs_le (u : ℕ → ℝ) (M : Finset ℕ) (d : ℕ) : |corrF u M d| ≤ corrF u M 0 := by
  classical
  rw [diag_corr0]
  set S := ∑ m ∈ M, u m ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun m _ => sq_nonneg _)
  set f : ℕ → ℝ := fun m => if m + d ∈ M then u m else 0 with hf
  set g : ℕ → ℝ := fun m => if m + d ∈ M then u (m + d) else 0 with hg
  have hfg : corrF u M d = ∑ m ∈ M, f m * g m := by
    unfold corrF
    refine Finset.sum_congr rfl (fun m _ => ?_)
    simp only [hf, hg]
    split_ifs <;> simp
  have h1 : ∑ m ∈ M, f m ^ 2 ≤ S := by
    refine Finset.sum_le_sum (fun m _ => ?_)
    simp only [hf]
    split_ifs
    · exact le_rfl
    · simp [sq_nonneg]
  have h2 : ∑ m ∈ M, g m ^ 2 ≤ S := by
    have e1 : ∑ m ∈ M, g m ^ 2 = ∑ m ∈ M.filter (fun m => m + d ∈ M), u (m + d) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [hg]
      split_ifs <;> simp
    have e2 : ∑ m ∈ M.filter (fun m => m + d ∈ M), u (m + d) ^ 2 =
        ∑ n ∈ (M.filter (fun m => m + d ∈ M)).image (fun m => m + d), u n ^ 2 := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      simpa using hxy
    rw [e1, e2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => sq_nonneg _)
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    exact (Finset.mem_filter.mp hm).2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq M f g
  have hsq : (corrF u M d) ^ 2 ≤ S ^ 2 := by
    rw [hfg]
    calc (∑ m ∈ M, f m * g m) ^ 2 ≤ (∑ m ∈ M, f m ^ 2) * ∑ m ∈ M, g m ^ 2 := hcs
      _ ≤ S * S := mul_le_mul h1 h2 (Finset.sum_nonneg (fun m _ => sq_nonneg _)) hS0
      _ = S ^ 2 := (sq S).symm
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hS0] at this

/-- Chebyshev: sum of log^2 p over primes p in (a, a+L]. -/
theorem diagW (a L : ℕ) :
    corrF w (Finset.Ioc a (a + L)) 0 ≤ 2 * ((a : ℝ) + L + 1) * Real.log ((a : ℝ) + L + 1) := by
  classical
  rw [diag_corr0]
  set n := a + L with hn
  have hX : ((a : ℝ) + L + 1) = ((n : ℝ) + 1) := by rw [hn]; push_cast; ring
  rw [hX]
  have hl0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have hpt : ∀ m ∈ Finset.Ioc a n, w m ^ 2 ≤ Real.log ((n : ℝ) + 1) * w m := by
    intro m hm
    have hmn : m ≤ n := (Finset.mem_Ioc.mp hm).2
    have hw : w m ≤ Real.log ((n : ℝ) + 1) := by
      unfold w
      split_ifs with hp
      · have h1 : (0 : ℝ) < m := by exact_mod_cast hp.pos
        have h2 : (m : ℝ) ≤ n + 1 := by
          have : (m : ℝ) ≤ n := by exact_mod_cast hmn
          linarith
        exact Real.log_le_log h1 h2
      · exact hl0
    rw [sq]
    exact mul_le_mul_of_nonneg_right hw (diag_w_nonneg m)
  have hsub : Finset.Ioc a n ⊆ Finset.range (n + 1) := by
    intro m hm
    rw [Finset.mem_range]
    have := (Finset.mem_Ioc.mp hm).2
    omega
  calc ∑ m ∈ Finset.Ioc a n, w m ^ 2 ≤ ∑ m ∈ Finset.Ioc a n, Real.log ((n : ℝ) + 1) * w m :=
        Finset.sum_le_sum hpt
    _ = Real.log ((n : ℝ) + 1) * ∑ m ∈ Finset.Ioc a n, w m := by rw [Finset.mul_sum]
    _ ≤ Real.log ((n : ℝ) + 1) * ∑ m ∈ Finset.range (n + 1), w m := by
        apply mul_le_mul_of_nonneg_left _ hl0
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => diag_w_nonneg m)
    _ ≤ Real.log ((n : ℝ) + 1) * (Real.log 4 * n) :=
        mul_le_mul_of_nonneg_left (diag_sum_w_le n) hl0
    _ ≤ 2 * ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h4 : Real.log 4 * n ≤ 2 * ((n : ℝ) + 1) := by
          have := diag_log4
          nlinarith
        nlinarith

theorem diagG : ∃ C : ℝ, 0 < C ∧ ∀ (V a b H : ℕ), 1 ≤ V → V ≤ H → 3 ≤ H → b ≤ H →
    corrG V a b 0 ≤ C * c0 V * (H : ℝ) * Real.log H := by
  classical
  refine ⟨20, by norm_num, ?_⟩
  intro V a b H hV1 hVH hH3 hbH
  have hphi : 0 < Nat.totient V := Nat.totient_pos.mpr (by omega)
  have hphiR : (0 : ℝ) < Nat.totient V := by exact_mod_cast hphi
  have hphiV : (Nat.totient V : ℝ) ≤ V := by exact_mod_cast Nat.totient_le V
  have hc1 : 1 ≤ c0 V := by
    unfold c0
    rw [le_div_iff₀ hphiR]; linarith
  have hc0 : 0 < c0 V := by linarith
  have hcphi : c0 V * (Nat.totient V : ℝ) = V := by
    unfold c0; field_simp
  have hHR : (3 : ℝ) ≤ H := by exact_mod_cast hH3
  have hlogH : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have hlogH1 : Real.log ((H : ℝ) + 1) ≤ 2 * Real.log H := by
    rw [← Real.log_rpow (by linarith)]
    apply Real.log_le_log (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  -- split the square
  unfold corrG
  rw [diag_corr0]
  have hpt : ∀ t ∈ Finset.Icc a b, gW V a b t ^ 2 ≤
      2 * w t ^ 2 + 2 * c0 V ^ 2 * (if Nat.Coprime t V then (1 : ℝ) else 0) := by
    intro t _
    unfold gW
    have q1 := sq_nonneg (w t)
    have q2 := sq_nonneg (c0 V)
    split_ifs with h2 h3
    · nlinarith [sq_nonneg (w t + c0 V)]
    · exact absurd h2.2.2 h3
    · nlinarith
    · nlinarith
  have hsplit := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsplit
  -- the w part
  have hw : ∑ t ∈ Finset.Icc a b, w t ^ 2 ≤ 2 * ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) := by
    have hW := diagW 0 H
    rw [diag_corr0] at hW
    have e : ((0 : ℕ) : ℝ) + (H : ℝ) + 1 = (H : ℝ) + 1 := by push_cast; ring
    rw [e, zero_add] at hW
    refine le_trans ?_ hW
    have e2 : ∑ t ∈ Finset.Icc a b, w t ^ 2 =
        ∑ t ∈ (Finset.Icc a b).filter (fun t => 0 < t), w t ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      split_ifs with ht
      · rfl
      · have : t = 0 := by omega
        subst this
        simp [w, Nat.not_prime_zero]
    rw [e2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun t _ _ => sq_nonneg _)
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    rw [Finset.mem_Ioc]
    omega
  -- the count part
  have hcnt : ∑ t ∈ Finset.Icc a b, (if Nat.Coprime t V then (1 : ℝ) else 0) ≤
      ((H / V + 1 : ℕ) : ℝ) * Nat.totient V := by
    rw [Finset.sum_boole]
    have hsub : (Finset.Icc a b).filter (fun t => Nat.Coprime t V) ⊆
        (Finset.range (V * (H / V + 1))).filter (fun t => Nat.Coprime t V) := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ht.2⟩
      have := Nat.lt_div_mul_add (a := H) (b := V) (by omega)
      have hm : V * (H / V + 1) = H / V * V + V := by ring
      omega
    have := Finset.card_le_card hsub
    rw [diag_count] at this
    exact_mod_cast this
  have hVk : (V : ℝ) * ((H / V + 1 : ℕ) : ℝ) ≤ 2 * H := by
    have : V * (H / V + 1) ≤ 2 * H := by
      have := Nat.div_mul_le_self H V
      have hm : V * (H / V + 1) = H / V * V + V := by ring
      omega
    exact_mod_cast this
  have hcount : c0 V ^ 2 * ∑ t ∈ Finset.Icc a b, (if Nat.Coprime t V then (1 : ℝ) else 0) ≤
      c0 V * (2 * H) := by
    calc c0 V ^ 2 * ∑ t ∈ Finset.Icc a b, (if Nat.Coprime t V then (1 : ℝ) else 0)
        ≤ c0 V ^ 2 * (((H / V + 1 : ℕ) : ℝ) * Nat.totient V) :=
          mul_le_mul_of_nonneg_left hcnt (sq_nonneg _)
      _ = c0 V * ((V : ℝ) * ((H / V + 1 : ℕ) : ℝ)) := by rw [← hcphi]; ring
      _ ≤ c0 V * (2 * H) := mul_le_mul_of_nonneg_left hVk hc0.le
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hlogH0 : (0 : ℝ) ≤ Real.log ((H : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hwb : 2 * ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) ≤ 8 * c0 V * H * Real.log H := by
    have s1 : 2 * ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) ≤ 2 * (2 * H) * (2 * Real.log H) := by
      apply mul_le_mul _ hlogH1 hlogH0 (by linarith)
      linarith
    have s2 : (0 : ℝ) ≤ H * Real.log H := by nlinarith
    nlinarith
  have hcb : c0 V * (2 * H) ≤ 2 * c0 V * H * Real.log H := by
    have : (0 : ℝ) ≤ c0 V * H := by positivity
    nlinarith
  nlinarith

end KcMC

-- @@ sieve
namespace KcMC
open Finset

theorem sieve_tele (M : ℕ) (hM : 2 ≤ M) :
    ∏ n ∈ Finset.Icc 3 M, (((n:ℝ) - 1) / ((n:ℝ) - 2) * (1 - ((n:ℝ))⁻¹)) = 2 - 2 / (M:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have h2 : (2:ℝ) ≤ M := by exact_mod_cast hM
    push_cast
    rw [show (M:ℝ) + 1 - 2 = M - 1 by ring]
    have h1 : (M:ℝ) - 1 ≠ 0 := by intro h; linarith
    have h3 : (M:ℝ) ≠ 0 := by intro h; linarith
    have h4 : (M:ℝ) + 1 ≠ 0 := by intro h; linarith
    field_simp
    ring

theorem sieve_fac_one_le (n : ℝ) (hn : 3 ≤ n) :
    1 ≤ (n - 1) / (n - 2) * (1 - n⁻¹) := by
  have h1 : 1 - n⁻¹ = (n - 1) / n := by field_simp
  rw [h1, div_mul_div_comm, le_div_iff₀ (by nlinarith)]
  nlinarith

theorem sieve_odd_prod (S : Finset ℕ) (M : ℕ) (hS : ∀ n ∈ S, 3 ≤ n ∧ n ≤ M) :
    ∏ n ∈ S, (((n:ℝ) - 1) / ((n:ℝ) - 2) * (1 - ((n:ℝ))⁻¹)) ≤ 2 := by
  have hsub : S ⊆ Finset.Icc 3 (max M 2) := by
    intro n hn
    have := hS n hn
    exact Finset.mem_Icc.mpr ⟨this.1, this.2.trans (le_max_left _ _)⟩
  calc _ ≤ ∏ n ∈ Finset.Icc 3 (max M 2), (((n:ℝ) - 1) / ((n:ℝ) - 2) * (1 - ((n:ℝ))⁻¹)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le₀ hsub
        · intro n hn
          have : (3:ℝ) ≤ n := by exact_mod_cast (hS n hn).1
          linarith [sieve_fac_one_le n this]
        · intro n hn _
          exact sieve_fac_one_le n (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
    _ = 2 - 2 / ((max M 2 : ℕ) : ℝ) := sieve_tele _ (le_max_right _ _)
    _ ≤ 2 := by
        have : (0:ℝ) ≤ 2 / ((max M 2 : ℕ) : ℝ) := by positivity
        linarith

theorem sieve_Ssing_le_c0 (n : ℕ) (hn : 0 < n) (he : 2 ∣ n) : Ssing n ≤ c0 n := by
  have htot : ((Nat.totient n : ℕ) : ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1 - ((p:ℝ))⁻¹) := by
    have hq := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at hq
    exact hq
  set A := ∏ p ∈ n.primeFactors, (1 - ((p:ℝ))⁻¹) with hA
  have hApos : 0 < A := by
    apply Finset.prod_pos
    intro p hp
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : ((p:ℝ))⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : c0 n = 1 / A := by
    unfold c0; rw [htot]; field_simp
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => 2 < p)
    (f := fun p => (1 - ((p:ℝ))⁻¹))
  have h2set : n.primeFactors.filter (fun p => ¬ 2 < p) = {2} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, _, _⟩, hlt⟩
      have := hp.two_le; omega
    · rintro rfl
      exact ⟨⟨Nat.prime_two, he, hn.ne'⟩, by omega⟩
  rw [h2set, Finset.prod_singleton] at hsplit
  have hodd := sieve_odd_prod (n.primeFactors.filter (fun p => 2 < p)) n (by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    exact ⟨hp2, Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp1)⟩)
  rw [Finset.prod_mul_distrib] at hodd
  rw [hc, le_div_iff₀ hApos]
  unfold Ssing
  rw [← hA] at hsplit
  rw [← hsplit]
  norm_num at hodd ⊢
  nlinarith [hodd]

theorem sieve_fac_ge (p : ℕ) (hp : 2 < p) : 1 ≤ ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
  have : (2:ℝ) < p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

theorem sieve_Ssing_one_le (k : ℕ) : 1 ≤ Ssing k :=
  Finset.one_le_prod₀ (fun p hp => sieve_fac_ge p (Finset.mem_filter.mp hp).2)

theorem sieve_Ssing_mul (m k : ℕ) (hm : m ≠ 0) (hk : k ≠ 0) :
    Ssing (m * k) ≤ Ssing m * Ssing k := by
  unfold Ssing
  rw [Nat.primeFactors_mul hm hk, Finset.filter_union]
  rw [← Finset.prod_union_inter]
  apply le_mul_of_one_le_right
  · exact Finset.prod_nonneg (fun p hp => by
      rcases Finset.mem_union.mp hp with h | h <;> linarith [sieve_fac_ge p (Finset.mem_filter.mp h).2])
  · exact Finset.one_le_prod₀ (fun p hp => sieve_fac_ge p
      (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2)

theorem sieve_sq_fac (p : ℕ) (hp : 2 < p) :
    (((p:ℝ) - 1) / ((p:ℝ) - 2)) ^ 2 ≤ 1 + 9 / (p:ℝ) := by
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have e : 1 + 9 / (p:ℝ) = ((p:ℝ) + 9) / p := by field_simp
  rw [e, div_pow, div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [sq_nonneg ((p:ℝ) - 3)]

theorem sieve_Ssing_sq (k : ℕ) : Ssing k ^ 2 ≤ ∏ p ∈ k.primeFactors, (1 + 9 / (p:ℝ)) := by
  unfold Ssing
  rw [← Finset.prod_pow]
  calc _ ≤ ∏ p ∈ k.primeFactors.filter (fun p => 2 < p), (1 + 9 / (p:ℝ)) :=
        Finset.prod_le_prod₀ (fun p _ => sq_nonneg _)
          (fun p hp => sieve_sq_fac p (Finset.mem_filter.mp hp).2)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
        (fun p _ => by positivity) (fun p _ _ => by
          have : (0:ℝ) ≤ 9 / (p:ℝ) := by positivity
          linarith)

theorem sieve_inv_sq_sum (K : ℕ) :
    ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime, 9 / (p:ℝ) / (p:ℝ) ≤ 9 := by
  have hsub : (Finset.range (K + 1)).filter Nat.Prime ⊆ Finset.Ioo 1 (K + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ioo.mpr ⟨h2.one_lt, Finset.mem_range.mp h1⟩
  have h := sum_Ioo_inv_sq_le (α := ℝ) 1 (K + 1)
  calc _ = 9 * ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime, ((p:ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_div, ← sq, div_eq_mul_inv]
    _ ≤ 9 * ∑ p ∈ Finset.Ioo 1 (K + 1), ((p:ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 9 := by norm_num at h; linarith

theorem sieve_mean (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ∏ p ∈ k.primeFactors, (1 + 9 / (p:ℝ)) ≤ Real.exp 9 * K := by
  classical
  set P := (Finset.range (K + 1)).filter Nat.Prime with hP
  set F : Finset ℕ → ℝ := fun t => ∏ p ∈ t, 9 / (p:ℝ) with hF
  have hFnn : ∀ t, 0 ≤ F t := fun t => Finset.prod_nonneg (fun p _ => by positivity)
  have hpf : ∀ k ∈ Finset.Icc 1 K, k.primeFactors ⊆ P := by
    intro k hk p hp
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hk2)),
      Nat.prime_of_mem_primeFactors hp⟩
  have hexp : ∀ k ∈ Finset.Icc 1 K, ∏ p ∈ k.primeFactors, (1 + 9 / (p:ℝ)) =
      ∑ t ∈ P.powerset, if t ⊆ k.primeFactors then F t else 0 := by
    intro k hk
    rw [Finset.prod_one_add, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨h.trans (hpf k hk), h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hcount : ∀ t ∈ P.powerset, ∑ k ∈ Finset.Icc 1 K, (if t ⊆ k.primeFactors then F t else 0) ≤
      (K:ℝ) * ∏ p ∈ t, (9 / (p:ℝ) / (p:ℝ)) := by
    intro t ht
    have htP : ∀ p ∈ t, p.Prime := fun p hp =>
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp ht) hp)).2
    set m := ∏ p ∈ t, p with hm
    have hmpos : 0 < m := Finset.prod_pos (fun p hp => (htP p hp).pos)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 K).filter (fun k => t ⊆ k.primeFactors)).card ≤ K / m := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      apply Finset.card_le_card
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk
      have hkI := Finset.mem_Icc.mp hk1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hkI.2⟩, ?_⟩
      exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hk2).trans (Nat.prod_primeFactors_dvd k)
    have hcr : (((Finset.Icc 1 K).filter (fun k => t ⊆ k.primeFactors)).card : ℝ) ≤ (K:ℝ) / (m:ℝ) :=
      (Nat.cast_le.mpr hcard).trans Nat.cast_div_le
    have hmr : (0:ℝ) < m := by exact_mod_cast hmpos
    have hprod : ∏ p ∈ t, (9 / (p:ℝ) / (p:ℝ)) = F t / (m:ℝ) := by
      rw [hm, Nat.cast_prod, ← Finset.prod_div_distrib]
    rw [hprod]
    calc _ ≤ ((K:ℝ) / (m:ℝ)) * F t := mul_le_mul_of_nonneg_right hcr (hFnn t)
      _ = _ := by ring
  calc _ ≤ ∑ t ∈ P.powerset, (K:ℝ) * ∏ p ∈ t, (9 / (p:ℝ) / (p:ℝ)) := Finset.sum_le_sum hcount
    _ = (K:ℝ) * ∏ p ∈ P, (1 + 9 / (p:ℝ) / (p:ℝ)) := by rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ (K:ℝ) * Real.exp 9 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc _ ≤ ∏ p ∈ P, Real.exp (9 / (p:ℝ) / (p:ℝ)) :=
              Finset.prod_le_prod₀ (fun p _ => by positivity)
                (fun p _ => by linarith [Real.add_one_le_exp (9 / (p:ℝ) / (p:ℝ))])
          _ = Real.exp (∑ p ∈ P, 9 / (p:ℝ) / (p:ℝ)) := (Real.exp_sum _ _).symm
          _ ≤ _ := Real.exp_le_exp.mpr (sieve_inv_sq_sum K)
    _ = _ := by ring

theorem sieve_sing_main : ∃ C : ℝ, 0 < C ∧ ∀ Z K : ℕ, 2 ≤ Z →
    ∑ k ∈ Finset.Icc 1 K, (Ssing (Vn Z * k)) ^ 2 ≤ C * (c0 (Vn Z)) ^ 2 * (K : ℝ) := by
  refine ⟨Real.exp 9, Real.exp_pos _, ?_⟩
  intro Z K hZ
  have hV0 : 0 < Vn Z := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  have hV2 : 2 ∣ Vn Z := Finset.dvd_prod_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
  have hSV := sieve_Ssing_le_c0 (Vn Z) hV0 hV2
  have hSV1 := sieve_Ssing_one_le (Vn Z)
  calc _ ≤ ∑ k ∈ Finset.Icc 1 K, (c0 (Vn Z)) ^ 2 * ∏ p ∈ k.primeFactors, (1 + 9 / (p:ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        have h1 := sieve_Ssing_mul (Vn Z) k hV0.ne' hk0
        have hk1 := sieve_Ssing_one_le k
        have h2 := sieve_Ssing_sq k
        calc _ ≤ (Ssing (Vn Z) * Ssing k) ^ 2 :=
              pow_le_pow_left₀ (by linarith [sieve_Ssing_one_le (Vn Z * k)]) h1 2
          _ = Ssing (Vn Z) ^ 2 * Ssing k ^ 2 := by ring
          _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by linarith) hSV 2) h2 (sq_nonneg _)
              (sq_nonneg _)
    _ = (c0 (Vn Z)) ^ 2 * ∑ k ∈ Finset.Icc 1 K, ∏ p ∈ k.primeFactors, (1 + 9 / (p:ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ (c0 (Vn Z)) ^ 2 * (Real.exp 9 * K) := mul_le_mul_of_nonneg_left (sieve_mean K) (sq_nonneg _)
    _ = _ := by ring

theorem sieve_corr_le (a L d : ℕ) (haL : a ≤ L) :
    corrF w (Finset.Ioc a (a + L)) d ≤ Real.log (3 * (L:ℝ)) ^ 2 *
      (((Finset.Ioc a (a + L)).filter (fun m => m.Prime ∧ (m + d).Prime)).card : ℝ) := by
  classical
  unfold corrF
  set M := Finset.Ioc a (a + L)
  rw [← Finset.sum_filter_add_sum_filter_not M (fun m => m.Prime ∧ (m + d).Prime)]
  have h0 : ∑ m ∈ M.filter (fun m => ¬ (m.Prime ∧ (m + d).Prime)),
      (if m + d ∈ M then w m * w (m + d) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hn := (Finset.mem_filter.mp hm).2
    split_ifs
    · by_cases hp : m.Prime
      · have : ¬ (m + d).Prime := fun h => hn ⟨hp, h⟩
        simp [w, this]
      · simp [w, hp]
    · rfl
  rw [h0, add_zero, mul_comm]
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro m hm
  obtain ⟨hmM, hp, hq⟩ := Finset.mem_filter.mp hm
  have hmI := Finset.mem_Ioc.mp hmM
  split_ifs with hin
  · have hinI := Finset.mem_Ioc.mp hin
    have hL : (m + d : ℝ) ≤ 3 * (L:ℝ) := by
      have : m + d ≤ 3 * L := by omega
      exact_mod_cast this
    have hm3 : (m : ℝ) ≤ 3 * (L:ℝ) := by
      have : m ≤ 3 * L := by omega
      exact_mod_cast this
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hp.one_le
    have hq1 : (1:ℝ) ≤ ((m + d : ℕ) : ℝ) := by exact_mod_cast hq.one_le
    simp only [w, hp, hq, ite_true]
    have l1 := Real.log_le_log (by linarith) hm3
    have l2 := Real.log_le_log (by linarith) (show ((m + d : ℕ) : ℝ) ≤ 3 * (L:ℝ) by push_cast; exact hL)
    have p1 := Real.log_nonneg hm1
    have p2 := Real.log_nonneg hq1
    rw [sq]
    exact mul_le_mul l1 l2 p2 (p1.trans l1)
  · exact sq_nonneg _

open Conjectures.Goldbach.ShiftPairSieve.Foundation in
open OAI.Problem337 in
theorem sieve_pair_count (a L d y : ℕ) (hd : 0 < d) :
    (((Finset.Ioc a (a + L)).filter (fun m => m.Prime ∧ (m + d).Prime)).card : ℝ) ≤
    (((Finset.Ico d (d + (a + L + 1))).filter
      (fun t => (primorial y).Coprime (t * (t - d)))).card : ℝ) + y := by
  classical
  set A := (Finset.Ioc a (a + L)).filter (fun m => m.Prime ∧ (m + d).Prime)
  set F := (Finset.Ico d (d + (a + L + 1))).filter (fun t => (primorial y).Coprime (t * (t - d)))
  have hsmall : (A.filter (fun m => m ≤ y)).card ≤ y := by
    apply le_trans (Finset.card_le_card_of_injOn (s := A.filter (fun m => m ≤ y))
      (t := Finset.Icc 1 y) (fun m => m) ?_ ?_) (by simp)
    · intro m hm
      obtain ⟨hmA, hmy⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hmA).2.1.one_le, hmy⟩
    · intro n _ m _ h; exact h
  have hlarge : (A.filter (fun m => ¬ m ≤ y)).card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (fun m => m + d)
    · intro m hm
      obtain ⟨hmA, hmy⟩ := Finset.mem_filter.mp hm
      obtain ⟨hI, h1, h2⟩ := Finset.mem_filter.mp hmA
      have hI' := Finset.mem_Ioc.mp hI
      show m + d ∈ F
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show m + d - d = m by omega]
      exact (h2.coprime_iff_not_dvd.mpr (fun hd' => by
          have := h2.dvd_primorial_iff.mp hd'; omega)).symm.mul_right
        (h1.coprime_iff_not_dvd.mpr (fun hd' => hmy (h1.dvd_primorial_iff.mp hd'))).symm
    · intro n _ m _ h
      change n + d = m + d at h
      omega
  have hsplit := Finset.card_filter_add_card_filter_not (fun m : ℕ => m ≤ y) (s := A)
  exact_mod_cast (show A.card ≤ F.card + y by omega)

open Conjectures.Goldbach.ShiftPairSieve.Foundation in
open OAI.Problem337 in
open CentralSelberg in
open Filter in
theorem sieve_pair_main : ∃ C : ℝ, 0 < C ∧ ∀ a L d : ℕ, 2 ≤ L → a ≤ L → 0 < d → d ≤ L → Even d →
    corrF w (Finset.Ioc a (a + L)) d ≤ C * (L : ℝ) * Ssing d := by
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp CentralSelberg.scales
  set N1 := max N0 3 with hN1
  have hN1r : (3:ℝ) ≤ (N1:ℝ) := by exact_mod_cast le_max_right N0 3
  set B := Real.log (3 * (N1:ℝ)) ^ 2 with hB
  have hB0 : 0 ≤ B := sq_nonneg _
  refine ⟨49224 + B, by positivity, ?_⟩
  intro a L d hL haL hd hdL hev
  have hS1 := sieve_Ssing_one_le d
  have hcorr := sieve_corr_le a L d haL
  set cnt := (((Finset.Ioc a (a + L)).filter (fun m => m.Prime ∧ (m + d).Prime)).card : ℝ)
    with hcnt
  have hLr : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hcnt0 : 0 ≤ cnt := Nat.cast_nonneg _
  by_cases hsmall : L < N1
  · -- trivial bound
    have hcL : cnt ≤ L := by
      have := Finset.card_filter_le (Finset.Ioc a (a + L)) (fun m => m.Prime ∧ (m + d).Prime)
      rw [Nat.card_Ioc, show a + L - a = L by omega] at this
      rw [hcnt]; exact_mod_cast this
    have hlog : Real.log (3 * (L:ℝ)) ^ 2 ≤ B := by
      have hLN : (L:ℝ) ≤ N1 := by exact_mod_cast hsmall.le
      have h1 := Real.log_le_log (by positivity) (show 3 * (L:ℝ) ≤ 3 * (N1:ℝ) by linarith)
      have h0 := Real.log_nonneg (show (1:ℝ) ≤ 3 * (L:ℝ) by linarith)
      exact pow_le_pow_left₀ h0 h1 2
    have hl0 : 0 ≤ Real.log (3 * (L:ℝ)) ^ 2 := sq_nonneg _
    calc _ ≤ Real.log (3 * (L:ℝ)) ^ 2 * cnt := hcorr
      _ ≤ B * L := mul_le_mul hlog hcL hcnt0 hB0
      _ ≤ (49224 + B) * L := by nlinarith
      _ ≤ (49224 + B) * L * Ssing d := le_mul_of_one_le_right (by positivity) hS1
  · rw [not_lt] at hsmall
    have hLN0 : N0 ≤ L := (le_max_left N0 3).trans hsmall
    have hL3 : 3 ≤ L := (le_max_right N0 3).trans hsmall
    have hL3r : (3:ℝ) ≤ L := by exact_mod_cast hL3
    have he : 2 ∣ d := even_iff_two_dvd.mp hev
    obtain ⟨y, hy, hlog, herr⟩ := hN0 L hLN0
    let D := GoldbachSelberg.denominator d (primorial y) (y ^ 8)
    have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
    have hD : 0 < D := GoldbachSelberg.denominator_pos d _ he (squarefree_primorial _) hz
    have hS : singular d = Ssing d := by
      apply Finset.prod_congr rfl
      intro l hl
      have hl2 : (2:ℝ) < l := by exact_mod_cast (Finset.mem_filter.mp hl).2
      have : (l:ℝ) - 2 ≠ 0 := by intro h; linarith
      field_simp
      ring
    have hLl : 0 < Real.log (L:ℝ) := Real.log_pos (by linarith)
    have hDen : (Real.log L) ^ 2 ≤ 4096 * singular d * D := by
      have hsq := pow_le_pow_left₀ hLl.le hlog 2
      have hEu := euler_mass d y he hd
      have hcut := retained d y he hy
      change _ ≤ 2 * singular d * mass d y at hEu
      change mass d y ≤ 2 * D at hcut
      have hsing := singular_one_le d
      nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := singular d) (by linarith)]
    rw [hS] at hDen
    have hT : ((a + L + 1 : ℕ) : ℝ) ≤ 3 * (L:ℝ) := by
      have : a + L + 1 ≤ 3 * L := by omega
      exact_mod_cast this
    have hmain : (((a + L + 1 : ℕ) : ℝ) / D) * (Real.log L) ^ 2 ≤ 12288 * (L:ℝ) * Ssing d := by
      calc _ ≤ (3 * (L:ℝ) / D) * (4096 * Ssing d * D) :=
            mul_le_mul (div_le_div_of_nonneg_right hT hD.le) hDen (sq_nonneg _) (by positivity)
        _ = _ := by field_simp; ring
    have hcount := sieve_pair_count a L d y hd
    have hs := Conjectures.Goldbach.ShiftPairSieve.sifted_bound d (a + L + 1) (primorial y) (y ^ 8)
      he (squarefree_primorial _) hz
    have hc : cnt ≤ ((a + L + 1 : ℕ) : ℝ) / D +
        ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 + y := by
      rw [hcnt]; linarith
    have h3L : Real.log (3 * (L:ℝ)) ≤ 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ Real.log L := Real.log_le_log (by norm_num) hL3r
      linarith
    have h3L0 : 0 ≤ Real.log (3 * (L:ℝ)) := Real.log_nonneg (by linarith)
    have hsq3 : Real.log (3 * (L:ℝ)) ^ 2 ≤ 4 * Real.log L ^ 2 := by nlinarith
    have hE0 : 0 ≤ ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 := by
      have : 0 ≤ Real.log ((y ^ 8 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hz)
      positivity
    have hyr : (0:ℝ) ≤ y := Nat.cast_nonneg _
    have hrhs0 : 0 ≤ ((a + L + 1 : ℕ) : ℝ) / D +
        ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 + y := by positivity
    rw [Nat.cast_pow] at herr hc hE0 hrhs0
    have hy2 : (y:ℝ) * Real.log L ^ 2 ≤ 2 * (y:ℝ) * Real.log L ^ 2 := by
      nlinarith [sq_nonneg (Real.log L)]
    calc _ ≤ Real.log (3 * (L:ℝ)) ^ 2 * cnt := hcorr
      _ ≤ (4 * Real.log L ^ 2) * cnt := mul_le_mul_of_nonneg_right hsq3 hcnt0
      _ ≤ (4 * Real.log L ^ 2) * (((a + L + 1 : ℕ) : ℝ) / D +
          ((y:ℝ) ^ 8) ^ 2 * (1 + Real.log ((y:ℝ) ^ 8)) ^ 4 + y) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 4 * ((((a + L + 1 : ℕ) : ℝ) / D) * (Real.log L) ^ 2) +
          4 * ((((y:ℝ) ^ 8) ^ 2 * (1 + Real.log ((y:ℝ) ^ 8)) ^ 4 + 2 * (y:ℝ)) * Real.log L ^ 2) -
          4 * ((y:ℝ) * Real.log L ^ 2) := by ring
      _ ≤ 4 * (12288 * (L:ℝ) * Ssing d) + 4 * (18 * (L:ℝ)) := by
          have : 0 ≤ (y:ℝ) * Real.log L ^ 2 := by positivity
          linarith [hmain, herr]
      _ ≤ (49224 + B) * L * Ssing d := by
          have h1 : (0:ℝ) ≤ L := by linarith
          have h2 : (L:ℝ) * 1 ≤ L * Ssing d := mul_le_mul_of_nonneg_left hS1 h1
          have h3 : 0 ≤ B * L * Ssing d := by positivity
          linarith

end KcMC

namespace KcMC
open Finset

/-- Selberg upper bound for prime pairs (m, m + d), log weighted, uniform in even d up to L. -/
theorem pair_sieve : ∃ C : ℝ, 0 < C ∧ ∀ a L d : ℕ, 2 ≤ L → a ≤ L → 0 < d → d ≤ L → Even d →
    corrF w (Finset.Ioc a (a + L)) d ≤ C * (L : ℝ) * Ssing d := by
  exact sieve_pair_main

/-- mean square of the singular series along multiples of V. -/
theorem sing_mean_sq : ∃ C : ℝ, 0 < C ∧ ∀ Z K : ℕ, 2 ≤ Z →
    ∑ k ∈ Finset.Icc 1 K, (Ssing (Vn Z * k)) ^ 2 ≤ C * (c0 (Vn Z)) ^ 2 * (K : ℝ) := by
  exact sieve_sing_main

end KcMC

-- @@ grh
namespace KcMC
open Finset

theorem grh_hyp : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    1/2 < z.re → (χ ≠ 1 ∨ z ≠ 1) → χ.LFunction z ≠ 0 := by
  intro q _ χ z hz hne h0
  by_cases h1 : 1 ≤ z.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hne h1 h0
  · have := LFunction_eq_zero_re q χ z (by linarith) (by linarith) h0
    linarith

/-- GRH major arc approximation of sharp prime sums for EVERY q ≤ X and |β| ≤ 1/2
(rational_pointwise_of_grh with the restrictions q ≤ sqrt X, |β| ≤ 1/(q sqrt X) removed). -/
theorem grh_pointwise : ∃ D : ℝ, 0 < D ∧ ∀ (X q a : ℕ) [NeZero q], 4 ≤ X → q ≤ X → a < q →
    a.Coprime q → ∀ β : ℝ, |β| ≤ 1 / 2 →
      ‖Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.primeSum X ((a : ℝ) / q + β) -
          DigitGoldbachRationalGrid.model q (a : ZMod q) *
            Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X β‖ ^ 2 ≤
        D * (X : ℝ) * q * (1 + (X : ℝ) * |β|) * (1 + Real.log X) ^ 4 := by
  obtain ⟨C,hC,H⟩ := DigitGoldbachSharpBand.inclusive_character_bounds grh_hyp
  refine ⟨2*C+2,by positivity,?_⟩
  intro X q a _ hX hqX ha _ β hhalf
  have hx4 : (4:ℝ)≤X := by exact_mod_cast hX
  have hx1 : (1:ℝ)≤X := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hqx : (q:ℝ) ≤ X := by exact_mod_cast hqX
  let L := 1+Real.log (X:ℝ)
  let W := 1+(X:ℝ)*|β|
  have hl : 1≤L := by dsimp [L]; linarith [Real.log_nonneg hx1]
  have hw : 1≤W := by dsimp [W]; linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (abs_nonneg β)]
  have hL2 : Real.log q ≤ L^2 := by
    have h0 := Real.log_le_log (by positivity : 0<(q:ℝ)) hqx
    have h1 : Real.log (X:ℝ) ≤ L := by dsimp [L]; linarith
    exact (h0.trans h1).trans (by nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith)])
  have hL4 : (Real.log q)^2 ≤ L^4 := (pow_le_pow_left₀ (Real.log_nonneg hq1) hL2 2).trans_eq (by ring)
  have hW : 1 ≤ (q:ℝ)*X*W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 hx1) hw
  have hfee : (Real.log q)^2 ≤ (q:ℝ)*X*W*L^4 :=
    hL4.trans (le_mul_of_one_le_left (by positivity) hW)
  have he : GoldbachWindow.poly (X+1) (fun _ => 1) =
      Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel X := by
    funext t
    simp [GoldbachWindow.poly,Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.kernel,
      GoldbachFourthMoment.phase,Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase]
  apply (DigitGoldbachGridArchive.sharp_pointwise (q:=q) X a ha β (C*X*W*L^4) (fun χ => ?_)).trans
  · change _ ≤ (2*C+2)*(X:ℝ)*q*W*L^4
    nlinarith only [hfee]
  · have Hχ := (H X q (by omega) hqX χ).2 β hhalf
    rw [he] at Hχ
    exact Hχ

end KcMC

