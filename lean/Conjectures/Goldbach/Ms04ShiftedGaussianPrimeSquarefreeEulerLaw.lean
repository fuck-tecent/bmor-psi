import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz



namespace Conjectures.Goldbach

private def Ng : ℤ × ℤ → ℤ := fun z => z.1 ^ 2 + z.2 ^ 2

private def mulg : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) := fun z w =>
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private lemma norm_mul (a b : ℤ × ℤ) : Ng (mulg a b) = Ng a * Ng b := by
  simp only [Ng, mulg]
  ring

private lemma mulg_assoc (a b c : ℤ × ℤ) : mulg (mulg a b) c = mulg a (mulg b c) := by
  simp only [mulg, Prod.mk.injEq]
  constructor <;> ring

private lemma mulg_one_left (z : ℤ × ℤ) : mulg (1, 0) z = z := by
  simp [mulg]

private lemma unit_inv {v : ℤ × ℤ} (hv : Ng v = 1) : mulg (v.1, -v.2) v = (1, 0) := by
  simp only [mulg, Prod.mk.injEq, Ng] at hv ⊢
  constructor
  · nlinarith
  · ring

private lemma units_classify {u : ℤ × ℤ} (h : Ng u = 1) :
    u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) := by
  obtain ⟨a, b⟩ := u
  have h' : a ^ 2 + b ^ 2 = 1 := h
  have hb1 : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · nlinarith [sq_nonneg (a + 1), sq_nonneg b]
    · nlinarith [sq_nonneg (a - 1), sq_nonneg b]
  have hb2 : -1 ≤ b ∧ b ≤ 1 := by
    constructor
    · nlinarith [sq_nonneg (b + 1), sq_nonneg a]
    · nlinarith [sq_nonneg (b - 1), sq_nonneg a]
  obtain ⟨ha1, ha2⟩ := hb1
  obtain ⟨hb1', hb2'⟩ := hb2
  interval_cases a <;> interval_cases b <;> simp_all

private lemma exists_canon (z : ℤ × ℤ) (hz : z ≠ (0, 0)) :
    ∃ z0 : ℤ × ℤ, 0 < z0.1 ∧ 0 ≤ z0.2 ∧ ∃ u : ℤ × ℤ, Ng u = 1 ∧ mulg u z0 = z := by
  obtain ⟨x, y⟩ := z
  simp only [ne_eq, Prod.mk.injEq] at hz
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · refine ⟨(-x, -y), by omega, by omega, (-1, 0), by simp [Ng], ?_⟩
      simp [mulg]
    · refine ⟨(-x, 0), by omega, by omega, (-1, 0), by simp [Ng], ?_⟩
      simp [mulg]; omega
    · refine ⟨(y, -x), by omega, by omega, (0, 1), by simp [Ng], ?_⟩
      simp [mulg]
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · refine ⟨(-y, 0), by omega, by omega, (0, -1), by simp [Ng], ?_⟩
      simp [mulg]; omega
    · exact absurd ⟨hx, hy⟩ hz
    · refine ⟨(y, 0), by omega, by omega, (0, 1), by simp [Ng], ?_⟩
      simp [mulg]; omega
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · refine ⟨(-y, x), by omega, by omega, (0, -1), by simp [Ng], ?_⟩
      simp [mulg]
    · refine ⟨(x, 0), by omega, by omega, (1, 0), by simp [Ng], ?_⟩
      simp [mulg]; omega
    · refine ⟨(x, y), by omega, by omega, (1, 0), by simp [Ng], ?_⟩
      simp [mulg]

private lemma canon_unique {z0 z1 : ℤ × ℤ} (h0a : 0 < z0.1) (h0b : 0 ≤ z0.2)
    (h1a : 0 < z1.1) (h1b : 0 ≤ z1.2) (u : ℤ × ℤ) (hu : Ng u = 1)
    (h : mulg u z0 = z1) : z0 = z1 := by
  obtain ⟨a, b⟩ := z0
  obtain ⟨c, d⟩ := z1
  simp only at h0a h0b h1a h1b
  rcases units_classify hu with rfl | rfl | rfl | rfl
  · simp only [mulg, Prod.mk.injEq] at h
    simp only [Prod.mk.injEq]
    omega
  · simp only [mulg, Prod.mk.injEq] at h
    omega
  · simp only [mulg, Prod.mk.injEq] at h
    omega
  · simp only [mulg, Prod.mk.injEq] at h
    omega

theorem canon_exists_unique (z : ℤ × ℤ) (hz : z ≠ (0, 0)) :
    ∃! z0 : ℤ × ℤ, 0 < z0.1 ∧ 0 ≤ z0.2 ∧ ∃ u : ℤ × ℤ, Ng u = 1 ∧ mulg u z0 = z := by
  obtain ⟨z0, h0a, h0b, u, hu, huz⟩ := exists_canon z hz
  refine ⟨z0, ⟨h0a, h0b, u, hu, huz⟩, ?_⟩
  intro z1 h1
  obtain ⟨h1a, h1b, v, hv, hvz⟩ := h1
  have hw : mulg (mulg (v.1, -v.2) u) z0 = z1 := by
    rw [mulg_assoc, huz, ← hvz, ← mulg_assoc, unit_inv hv, mulg_one_left]
  have hv' : Ng (v.1, -v.2) = 1 := by
    simp only [Ng] at hv ⊢
    nlinarith
  have hunit : Ng (mulg (v.1, -v.2) u) = 1 := by
    rw [norm_mul, hv', hu]
    norm_num
  exact (canon_unique h0a h0b h1a h1b _ hunit hw).symm

end Conjectures.Goldbach


/- Squarefree products and their local densities -/
open GaussianChen Filter Finset
open scoped Classical Topology
noncomputable section
namespace ShiftG

def D (s : Finset GaussianInt) := ∏ p ∈ s, p
def N (s : Finset GaussianInt) : ℝ := gnorm (D s)
def Good (s : Finset GaussianInt) := ∀ p ∈ s, IsPrimaryPrime p
def wt (p : GaussianInt) : ℝ := 2 * Real.sqrt (gnorm p) / (gnorm p : ℝ)^2
def W (s : Finset GaussianInt) := ∏ p ∈ s, wt p
def rho (e p : GaussianInt) : ℝ :=
  if p ∣ e then 0 else 1 / ((gnorm p : ℝ) * ((gnorm p : ℝ) - 1))
def R (e : GaussianInt) (s : Finset GaussianInt) := ∏ p ∈ s, rho e p
def factor (e p : GaussianInt) : ℝ := if IsPrimaryPrime p then 1 + -rho e p else 1

variable {s : Finset GaussianInt} {e : GaussianInt}

lemma D_ne (hs : Good s) : D s ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp => (hs p hp).2.ne_zero

lemma N_ge (hs : Good s) : 1 ≤ N s := by
  unfold N
  exact_mod_cast (gnorm_pos_iff _).mpr (D_ne hs)

lemma N_prod (s : Finset GaussianInt) : N s = ∏ p ∈ s, (gnorm p : ℝ) := by
  unfold N D
  rw [gnorm_prod, Nat.cast_prod]

lemma W_eq (s : Finset GaussianInt) :
    W s = 2 ^ s.card * Real.sqrt (N s) / N s ^ 2 := by
  unfold W wt
  rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_pow, N_prod,
      Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _)]

lemma W_nn (s : Finset GaussianInt) : 0 ≤ W s := by
  rw [W_eq]
  positivity

lemma W_ge (hs : Good s) : 1 ≤ W s * N s ^ 2 := by
  have hn := N_ge hs
  have hn' : 0 < N s := by linarith
  rw [W_eq, div_mul_cancel₀ _ (by positivity)]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (Real.one_le_sqrt.mpr hn)

lemma rho_bounds (e : GaussianInt) {p : GaussianInt} (hp : Prime p) :
    0 ≤ rho e p ∧ rho e p ≤ 2 / (gnorm p : ℝ)^2 := by
  have hn : (2 : ℝ) ≤ gnorm p := by exact_mod_cast gnorm_prime_ge_two hp
  have hn' : 0 < (gnorm p : ℝ) - 1 := by linarith
  unfold rho
  split
  · exact ⟨le_rfl, by positivity⟩
  · refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma R_nn (e : GaussianInt) (hs : Good s) : 0 ≤ R e s :=
  prod_nonneg fun p hp => (rho_bounds e (hs p hp).2).1

lemma R_bound (e : GaussianInt) (hs : Good s) :
    R e s * Real.sqrt (N s) ≤ W s := by
  have hb : R e s ≤ 2 ^ s.card / N s ^ 2 := by
    calc
      R e s ≤ ∏ p ∈ s, 2 / (gnorm p : ℝ)^2 := by
        apply Finset.prod_le_prod₀
        · exact fun p hp => (rho_bounds e (hs p hp).2).1
        · exact fun p hp => (rho_bounds e (hs p hp).2).2
      _ = _ := by rw [prod_div_distrib, prod_const, prod_pow, N_prod]
  rw [W_eq, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)

lemma R_phi (hs : Good s) (he : ∀ p ∈ s, ¬p ∣ e) :
    R e s = 1 / (gPhi (D s ^ 2) : ℝ) := by
  have hg : gPrimeFactors (D s) = s := gPrimeFactors_prod_of_primaryPrimes hs
  rw [gPhi_eq_gnorm_mul_prod (pow_ne_zero 2 (D_ne hs)),
    gPrimeFactors_pow (D_ne hs) (by decide : 1 ≤ 2), hg, gnorm_pow, Nat.cast_pow]
  change R e s = 1 / (N s ^ 2 * _)
  rw [N_prod, ← prod_pow, ← prod_mul_distrib, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [rho, ite_eq_right (he p hp), one_div]
  have hn : (2 : ℝ) ≤ gnorm p := by exact_mod_cast gnorm_prime_ge_two (hs p hp).2
  congr 1
  field_simp

lemma dvd_D (hs : Good s) (z : GaussianInt) :
    D s ^ 2 ∣ z ↔ ∀ p ∈ s, p^2 ∣ z := by
  rw [D, ← prod_pow]
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem (fun p : GaussianInt => p ^ 2) hp) h, fun h =>
    prod_dvd_of_coprime ?_ h⟩
  intro p hp q hq hne
  exact ((hs p hp).2.coprime_iff_not_dvd.mpr
    (primaryPrime_not_dvd_of_ne (hs p hp) (hs q hq) hne)).pow

def L (w : GaussianInt) := Real.log (gnorm w : ℝ)
def APset (n : ℕ) (e : GaussianInt) (s : Finset GaussianInt) :=
  ((gPrimeBall n).filter fun w => D s ^ 2 ∣ w - e).erase e
def AP (n : ℕ) (e : GaussianInt) (s : Finset GaussianInt) :=
  ∑ w ∈ APset n e s, L w

lemma L_bounds {w : GaussianInt} {n : ℕ} (hw : w ∈ gPrimeBall n) :
    0 ≤ L w ∧ L w ≤ Real.log n := by
  obtain ⟨hp,h⟩ := mem_gPrimeBall.mp hw
  have hn : (2 : ℝ) ≤ gnorm w := by exact_mod_cast gnorm_prime_ge_two hp
  exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by positivity) (by exact_mod_cast h)⟩

lemma AP_bounds (n : ℕ) (e : GaussianInt) (s : Finset GaussianInt) :
    0 ≤ AP n e s ∧ AP n e s ≤ ((APset n e s).card : ℝ) * Real.log n := by
  have hb : ∀ w ∈ APset n e s, 0 ≤ L w ∧ L w ≤ Real.log n :=
    fun w hw => L_bounds (mem_filter.mp (mem_erase.mp hw).2).1
  exact ⟨sum_nonneg fun w hw => (hb w hw).1, by
    simpa [AP, nsmul_eq_mul] using sum_le_card_nsmul (APset n e s) L (Real.log n)
      (fun w hw => (hb w hw).2)⟩

end ShiftG
end

/- The disk estimate and the exceptional progressions -/
open GaussianChen Filter Finset
open scoped Classical Topology
noncomputable section
namespace ShiftG

variable {n : ℕ} {s : Finset GaussianInt} {e : GaussianInt}

lemma rho_le_one (e : GaussianInt) {p : GaussianInt} (hp : Prime p) : rho e p ≤ 1 := by
  have hn : (2 : ℝ) ≤ gnorm p := by exact_mod_cast gnorm_prime_ge_two hp
  apply (rho_bounds e hp).2.trans
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma R_le_one (e : GaussianInt) (hs : Good s) : R e s ≤ 1 :=
  prod_le_one₀ (fun p hp => (rho_bounds e (hs p hp).2).1)
    (fun p hp => rho_le_one e (hs p hp).2)

lemma diff_bound {x y : GaussianInt} (hx : gnorm x ≤ n) (hy : gnorm y ≤ n) :
    gnorm (x-y) ≤ 4*n := by
  have h : (gnorm (x-y) : ℤ) ≤ 2 * ((gnorm x : ℤ) + gnorm y) := by
    simp only [gnorm_eq_int]
    change (x.re - y.re)^2 + (x.im - y.im)^2 ≤ 2 * (x.re^2 + x.im^2 + (y.re^2 + y.im^2))
    nlinarith only [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
  omega

lemma AP_card (hs : Good s) (he : gnorm e ≤ n) :
    ((APset n e s).card : ℝ) ≤ 200 * (n / N s^2) := by
  have hn : 0 < N s := lt_of_lt_of_le zero_lt_one (N_ge hs)
  rcases (APset n e s).eq_empty_or_nonempty with hem | ⟨w,hw⟩
  · rw [hem, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hne,hw'⟩ := mem_erase.mp hw
  obtain ⟨hwp,hd⟩ := mem_filter.mp hw'
  have hle := (gnorm_le_of_dvd (sub_ne_zero.mpr hne) hd).trans
    (diff_bound (mem_gPrimeBall.mp hwp).2 he)
  rw [gnorm_pow] at hle
  have hratio : (1:ℝ) ≤ 4 * (n / N s^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    unfold N
    exact_mod_cast hle
  have hsub : APset n e s ⊆ (gBall n).filter (fun z => D s ^ 2 ∣ z - e) := by
    intro z hz
    obtain ⟨hz',h⟩ := mem_filter.mp (mem_erase.mp hz).2
    exact mem_filter.mpr ⟨mem_gBall.mpr (mem_gPrimeBall.mp hz').2,h⟩
  have h := (abs_le.mp (congruence_disk_card n (pow_ne_zero 2 (D_ne hs)) e)).2
  rw [gnorm_pow, Nat.cast_pow, mul_div_assoc] at h
  have hr := Real.sq_sqrt (show 0 ≤ (n:ℝ) / N s^2 by positivity)
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le
    (show 0 ≤ (n:ℝ) / N s^2 by positivity)
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  unfold N at *
  nlinarith only [hc,hpi,h,hratio,hr,sq_nonneg (Real.sqrt ((n:ℝ) / (gnorm (D s) : ℝ)^2) - 1)]

lemma AP_bad (hs : Good s) {p : GaussianInt} (hp : p ∈ s) (hd : p ∣ e) (n : ℕ) :
    (APset n e s).card ≤ 4 := by
  have hsub : APset n e s ⊆ gUnits.image (fun u => p * u) := by
    intro w hw
    obtain ⟨hw',h⟩ := mem_filter.mp (mem_erase.mp hw).2
    have h1 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ((dvd_D hs _).mp h p hp)
    have h2 : p ∣ w := by simpa using dvd_add h1 hd
    obtain ⟨u,hu⟩ := h2
    have hu' := ((mem_gPrimeBall.mp hw').1.irreducible.isUnit_or_isUnit hu).resolve_left
      (hs p hp).2.not_isUnit
    exact mem_image.mpr ⟨u,(mem_gUnits_iff u).mpr hu',hu.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans card_gUnits.le)

lemma AP_erase (n : ℕ) (e : GaussianInt) (s : Finset GaussianInt) (hl : 1 ≤ Real.log n) :
    |AP n e s - ∑ w ∈ (gPrimeBall n).filter (fun w =>
      gModMk (D s^2) w = gModMk (D s^2) e), L w| ≤ Real.log n := by
  simp only [gModMk_eq_iff, AP, APset]
  let t := (gPrimeBall n).filter (fun w => D s^2 ∣ w-e)
  change |(∑ w ∈ t.erase e, L w) - ∑ w ∈ t, L w| ≤ _
  by_cases h : e ∈ t
  · obtain ⟨h0,h1⟩ := L_bounds (mem_filter.mp h).1
    rw [← sum_erase_add t L h, sub_add_cancel_left, abs_neg, abs_of_nonneg h0]
    exact h1
  · rw [erase_eq_of_notMem h, sub_self, abs_zero]
    linarith

lemma factor_bounds (e p : GaussianInt) : 0 ≤ factor e p ∧ factor e p ≤ 1 := by
  unfold factor
  split
  next h =>
    have h1 := rho_le_one e h.2
    have h0 := (rho_bounds e h.2).1
    constructor <;> linarith
  next => simp

lemma fac_limit (e : GaussianInt) :
    Tendsto (fun F : Finset GaussianInt => ∏ p ∈ F, factor e p)
      atTop (𝓝 (∏' p, factor e p)) := by
  have hm : Multipliable (factor e) := by
    refine ⟨_, tendsto_atTop_ciInf (f := fun F : Finset GaussianInt => ∏ p ∈ F, factor e p) ?_ ?_⟩
    · intro F G h
      exact prod_le_prod_of_subset_of_le_one₀ h (fun p _ => (factor_bounds e p).1)
        (fun p _ _ => (factor_bounds e p).2)
    · refine ⟨0, ?_⟩
      rintro _ ⟨F,rfl⟩
      exact prod_nonneg fun p _ => (factor_bounds e p).1
  exact hm.hasProd

end ShiftG
end

/- Inclusion-exclusion and passage to the infinite product -/
open GaussianChen Filter Finset
open scoped Classical Topology
noncomputable section
namespace ShiftG

variable {n : ℕ} {s t : Finset GaussianInt} {e : GaussianInt}

def count (n : ℕ) (e : GaussianInt) :=
  ∑ w ∈ (gPrimeBall n).filter (fun w => gSquarefree (w-e)), L w

lemma sf_iff (ht : Good t) (hbig : gPrimaryPrimes (4*n) ⊆ t)
    {z : GaussianInt} (hz : z ≠ 0) (hn : gnorm z ≤ 4*n) :
    gSquarefree z ↔ ∀ p ∈ t, ¬p^2 ∣ z := by
  rw [gSquarefree_iff_forall_prime]
  refine ⟨fun h p hp => h.2 p (ht p hp).2, fun h => ⟨hz, ?_⟩⟩
  intro p hp hd
  have ha : primary p ^ 2 ∣ z := by
    apply dvd_trans _ hd
    exact pow_dvd_pow_of_dvd (primary_associated p).dvd 2
  have hb := (gnorm_le_of_dvd hz (dvd_trans
    (dvd_pow_self (primary p) (by decide : 2 ≠ 0)) ha)).trans hn
  exact h _ (hbig (mem_gPrimaryPrimes.mpr ⟨isPrimaryPrime_primary hp,hb⟩)) ha

def bad (z p : GaussianInt) : ℝ := if p^2 ∣ z then -1 else 0

lemma bad_prod (hs : Good s) (z : GaussianInt) :
    (∏ p ∈ s, bad z p) = if D s ^ 2 ∣ z then (-1:ℝ)^s.card else 0 := by
  rw [dvd_D hs]
  split
  next h =>
    rw [← prod_const]
    exact prod_congr rfl (fun p hp => by simp [bad,h p hp])
  next h =>
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    exact prod_eq_zero hp (by simp [bad,hd])

lemma bad_expand (ht : Good t) (hbig : gPrimaryPrimes (4*n) ⊆ t)
    {z : GaussianInt} (hz : z ≠ 0) (hn : gnorm z ≤ 4*n) :
    (if gSquarefree z then (1:ℝ) else 0) =
      ∑ s ∈ t.powerset, if D s^2 ∣ z then (-1:ℝ)^s.card else 0 := by
  calc
    _ = ∏ p ∈ t, (1 + bad z p) := by
      rw [sf_iff ht hbig hz hn]
      split
      next h => exact (prod_eq_one fun p hp => by simp [bad,h p hp]).symm
      next h =>
        push Not at h
        obtain ⟨p,hp,hd⟩ := h
        exact (prod_eq_zero hp (by simp [bad,hd])).symm
    _ = _ := by
      rw [prod_one_add]
      exact sum_congr rfl fun s hs => bad_prod (fun p hp => ht p (mem_powerset.mp hs hp)) z

lemma count_expand (ht : Good t) (hbig : gPrimaryPrimes (4*n) ⊆ t) (he : gnorm e ≤ n) :
    count n e = ∑ s ∈ t.powerset, (-1:ℝ)^s.card * AP n e s := by
  have hap : ∀ s, AP n e s = ∑ w ∈ gPrimeBall n,
      if w ≠ e ∧ D s ^ 2 ∣ w - e then L w else 0 := by
    intro s
    rw [← sum_filter]
    have heq : APset n e s = (gPrimeBall n).filter
        (fun w => w ≠ e ∧ D s ^ 2 ∣ w - e) := by
      ext w
      simp only [APset, mem_filter, mem_erase]
      tauto
    rw [AP, heq]
  unfold count
  rw [sum_filter]
  simp only [hap, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  by_cases h : w = e
  · subst w
    simp [gSquarefree]
  have hb := bad_expand ht hbig (sub_ne_zero.mpr h) (diff_bound (mem_gPrimeBall.mp hw).2 he)
  have hm := congrArg (fun x : ℝ => x * L w) hb
  simpa only [sum_mul, ite_mul, one_mul, zero_mul, h, ne_eq, not_false_eq_true, true_and,
    mul_ite, mul_zero] using hm

lemma prod_expand (F : Finset GaussianInt) (e : GaussianInt) :
    (∏ p ∈ F, factor e p) =
    ∑ s ∈ (F.filter IsPrimaryPrime).powerset, (-1:ℝ)^s.card * R e s := by
  unfold factor
  rw [← prod_filter, prod_one_add]
  exact sum_congr rfl fun s _ => by rw [prod_neg, R]

lemma aggregate {X K : ℝ} (hK : 0 ≤ K) (hw : Summable W)
    (he : gnorm e ≤ n)
    (h : ∀ s, Good s → |AP n e s - 4 * X * R e s| ≤ K * W s) :
    |count n e - 4 * X * (∏' p, factor e p)| ≤ K * ∑' s, W s := by
  apply le_of_tendsto ((tendsto_const_nhds (x := count n e)).sub
    ((tendsto_const_nhds (x := 4 * X)).mul (fac_limit e))).abs
  filter_upwards [eventually_ge_atTop (gPrimaryPrimes (4*n))] with F hF
  let t := F.filter IsPrimaryPrime
  have ht : Good t := fun p hp => (mem_filter.mp hp).2
  have hb : gPrimaryPrimes (4*n) ⊆ t := fun p hp =>
    mem_filter.mpr ⟨hF hp,(mem_gPrimaryPrimes.mp hp).1⟩
  change |count n e - 4 * X * (∏ p ∈ F, factor e p)| ≤ _
  rw [count_expand ht hb he, prod_expand, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ s ∈ t.powerset, K * W s := by
      refine sum_le_sum fun s hs => ?_
      rw [mul_left_comm (4 * X), ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact h s fun p hp => ht p (mem_powerset.mp hs hp)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum _ fun s _ => W_nn s) hK

end ShiftG
end

/- Uniform estimates for individual inclusion-exclusion terms -/
open GaussianChen Filter Finset
open scoped Classical Topology
noncomputable section
namespace ShiftG

variable {n : ℕ} {s : Finset GaussianInt} {e : GaussianInt} {X U V C : ℝ}

lemma large_modulus (hs : Good s) (he : gnorm e ≤ n) (hn : (n:ℝ) ≤ X)
    (hq : 1 ≤ Real.log n) (hu : 0 < U) (hc : 0 < C)
    (hlarge : (U * Real.log n)^2 ≤ N s) :
    |AP n e s - 4 * X * R e s| ≤ ((C + 210) * X / U) * W s := by
  have hx := (Nat.cast_nonneg (α := ℝ) n).trans hn
  have hw := W_nn s
  have hq0 : 0 < Real.log n := by linarith
  have hN : 0 < N s := lt_of_lt_of_le zero_lt_one (N_ge hs)
  have hT : U * Real.log n ≤ Real.sqrt (N s) := by
    rw [Real.le_sqrt (by positivity) hN.le]
    exact hlarge
  have hR : R e s * U ≤ W s :=
    (mul_le_mul_of_nonneg_left (show U ≤ Real.sqrt (N s) from
      (le_mul_of_one_le_right hu.le hq).trans hT) (R_nn e hs)).trans (R_bound e hs)
  have hW : U * Real.log n / N s ^ 2 ≤ W s := by
    rw [W_eq]
    exact div_le_div_of_nonneg_right
      (hT.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))))
      (by positivity)
  have hA : AP n e s * U ≤ 200 * X * W s := by
    calc
      _ ≤ 200 * (n / N s^2) * Real.log n * U := by
        exact mul_le_mul_of_nonneg_right ((AP_bounds n e s).2.trans
          (mul_le_mul_of_nonneg_right (AP_card hs he) hq0.le)) hu.le
      _ = 200 * n * (U * Real.log n / N s^2) := by ring
      _ ≤ _ := mul_le_mul (by gcongr) hW (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ hu, ← abs_of_pos hu, ← abs_mul, sub_mul, abs_le]
  have hA0 := mul_nonneg (AP_bounds n e s).1 hu.le
  have hR0 := mul_nonneg (R_nn e hs) hu.le
  have hC := mul_nonneg (mul_nonneg hc.le hx) hw
  have hB := mul_le_mul_of_nonneg_left hR hx
  have hB0 := mul_nonneg hx hR0
  constructor <;> linarith only [hA,hA0,hC,hB,hB0,mul_nonneg hx hw]

def Prog (n : ℕ) (e : GaussianInt) (s : Finset GaussianInt) :=
  ∑ w ∈ (gPrimeBall n).filter (fun w => gModMk (D s^2) w = gModMk (D s^2) e), L w

lemma small_error (hs : Good s) (hn : (n:ℝ) ≤ X) (hx : X ≤ n + 1)
    (hq : 1 ≤ Real.log n) (hv : 0 < V) (hc : 0 < C) (hV : V * Real.log n ≤ n)
    (hsw : IsCoprime e (D s ^ 2) →
      |Prog n e s - 4 * (n:ℝ) / (gPhi (D s ^ 2) : ℝ)| ≤ C * n / V) :
    |AP n e s - 4 * X * R e s| ≤ (C + 210) * X / V := by
  have hx0 := (Nat.cast_nonneg (α := ℝ) n).trans hn
  have hqV : Real.log n ≤ X / V := (le_div_iff₀ hv).mpr (by rw [mul_comm]; exact hV.trans hn)
  have hC : 0 ≤ C * X / V := by positivity
  have hCX : C * n / V ≤ C * X / V := by gcongr
  by_cases hd : ∀ p ∈ s, ¬p ∣ e
  · have hcop : IsCoprime e (D s ^ 2) :=
      IsCoprime.pow_right (IsCoprime.prod_right (fun p hp =>
        ((hs p hp).2.coprime_iff_not_dvd.mpr (hd p hp)).symm))
    have hp := hsw hcop
    rw [div_eq_mul_one_div, ← R_phi hs hd] at hp
    have ha : |AP n e s - Prog n e s| ≤ Real.log n := AP_erase n e s hq
    have h1 := mul_nonneg (sub_nonneg.mpr hn) (R_nn e hs)
    have h2 := mul_le_mul_of_nonneg_left (R_le_one e hs) (sub_nonneg.mpr hn)
    rw [abs_le] at ha hp ⊢
    simp only [div_eq_mul_inv] at hp hqV hCX ⊢
    constructor <;> linarith only [ha.1,ha.2,hp.1,hp.2,h1,h2,hq,hqV,hCX,hx]
  · push Not at hd
    obtain ⟨p,hp,hd⟩ := hd
    have h0 : R e s = 0 := prod_eq_zero hp (by simp [rho,hd])
    rw [h0, mul_zero, sub_zero, abs_of_nonneg (AP_bounds n e s).1]
    have hb : ((APset n e s).card : ℝ) ≤ 4 := by exact_mod_cast AP_bad hs hp hd n
    have ha := (AP_bounds n e s).2.trans (mul_le_mul_of_nonneg_right hb (by linarith))
    simp only [div_eq_mul_inv] at hqV hC ⊢
    linarith only [ha,hqV,hq,hC]

lemma term_bound (hs : Good s) (he : gnorm e ≤ n) (hn : (n:ℝ) ≤ X) (hx : X ≤ n + 1)
    (hq : 1 ≤ Real.log n) (hu : 0 < U) (hc : 0 < C)
    (hV : U * (U * Real.log n)^4 * Real.log n ≤ n)
    (hsw : (gnorm (D s^2) : ℝ) ≤ (U * Real.log n)^4 → IsCoprime e (D s ^ 2) →
      |Prog n e s - 4 * (n:ℝ) / (gPhi (D s ^ 2) : ℝ)| ≤ C * n / (U * (U * Real.log n)^4)) :
    |AP n e s - 4 * X * R e s| ≤ ((C + 210) * X / U) * W s := by
  rcases le_total ((U * Real.log n)^2) (N s) with h | h
  · exact large_modulus hs he hn hq hu hc h
  have hq0 : 0 < Real.log n := by linarith
  have hx0 := (Nat.cast_nonneg (α := ℝ) n).trans hn
  have hN : N s ^ 2 ≤ (U * Real.log n)^4 := by
    convert pow_le_pow_left₀ (show 0 ≤ N s from zero_le_one.trans (N_ge hs)) h 2 using 1
    ring
  have hmod : (gnorm (D s ^ 2) : ℝ) ≤ (U * Real.log n)^4 := by
    rw [gnorm_pow, Nat.cast_pow]
    exact hN
  refine (small_error hs hn hx hq (by positivity) hc hV (hsw hmod)).trans ?_
  rw [div_mul_eq_div_div, div_le_iff₀ (by positivity), mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    ((W_ge hs).trans (mul_le_mul_of_nonneg_left hN (W_nn s)))

end ShiftG
end

/- Logarithmic cutoffs and summability of the error majorant -/
open GaussianChen Filter Finset
open scoped Classical Topology
noncomputable section
namespace ShiftG

lemma W_sum : Summable W := by
  apply summable_finsetProd_of_summable_nonneg (fun p => by unfold wt; positivity)
  have hs := (summable_gnorm_rpow (by norm_num : (1:ℝ) < 3/2)).mul_left 2
  refine hs.congr fun p => ?_
  by_cases h : p = 0
  · simp [h,wt,gnorm_zero]
  have hn : (0:ℝ) < gnorm p := by exact_mod_cast (gnorm_pos_iff _).mpr h
  simp only [ite_eq_right h, wt, Real.sqrt_eq_rpow]
  rw [show -(3/2:ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub hn, Real.rpow_two, mul_div_assoc]

lemma log_power (B q : ℝ) (hq : 0 < q) :
    q ^ ((B+1)*4) = (q ^ B * q)^4 := by
  rw [← Real.rpow_add_one hq.ne']
  simpa using Real.rpow_mul_natCast hq.le (B+1) 4

lemma finish_bound {B X q C y z : ℝ} (hb : 0 < B) (hx : 0 < X)
    (hq : 0 < q) (hc : 0 < C) (hl : 0 < Real.log X) (hlq : Real.log X ≤ 2 * q)
    (h : |y - 4 * X * z| ≤ ((C + 210) * X / q^B) * ∑' s, W s) :
    |1 / (4 * X) * y - z| ≤
      ((C + 210) * ((∑' s, W s) + 1) * 2^B) * (Real.log X) ^ (-B) := by
  have hw : 0 ≤ ∑' s, W s := tsum_nonneg W_nn
  have hp := Real.rpow_le_rpow hl.le hlq hb.le
  rw [Real.mul_rpow (by norm_num) hq.le] at hp
  have hd : (1:ℝ) / q^B ≤ 2^B * (Real.log X)^(-B) := by
    rw [Real.rpow_neg hl.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact hp
  rw [show 1 / (4 * X) * y - z = (y - 4 * X * z) / (4 * X) by field_simp,
    abs_div, abs_of_pos (by positivity : 0 < 4 * X)]
  calc
    _ ≤ ((C + 210) * X / q^B * ∑' s, W s) / (4*X) := by gcongr
    _ = (C+210) * ((∑' s, W s)/4) * (1 / q^B) := by field_simp
    _ ≤ (C+210) * ((∑' s, W s)+1) * (2^B * (Real.log X)^(-B)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hd
        (by positivity) (by positivity)
    _ = _ := by ring

theorem uniform (B : ℝ) (hb : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, 0 < X ∧ ∀ e : GaussianInt, gnorm e ≤ ⌊X⌋₊ →
      |1 / (4 * X) * count ⌊X⌋₊ e - (∏' p, factor e p)| ≤ K * (Real.log X)^(-B) := by
  let M := (B+1)*4
  let A := B+M
  have hm : 0 < M := by unfold M; positivity
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨C,hc,hsw⟩ := gaussian_siegel_walfisz_primeBall A M ha hm
  have hw : 0 ≤ ∑' s, W s := tsum_nonneg W_nn
  refine ⟨(C+210) * ((∑' s, W s)+1) * 2^B, by positivity, ?_⟩
  have ht : Tendsto (fun X : ℝ => (⌊X⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hev := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A+1) (by norm_num : (0:ℝ)<1)
  filter_upwards [ht.eventually hev, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 1), eventually_ge_atTop (2:ℝ)] with X hV hq hX
  let n := ⌊X⌋₊
  let q := Real.log (n:ℝ)
  change 1 ≤ q at hq
  have hq0 : 0 < q := by linarith
  have hx : 0 < X := by linarith
  have hn : (n : ℝ) ≤ X := Nat.floor_le hx.le
  have hx' : X ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one X).le
  have hn2 : 2 ≤ n := Nat.le_floor (by simpa using hX)
  have hn2' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hlq : Real.log X ≤ 2 * q := by
    calc
      _ ≤ Real.log ((n : ℝ)^2) := Real.log_le_log hx (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num [q]
  have hM : q ^ M = (q ^ B * q)^4 := log_power B q hq0
  have hA : q ^ A = q ^ B * (q ^ B * q)^4 := by
    rw [show A = B+M from rfl, Real.rpow_add hq0, hM]
  change q ^ (A+1) ≤ (n : ℝ) ^ (1:ℝ) at hV
  rw [Real.rpow_one, Real.rpow_add_one hq0.ne', hA] at hV
  refine ⟨hx,fun e he => ?_⟩
  apply finish_bound hb hx hq0 hc (Real.log_pos (by linarith)) hlq
  apply aggregate (by positivity) W_sum he
  intro s hs
  apply term_bound hs he hn hx' hq (by positivity) hc hV
  intro hd hcop
  have hmod : (gnorm (D s^2) : ℝ) ≤ q ^ M := hd.trans_eq hM.symm
  rw [← hA]
  exact hsw n hn2 (D s^2) (pow_ne_zero 2 (D_ne hs)) hmod e hcop

end ShiftG
end

/- Transport from Gaussian integers to pairs of integers -/
open GaussianChen Filter Finset
open scoped Classical Topology
noncomputable section
namespace ShiftG

def G : (ℤ × ℤ) ≃ GaussianInt where
  toFun z := ⟨z.1,z.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

def normP (z : ℤ × ℤ) := z.1 ^ 2 + z.2 ^ 2
def mulP (z w : ℤ × ℤ) := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def primeP (z : ℤ × ℤ) := 1 < normP z ∧
  ∀ a b : ℤ × ℤ, mulP a b = z → normP a = 1 ∨ normP b = 1
def sfP (z : ℤ × ℤ) := z ≠ (0, 0) ∧ ∀ p : ℤ × ℤ, primeP p →
    ¬ (∃ q : ℤ × ℤ, mulP (mulP p p) q = z)

lemma normP_eq (z : ℤ × ℤ) : normP z = (gnorm (G z) : ℤ) := (gnorm_eq_int (G z)).symm
lemma normP_real (z : ℤ × ℤ) : (normP z : ℝ) = (gnorm (G z) : ℝ) := by
  rw [normP_eq, Int.cast_natCast]

lemma mulP_eq (z w : ℤ × ℤ) : G (mulP z w) = G z * G w := by
  change (⟨_,_⟩ : GaussianInt) = ⟨_,_⟩
  congr 1; simp [mulP,G]; ring

lemma unitP (z : ℤ × ℤ) : normP z = 1 ↔ IsUnit (G z) := by
  rw [isUnit_iff_gnorm_eq_one, normP_eq]
  omega

lemma primeP_iff (z : ℤ × ℤ) : primeP z ↔ Prime (G z) := by
  constructor
  · rintro ⟨hn,h⟩
    apply irreducible_iff_prime.mp
    refine irreducible_iff.mpr ⟨fun hu => (ne_of_gt hn) ((unitP z).mpr hu), ?_⟩
    intro a b hab
    obtain ⟨a,rfl⟩ := G.surjective a
    obtain ⟨b,rfl⟩ := G.surjective b
    rw [← unitP, ← unitP]
    exact h a b (G.injective ((mulP_eq a b).trans hab.symm))
  · intro hp
    constructor
    · have h := gnorm_prime_ge_two hp
      rw [normP_eq]; omega
    · intro a b h
      rw [unitP,unitP]
      exact hp.irreducible.isUnit_or_isUnit ((congrArg G h.symm).trans (mulP_eq a b))

lemma dvdP (p z : ℤ × ℤ) : (∃ q : ℤ × ℤ, mulP p q = z) ↔ G p ∣ G z := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨G q, mulP_eq p q⟩
  · rintro ⟨b,h⟩
    obtain ⟨q,rfl⟩ := G.surjective b
    exact ⟨q,G.injective ((mulP_eq p q).trans h.symm)⟩

lemma sfP_iff (z : ℤ × ℤ) : sfP z ↔ gSquarefree (G z) := by
  have hz : z ≠ (0,0) ↔ G z ≠ 0 := G.injective.ne_iff.symm
  simp only [sfP, hz, gSquarefree_iff_forall_prime, primeP_iff, dvdP, mulP_eq, pow_two]
  apply and_congr_right
  intro _
  constructor
  · intro h p
    obtain ⟨q,rfl⟩ := G.surjective p
    exact h q
  · exact fun h p => h (G p)

def boxP (X : ℝ) :=
  let r : ℤ := ⌊Real.sqrt X⌋₊ + 1
  (Finset.Icc (-r) r) ×ˢ (Finset.Icc (-r) r)

lemma in_box {X : ℝ} (z : ℤ × ℤ) (hz : (normP z : ℝ) ≤ X) : z ∈ boxP X := by
  have hn : (z.1 : ℝ)^2 + (z.2 : ℝ)^2 ≤ X := by
    simpa [normP] using hz
  have hx : 0 ≤ X := by linarith [sq_nonneg (z.1 : ℝ),sq_nonneg (z.2 : ℝ)]
  have hc : ∀ a : ℤ, (a : ℝ)^2 ≤ X →
      a ∈ Finset.Icc (-(↑⌊Real.sqrt X⌋₊ + 1) : ℤ) (↑⌊Real.sqrt X⌋₊ + 1) := by
    intro a ha
    have hb := Nat.lt_floor_add_one (Real.sqrt X)
    have hl := Real.sqrt_nonneg X
    have hs := Real.sq_sqrt hx
    have hu : (a:ℝ) ≤ Real.sqrt X := by nlinarith
    have hd : -(Real.sqrt X) ≤ (a:ℝ) := by nlinarith
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast (show -(↑⌊Real.sqrt X⌋₊ + 1 : ℝ) ≤ (a:ℝ) by linarith)
    · exact_mod_cast (show (a:ℝ) ≤ ↑⌊Real.sqrt X⌋₊ + 1 by linarith)
  exact mem_product.mpr ⟨hc _ (by linarith [sq_nonneg (z.2 : ℝ)]),
    hc _ (by linarith [sq_nonneg (z.1 : ℝ)])⟩

def countP (X : ℝ) (a : ℤ × ℤ) :=
  letI := Classical.propDecidable;
  ((boxP X).filter (fun w =>
    primeP w ∧ (normP w : ℝ) ≤ X ∧ (w.1 + a.1, w.2 + a.2) ≠ (0, 0) ∧
      sfP (w.1 + a.1, w.2 + a.2))).sum (fun w => Real.log (normP w : ℝ))

lemma countP_eq {X : ℝ} (hx : 0 ≤ X) (a : ℤ × ℤ) : countP X a = count ⌊X⌋₊ (-G a) := by
  apply sum_equiv G
  · intro w
    have hsf : sfP (w.1 + a.1, w.2 + a.2) ↔ gSquarefree (G w - -G a) := by
      rw [sfP_iff,sub_neg_eq_add]
      rfl
    letI dec := Classical.propDecidable
    rw [mem_filter]
    clear dec
    rw [mem_filter, mem_gPrimeBall, Nat.le_floor_iff hx,
      ← normP_real, ← primeP_iff, ← hsf]
    exact ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2.2⟩,
      fun h => ⟨in_box w h.1.2,h.1.1,h.1.2,h.2.1,h.2⟩⟩
  · intro w _
    rw [normP_real]
    rfl

def factorP (a p : ℤ × ℤ) : ℝ :=
  letI := Classical.propDecidable;
  if 0 < p.1 ∧ 0 ≤ p.2 ∧ primeP p ∧ ¬ (∃ q : ℤ × ℤ, mulP p q = a) then
    1 - 1 / ((normP p : ℝ) * ((normP p : ℝ) - 1))
  else 1

lemma prodP_eq (a : ℤ × ℤ) : (∏' p, factorP a p) = ∏' p, factor (-G a) p := by
  rw [← G.tprod_eq (factor (-G a))]
  apply tprod_congr
  intro p
  simp only [factorP, factor, IsPrimaryPrime, IsPrimary, primeP_iff, dvdP, rho,
    dvd_neg, normP_real, sub_eq_add_neg]
  change (if 0 < p.1 ∧ 0 ≤ p.2 ∧ Prime (G p) ∧ ¬ G p ∣ G a then _ else _) =
    (if (0 < p.1 ∧ 0 ≤ p.2) ∧ Prime (G p) then _ else _)
  split_ifs <;> simp_all

end ShiftG
end

open ShiftG

theorem Conjectures.Goldbach.Ms04ShiftedGaussianPrimeSquarefreeEulerLaw : (letI := Classical.propDecidable;
let N_g : ℤ × ℤ → ℤ := fun z => z.1 ^ 2 + z.2 ^ 2
let mul_g : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) := fun z w =>
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
let isPrime_g : (ℤ × ℤ) → Prop := fun pi_g =>
  1 < N_g pi_g ∧ ∀ a b : ℤ × ℤ, mul_g a b = pi_g → N_g a = 1 ∨ N_g b = 1
let isSqFree_g : (ℤ × ℤ) → Prop := fun w =>
  w ≠ (0, 0) ∧ ∀ pi_g : ℤ × ℤ, isPrime_g pi_g →
    ¬ (∃ q : ℤ × ℤ, mul_g (mul_g pi_g pi_g) q = w)
(∀ z : ℤ × ℤ, z ≠ (0, 0) →
  ∃! z0 : ℤ × ℤ, 0 < z0.1 ∧ 0 ≤ z0.2 ∧ ∃ u : ℤ × ℤ, N_g u = 1 ∧ mul_g u z0 = z) ∧
(∀ B0 : ℝ, 0 < B0 →
  ∃ C_B0 : ℝ, 0 < C_B0 ∧
    Filter.Eventually (fun X : ℝ =>
      let R_b : ℤ := ⌊Real.sqrt X⌋₊ + 1
      let box : Finset (ℤ × ℤ) :=
        (Finset.Icc (-R_b) R_b) ×ˢ (Finset.Icc (-R_b) R_b)
      ∀ eta : ℤ × ℤ, eta ≠ (0, 0) → (N_g eta : ℝ) ≤ X →
        let prod_factor : ℤ × ℤ → ℝ := fun p_id =>
          if 0 < p_id.1 ∧ 0 ≤ p_id.2 ∧ isPrime_g p_id ∧ ¬ (∃ q : ℤ × ℤ, mul_g p_id q = eta) then
            1 - 1 / ((N_g p_id : ℝ) * ((N_g p_id : ℝ) - 1))
          else 1
        |(1 / (4 * X)) *
            ((box.filter (fun w =>
              isPrime_g w ∧ (N_g w : ℝ) ≤ X ∧ (w.1 + eta.1, w.2 + eta.2) ≠ (0, 0) ∧
                isSqFree_g (w.1 + eta.1, w.2 + eta.2))).sum
              (fun w => Real.log (N_g w : ℝ))) -
          (∏' p_id : ℤ × ℤ, prod_factor p_id)| ≤
          C_B0 * (Real.log X) ^ (- B0))
      Filter.atTop)) := by
  constructor
  · exact Conjectures.Goldbach.canon_exists_unique
  intro B hB
  obtain ⟨K,hK,h⟩ := ShiftG.uniform B hB
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with X hX
  intro _ _ a _ ha _
  change |1 / (4 * X) * countP X a - (∏' p, factorP a p)| ≤ K * (Real.log X)^(-B)
  rw [countP_eq hX.1.le, prodP_eq]
  apply hX.2
  rw [gnorm_neg]
  apply Nat.le_floor
  rw [← normP_real]
  exact ha
