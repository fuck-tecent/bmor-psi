import Mathlib
import Main
import Conjectures.Goldbach.SingleNPrimeKthPowerGrh
import Conjectures.Goldbach.KcDeviationMomentInequality
import Conjectures.Goldbach.KcDeviationSquaresCount
import Conjectures.Goldbach.KcDeviationHigherPowers.G


open Finset Real MeasureTheory
open SingleN2sMain
open scoped BigOperators
noncomputable section
namespace KcHP

-- @@ sing_mult

/-- The comb summand, a real function of the modulus m. -/
def sing_mult_F (n m : ℕ) : ℝ :=
  (ArithmeticFunction.moebius m : ℝ) ^ 2 * (ramanujanSum m n).re / (Nat.totient m : ℝ) ^ 2

/-- Explicit form of the summand. -/
def sing_mult_g (n m : ℕ) : ℝ :=
  (ArithmeticFunction.moebius m : ℝ) ^ 2 *
    ((ArithmeticFunction.moebius (m / Nat.gcd m n) : ℝ) * (Nat.totient (Nat.gcd m n) : ℝ)) /
      (Nat.totient m : ℝ) ^ 2

theorem sing_mult_F_eq (n m : ℕ) : sing_mult_F n m = sing_mult_g n m := by
  unfold sing_mult_F sing_mult_g
  by_cases hm : Squarefree m
  · rw [ramanujanSum_squarefree hm n]
    simp [Complex.mul_re]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm]
    simp

theorem sing_mult_F_zero (n m : ℕ) (hm : ¬ Squarefree m) : sing_mult_F n m = 0 := by
  unfold sing_mult_F
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hm]
  simp

theorem sing_mult_g_mul (n a b : ℕ) (hab : Nat.Coprime a b) :
    sing_mult_g n (a * b) = sing_mult_g n a * sing_mult_g n b := by
  unfold sing_mult_g
  have hg : Nat.gcd (a * b) n = Nat.gcd a n * Nat.gcd b n := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul n hab, Nat.gcd_comm n a, Nat.gcd_comm n b]
  have hga : Nat.gcd a n ∣ a := Nat.gcd_dvd_left a n
  have hgb : Nat.gcd b n ∣ b := Nat.gcd_dvd_left b n
  have hdiv : a * b / (Nat.gcd a n * Nat.gcd b n) = (a / Nat.gcd a n) * (b / Nat.gcd b n) :=
    (Nat.div_mul_div_comm hga hgb).symm
  have hc1 : Nat.Coprime (a / Nat.gcd a n) (b / Nat.gcd b n) :=
    Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hga)
      (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgb) hab)
  have hc2 : Nat.Coprime (Nat.gcd a n) (Nat.gcd b n) :=
    Nat.Coprime.coprime_dvd_left hga (Nat.Coprime.coprime_dvd_right hgb hab)
  rw [hg, hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc1, Nat.totient_mul hc2,
    Nat.totient_mul hab]
  push_cast
  ring

theorem sing_mult_g_prime (n p : ℕ) (hp : p.Prime) :
    sing_mult_g n p = GoldbachDensity.localTerm n p := by
  have hφ : ((Nat.totient p : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    simp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold sing_mult_g GoldbachDensity.localTerm
  by_cases hd : p ∣ n
  · simp only [hd, ↓reduceIte]
    rw [Nat.gcd_eq_left hd, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp, hφ]
    simp
    field_simp
  · have hcop : Nat.gcd p n = 1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hd
    simp only [hd, ↓reduceIte]
    rw [hcop, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp, hφ]
    simp

theorem sing_mult_coprime_prod (a : ℕ) (t : Finset ℕ) (ha : a.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hat : a ∉ t) : Nat.Coprime a (∏ p ∈ t, p) :=
  Nat.Coprime.prod_right (fun p hp =>
    (Nat.coprime_primes ha (ht p hp)).mpr (fun h => hat (h ▸ hp)))

theorem sing_mult_g_prod (n : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) :
    sing_mult_g n (∏ p ∈ t, p) = ∏ p ∈ t, GoldbachDensity.localTerm n p := by
  induction t using Finset.induction_on with
  | empty => simp [sing_mult_g]
  | insert a t ha ih =>
    have ha' : a.Prime := ht a (Finset.mem_insert_self _ _)
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      sing_mult_g_mul n a _ (sing_mult_coprime_prod a t ha' ht' ha), sing_mult_g_prime n a ha', ih ht']

theorem sing_mult_sqf_prod (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) : Squarefree (∏ p ∈ t, p) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ha' : a.Prime := ht a (Finset.mem_insert_self _ _)
    have ht' : ∀ p ∈ t, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    exact ⟨sing_mult_coprime_prod a t ha' ht' ha, ha'.squarefree, ih ht'⟩

theorem sing_mult_prod_pos (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime) : 0 < ∏ p ∈ t, p :=
  Finset.prod_pos (fun p hp => (ht p hp).pos)

/-- Squarefree sums as sums over sets of primes. -/
theorem sing_mult_sum_sqf (D S : Finset ℕ) (F : ℕ → ℝ) (hS : ∀ p ∈ S, p.Prime)
    (hF : ∀ m, ¬ Squarefree m → F m = 0) (hD : ∀ m ∈ D, Squarefree m → m.primeFactors ⊆ S) :
    ∑ m ∈ D, F m = ∑ t ∈ S.powerset.filter (fun t => (∏ p ∈ t, p) ∈ D), F (∏ p ∈ t, p) := by
  rw [← Finset.sum_filter_of_ne (p := Squarefree) (fun m _ h => by
    by_contra hc
    exact h (hF m hc))]
  apply Finset.sum_nbij' (fun m => m.primeFactors) (fun t => ∏ p ∈ t, p)
  · intro m hm
    have hm' := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hD m hm'.1 hm'.2), ?_⟩
    rw [Nat.prod_primeFactors_of_squarefree hm'.2]
    exact hm'.1
  · intro t ht
    have ht' := Finset.mem_filter.mp ht
    have hsub := Finset.mem_powerset.mp ht'.1
    exact Finset.mem_filter.mpr ⟨ht'.2, sing_mult_sqf_prod t (fun p hp => hS p (hsub hp))⟩
  · intro m hm
    exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hm).2
  · intro t ht
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    exact Nat.primeFactors_prod (fun p hp => hS p (hsub hp))
  · intro m hm
    rw [Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hm).2]



/-- The odd-prime weight 1/(p-1)^2. -/
def sing_mult_w (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1) ^ 2

theorem sing_mult_w_bounds (p : ℕ) (hp : 3 ≤ p) : 0 < sing_mult_w p ∧ sing_mult_w p ≤ 1 / 4 := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  unfold sing_mult_w
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem sing_mult_kC2_ge : (1 / 4 : ℝ) ≤ KcSq.kC2 := by
  have h := KcSq.kC2P_mul_le_kC2 3 (by norm_num)
  have h3 : KcSq.kC2P 3 = 3 / 4 := by
    unfold KcSq.kC2P KcSq.kTwin
    simp [Finset.prod_range_succ]
    norm_num
  rw [h3] at h
  norm_num at h ⊢
  linarith

theorem sing_mult_prod_tw (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    1 / 4 ≤ ∏ p ∈ S, (1 - sing_mult_w p) := by
  have hsub : S ⊆ Finset.range (S.sup id + 1) := by
    intro p hp
    have : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact Finset.mem_range.mpr (by omega)
  have hsplit := Finset.prod_sdiff hsub (f := KcSq.kTwin)
  have hrest : ∏ p ∈ Finset.range (S.sup id + 1) \ S, KcSq.kTwin p ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => (KcSq.kTwin_pos_le p).1.le) (fun p _ => (KcSq.kTwin_pos_le p).2)
  have hSpos : 0 ≤ ∏ p ∈ S, KcSq.kTwin p :=
    Finset.prod_nonneg (fun p _ => (KcSq.kTwin_pos_le p).1.le)
  have hrestpos : 0 ≤ ∏ p ∈ Finset.range (S.sup id + 1) \ S, KcSq.kTwin p :=
    Finset.prod_nonneg (fun p _ => (KcSq.kTwin_pos_le p).1.le)
  have heq : ∏ p ∈ S, KcSq.kTwin p = ∏ p ∈ S, (1 - sing_mult_w p) := by
    apply Finset.prod_congr rfl
    intro p hp
    have h := hS p hp
    unfold KcSq.kTwin sing_mult_w
    rw [ite_eq_left ⟨h.1, by omega⟩]
  have h1 : KcSq.kC2 ≤ KcSq.kC2P (S.sup id) := KcSq.kC2_le_kC2P _
  have h2 : KcSq.kC2P (S.sup id) ≤ ∏ p ∈ S, KcSq.kTwin p := by
    unfold KcSq.kC2P
    rw [← hsplit]
    exact mul_le_of_le_one_left hSpos hrest
  rw [← heq]
  linarith [sing_mult_kC2_ge]

theorem sing_mult_prod_one_add_w (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ∏ p ∈ S, (1 + sing_mult_w p) ≤ 4 := by
  have hY := sing_mult_prod_tw S hS
  have hX : 0 ≤ ∏ p ∈ S, (1 + sing_mult_w p) :=
    Finset.prod_nonneg (fun p hp => by linarith [(sing_mult_w_bounds p (hS p hp).2).1])
  have hXY : (∏ p ∈ S, (1 + sing_mult_w p)) * ∏ p ∈ S, (1 - sing_mult_w p) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_one₀
    · intro p hp
      have h := sing_mult_w_bounds p (hS p hp).2
      nlinarith
    · intro p hp
      have h := sing_mult_w_bounds p (hS p hp).2
      nlinarith
  nlinarith

theorem sing_mult_prod_one_add_2w (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ∏ p ∈ S, (1 + 2 * sing_mult_w p) ≤ 16 := by
  have hY := sing_mult_prod_tw S hS
  have hX : 0 ≤ ∏ p ∈ S, (1 + 2 * sing_mult_w p) :=
    Finset.prod_nonneg (fun p hp => by linarith [(sing_mult_w_bounds p (hS p hp).2).1])
  have hXY : (∏ p ∈ S, (1 + 2 * sing_mult_w p)) * ((∏ p ∈ S, (1 - sing_mult_w p)) *
      ∏ p ∈ S, (1 - sing_mult_w p)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_one₀
    · intro p hp
      have h := sing_mult_w_bounds p (hS p hp).2
      have h1 : 0 ≤ 1 - sing_mult_w p := by linarith
      exact mul_nonneg (by linarith) (mul_nonneg h1 h1)
    · intro p hp
      have h := sing_mult_w_bounds p (hS p hp).2
      nlinarith [mul_pos h.1 h.1]
  have hYY : 1 / 16 ≤ (∏ p ∈ S, (1 - sing_mult_w p)) * ∏ p ∈ S, (1 - sing_mult_w p) := by
    nlinarith
  nlinarith

/-- Telescoping bound for the inverse squares from K on. -/
theorem sing_mult_tele (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / ((K + i : ℕ) : ℝ) ^ 2 ≤ 2 / (K : ℝ) - 2 / ((K + N : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hk : (1 : ℝ) ≤ ((K + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + N)
    have hstep : 1 / ((K + N : ℕ) : ℝ) ^ 2 ≤
        2 / ((K + N : ℕ) : ℝ) - 2 / ((K + (N + 1) : ℕ) : ℝ) := by
      have he : ((K + (N + 1) : ℕ) : ℝ) = ((K + N : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [he]
      set x := ((K + N : ℕ) : ℝ)
      have hx : 0 < x := by linarith
      rw [div_sub_div _ _ hx.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem sing_mult_inv_sq_sum (Z : Finset ℕ) (b Q : ℕ) (hb : 1 ≤ b) (hQ : 1 ≤ Q)
    (hZ : ∀ m ∈ Z, Q < b * m) :
    ∑ m ∈ Z, 1 / (m : ℝ) ^ 2 ≤ 2 * (b : ℝ) / (Q : ℝ) := by
  set K := Q / b + 1 with hKdef
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hKm : ∀ m ∈ Z, K ≤ m := by
    intro m hm
    have h := hZ m hm
    have : Q / b < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [h, mul_comm b m])
    omega
  set N := Z.sup id + 1
  have hsub : Z ⊆ (Finset.range N).image (fun i => K + i) := by
    intro m hm
    have hle : m ≤ Z.sup id := Finset.le_sup (f := id) hm
    refine Finset.mem_image.mpr ⟨m - K, Finset.mem_range.mpr ?_, ?_⟩
    · have := hKm m hm
      omega
    · have := hKm m hm
      omega
  have h1 : ∑ m ∈ Z, 1 / (m : ℝ) ^ 2 ≤ ∑ m ∈ (Finset.range N).image (fun i => K + i), 1 / (m : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [Finset.sum_image (fun x _ y _ h => by simpa using h)] at h1
  have h2 := sing_mult_tele K hK1 N
  have h3 : 0 ≤ 2 / ((K + N : ℕ) : ℝ) := by positivity
  have hKQ : Q < b * K := Nat.lt_mul_div_succ Q (by omega)
  have hKQ' : (Q : ℝ) ≤ (b : ℝ) * (K : ℝ) := by exact_mod_cast hKQ.le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h4 : 2 / (K : ℝ) ≤ 2 * (b : ℝ) / (Q : ℝ) := by
    rw [div_le_div_iff₀ hK0 hQ0]
    linarith
  linarith

/-- Tail of the sum of 1/phi(m)^2 over odd squarefree m with prime factors in S. -/
theorem sing_mult_tail (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ t ∈ S.powerset.filter (fun t => Q < ∏ p ∈ t, p), ∏ p ∈ t, sing_mult_w p ≤ 32 / (Q : ℝ) := by
  set A := S.powerset.filter (fun t => Q < ∏ p ∈ t, p) with hA
  set h : ℕ → ℝ := fun p => (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 with hhdef
  set k : Finset ℕ → ℝ := fun t => ((∏ p ∈ t, p : ℕ) : ℝ) with hkdef
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk : ∀ t, k t = ∏ p ∈ t, (p : ℝ) := fun t => by simp [k]
  have hh0 : ∀ p ∈ S, 0 ≤ h p := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
    simp only [h]
    apply div_nonneg <;> nlinarith
  have hi : ∀ t ∈ A, ∏ p ∈ t, sing_mult_w p = ∑ u ∈ t.powerset, (∏ p ∈ u, h p) / k t ^ 2 := by
    intro t ht
    have htS : t ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    have hfac : ∀ p ∈ t, sing_mult_w p = (1 + h p) * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p (htS hp)).2
      have hne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hne' : (p : ℝ) ≠ 0 := by linarith
      simp only [sing_mult_w, h]
      field_simp
      ring
    have hpk : ∏ p ∈ t, (1 / (p : ℝ) ^ 2) = 1 / k t ^ 2 := by
      rw [hk, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_one_add, hpk, mul_one_div,
      Finset.sum_div]
  have hsum2 : ∑ t ∈ A, ∑ u ∈ t.powerset, (∏ p ∈ u, h p) / k t ^ 2 =
      ∑ u ∈ S.powerset, ∑ t ∈ A.filter (fun t => u ⊆ t), (∏ p ∈ u, h p) / k t ^ 2 := by
    apply Finset.sum_comm'
    intro t u
    constructor
    · rintro ⟨htA, hu⟩
      exact ⟨Finset.mem_filter.mpr ⟨htA, Finset.mem_powerset.mp hu⟩,
        Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hu).trans
          (Finset.mem_powerset.mp (Finset.mem_filter.mp htA).1))⟩
    · rintro ⟨ht, _⟩
      exact ⟨(Finset.mem_filter.mp ht).1, Finset.mem_powerset.mpr (Finset.mem_filter.mp ht).2⟩
  have hiii : ∀ u ∈ S.powerset, ∑ t ∈ A.filter (fun t => u ⊆ t), (∏ p ∈ u, h p) / k t ^ 2 ≤
      (2 / (Q : ℝ)) * ∏ p ∈ u, (h p / (p : ℝ)) := by
    intro u hu
    have huS := Finset.mem_powerset.mp hu
    have hu_pr : ∀ p ∈ u, p.Prime := fun p hp => (hS p (huS hp)).1
    set b := ∏ p ∈ u, p with hbdef
    have hb : 1 ≤ b := sing_mult_prod_pos u hu_pr
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    have hHu : 0 ≤ ∏ p ∈ u, h p := Finset.prod_nonneg (fun p hp => hh0 p (huS hp))
    have hkt : ∀ t ∈ A.filter (fun t => u ⊆ t), k t = (b : ℝ) * ((∏ p ∈ t \ u, p : ℕ) : ℝ) := by
      intro t ht
      have hut := (Finset.mem_filter.mp ht).2
      simp only [k, hbdef]
      rw [← Finset.prod_sdiff hut]
      push_cast
      ring
    have hrw : ∑ t ∈ A.filter (fun t => u ⊆ t), (∏ p ∈ u, h p) / k t ^ 2 =
        ((∏ p ∈ u, h p) / (b : ℝ) ^ 2) *
          ∑ t ∈ A.filter (fun t => u ⊆ t), 1 / ((∏ p ∈ t \ u, p : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [hkt t ht]
      ring
    have himg : ∑ t ∈ A.filter (fun t => u ⊆ t), 1 / ((∏ p ∈ t \ u, p : ℕ) : ℝ) ^ 2 =
        ∑ m ∈ (A.filter (fun t => u ⊆ t)).image (fun t => ∏ p ∈ t \ u, p), 1 / (m : ℝ) ^ 2 := by
      rw [Finset.sum_image]
      intro t1 ht1 t2 ht2 heq
      have ht1' := Finset.mem_filter.mp ht1
      have ht2' := Finset.mem_filter.mp ht2
      have ht1S := Finset.mem_powerset.mp (Finset.mem_filter.mp ht1'.1).1
      have ht2S := Finset.mem_powerset.mp (Finset.mem_filter.mp ht2'.1).1
      have hpf := congrArg Nat.primeFactors heq
      simp only at hpf
      rw [Nat.primeFactors_prod (fun p hp => (hS p (ht1S (Finset.sdiff_subset hp))).1),
        Nat.primeFactors_prod (fun p hp => (hS p (ht2S (Finset.sdiff_subset hp))).1)] at hpf
      rw [← Finset.union_sdiff_of_subset ht1'.2, ← Finset.union_sdiff_of_subset ht2'.2, hpf]
    have hZ := sing_mult_inv_sq_sum ((A.filter (fun t => u ⊆ t)).image (fun t => ∏ p ∈ t \ u, p))
      b Q hb hQ (by
        intro m hm
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
        have hQt := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        rw [← Finset.prod_sdiff (Finset.mem_filter.mp ht).2] at hQt
        rw [mul_comm]
        exact hQt)
    have hcoef : 0 ≤ (∏ p ∈ u, h p) / (b : ℝ) ^ 2 := by positivity
    have hdiv : (∏ p ∈ u, h p) / (b : ℝ) = ∏ p ∈ u, (h p / (p : ℝ)) := by
      rw [hbdef, Nat.cast_prod, ← Finset.prod_div_distrib]
    rw [hrw, himg]
    calc ((∏ p ∈ u, h p) / (b : ℝ) ^ 2) *
          ∑ m ∈ (A.filter (fun t => u ⊆ t)).image (fun t => ∏ p ∈ t \ u, p), 1 / (m : ℝ) ^ 2
        ≤ ((∏ p ∈ u, h p) / (b : ℝ) ^ 2) * (2 * (b : ℝ) / (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hZ hcoef
      _ = (2 / (Q : ℝ)) * ((∏ p ∈ u, h p) / (b : ℝ)) := by
          field_simp
      _ = (2 / (Q : ℝ)) * ∏ p ∈ u, (h p / (p : ℝ)) := by rw [hdiv]
  have hfin : ∏ p ∈ S, (1 + h p / (p : ℝ)) ≤ 16 := by
    refine le_trans (Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_))
      (sing_mult_prod_one_add_2w S hS)
    · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
      have := hh0 p hp
      have : 0 ≤ h p / (p : ℝ) := by positivity
      linarith
    · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
      have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
      simp only [h, sing_mult_w]
      rw [div_div, mul_one_div, add_le_add_iff_left,
        div_le_div_iff₀ (by positivity) hpos]
      nlinarith
  rw [Finset.sum_congr rfl hi, hsum2]
  calc ∑ u ∈ S.powerset, ∑ t ∈ A.filter (fun t => u ⊆ t), (∏ p ∈ u, h p) / k t ^ 2
      ≤ ∑ u ∈ S.powerset, (2 / (Q : ℝ)) * ∏ p ∈ u, (h p / (p : ℝ)) := Finset.sum_le_sum hiii
    _ = (2 / (Q : ℝ)) * ∏ p ∈ S, (1 + h p / (p : ℝ)) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ (2 / (Q : ℝ)) * 16 := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 32 / (Q : ℝ) := by ring

/-- Tail and total bounds when one prime r carries the larger weight 1/(r-1). -/
theorem sing_mult_tail_r (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (r : ℕ) (hr : 2 ≤ r)
    (f : ℕ → ℝ) (hf0 : ∀ p, 0 ≤ f p) (hfw : ∀ p ∈ S, p ≠ r → f p = sing_mult_w p)
    (hfr : f r ≤ 2 / (r : ℝ)) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ t ∈ S.powerset.filter (fun t => Q < ∏ p ∈ t, p), ∏ p ∈ t, f p ≤ 32 / (Q : ℝ) + 8 / (r : ℝ) ∧
      ∏ p ∈ S, (1 + f p) ≤ 8 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hfr1 : f r ≤ 1 := le_trans hfr (by rw [div_le_one hr0]; exact hr2)
  have hpos8 : (0 : ℝ) ≤ 8 / (r : ℝ) := by positivity
  by_cases hrS : r ∈ S
  · set S0 := S.erase r with hS0def
    have hS0 : ∀ p ∈ S0, p.Prime ∧ 3 ≤ p := fun p hp => hS p (Finset.mem_of_mem_erase hp)
    have hfw0 : ∀ p ∈ S0, f p = sing_mult_w p := fun p hp =>
      hfw p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
    have hSeq : S = insert r S0 := (Finset.insert_erase hrS).symm
    have hrn : r ∉ S0 := Finset.notMem_erase r S
    have hP0 := sing_mult_prod_one_add_w S0 hS0
    have hP0nn : 0 ≤ ∏ p ∈ S0, (1 + sing_mult_w p) :=
      Finset.prod_nonneg (fun p hp => by linarith [(sing_mult_w_bounds p (hS0 p hp).2).1])
    constructor
    · rw [hSeq, Finset.sum_filter, Finset.sum_powerset_insert hrn]
      have h1 : ∑ t ∈ S0.powerset, (if Q < ∏ p ∈ t, p then ∏ p ∈ t, f p else 0) ≤ 32 / (Q : ℝ) := by
        rw [← Finset.sum_filter]
        calc ∑ t ∈ S0.powerset.filter (fun t => Q < ∏ p ∈ t, p), ∏ p ∈ t, f p
            = ∑ t ∈ S0.powerset.filter (fun t => Q < ∏ p ∈ t, p), ∏ p ∈ t, sing_mult_w p :=
              Finset.sum_congr rfl (fun t ht => Finset.prod_congr rfl (fun p hp =>
                hfw0 p (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp)))
          _ ≤ 32 / (Q : ℝ) := sing_mult_tail S0 hS0 Q hQ
      have h2 : ∑ t ∈ S0.powerset,
          (if Q < ∏ p ∈ insert r t, p then ∏ p ∈ insert r t, f p else 0) ≤ 8 / (r : ℝ) := by
        calc ∑ t ∈ S0.powerset,
              (if Q < ∏ p ∈ insert r t, p then ∏ p ∈ insert r t, f p else 0)
            ≤ ∑ t ∈ S0.powerset, ∏ p ∈ insert r t, f p := by
              apply Finset.sum_le_sum
              intro t _
              split_ifs
              · exact le_rfl
              · exact Finset.prod_nonneg (fun p _ => hf0 p)
          _ = ∑ t ∈ S0.powerset, f r * ∏ p ∈ t, sing_mult_w p := by
              apply Finset.sum_congr rfl
              intro t ht
              rw [Finset.prod_insert (fun h => hrn (Finset.mem_powerset.mp ht h)),
                Finset.prod_congr rfl (fun p hp => hfw0 p (Finset.mem_powerset.mp ht hp))]
          _ = f r * ∏ p ∈ S0, (1 + sing_mult_w p) := by
              rw [← Finset.mul_sum, Finset.prod_one_add]
          _ ≤ (2 / (r : ℝ)) * 4 := mul_le_mul hfr hP0 hP0nn (by positivity)
          _ = 8 / (r : ℝ) := by ring
      linarith
    · rw [hSeq, Finset.prod_insert hrn,
        Finset.prod_congr rfl (fun p hp => by rw [hfw0 p hp])]
      calc (1 + f r) * ∏ p ∈ S0, (1 + sing_mult_w p) ≤ 2 * 4 :=
            mul_le_mul (by linarith) hP0 hP0nn (by norm_num)
        _ = 8 := by norm_num
  · have hfw' : ∀ p ∈ S, f p = sing_mult_w p := fun p hp => hfw p hp (fun h => hrS (h ▸ hp))
    constructor
    · calc ∑ t ∈ S.powerset.filter (fun t => Q < ∏ p ∈ t, p), ∏ p ∈ t, f p
          = ∑ t ∈ S.powerset.filter (fun t => Q < ∏ p ∈ t, p), ∏ p ∈ t, sing_mult_w p :=
            Finset.sum_congr rfl (fun t ht => Finset.prod_congr rfl (fun p hp =>
              hfw' p (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp)))
        _ ≤ 32 / (Q : ℝ) := sing_mult_tail S hS Q hQ
        _ ≤ 32 / (Q : ℝ) + 8 / (r : ℝ) := by linarith
    · rw [Finset.prod_congr rfl (fun p hp => by rw [hfw' p hp])]
      linarith [sing_mult_prod_one_add_w S hS]

/-- Singular series of M r^d against the comb truncation with modulus M. -/
theorem sing_mult : ∃ C : ℝ, 0 < C ∧ ∀ (M Q r d : ℕ), 2 ≤ M → Even M → 1 ≤ Q → Nat.Prime r → 1 ≤ d →
    |KcSq.kS (M * r ^ d) - Strunc M Q (M * r ^ d)| ≤
      C * Real.log ((M : ℝ) + 2) * (1 / (Q : ℝ) + 1 / (r : ℝ)) := by
  refine ⟨400, by norm_num, ?_⟩
  intro M Q r d hM hMe hQ hr hd
  have hr2 := hr.two_le
  have hrpos : 0 < r ^ d := pow_pos hr.pos d
  have hMn : M ≤ M * r ^ d := Nat.le_mul_of_pos_right M hrpos
  have hrn : r ∣ M * r ^ d :=
    dvd_trans (dvd_pow_self r (by omega)) (dvd_mul_left _ _)
  set n := M * r ^ d with hn_def
  have hn0 : 0 < n := Nat.mul_pos (by omega) hrpos
  have hne : Even n := hMe.mul_right _
  set P := n + 112 * Q with hPdef
  have hP2 : 2 ≤ P := by omega
  have hnP : n ≤ P ^ 4 := le_trans (by omega : n ≤ P) (Nat.le_self_pow (by norm_num) P)
  have hdvdn : ∀ p, p.Prime → p ∣ n → p ∣ M ∨ p = r := by
    intro p hp hpn
    rcases (Nat.Prime.dvd_mul hp).mp hpn with h | h
    · exact Or.inl h
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h))
  set S := (GoldbachDensity.primesThrough P).filter (fun p => ¬ p ∣ M) with hSdef
  have hSmem : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ M := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := (Finset.mem_filter.mp h1).2
    refine ⟨hpp, ?_, h2⟩
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ even_iff_two_dvd.mp hMe)
    have := hpp.two_le
    omega
  have hPF : (GoldbachDensity.primesThrough P).filter (fun p => p ∣ M) = M.primeFactors := by
    ext p
    simp only [Finset.mem_filter, GoldbachDensity.primesThrough, Finset.mem_range,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp⟩, hdv⟩
      exact ⟨hp, hdv, by omega⟩
    · rintro ⟨hp, hdv, _⟩
      have := Nat.le_of_dvd (by omega) hdv
      exact ⟨⟨by omega, hp⟩, hdv⟩
  -- the local factor L
  set L := localSingSeries M n with hLdef
  have hLsum : L = ∑ u ∈ M.divisors, sing_mult_F n u := by
    rw [hLdef]
    unfold localSingSeries
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Complex.re_ofReal_mul]
    unfold sing_mult_F
    ring
  have hDM : ∀ m ∈ M.divisors, Squarefree m → m.primeFactors ⊆ M.primeFactors :=
    fun m hm _ => Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hm) (by omega)
  have hLprod : L = ∏ p ∈ M.primeFactors, (1 + GoldbachDensity.localTerm n p) := by
    rw [hLsum, sing_mult_sum_sqf M.divisors M.primeFactors (sing_mult_F n)
      (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun m hm => sing_mult_F_zero n m hm) hDM,
      Finset.prod_one_add]
    rw [Finset.filter_true_of_mem]
    · apply Finset.sum_congr rfl
      intro t ht
      rw [sing_mult_F_eq, sing_mult_g_prod n t
        (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp))]
    · intro t ht
      have hsub := Finset.mem_powerset.mp ht
      refine Nat.mem_divisors.mpr ⟨dvd_trans ?_ (Nat.prod_primeFactors_dvd M), by omega⟩
      exact Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
  have hLterm : ∀ u ∈ M.divisors, sing_mult_F n u =
      (ArithmeticFunction.moebius u : ℝ) ^ 2 / (Nat.totient u : ℝ) := by
    intro u hu
    have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
    have hun : u ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hu) (dvd_mul_right M _)
    have hφ : (0 : ℝ) < (Nat.totient u : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hu0
    rw [sing_mult_F_eq]
    unfold sing_mult_g
    rw [Nat.gcd_eq_left hun, Nat.div_self hu0]
    simp
    field_simp
  have hLnn : 0 ≤ L := by
    rw [hLsum]
    apply Finset.sum_nonneg
    intro u hu
    rw [hLterm u hu]
    positivity
  have hLle : L ≤ 12 * Real.log ((M : ℝ) + 2) := by
    rw [hLsum, Finset.sum_congr rfl hLterm]
    have hsub : M.divisors ⊆ Finset.Icc 1 M := by
      intro u hu
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu, Nat.divisor_le hu⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun m => (ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ))
      (fun _ _ _ => by positivity)
    have h2 := sum_mu_sq_div_totient_le hM
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have h3 : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 2) := Real.log_le_log hM0 (by linarith)
    linarith
  -- the coprime part E
  set E := ∏ p ∈ S, (1 + GoldbachDensity.localTerm n p) with hEdef
  have hall : ∏ p ∈ GoldbachDensity.primesThrough P, (1 + GoldbachDensity.localTerm n p) = L * E := by
    rw [← Finset.prod_filter_mul_prod_filter_not (GoldbachDensity.primesThrough P) (fun p => p ∣ M),
      hPF, hLprod]
  have hfw : ∀ p ∈ S, p ≠ r → |GoldbachDensity.localTerm n p| = sing_mult_w p := by
    intro p hp hpr
    obtain ⟨hpp, hp3, hpM⟩ := hSmem p hp
    have hpn : ¬ p ∣ n := fun h => by
      rcases hdvdn p hpp h with h' | h'
      · exact hpM h'
      · exact hpr h'
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    unfold GoldbachDensity.localTerm sing_mult_w
    simp only [hpn, ↓reduceIte]
    have hq : (0:ℝ) < ((p:ℝ) - 1) ^ 2 := by nlinarith
    rw [neg_div, abs_neg, abs_of_pos (one_div_pos.mpr hq)]
  have hfr : |GoldbachDensity.localTerm n r| ≤ 2 / (r : ℝ) := by
    have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    unfold GoldbachDensity.localTerm
    simp only [hrn, ↓reduceIte]
    have hq : (0:ℝ) < (r:ℝ) - 1 := by linarith
    rw [abs_of_pos (one_div_pos.mpr hq)]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨htail, hprod8⟩ := sing_mult_tail_r S (fun p hp => ⟨(hSmem p hp).1, (hSmem p hp).2.1⟩)
    r hr2 (fun p => |GoldbachDensity.localTerm n p|) (fun p => abs_nonneg _) hfw hfr Q hQ
  have hE8 : |E| ≤ 8 := by
    rw [hEdef, Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p _ => ?_)) hprod8
    calc |1 + GoldbachDensity.localTerm n p| ≤ |(1 : ℝ)| + |GoldbachDensity.localTerm n p| :=
          abs_add_le _ _
      _ = 1 + |GoldbachDensity.localTerm n p| := by rw [abs_one]
  -- the truncated coprime part T
  set D := (Finset.Icc 1 Q).filter (fun m => Nat.Coprime m M) with hDdef
  set T := ∑ m ∈ D, sing_mult_F n m with hTdef
  have hStrunc : Strunc M Q n = L * T := rfl
  have hD2 : ∀ m ∈ D, Squarefree m → m.primeFactors ⊆ S := by
    intro m hm _ p hp
    obtain ⟨hmI, hcop⟩ := Finset.mem_filter.mp hm
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hm1 := Finset.mem_Icc.mp hmI
    have hple := Nat.le_of_dvd (by omega) hpm
    have hnot : ¬ p ∣ M :=
      (Nat.Prime.coprime_iff_not_dvd hpp).mp (Nat.Coprime.coprime_dvd_left hpm hcop)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp⟩, hnot⟩
  have hTsum : T = ∑ t ∈ S.powerset.filter (fun t => (∏ p ∈ t, p) ∈ D),
      ∏ p ∈ t, GoldbachDensity.localTerm n p := by
    rw [hTdef, sing_mult_sum_sqf D S (sing_mult_F n) (fun p hp => (hSmem p hp).1)
      (fun m hm => sing_mult_F_zero n m hm) hD2]
    apply Finset.sum_congr rfl
    intro t ht
    rw [sing_mult_F_eq, sing_mult_g_prod n t (fun p hp =>
      (hSmem p (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp)).1)]
  have hEsum : E = ∑ t ∈ S.powerset, ∏ p ∈ t, GoldbachDensity.localTerm n p :=
    Finset.prod_one_add S
  have hsubQ : S.powerset.filter (fun t => ¬ (∏ p ∈ t, p) ∈ D) ⊆
      S.powerset.filter (fun t => Q < ∏ p ∈ t, p) := by
    intro t ht
    obtain ⟨htS, hnD⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htS, ?_⟩
    have hsub := Finset.mem_powerset.mp htS
    have hpos := sing_mult_prod_pos t (fun p hp => (hSmem p (hsub hp)).1)
    have hcop : Nat.Coprime (∏ p ∈ t, p) M := Nat.Coprime.prod_left (fun p hp =>
      (Nat.Prime.coprime_iff_not_dvd (hSmem p (hsub hp)).1).mpr (hSmem p (hsub hp)).2.2)
    by_contra hc
    exact hnD (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hcop⟩)
  have hET : |E - T| ≤ 32 / (Q : ℝ) + 8 / (r : ℝ) := by
    rw [hEsum, hTsum, ← Finset.sum_filter_add_sum_filter_not S.powerset
      (fun t => (∏ p ∈ t, p) ∈ D), add_sub_cancel_left]
    calc |∑ t ∈ S.powerset.filter (fun t => ¬ (∏ p ∈ t, p) ∈ D),
            ∏ p ∈ t, GoldbachDensity.localTerm n p|
        ≤ ∑ t ∈ S.powerset.filter (fun t => ¬ (∏ p ∈ t, p) ∈ D),
            |∏ p ∈ t, GoldbachDensity.localTerm n p| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t ∈ S.powerset.filter (fun t => ¬ (∏ p ∈ t, p) ∈ D),
            ∏ p ∈ t, |GoldbachDensity.localTerm n p| :=
          Finset.sum_congr rfl (fun t _ => Finset.abs_prod _ _)
      _ ≤ ∑ t ∈ S.powerset.filter (fun t => Q < ∏ p ∈ t, p),
            ∏ p ∈ t, |GoldbachDensity.localTerm n p| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubQ
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => abs_nonneg _))
      _ ≤ 32 / (Q : ℝ) + 8 / (r : ℝ) := htail
  -- comparison with the full singular series
  have hcmp := KcSq.singular_compare n P hn0 hne hP2 hnP
  rw [hall] at hcmp
  rw [hStrunc]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hPQ : (112 : ℝ) * Q ≤ P := by exact_mod_cast (by omega : 112 * Q ≤ P)
  have hLE : L * E ≤ 8 * L := by
    have := le_abs_self E
    nlinarith
  have hkey : |KcSq.kS n - L * T| ≤ |KcSq.kS n - L * E| + L * |E - T| := by
    have he : KcSq.kS n - L * T = (KcSq.kS n - L * E) + L * (E - T) := by ring
    rw [he]
    calc |(KcSq.kS n - L * E) + L * (E - T)| ≤ |KcSq.kS n - L * E| + |L * (E - T)| :=
          abs_add_le _ _
      _ = |KcSq.kS n - L * E| + L * |E - T| := by rw [abs_mul, abs_of_nonneg hLnn]
  have h1 : 14 / (P : ℝ) * (L * E) ≤ L * (1 / (Q : ℝ)) := by
    rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ hP0 hQ0]
    nlinarith [mul_le_mul_of_nonneg_right hLE hQ0.le, mul_le_mul_of_nonneg_left hPQ hLnn]
  have hx : 0 ≤ 1 / (Q : ℝ) := by positivity
  have hy : 0 ≤ 1 / (r : ℝ) := by positivity
  have hG : 0 ≤ Real.log ((M : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)])
  have hET' : |E - T| ≤ 32 * (1 / (Q : ℝ)) + 8 * (1 / (r : ℝ)) := by
    have e1 : 32 / (Q : ℝ) = 32 * (1 / (Q : ℝ)) := by ring
    have e2 : 8 / (r : ℝ) = 8 * (1 / (r : ℝ)) := by ring
    rw [← e1, ← e2]
    exact hET
  have h2 : L * |E - T| ≤ L * (32 * (1 / (Q : ℝ)) + 8 * (1 / (r : ℝ))) :=
    mul_le_mul_of_nonneg_left hET' hLnn
  have h3 : L * (1 / (Q : ℝ)) + L * (32 * (1 / (Q : ℝ)) + 8 * (1 / (r : ℝ))) ≤
      L * (33 * (1 / (Q : ℝ) + 1 / (r : ℝ))) := by
    have e : L * (33 * (1 / (Q : ℝ) + 1 / (r : ℝ))) -
        (L * (1 / (Q : ℝ)) + L * (32 * (1 / (Q : ℝ)) + 8 * (1 / (r : ℝ)))) =
        25 * (L * (1 / (r : ℝ))) := by ring
    linarith [mul_nonneg hLnn hy]
  have h4 : L * (33 * (1 / (Q : ℝ) + 1 / (r : ℝ))) ≤
      (12 * Real.log ((M : ℝ) + 2)) * (33 * (1 / (Q : ℝ) + 1 / (r : ℝ))) :=
    mul_le_mul_of_nonneg_right hLle (by positivity)
  have h5 : (12 * Real.log ((M : ℝ) + 2)) * (33 * (1 / (Q : ℝ) + 1 / (r : ℝ))) ≤
      400 * Real.log ((M : ℝ) + 2) * (1 / (Q : ℝ) + 1 / (r : ℝ)) := by
    have e : 400 * Real.log ((M : ℝ) + 2) * (1 / (Q : ℝ) + 1 / (r : ℝ)) -
        (12 * Real.log ((M : ℝ) + 2)) * (33 * (1 / (Q : ℝ) + 1 / (r : ℝ))) =
        4 * (Real.log ((M : ℝ) + 2) * (1 / (Q : ℝ) + 1 / (r : ℝ))) := by ring
    linarith [mul_nonneg hG (add_nonneg hx hy)]
  linarith

end KcHP
end
