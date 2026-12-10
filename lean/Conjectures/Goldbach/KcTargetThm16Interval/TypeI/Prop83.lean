import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.TypeI.Prop83Helpers
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks

/-!
Proposition 8.3 (Type I part, Karalis-Cleveland Sections 8.3 and 10.3):
Evaluates `T1(F_log) - T2(F_log)` for `F_log(v) = V^(-1) * sum_{a in A, q prime, aq = N - v} log q * 1_J(v)`
uniformly in `eta in [L^(-gamma0), 1/2]`, `J subset [eta N, (1 - eta) N]`, and admissible families `A`.
-/

namespace KcThm16.TypeI

open Finset Filter Topology ArithmeticFunction KcThm16 KcThm16.MinRed
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable section

/-- Real rough indicator `Rz(z, n) = 1` iff all prime factors of `n` exceed `z`. -/
def RzR (z : ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0

lemma RzR_eq_iff_Z {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    RzR z n = if ∀ p ∈ n.primeFactors, ⌊z⌋₊ < p then 1 else 0 := by
  unfold RzR
  have hiff : (∀ p ∈ n.primeFactors, z < (p : ℝ)) ↔ (∀ p ∈ n.primeFactors, ⌊z⌋₊ < p) :=
    forall₂_congr fun p _ => (Nat.floor_lt hz).symm
  simp only [hiff]

lemma RzR_mul {z : ℝ} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    RzR z (a * b) = RzR z a * RzR z b := by
  unfold RzR
  rw [Nat.primeFactors_mul ha hb]
  by_cases h1 : ∀ p ∈ a.primeFactors, z < (p : ℝ)
  · by_cases h2 : ∀ p ∈ b.primeFactors, z < (p : ℝ)
    · rw [if_pos, if_pos h1, if_pos h2, mul_one]
      intro p hp; rcases Finset.mem_union.mp hp with hp | hp <;> [exact h1 p hp; exact h2 p hp]
    · rw [if_neg, if_pos h1, if_neg h2, mul_zero]
      intro h; exact h2 fun p hp => h p (Finset.mem_union_right _ hp)
  · rw [if_neg, if_neg h1, zero_mul]
    intro h; exact h1 fun p hp => h p (Finset.mem_union_left _ hp)

/-- Existence of a unique coprime residue class solving `a * q ≡ N (mod m)`. -/
lemma coprime_congr_class {N a m : ℕ} (hm : 0 < m) (hca : Nat.Coprime a m) (hcN : Nat.Coprime N m) :
    ∃ c : ℕ, Nat.Coprime c m ∧ ∀ q : ℕ, a * q ≤ N → (m ∣ N - a * q ↔ q % m = c % m) := by
  haveI : NeZero m := ⟨by omega⟩
  let uA : (ZMod m)ˣ := ZMod.unitOfCoprime a hca
  let cZ : ZMod m := (N : ZMod m) * (uA⁻¹ : (ZMod m)ˣ)
  let c : ℕ := cZ.val
  have hc_cast : (c : ZMod m) = cZ := ZMod.natCast_zmod_val cZ
  have hc_unit : IsUnit (c : ZMod m) := by
    rw [hc_cast]
    have hN_u : IsUnit (N : ZMod m) := (ZMod.isUnit_iff_coprime N m).mpr hcN
    exact hN_u.mul (Units.isUnit uA⁻¹)
  have hcm : Nat.Coprime c m := (ZMod.isUnit_iff_coprime c m).mp hc_unit
  refine ⟨c, hcm, fun q hq => ?_⟩
  have h1 : m ∣ N - a * q ↔ ((N - a * q : ℕ) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff (N - a * q) m).symm
  rw [h1, Nat.cast_sub hq, Nat.cast_mul, sub_eq_zero]
  have h2 : (N : ZMod m) = (a : ZMod m) * (q : ZMod m) ↔ (q : ZMod m) = (c : ZMod m) := by
    rw [hc_cast]
    have ha_eq : (a : ZMod m) = (uA : ZMod m) := rfl
    rw [ha_eq]
    constructor
    · intro h
      have := congrArg (fun x => x * (uA⁻¹ : ZMod m)) h
      change (N : ZMod m) * (↑(uA⁻¹) : ZMod m) = (uA * (q : ZMod m)) * (↑(uA⁻¹) : ZMod m) at this
      rw [mul_comm (uA : ZMod m) (q : ZMod m), mul_assoc, Units.mul_inv, mul_one] at this
      exact this.symm
    · intro h
      rw [h]; dsimp only [cZ]; rw [mul_left_comm, Units.mul_inv, mul_one]
  rw [h2, ZMod.natCast_eq_natCast_iff']

open Classical in
/-- Family size and mass bounds for an admissible family `Family N k lam B0 theta2`. -/
lemma family_basic_bounds {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hk : 1 ≤ k) (hB : 2 ≤ B₀) (hθ₂0 : 0 < θ₂) (hθ₂ : θ₂ < 1 / 2)
    (hN : 3 ≤ N) (hL : Real.exp 20 ≤ Real.log (N : ℝ))
    (hF : Family N k lam B₀ θ₂) :
    let L := Real.log (N : ℝ)
    let A := (Finset.Icc 1 N).filter (InA N k lam)
    (∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) ∧ Nat.Coprime a N ∧
      ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (2 * L ^ θ₂)) ∧
    (A.card : ℝ) ≤ Real.exp (3 * L ^ θ₂) ∧
    (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) = Vmass N k lam ∧
    (1 / 30 : ℝ) ^ k ≤ Vmass N k lam ∧ Vmass N k lam ≤ (6 : ℝ) ^ k := by
  dsimp only
  set L := Real.log (N : ℝ)
  set A := (Finset.Icc 1 N).filter (InA N k lam)
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF (by linarith) hN hij
  have hfl := family_large hF hB hθ₂ hL
  have hN4 : 4 ≤ N := by
    by_contra hn
    have heq : N = 3 := by omega
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have hL3 : L = Real.log 3 := by dsimp only [L]; rw [heq]; norm_num
    linarith only [exp_twenty_ge, hlog, hL, hL3]
  have hmass := (Vi_bounds hF (by linarith only [hB]) hN4 hfl.1 hfl.2.1 hfl.2.2).2
  -- Sum of lam(i+1) over i : Fin k is <= (7/6) * lam k <= (7/6) * L^θ₂
  have hsum_lam : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (3 / 2 : ℝ) * L ^ θ₂ := by
    have hpow : ∀ i : Fin k, lam ((i : ℕ) + 1) ≤ (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k := by
      intro i
      have hrec : ∀ d : ℕ, ∀ m : ℕ, 1 ≤ m → m + d ≤ k →
          lam m ≤ (1 / 7 : ℝ) ^ d * lam (m + d) := by
        intro d
        induction d with
        | zero => intro m _ _; simp
        | succ d ih =>
          intro m hm hmd
          have h7 := hF.2.2 m hm (by omega)
          have hstep := ih (m + 1) (by omega) (by omega)
          have hrew : m + 1 + d = m + (d + 1) := by omega
          rw [hrew] at hstep
          have h1 : lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := by linarith
          calc lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := h1
            _ ≤ (1 / 7 : ℝ) * ((1 / 7 : ℝ) ^ d * lam (m + (d + 1))) :=
                mul_le_mul_of_nonneg_left hstep (by norm_num)
            _ = (1 / 7 : ℝ) ^ (d + 1) * lam (m + (d + 1)) := by rw [pow_succ']; ring
      have h1 := hrec (k - 1 - (i : ℕ)) ((i : ℕ) + 1) (by omega) (by omega)
      have heq : (i : ℕ) + 1 + (k - 1 - (i : ℕ)) = k := by omega
      rwa [heq] at h1
    have hlamk_nn : 0 ≤ lam k :=
      le_trans (lam_one_pos hF (by linarith) hN).le (lam_one_le hF (by linarith) hN k hk le_rfl)
    have hgeom : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) ≤ 3 / 2 := by
      have hbij : ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) =
          ∑ j ∈ Finset.range k, (1 / 7 : ℝ) ^ j := by
        refine Finset.sum_bij (fun i _ => k - 1 - (i : ℕ)) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_range.mpr (by omega)
        · intro i₁ _ i₂ _ h; ext; omega
        · intro j hj
          have hjk := Finset.mem_range.mp hj
          exact ⟨⟨k - 1 - j, by omega⟩, Finset.mem_univ _, by change k - 1 - (k - 1 - j) = j; omega⟩
        · intro _ _; rfl
      rw [hbij, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
      have hnn : 0 ≤ (1 / 7 : ℝ) ^ k := by positivity
      linarith only [hnn]
    calc ∑ i : Fin k, lam ((i : ℕ) + 1)
        ≤ ∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ)) * lam k := Finset.sum_le_sum fun i _ => hpow i
      _ = (∑ i : Fin k, (1 / 7 : ℝ) ^ (k - 1 - (i : ℕ))) * lam k := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 / 2 : ℝ) * lam k := mul_le_mul_of_nonneg_right hgeom hlamk_nn
      _ ≤ (3 / 2 : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (by norm_num)
  have ha_props : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ Real.exp (3 * L ^ θ₂) ∧ Nat.Coprime a N ∧
      ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Real.exp (2 * L ^ θ₂) := by
    intro a ha
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have haA := (Finset.mem_filter.mp ha).2
    obtain ⟨f, hf, rfl⟩ := (inA_iff_prod hdisj a).mp haA
    refine ⟨haI.1, ?_, ?_, ?_⟩
    · calc ((∏ i : Fin k, f i : ℕ) : ℝ)
          = ∏ i : Fin k, (f i : ℝ) := by push_cast; rfl
        _ ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => (mem_markSet.mp (hf i)).2.2.2.2
        _ = Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
        _ = Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by rw [Finset.mul_sum]
        _ ≤ Real.exp (3 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
    · refine Nat.Coprime.prod_left fun i _ => ?_
      have hmi := mem_markSet.mp (hf i)
      exact hmi.2.1.coprime_iff_not_dvd.mpr hmi.2.2.1
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨i, _, hpi⟩ := hpr.prime.exists_mem_finset_dvd hpd
      have hfi := mem_markSet.mp (hf i)
      have hpeq : p = f i := (Nat.prime_dvd_prime_iff_eq hpr hfi.2.1).mp hpi
      rw [hpeq]
      have hmono : lam ((i : ℕ) + 1) ≤ lam k := lam_mono hF (by linarith) hN _ _ (by omega) (by omega) le_rfl
      exact hfi.2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith [hF.2.1]))
  have hcard : (A.card : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
    have hsub : A ⊆ Finset.Icc 1 ⌊Real.exp (3 * L ^ θ₂)⌋₊ := by
      intro a ha
      exact Finset.mem_Icc.mpr ⟨(ha_props a ha).1, Nat.le_floor (ha_props a ha).2.1⟩
    have hle : A.card ≤ ⌊Real.exp (3 * L ^ θ₂)⌋₊ :=
      (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
    exact le_trans (by exact_mod_cast hle) (Nat.floor_le (Real.exp_pos _).le)
  -- Sum 1/a = Vmass
  have hprod_le_N : ∀ f ∈ Fintype.piFinset (markSet N k lam), (∏ i : Fin k, f i) ≤ N := by
    intro f hf
    have hf' : ∀ i : Fin k, f i ∈ markSet N k lam i := fun i => Fintype.mem_piFinset.mp hf i
    have h1 : ((∏ i : Fin k, f i : ℕ) : ℝ) ≤ Real.exp (3 * L ^ θ₂) := by
      calc ((∏ i : Fin k, f i : ℕ) : ℝ) = ∏ i : Fin k, (f i : ℝ) := by push_cast; rfl
        _ ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => (mem_markSet.mp (hf' i)).2.2.2.2
        _ = Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp (3 * L ^ θ₂) := Real.exp_le_exp.mpr (by linarith)
    have hL1 : 1 ≤ L := by linarith [exp_twenty_ge]
    have hLθ : 3 * L ^ θ₂ ≤ L := by
      have hrp : L ^ θ₂ ≤ Real.sqrt L := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL1 hθ₂.le
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
      have h3 : 3 ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith [exp_twenty_ge]
      nlinarith [Real.sqrt_nonneg L]
    have hN_eq : Real.exp L = (N : ℝ) := Real.exp_log (by exact_mod_cast (by omega : 0 < N))
    exact_mod_cast h1.trans ((Real.exp_le_exp.mpr hLθ).trans_eq hN_eq)
  have hsum_inv : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) = Vmass N k lam := by
    unfold Vmass
    rw [Finset.prod_univ_sum]
    symm
    refine Finset.sum_bij (fun f _ => ∏ i : Fin k, f i) ?_ ?_ ?_ ?_
    · intro f hf
      have hf' : ∀ i : Fin k, f i ∈ markSet N k lam i := fun i => Fintype.mem_piFinset.mp hf i
      have hpos : 1 ≤ ∏ i : Fin k, f i :=
        Finset.one_le_prod fun i _ => (mem_markSet.mp (hf' i)).1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hprod_le_N f hf⟩,
        (inA_iff_prod hdisj _).mpr ⟨f, hf', rfl⟩⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      have hf₁' : ∀ i, f₁ i ∈ markSet N k lam i := fun i => Fintype.mem_piFinset.mp hf₁ i
      have hf₂' : ∀ i, f₂ i ∈ markSet N k lam i := fun i => Fintype.mem_piFinset.mp hf₂ i
      funext i
      have hp1 : (f₁ i).Prime := (mem_markSet.mp (hf₁' i)).2.1
      have hdvd : f₁ i ∣ ∏ j : Fin k, f₂ j := by
        rw [← heq]; exact Finset.dvd_prod_of_mem f₁ (Finset.mem_univ i)
      obtain ⟨j, _, hdiv⟩ := hp1.prime.exists_mem_finset_dvd hdvd
      have hfeq : f₁ i = f₂ j := (Nat.prime_dvd_prime_iff_eq hp1 (mem_markSet.mp (hf₂' j)).2.1).mp hdiv
      by_cases hij : i = j
      · subst hij; exact hfeq
      · exfalso
        have h1 := hf₁' i
        rw [hfeq] at h1
        exact Finset.disjoint_left.mp (hdisj i j hij) h1 (hf₂' j)
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := (inA_iff_prod hdisj a).mp (Finset.mem_filter.mp ha).2
      exact ⟨f, Fintype.mem_piFinset.mpr hf, rfl⟩
    · intro f _
      rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  exact ⟨ha_props, hcard, hsum_inv, hmass⟩

/-! ### Single-multiplier Type I sums `T1_a` and `T2_a` -/

/-- Prime log weight at `v` from a single multiplier `a` on interval `[u1, u2]`:
    equals `log q` if `u1 <= v <= u2` and `N - v = a * q` with `q` prime, else `0`. -/
def Fa (N a u₁ u₂ v : ℕ) : ℝ :=
  if u₁ ≤ v ∧ v ≤ u₂ ∧ v < N ∧ a ∣ (N - v) ∧ ((N - v) / a).Prime then
    Real.log (((N - v) / a : ℕ) : ℝ)
  else 0

/-- Single-multiplier `T1(Fa)` with cutoff `U0` and roughness `z`. -/
def T1a (N a u₁ u₂ U₀ : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
    ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Fa N a u₁ u₂ (d * g)

/-- Single-multiplier `T2(Fa)` with cutoffs `U0, U0` and roughness `z`. -/
def T2a (N a u₁ u₂ U₀ : ℕ) (z : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀, ∑ g ∈ Finset.Icc 1 N,
    ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Fa N a u₁ u₂ (d * ℓ * g)

/-- Cofactor range `Ia = {q in [1, N] : a * q < N ∧ u1 <= N - a * q <= u2}` is an interval `Icc q1 q2`. -/
lemma Ia_eq_Icc {N a u₁ u₂ : ℕ} (ha : 1 ≤ a) (hu₁ : 1 ≤ u₁) (hu₂ : u₂ < N) :
    let q₁ := (N - u₂ + a - 1) / a
    let q₂ := (N - u₁) / a
    (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂) =
      Finset.Icc q₁ q₂ := by
  dsimp only
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hq1, hqN⟩, hlt, hlo, hhi⟩
    have h1 : N - u₂ ≤ a * q := by omega
    have h2 : a * q ≤ N - u₁ := by omega
    refine ⟨?_, ?_⟩
    · have : N - u₂ + a - 1 < a * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hdiv : (N - u₂ + a - 1) / a < q + 1 := (Nat.div_lt_iff_lt_mul ha).mpr (by rw [mul_comm]; exact this)
      omega
    · exact (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact h2)
  · rintro ⟨hq1, hq2⟩
    have h2 : a * q ≤ N - u₁ := by
      have := (Nat.le_div_iff_mul_le ha).mp hq2; rw [mul_comm] at this; exact this
    have h1 : N - u₂ ≤ a * q := by
      have hlt : N - u₂ + a - 1 < a * (q + 1) := by
        have hlt0 : (N - u₂ + a - 1) / a < q + 1 := by omega
        have := (Nat.div_lt_iff_lt_mul ha).mp hlt0
        simpa only [mul_comm] using this
      rw [Nat.mul_add, Nat.mul_one] at hlt; omega
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      subst q; simp at h1; omega
    have hq_le_N : q ≤ N := (Nat.le_mul_of_pos_left q ha).trans (h2.trans (Nat.sub_le _ _))
    exact ⟨⟨hq_pos, hq_le_N⟩, by omega, by omega, by omega⟩

/-- Rewrite `T1a` as an outer sum over `d <= U0` and inner sum over primes `q in Ia` with `d | N - a*q`. -/
lemma T1a_eq_qsum {N a u₁ u₂ U₀ : ℕ} {z : ℝ} (ha : 1 ≤ a) (hu₁ : 1 ≤ u₁) (hu₂ : u₂ < N) :
    let Ia := (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)
    T1a N a u₁ u₂ U₀ z =
      ∑ d ∈ Finset.Icc 1 U₀, ((μ d : ℤ) : ℝ) * RzR z d *
        ∑ q ∈ Ia.filter (fun q => q.Prime ∧ d ∣ N - a * q),
          RzR z ((N - a * q) / d) * Real.log (((N - a * q) / d : ℕ) : ℝ) * Real.log (q : ℝ) := by
  dsimp only
  unfold T1a
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.mul_sum]
  -- Drop g where Fa(d * g) = 0
  have hlhs : ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℝ) * RzR z d * RzR z g * Real.log (g : ℝ) * Fa N a u₁ u₂ (d * g) =
      ∑ g ∈ (Finset.Icc 1 N).filter (fun g => u₁ ≤ d * g ∧ d * g ≤ u₂ ∧ d * g < N ∧
          a ∣ (N - d * g) ∧ ((N - d * g) / a).Prime),
        ((μ d : ℤ) : ℝ) * RzR z d * (RzR z g * Real.log (g : ℝ) *
          Real.log (((N - d * g) / a : ℕ) : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold Fa
    split_ifs <;> ring
  rw [hlhs]
  refine Finset.sum_bij (fun g _ => (N - d * g) / a) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    have hmul : a * ((N - d * g) / a) = N - d * g := Nat.mul_div_cancel' hg.2.2.2.2.1
    have hq_pos : 1 ≤ (N - d * g) / a := hg.2.2.2.2.2.one_le
    have hq_le : (N - d * g) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le N _)
    have hsub : N - a * ((N - d * g) / a) = d * g := by omega
    exact ⟨⟨⟨hq_pos, hq_le⟩, by omega, by omega, by omega⟩, hg.2.2.2.2.2,
      by rw [hsub]; exact dvd_mul_right d g⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_filter] at hg₁ hg₂
    have h1 : a * ((N - d * g₁) / a) = N - d * g₁ := Nat.mul_div_cancel' hg₁.2.2.2.2.1
    have h2 : a * ((N - d * g₂) / a) = N - d * g₂ := Nat.mul_div_cancel' hg₂.2.2.2.2.1
    have hdg : d * g₁ = d * g₂ := by
      have : N - d * g₁ = N - d * g₂ := by rw [← h1, ← h2, heq]
      omega
    exact Nat.eq_of_mul_eq_mul_left hd1 hdg
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hq
    set g := (N - a * q) / d
    have hdg : d * g = N - a * q := Nat.mul_div_cancel' hq.2.2
    have hg1 : 1 ≤ g := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.1.2.1) hq.2.2) hd1
    have hgN : g ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le N _)
    have hsub : N - d * g = a * q := by omega
    refine ⟨g, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hg1, hgN⟩, by omega, by omega, by omega, by rw [hsub]; exact dvd_mul_right a q, ?_⟩
      rw [hsub, Nat.mul_div_cancel_left q ha]; exact hq.2.1
    · rw [hsub, Nat.mul_div_cancel_left q ha]
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hmul : a * ((N - d * g) / a) = N - d * g := Nat.mul_div_cancel' hg.2.2.2.2.1
    have hsub : N - a * ((N - d * g) / a) = d * g := by omega
    rw [hsub, Nat.mul_div_cancel_left g hd1]

/-- Rewrite `T2a` as an outer sum over `(d, l)` and inner sum over primes `q in Ia` with `d*l | N - a*q`. -/
lemma T2a_eq_qsum {N a u₁ u₂ U₀ : ℕ} {z : ℝ} (ha : 1 ≤ a) (hu₁ : 1 ≤ u₁) (hu₂ : u₂ < N) :
    let Ia := (Finset.Icc 1 N).filter (fun q => a * q < N ∧ u₁ ≤ N - a * q ∧ N - a * q ≤ u₂)
    T2a N a u₁ u₂ U₀ z =
      ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ Finset.Icc 1 U₀,
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ) := by
  dsimp only
  unfold T2a
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hdl1 : 1 ≤ d * ℓ := Nat.mul_pos hd1 hℓ1
  rw [Finset.mul_sum]
  have hlhs : ∑ g ∈ Finset.Icc 1 N,
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * RzR z g * Fa N a u₁ u₂ (d * ℓ * g) =
      ∑ g ∈ (Finset.Icc 1 N).filter (fun g => u₁ ≤ d * ℓ * g ∧ d * ℓ * g ≤ u₂ ∧ d * ℓ * g < N ∧
          a ∣ (N - d * ℓ * g) ∧ ((N - d * ℓ * g) / a).Prime),
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) * (RzR z g *
          Real.log (((N - d * ℓ * g) / a : ℕ) : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold Fa; split_ifs <;> ring
  rw [hlhs]
  refine Finset.sum_bij (fun g _ => (N - d * ℓ * g) / a) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Finset.mem_Icc] at hg
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    have hmul : a * ((N - d * ℓ * g) / a) = N - d * ℓ * g := Nat.mul_div_cancel' hg.2.2.2.2.1
    have hq_pos : 1 ≤ (N - d * ℓ * g) / a := hg.2.2.2.2.2.one_le
    have hq_le : (N - d * ℓ * g) / a ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le N _)
    have hsub : N - a * ((N - d * ℓ * g) / a) = d * ℓ * g := by omega
    exact ⟨⟨⟨hq_pos, hq_le⟩, by omega, by omega, by omega⟩, hg.2.2.2.2.2,
      by rw [hsub]; exact dvd_mul_right (d * ℓ) g⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_filter] at hg₁ hg₂
    have h1 : a * ((N - d * ℓ * g₁) / a) = N - d * ℓ * g₁ := Nat.mul_div_cancel' hg₁.2.2.2.2.1
    have h2 : a * ((N - d * ℓ * g₂) / a) = N - d * ℓ * g₂ := Nat.mul_div_cancel' hg₂.2.2.2.2.1
    have hdg : d * ℓ * g₁ = d * ℓ * g₂ := by
      have : N - d * ℓ * g₁ = N - d * ℓ * g₂ := by rw [← h1, ← h2, heq]
      omega
    exact Nat.eq_of_mul_eq_mul_left hdl1 hdg
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hq
    set g := (N - a * q) / (d * ℓ)
    have hdg : d * ℓ * g = N - a * q := Nat.mul_div_cancel' hq.2.2
    have hg1 : 1 ≤ g := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.1.2.1) hq.2.2) hdl1
    have hgN : g ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le N _)
    have hsub : N - d * ℓ * g = a * q := by omega
    refine ⟨g, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hg1, hgN⟩, by omega, by omega, by omega, by rw [hsub]; exact dvd_mul_right a q, ?_⟩
      rw [hsub, Nat.mul_div_cancel_left q ha]; exact hq.2.1
    · rw [hsub, Nat.mul_div_cancel_left q ha]
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hmul : a * ((N - d * ℓ * g) / a) = N - d * ℓ * g := Nat.mul_div_cancel' hg.2.2.2.2.1
    have hsub : N - a * ((N - d * ℓ * g) / a) = d * ℓ * g := by omega
    rw [hsub, Nat.mul_div_cancel_left g hdl1]

/-! ### Steps 2 & 3 unified: single-modulus rough progression evaluation -/

/-- For `h` rough, `h | v`, `v = N - a*q` with `q` prime `> Z`, `(a, N) = 1`:
    `RzR z (v / h) = 1` iff no prime `p in Pa` divides `v`. -/
lemma RzR_div_eq_ite_Pa {N a h q Z : ℕ} {z : ℝ} (hz : 0 ≤ z) (hZ : Z = ⌊z⌋₊)
    (hcop_aN : Nat.Coprime a N) (hq_pr : q.Prime) (hq_gt : Z < q) (haq : a * q < N)
    (hh_pos : 1 ≤ h) (hh_rough : ∀ p ∈ h.primeFactors, Z < p) (hh_dvd : h ∣ N - a * q) :
    let Pa := (Finset.Icc 1 Z).filter (fun p => p.Prime ∧ ¬ p ∣ a * N)
    RzR z ((N - a * q) / h) =
      if Pa.filter (fun p => p ∣ N - a * q) = ∅ then 1 else 0 := by
  dsimp only
  set v := N - a * q
  have hv_pos : 1 ≤ v := by omega
  rw [RzR_eq_iff_Z hz, ← hZ]
  have hiff : (∀ p ∈ (v / h).primeFactors, Z < p) ↔
      ((Finset.Icc 1 Z).filter (fun p => p.Prime ∧ ¬ p ∣ a * N)).filter (fun p => p ∣ v) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hr p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpr := hp.1.2.1
      have hpZ : p ≤ Z := hp.1.1.2
      have hp_dvd_v : p ∣ v := hp.2
      have hp_not_h : ¬ p ∣ h := fun hph => by
        have := hh_rough p (Nat.mem_primeFactors.mpr ⟨hpr, hph, by omega⟩)
        omega
      have hp_dvd_q : p ∣ v / h := by
        have hmul : h * (v / h) = v := Nat.mul_div_cancel' hh_dvd
        rw [← hmul] at hp_dvd_v
        exact (hpr.coprime_iff_not_dvd.mpr hp_not_h).dvd_of_dvd_mul_left hp_dvd_v
      have hvq1 : 1 ≤ v / h := Nat.div_pos (Nat.le_of_dvd hv_pos hh_dvd) hh_pos
      have := hr p (Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_q, by omega⟩)
      omega
    · intro hemp p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hh_dvd)
      by_contra hle; push Not at hle
      have hnd_aN : ¬ p ∣ a * N := by
        intro hd
        rcases hpr.dvd_mul.mp hd with hpa | hpN
        · have hpN' : p ∣ N := by
            have h1 : p ∣ a * q + v := dvd_add (dvd_mul_of_dvd_left hpa q) hpd
            have h2 : a * q + v = N := by omega
            rwa [h2] at h1
          have := Nat.dvd_gcd hpa hpN'
          rw [hcop_aN.gcd_eq_one] at this; exact hpr.not_dvd_one this
        · have hpaq : p ∣ a * q := by
            have h2 : a * q = N - v := by omega
            rw [h2]; exact Nat.dvd_sub hpN hpd
          rcases hpr.dvd_mul.mp hpaq with hpa | hpq
          · have := Nat.dvd_gcd hpa hpN
            rw [hcop_aN.gcd_eq_one] at this; exact hpr.not_dvd_one this
          · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq_pr).mp hpq
            omega
      exact hemp p (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr, hnd_aN⟩, hpd⟩)
  simp only [hiff]

private theorem prod_primes_dvd {T : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ T, p.Prime) (hdvd : ∀ p ∈ T, p ∣ n) :
    (∏ p ∈ T, p) ∣ n := by
  apply Int.ofNat_dvd.mp
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ fun p hp => Int.ofNat_dvd.mpr (hdvd p hp)
  intro p hp r hr hpr
  exact ((Nat.coprime_primes (hprime p hp) (hprime r hr)).mpr hpr).isCoprime

/-- Unified Steps 2 and 3 (Brun inclusion-exclusion + GRH progressions) for a single rough
    modulus `h` and non-increasing weight `0 <= w <= B` on `[q1, q2]`. -/
theorem rough_prog_eval {N a h q₁ q₂ Z R₀ : ℕ} {z B C_grh : ℝ}
    (hz : 2 ≤ z) (hZ : Z = ⌊z⌋₊) (hEven : Even N)
    (ha1 : 1 ≤ a) (hcop_aN : Nat.Coprime a N)
    (hh1 : 1 ≤ h) (hh_rough : ∀ p ∈ h.primeFactors, Z < p)
    (hcop_hN : Nat.Coprime h N) (hcop_ha : Nat.Coprime h a)
    (hq₁_gt : Z < q₁) (hq12 : q₁ ≤ q₂) (hq₂_ge2 : 2 ≤ q₂) (haq₂ : a * q₂ < N)
    (w : ℕ → ℝ) (hB : 0 ≤ B)
    (hw : ∀ q ∈ Finset.Icc q₁ q₂, 0 ≤ w q ∧ w q ≤ B)
    (hanti : ∀ q ∈ Finset.Icc q₁ (q₂ - 1), w (q + 1) ≤ w q)
    (hgrh_bd : ∀ (m c : ℕ), 0 < m → Nat.Coprime c m →
      |∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q % m = c % m), Λ q * w q -
        (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.Icc q₁ q₂, Λ q * w q| ≤
        C_grh * B * Real.sqrt (q₂ : ℝ) * (Real.log (2 * (m : ℝ) * (q₂ : ℝ))) ^ 2) :
    let Pa := (Finset.Icc 1 Z).filter (fun p => p.Prime ∧ ¬ p ∣ a * N)
    |∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
        RzR z ((N - a * q) / h) * w q * Real.log (q : ℝ) -
      (Va N a z / (Nat.totient h : ℝ)) *
        ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)| ≤
    B * Real.log (N : ℝ) *
      (((q₂ : ℝ) / (h : ℝ)) * (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
        ((Pa.powersetCard (R₀ + 1)).card : ℝ)) +
    ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
      (C_grh + 4) * B * Real.sqrt (q₂ : ℝ) *
        (Real.log (2 * ((h * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2 +
    (1 / (Nat.totient h : ℝ)) *
      |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
        (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| *
      (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)) := by
  dsimp only
  set Pa := (Finset.Icc 1 Z).filter (fun p => p.Prime ∧ ¬ p ∣ a * N)
  set S_tr := ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
    (-1 : ℝ) ^ T.card *
      ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ (h * ∏ p ∈ T, p) ∣ N - a * q),
        w q * Real.log (q : ℝ)
  set S_main_tr := (∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
      (-1 : ℝ) ^ T.card / (Nat.totient (h * ∏ p ∈ T, p) : ℝ)) *
    ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)
  -- Helper properties for T subset Pa
  have hT_props : ∀ T ∈ Pa.powerset,
      1 ≤ ∏ p ∈ T, p ∧ Nat.Coprime h (∏ p ∈ T, p) ∧ Nat.Coprime a (∏ p ∈ T, p) ∧
      Nat.Coprime N (∏ p ∈ T, p) ∧
      Nat.totient (h * ∏ p ∈ T, p) = Nat.totient h * ∏ p ∈ T, (p - 1) ∧
      ∀ p ∈ T, p.Prime ∧ 3 ≤ p := by
    intro T hT
    have hTsub : T ⊆ Pa := Finset.mem_powerset.mp hT
    have hP_elem : ∀ p ∈ T, p.Prime ∧ p ≤ Z ∧ ¬ p ∣ a * N ∧ 3 ≤ p := by
      intro p hp
      have hm := Finset.mem_filter.mp (hTsub hp)
      have hpr := hm.2.1
      have hnd := hm.2.2
      have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
      have hpne2 : p ≠ 2 := fun h => by subst h; exact hnd (dvd_mul_of_dvd_right h2N a)
      exact ⟨hpr, (Finset.mem_Icc.mp hm.1).2, hnd, by have := hpr.two_le; omega⟩
    have hpos : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod' fun p hp => (hP_elem p hp).1.one_le
    have hc_h : Nat.Coprime h (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have ⟨hpr, hpZ, _, _⟩ := hP_elem p hp
      exact (hpr.coprime_iff_not_dvd.mpr fun hph => by
        have := hh_rough p (Nat.mem_primeFactors.mpr ⟨hpr, hph, by omega⟩); omega).symm
    have hc_a : Nat.Coprime a (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have ⟨hpr, _, hnd, _⟩ := hP_elem p hp
      exact (hpr.coprime_iff_not_dvd.mpr fun hpa => hnd (dvd_mul_of_dvd_left hpa N)).symm
    have hc_N : Nat.Coprime N (∏ p ∈ T, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have ⟨hpr, _, hnd, _⟩ := hP_elem p hp
      exact (hpr.coprime_iff_not_dvd.mpr fun hpN => hnd (dvd_mul_of_dvd_right hpN a)).symm
    have hphi_T : Nat.totient (∏ p ∈ T, p) = ∏ p ∈ T, (p - 1) := by
      clear hT hTsub hc_h hc_a hc_N hpos
      induction T using Finset.induction_on with
      | empty => simp
      | insert p S hpS ih =>
        have hpe := hP_elem p (Finset.mem_insert_self p S)
        have hSe : ∀ q ∈ S, q.Prime ∧ q ≤ Z ∧ ¬ q ∣ a * N ∧ 3 ≤ q :=
          fun q hq => hP_elem q (Finset.mem_insert_of_mem hq)
        have hcop_pS : Nat.Coprime p (∏ q ∈ S, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hne : p ≠ q := fun h => hpS (h ▸ hq)
          exact (Nat.coprime_primes hpe.1 (hSe q hq).1).mpr hne
        rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.totient_mul hcop_pS,
          Nat.totient_prime hpe.1, ih hSe]
    exact ⟨hpos, hc_h, hc_a, hc_N, by rw [Nat.totient_mul hc_h, hphi_T],
      fun p hp => ⟨(hP_elem p hp).1, (hP_elem p hp).2.2.2⟩⟩
  -- Part 1: Brun IE truncation error |LHS - S_tr|
  have hbrun : |∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
        RzR z ((N - a * q) / h) * w q * Real.log (q : ℝ) - S_tr| ≤
      B * Real.log (N : ℝ) *
        (((q₂ : ℝ) / (h : ℝ)) * (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
          ((Pa.powersetCard (R₀ + 1)).card : ℝ)) := by
    -- Express S_tr as sum over q first
    have hStr_swap : S_tr =
        ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
          (∑ T ∈ (Pa.filter (fun p => p ∣ N - a * q)).powerset.filter (fun T => T.card ≤ R₀),
            (-1 : ℝ) ^ T.card) * (w q * Real.log (q : ℝ)) := by
      dsimp only [S_tr]
      have hrew : ∀ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
          (-1 : ℝ) ^ T.card *
            ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ (h * ∏ p ∈ T, p) ∣ N - a * q),
              w q * Real.log (q : ℝ) =
          ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
            (if T ⊆ Pa.filter (fun p => p ∣ N - a * q) then (-1 : ℝ) ^ T.card else 0) *
              (w q * Real.log (q : ℝ)) := by
        intro T hT
        have hTpow := (Finset.mem_filter.mp hT).1
        have ⟨_, hc_h, _, _, _, hTpr⟩ := hT_props T hTpow
        have hTsub := Finset.mem_powerset.mp hTpow
        rw [Finset.mul_sum]
        have hfilt : (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ (h * ∏ p ∈ T, p) ∣ N - a * q) =
            ((Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q)).filter
              (fun q => T ⊆ Pa.filter (fun p => p ∣ N - a * q)) := by
          ext q
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hqI, hqpr, hmul_dvd⟩
            refine ⟨⟨hqI, hqpr, (dvd_mul_right h _).trans hmul_dvd⟩, fun p hp => ?_⟩
            refine Finset.mem_filter.mpr ⟨hTsub hp, ?_⟩
            exact ((Finset.dvd_prod_of_mem _ hp).trans (dvd_mul_left _ h)).trans hmul_dvd
          · rintro ⟨⟨hqI, hqpr, hhd⟩, hsub⟩
            refine ⟨hqI, hqpr, hc_h.mul_dvd_of_dvd_of_dvd hhd ?_⟩
            exact prod_primes_dvd (fun p hp => (hTpr p hp).1)
              (fun p hp => (Finset.mem_filter.mp (hsub hp)).2)
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_filter]
      congr 2
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨_, hle⟩, hsub⟩; exact ⟨hsub, hle⟩
      · rintro ⟨hsub, hle⟩; exact ⟨⟨hsub.trans (Finset.filter_subset _ _), hle⟩, hsub⟩
    rw [hStr_swap, ← Finset.sum_sub_distrib]
    have hstep : ∀ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
        |RzR z ((N - a * q) / h) * w q * Real.log (q : ℝ) -
          (∑ T ∈ (Pa.filter (fun p => p ∣ N - a * q)).powerset.filter (fun T => T.card ≤ R₀),
            (-1 : ℝ) ^ T.card) * (w q * Real.log (q : ℝ))| ≤
          B * Real.log (N : ℝ) * (((Pa.filter (fun p => p ∣ N - a * q)).powersetCard (R₀ + 1)).card : ℝ) := by
      intro q hq
      have hqI := (Finset.mem_filter.mp hq).1
      have hqpr := (Finset.mem_filter.mp hq).2.1
      have hhd := (Finset.mem_filter.mp hq).2.2
      have hq_ge : q₁ ≤ q := (Finset.mem_Icc.mp hqI).1
      have hq_le : q ≤ q₂ := (Finset.mem_Icc.mp hqI).2
      have haq : a * q < N := lt_of_le_of_lt (Nat.mul_le_mul_left a hq_le) haq₂
      have hRz := RzR_div_eq_ite_Pa (by linarith) hZ hcop_aN hqpr (by omega) haq hh1 hh_rough hhd
      dsimp only at hRz
      rw [mul_assoc, ← sub_mul, abs_mul, hRz]
      have hwq := hw q hqI
      have hlogq : 0 ≤ Real.log (q : ℝ) ∧ Real.log (q : ℝ) ≤ Real.log (N : ℝ) :=
        ⟨Real.log_nonneg (by exact_mod_cast hqpr.one_le),
         Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast (show q ≤ N by nlinarith))⟩
      have hwl : |w q * Real.log (q : ℝ)| ≤ B * Real.log (N : ℝ) := by
        rw [abs_of_nonneg (mul_nonneg hwq.1 hlogq.1)]
        exact mul_le_mul hwq.2 hlogq.2 hlogq.1 hB
      have hbr := brun_ie_bound (Pa.filter (fun p => p ∣ N - a * q)) R₀
      rw [mul_comm (B * Real.log (N : ℝ))]
      exact mul_le_mul hbr hwl (abs_nonneg _) (Nat.cast_nonneg _)
    -- Swap sum over q and T in Pa.powersetCard (R0 + 1)
    have hcount_swap : ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
          (((Pa.filter (fun p => p ∣ N - a * q)).powersetCard (R₀ + 1)).card : ℝ) ≤
        ((q₂ : ℝ) / (h : ℝ)) * (∑ T ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) / ((∏ p ∈ T, p : ℕ) : ℝ)) +
          ((Pa.powersetCard (R₀ + 1)).card : ℝ) := by
      have hrew : ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
            (((Pa.filter (fun p => p ∣ N - a * q)).powersetCard (R₀ + 1)).card : ℝ) =
          ∑ T ∈ Pa.powersetCard (R₀ + 1),
            (((Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ (h * ∏ p ∈ T, p) ∣ N - a * q)).card : ℝ) := by
        have h1 : ∀ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
            (((Pa.filter (fun p => p ∣ N - a * q)).powersetCard (R₀ + 1)).card : ℝ) =
            ∑ T ∈ Pa.powersetCard (R₀ + 1),
              if T ⊆ Pa.filter (fun p => p ∣ N - a * q) then (1 : ℝ) else 0 := by
          intro q _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext T
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · intro ⟨hsub, hc⟩; exact ⟨⟨hsub.trans (Finset.filter_subset _ _), hc⟩, hsub⟩
          · intro ⟨⟨_, hc⟩, hsub⟩; exact ⟨hsub, hc⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTsub := (Finset.mem_powersetCard.mp hT).1
        have ⟨_, hc_h, _, _, _, hTpr⟩ := hT_props T (Finset.mem_powerset.mpr hTsub)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext q
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hqI, hqpr, hhd⟩, hsub⟩
          refine ⟨hqI, hqpr, hc_h.mul_dvd_of_dvd_of_dvd hhd ?_⟩
          exact prod_primes_dvd (fun p hp => (hTpr p hp).1)
            (fun p hp => (Finset.mem_filter.mp (hsub hp)).2)
        · rintro ⟨hqI, hqpr, hmul⟩
          refine ⟨⟨hqI, hqpr, (dvd_mul_right h _).trans hmul⟩, fun p hp => ?_⟩
          exact Finset.mem_filter.mpr ⟨hTsub hp,
            ((Finset.dvd_prod_of_mem _ hp).trans (dvd_mul_left _ h)).trans hmul⟩
      have hc : ((Pa.powersetCard (R₀ + 1)).card : ℝ) =
          ∑ _ ∈ Pa.powersetCard (R₀ + 1), (1 : ℝ) := by simp
      nth_rw 1 [hrew]
      rw [Finset.mul_sum, hc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun T hT => ?_
      have hTsub := (Finset.mem_powersetCard.mp hT).1
      have ⟨hTpos, _, hc_a, hc_N, _, _⟩ := hT_props T (Finset.mem_powerset.mpr hTsub)
      set m := h * ∏ p ∈ T, p
      have hm_pos : 0 < m := Nat.mul_pos hh1 hTpos
      have hca_m : Nat.Coprime a m := Nat.coprime_mul_iff_right.mpr ⟨hcop_ha.symm, hc_a⟩
      have hcN_m : Nat.Coprime N m := Nat.coprime_mul_iff_right.mpr ⟨hcop_hN.symm, hc_N⟩
      obtain ⟨c, _, hc_iff⟩ := coprime_congr_class hm_pos hca_m hcN_m
      have hsub : (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ m ∣ N - a * q) ⊆
          (Finset.Icc q₁ q₂).filter (fun q => q % m = c % m) := by
        intro q hq
        rw [Finset.mem_filter] at hq ⊢
        have hqle := (Finset.mem_Icc.mp hq.1).2
        have haq : a * q ≤ N := (lt_of_le_of_lt (Nat.mul_le_mul_left a hqle) haq₂).le
        exact ⟨hq.1, (hc_iff q haq).mp hq.2.2⟩
      have hle := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (card_prog_Icc_le q₁ q₂ m c hm_pos)
      refine hle.trans_eq ?_
      dsimp only [m]
      rw [Nat.cast_mul]; ring
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
      have : 1 ≤ N := by nlinarith
      exact_mod_cast this)
    calc _ ≤ ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
            B * Real.log (N : ℝ) * (((Pa.filter (fun p => p ∣ N - a * q)).powersetCard (R₀ + 1)).card : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hstep)
      _ = B * Real.log (N : ℝ) * ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
            (((Pa.filter (fun p => p ∣ N - a * q)).powersetCard (R₀ + 1)).card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount_swap (mul_nonneg hB hlogN_nn)
  -- Part 2: GRH progression error |S_tr - S_main_tr|
  have hprog_err : |S_tr - S_main_tr| ≤
      ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
        (C_grh + 4) * B * Real.sqrt (q₂ : ℝ) *
          (Real.log (2 * ((h * ∏ p ∈ T, p : ℕ) : ℝ) * (q₂ : ℝ))) ^ 2 := by
    dsimp only [S_tr, S_main_tr]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T hT => ?_)
    have hTpow := (Finset.mem_filter.mp hT).1
    have ⟨hTpos, _, hc_a, hc_N, _, _⟩ := hT_props T hTpow
    set m := h * ∏ p ∈ T, p
    have hm_pos : 0 < m := Nat.mul_pos hh1 hTpos
    have hca_m : Nat.Coprime a m := Nat.coprime_mul_iff_right.mpr ⟨hcop_ha.symm, hc_a⟩
    have hcN_m : Nat.Coprime N m := Nat.coprime_mul_iff_right.mpr ⟨hcop_hN.symm, hc_N⟩
    obtain ⟨c, hcm, hc_iff⟩ := coprime_congr_class hm_pos hca_m hcN_m
    have hrew_sub : (-1 : ℝ) ^ T.card *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ m ∣ N - a * q), w q * Real.log (q : ℝ)) -
        (-1 : ℝ) ^ T.card / (Nat.totient m : ℝ) *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)) =
        (-1 : ℝ) ^ T.card *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) * w q -
            (1 / (Nat.totient m : ℝ)) *
              ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q) := by
      have hfeq : (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ m ∣ N - a * q) =
          (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m) := by
        ext q; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hqI, hqpr, hmd⟩
          exact ⟨hqI, hqpr, (hc_iff q (lt_of_le_of_lt (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hqI).2) haq₂).le).mp hmd⟩
        · rintro ⟨hqI, hqpr, hmod⟩
          exact ⟨hqI, hqpr, (hc_iff q (lt_of_le_of_lt (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hqI).2) haq₂).le).mpr hmod⟩
      rw [hfeq]
      have hcomm1 : ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), w q * Real.log (q : ℝ) =
          ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) * w q :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hcomm2 : ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ) =
          ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm1, hcomm2]; ring
    rw [hrew_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    -- Compare prime sum to von Mangoldt sum on both terms
    let w' : ℕ → ℝ := fun q => if q ∈ Finset.Icc q₁ q₂ then w q else 0
    let w_mod : ℕ → ℝ := fun q => if q % m = c % m then w' q else 0
    have hw'_bd : ∀ q, 0 ≤ w' q ∧ w' q ≤ B := fun q => by
      dsimp only [w']; split_ifs with hq
      · exact hw q hq
      · exact ⟨le_rfl, hB⟩
    have hw_mod_bd : ∀ q, 0 ≤ w_mod q ∧ w_mod q ≤ B := fun q => by
      dsimp only [w_mod]; split_ifs
      · exact hw'_bd q
      · exact ⟨le_rfl, hB⟩
    have hpp1 := vonMangoldt_sub_primes_Icc_le q₁ q₂ w_mod B hw_mod_bd hq₂_ge2
    have hpp2 := vonMangoldt_sub_primes_Icc_le q₁ q₂ w' B hw'_bd hq₂_ge2
    have hgrh := hgrh_bd m c hm_pos hcm
    have hrew1 : ∑ q ∈ Finset.Icc q₁ q₂, Λ q * w_mod q =
        ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q % m = c % m), Λ q * w q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => by simp only [w_mod, w', if_pos hq, mul_ite, mul_zero]
    have hrew2 : ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w_mod q =
        ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) * w q := by
      have hff : (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m) =
          ((Finset.Icc q₁ q₂).filter Nat.Prime).filter (fun q => q % m = c % m) := by
        ext q
        simp only [Finset.mem_filter, and_assoc]
      rw [hff]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq => by
        simp only [w_mod, w', if_pos (Finset.mem_filter.mp hq).1, mul_ite, mul_zero]
    have hrew3 : ∑ q ∈ Finset.Icc q₁ q₂, Λ q * w' q = ∑ q ∈ Finset.Icc q₁ q₂, Λ q * w q :=
      Finset.sum_congr rfl fun q hq => by simp only [w', if_pos hq]
    have hrew4 : ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w' q =
        ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q :=
      Finset.sum_congr rfl fun q hq => by simp only [w', if_pos (Finset.mem_filter.mp hq).1]
    rw [hrew1, hrew2] at hpp1
    rw [hrew3, hrew4] at hpp2
    have hlog_le : Real.log (q₂ : ℝ) ≤ Real.log (2 * (m : ℝ) * (q₂ : ℝ)) := by
      refine Real.log_le_log (by exact_mod_cast (by omega : 0 < q₂)) ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hq2pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
      nlinarith
    have hlog_nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₂))
    have hlog_sq : (Real.log (q₂ : ℝ)) ^ 2 ≤ (Real.log (2 * (m : ℝ) * (q₂ : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hinv_phi : 1 / (Nat.totient m : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
      exact div_le_one_of_le₀ h1 (by linarith)
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
    have htri : |∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) * w q -
          (1 / (Nat.totient m : ℝ)) * ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q| ≤
        |∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q % m = c % m), Λ q * w q -
          ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) * w q| +
        |∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q % m = c % m), Λ q * w q -
          (1 / (Nat.totient m : ℝ)) * ∑ q ∈ Finset.Icc q₁ q₂, Λ q * w q| +
        (1 / (Nat.totient m : ℝ)) *
          |∑ q ∈ Finset.Icc q₁ q₂, Λ q * w q -
            ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q| := by
      set A1 := ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ q % m = c % m), Real.log (q : ℝ) * w q
      set A2 := ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q % m = c % m), Λ q * w q
      set B1 := ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q
      set B2 := ∑ q ∈ Finset.Icc q₁ q₂, Λ q * w q
      set r := 1 / (Nat.totient m : ℝ)
      have heq : A1 - r * B1 = -(A2 - A1) + (A2 - r * B2) + r * (B2 - B1) := by ring
      rw [heq]
      calc |-(A2 - A1) + (A2 - r * B2) + r * (B2 - B1)|
          ≤ |-(A2 - A1) + (A2 - r * B2)| + |r * (B2 - B1)| := abs_add_le _ _
        _ ≤ |-(A2 - A1)| + |A2 - r * B2| + |r * (B2 - B1)| := by linarith [abs_add_le (-(A2 - A1)) (A2 - r * B2)]
        _ = |A2 - A1| + |A2 - r * B2| + r * |B2 - B1| := by rw [abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hphi_pos)]
    have hpp1' : 2 * B * Real.sqrt (q₂ : ℝ) * (Real.log (q₂ : ℝ)) ^ 2 ≤
        2 * B * Real.sqrt (q₂ : ℝ) * (Real.log (2 * (m : ℝ) * (q₂ : ℝ))) ^ 2 := by gcongr
    have hpp2' : (1 / (Nat.totient m : ℝ)) *
          |∑ q ∈ Finset.Icc q₁ q₂, Λ q * w q -
            ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, Real.log (q : ℝ) * w q| ≤
        2 * B * Real.sqrt (q₂ : ℝ) * (Real.log (2 * (m : ℝ) * (q₂ : ℝ))) ^ 2 := by
      calc _ ≤ 1 * (2 * B * Real.sqrt (q₂ : ℝ) * (Real.log (q₂ : ℝ)) ^ 2) :=
            mul_le_mul hinv_phi hpp2 (abs_nonneg _) zero_le_one
        _ = 2 * B * Real.sqrt (q₂ : ℝ) * (Real.log (q₂ : ℝ)) ^ 2 := one_mul _
        _ ≤ _ := hpp1'
    linarith
  -- Part 3: Euler product truncation error |S_main_tr - Va/phi(h) * sum|
  have heuler : |S_main_tr - (Va N a z / (Nat.totient h : ℝ)) *
        ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)| =
      (1 / (Nat.totient h : ℝ)) *
        |Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
          (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))| *
        (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)) := by
    have hsum_eq : ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
          (-1 : ℝ) ^ T.card / (Nat.totient (h * ∏ p ∈ T, p) : ℝ) =
        (1 / (Nat.totient h : ℝ)) *
          ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have ⟨_, _, _, _, hphi, hTpr⟩ := hT_props T (Finset.mem_filter.mp hT).1
      rw [hphi, Nat.cast_mul, Nat.cast_prod]
      have hcast : ∏ p ∈ T, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ T, ((p : ℝ) - 1) :=
        Finset.prod_congr rfl fun p hp => by
          rw [Nat.cast_sub (hTpr p hp).1.one_le, Nat.cast_one]
      rw [hcast, Finset.prod_div_distrib, Finset.prod_const_one]
      ring
    have hphi_pos : (0 : ℝ) < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh1
    have hqsum_nn : 0 ≤ ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ) :=
      Finset.sum_nonneg fun q hq => mul_nonneg (hw q (Finset.mem_filter.mp hq).1).1
        (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hq).2.one_le))
    dsimp only [S_main_tr]
    rw [hsum_eq]
    have hfac : ((1 / (Nat.totient h : ℝ)) *
          ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))) *
        (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)) -
        (Va N a z / (Nat.totient h : ℝ)) *
        (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)) =
        -(1 / (Nat.totient h : ℝ)) *
          (Va N a z - ∑ T ∈ Pa.powerset.filter (fun T => T.card ≤ R₀),
            (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / ((p : ℝ) - 1))) *
          (∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)) := by ring
    rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hqsum_nn]
  -- Triangle inequality combining Parts 1, 2, 3
  set L1 := ∑ q ∈ (Finset.Icc q₁ q₂).filter (fun q => q.Prime ∧ h ∣ N - a * q),
    RzR z ((N - a * q) / h) * w q * Real.log (q : ℝ)
  set R1 := (Va N a z / (Nat.totient h : ℝ)) *
    ∑ q ∈ (Finset.Icc q₁ q₂).filter Nat.Prime, w q * Real.log (q : ℝ)
  have htri : |L1 - R1| ≤ |L1 - S_tr| + |S_tr - S_main_tr| + |S_main_tr - R1| := by
    have : L1 - R1 = (L1 - S_tr) + (S_tr - S_main_tr) + (S_main_tr - R1) := by ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-! ### Step 1 degenerate bound for `T2a` and coprime reduction -/

/-- Harmonic sum bound `sum_{k in [1, M]} 1/k <= 1 + log M` for `1 <= M`. -/
lemma harmonic_Icc_le_one_add_log {M : ℕ} (_hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
    harmonic_le_one_add_log M

/-- Step 1: degenerate `T2a` terms (where `¬ Nat.Coprime d l`) contribute at most
    `4 * (q2 : ℝ) * L^3 / Z + (U0 : ℝ)^2 * L^2`. -/
lemma T2a_degenerate_le {N a q₁ q₂ U₀ Z : ℕ} {z : ℝ}
    (hN3 : 3 ≤ N) (hz : 2 ≤ z) (hZ : Z = ⌊z⌋₊) (hU₀1 : 1 ≤ U₀) (hU₀N : U₀ ≤ N)
    (ha1 : 1 ≤ a) (hcop_aN : Nat.Coprime a N)
    (ha_pf : ∀ p ∈ a.primeFactors, p ≤ Z)
    (hq12 : q₁ ≤ q₂) (hq₁_gt : U₀ * U₀ < q₁) (haq₂ : a * q₂ < N) :
    let L := Real.log (N : ℝ)
    let Ia := Finset.Icc q₁ q₂
    |∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)| ≤
      4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) + ((U₀ : ℝ) ^ 2) * L ^ 2 := by
  dsimp only
  set L := Real.log (N : ℝ)
  set Ia := Finset.Icc q₁ q₂
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL1 : 1 ≤ L := (one_lt_log_of_three_le hN3).le
  have hZ2 : 2 ≤ Z := hZ ▸ Nat.le_floor (by exact_mod_cast hz)
  -- For any (d, l) with l not coprime to d, mu d != 0, Lambda l != 0, Rz(d*l)=1, and q in Ia with d*l | N - a*q:
  -- d*l is coprime to a and N, and l = p^j with p | d, p > Z, so p^(j+1) | d*l.
  have hterm_le : ∀ d ∈ Finset.Icc 1 U₀, ∀ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
      |((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)| ≤
      if ∀ p ∈ (d * ℓ).primeFactors, Z < p then
        Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) + 1)
      else 0 := by
    intro d hd ℓ hℓ
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdU : d ≤ U₀ := (Finset.mem_Icc.mp hd).2
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
    have hℓU : ℓ ≤ U₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2
    have hdl1 : 1 ≤ d * ℓ := Nat.mul_pos hd1 hℓ1
    have hdl_le : d * ℓ ≤ U₀ * U₀ := Nat.mul_le_mul hdU hℓU
    rw [RzR_eq_iff_Z (by linarith), ← hZ]
    by_cases hrough : ∀ p ∈ (d * ℓ).primeFactors, Z < p
    · rw [if_pos hrough, if_pos hrough, mul_one]
      have hcop_dl_a : Nat.Coprime a (d * ℓ) := by
        refine Nat.coprime_of_dvd fun p hp hpa hpdl => ?_
        have h1 := ha_pf p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)
        have h2 := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpdl, by omega⟩)
        omega
      -- Either (d*l, N) = 1 or the inner sum is empty!
      by_cases hcop_dl_N : Nat.Coprime N (d * ℓ)
      · obtain ⟨c, _, hc_iff⟩ := coprime_congr_class hdl1 hcop_dl_a hcop_dl_N
        have hsub : Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q) ⊆
            Ia.filter (fun q => q % (d * ℓ) = c % (d * ℓ)) := by
          intro q hq
          rw [Finset.mem_filter] at hq ⊢
          have haq : a * q ≤ N := (lt_of_le_of_lt (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hq.1).2) haq₂).le
          exact ⟨hq.1, (hc_iff q haq).mp hq.2.2⟩
        have hinner : |∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
              RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)| ≤
            L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) + 1) := by
          have h1 : |∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
                RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)| ≤
              ∑ _q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q), L := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
            have hqpr := (Finset.mem_filter.mp hq).2.1
            have hqle : q ≤ N := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
              nlinarith
            have hRz_le : |RzR z ((N - a * q) / (d * ℓ))| ≤ 1 := by
              unfold RzR; split_ifs <;> norm_num
            have hlog_le : |Real.log (q : ℝ)| ≤ L := by
              rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hqpr.one_le))]
              exact Real.log_le_log (by exact_mod_cast hqpr.pos) (by exact_mod_cast hqle)
            rw [abs_mul]
            exact (mul_le_mul hRz_le hlog_le (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          calc _ ≤ ((Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q)).card : ℝ) * L := by
                simpa [Finset.sum_const] using h1
            _ ≤ ((Ia.filter (fun q => q % (d * ℓ) = c % (d * ℓ))).card : ℝ) * L := by
                gcongr
            _ ≤ ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) + 1) * L :=
                mul_le_mul_of_nonneg_right (card_prog_Icc_le q₁ q₂ (d * ℓ) c hdl1) hL_nn
            _ = L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) + 1) := mul_comm _ _
        rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hmu1 : |((μ d : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc |((μ d : ℤ) : ℝ)| * Λ ℓ * |∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
                RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)|
            ≤ 1 * Λ ℓ * (L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) + 1)) := by gcongr
          _ = Λ ℓ * L * ((q₂ : ℝ) / ((d * ℓ : ℕ) : ℝ) + 1) := by ring
      · -- Not coprime to N => inner filter is empty!
        have hemp : Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          rw [Finset.mem_filter] at hq
          have hg := hcop_dl_N
          rw [Nat.coprime_iff_gcd_eq_one] at hg
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
          have hpN : p ∣ N := hpg.trans (Nat.gcd_dvd_left _ _)
          have hpdl : p ∣ d * ℓ := hpg.trans (Nat.gcd_dvd_right _ _)
          have hpv : p ∣ N - a * q := hpdl.trans hq.2.2
          have haq : a * q ≤ N := (lt_of_le_of_lt (Nat.mul_le_mul_left a (Finset.mem_Icc.mp hq.1).2) haq₂).le
          have hpaq : p ∣ a * q := by
            have hsub : a * q = N - (N - a * q) := by omega
            rw [hsub]; exact Nat.dvd_sub hpN hpv
          rcases hp.dvd_mul.mp hpaq with hpa | hpq
          · have := Nat.dvd_gcd hpa hpN; rw [hcop_aN.gcd_eq_one] at this; exact hp.not_dvd_one this
          · have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hpq
            have hple : p ≤ d * ℓ := Nat.le_of_dvd hdl1 hpdl
            have hqge : q₁ ≤ q := (Finset.mem_Icc.mp hq.1).1
            omega
        rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
        have hLam_nn : 0 ≤ Λ ℓ := ArithmeticFunction.vonMangoldt_nonneg
        positivity
    · rw [if_neg hrough, if_neg hrough, mul_zero, zero_mul, abs_zero]
  -- Split the bound into the (q2 / (d*l)) term and the (+1) term
  have hsum_le : |∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
        ((μ d : ℤ) : ℝ) * Λ ℓ * RzR z (d * ℓ) *
        ∑ q ∈ Ia.filter (fun q => q.Prime ∧ d * ℓ ∣ N - a * q),
          RzR z ((N - a * q) / (d * ℓ)) * Real.log (q : ℝ)| ≤
      (q₂ : ℝ) * L * (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
        if ∀ p ∈ (d * ℓ).primeFactors, Z < p then Λ ℓ / ((d * ℓ : ℕ) : ℝ) else 0) +
      L * (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ), Λ ℓ) := by
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ => hterm_le d hd ℓ hℓ))
    refine h1.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    split_ifs
    · ring_nf; rfl
    · have : 0 ≤ Λ ℓ := ArithmeticFunction.vonMangoldt_nonneg
      positivity
  -- Bound second sum: <= U0^2 * L
  have hsec : L * (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ), Λ ℓ) ≤
      ((U₀ : ℝ) ^ 2) * L ^ 2 := by
    have hinner : ∀ d ∈ Finset.Icc 1 U₀,
        ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ), Λ ℓ ≤ (U₀ : ℝ) * L := by
      intro d _
      calc _ ≤ ∑ _ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ), L := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓI := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hℓI.1) (by exact_mod_cast (hℓI.2.trans hU₀N)))
        _ = (((Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ)).card : ℝ) * L := by simp [Finset.sum_const]
        _ ≤ (U₀ : ℝ) * L := by
            gcongr
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    calc L * ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ), Λ ℓ
        ≤ L * ∑ _d ∈ Finset.Icc 1 U₀, ((U₀ : ℝ) * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hL_nn
      _ = ((U₀ : ℝ) ^ 2) * L ^ 2 := by simp [Finset.sum_const, Nat.card_Icc]; ring
  -- Bound first sum: pairs (d, l) with l = p^j, p | d, p > Z contribute <= 4 * L^2 / Z
  have hfirst : ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
        (if ∀ p ∈ (d * ℓ).primeFactors, Z < p then Λ ℓ / ((d * ℓ : ℕ) : ℝ) else 0) ≤
      4 * L ^ 2 / (Z : ℝ) := by
    let Pbig := (Finset.Icc (Z + 1) U₀).filter Nat.Prime
    -- Reindex nonzero pairs (d, l) into (p in Pbig, j in [1, log_2 U0 + 1], d' in [1, U0]) via (p*d', p^j)
    let Dom := (Finset.Icc 1 U₀).sigma (fun d => (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ))
    let Dom1 := Dom.filter (fun x => (∀ p ∈ (x.1 * x.2).primeFactors, Z < p) ∧ Λ x.2 ≠ 0)
    let Tgt := (Pbig ×ˢ Finset.Icc 1 (Nat.log 2 U₀ + 1)) ×ˢ Finset.Icc 1 U₀
    have hsum_eq : ∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
          (if ∀ p ∈ (d * ℓ).primeFactors, Z < p then Λ ℓ / ((d * ℓ : ℕ) : ℝ) else 0) =
        ∑ x ∈ Dom1, Λ x.2 / ((x.1 * x.2 : ℕ) : ℝ) := by
      rw [Finset.sum_sigma', Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : ∀ p ∈ (x.1 * x.2).primeFactors, Z < p
      · by_cases h2 : Λ x.2 ≠ 0
        · rw [if_pos h1, if_pos ⟨h1, h2⟩]
        · push Not at h2; rw [if_pos h1, if_neg (by tauto), h2, zero_div]
      · rw [if_neg h1, if_neg (by tauto)]
    rw [hsum_eq]
    let emb : (ℕ × ℕ) × ℕ → Σ _ : ℕ, ℕ := fun t => ⟨t.1.1 * t.2, t.1.1 ^ t.1.2⟩
    have hsub : Dom1 ⊆ Tgt.image emb := by
      intro ⟨d, ℓ⟩ hx
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hx
      dsimp only at hx
      obtain ⟨p, j, hp, hj, hℓeq⟩ := (isPrimePow_nat_iff ℓ).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hx.2.2)
      subst hℓeq
      have hpd : p ∣ d := by
        by_contra hnp
        exact hx.1.2.2 ((hp.coprime_iff_not_dvd.mpr hnp).pow_left j).symm
      have hp_gtZ : Z < p := hx.2.1 p (Nat.mem_primeFactors.mpr
        ⟨hp, (dvd_pow_self p (by omega)).trans (dvd_mul_left _ d),
         by have := Nat.mul_pos hx.1.1.1 (pow_pos hp.pos j); omega⟩)
      have hp_leU : p ≤ U₀ := (Nat.le_of_dvd hx.1.1.1 hpd).trans hx.1.1.2
      have hd'1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd hx.1.1.1 hpd) hp.pos
      have hd'U : d / p ≤ U₀ := (Nat.div_le_self d p).trans hx.1.1.2
      have hj_le : j ≤ Nat.log 2 U₀ + 1 := by
        have h2j : 2 ^ j ≤ U₀ := (Nat.pow_le_pow_left hp.two_le j).trans hx.1.2.1.2
        have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2j; omega
      refine Finset.mem_image.mpr ⟨((p, j), d / p), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hp_gtZ, hp_leU⟩, hp⟩,
           Finset.mem_Icc.mpr ⟨hj, hj_le⟩⟩, Finset.mem_Icc.mpr ⟨hd'1, hd'U⟩⟩
      · exact Sigma.ext (Nat.mul_div_cancel' hpd) HEq.rfl
    have hinj_Tgt : ∀ t ∈ Tgt, ∀ x ∈ Dom1, emb t = x →
        Λ x.2 / ((x.1 * x.2 : ℕ) : ℝ) = Real.log (t.1.1 : ℝ) / (((t.1.1 : ℝ) ^ (t.1.2 + 1)) * (t.2 : ℝ)) := by
      intro ⟨⟨p, j⟩, d'⟩ ht ⟨d, ℓ⟩ _ heq
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at ht
      have hp : p.Prime := ht.1.1.2
      have hj : 1 ≤ j := ht.1.2.1
      have hd_eq : p * d' = d := congrArg Sigma.fst heq
      have hℓ_eq : p ^ j = ℓ := by simpa using congrArg Sigma.snd heq
      rw [← hd_eq, ← hℓ_eq, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast; rw [pow_succ]; ring
    have hle_img : ∑ x ∈ Dom1, Λ x.2 / ((x.1 * x.2 : ℕ) : ℝ) ≤
        ∑ t ∈ Tgt, Real.log (t.1.1 : ℝ) / (((t.1.1 : ℝ) ^ (t.1.2 + 1)) * (t.2 : ℝ)) := by
      -- Map each x in Dom1 back to Tgt via Classical.choose
      have hchoose : ∀ x ∈ Dom1, ∃ t ∈ Tgt, emb t = x := fun x hx =>
        Finset.mem_image.mp (hsub hx)
      choose g hg_mem hg_eq using hchoose
      have hsum_g : ∑ x ∈ Dom1, Λ x.2 / ((x.1 * x.2 : ℕ) : ℝ) =
          ∑ x ∈ Dom1.attach, Real.log ((g x.1 x.2).1.1 : ℝ) /
            ((((g x.1 x.2).1.1 : ℝ) ^ ((g x.1 x.2).1.2 + 1)) * ((g x.1 x.2).2 : ℝ)) := by
        rw [← Finset.sum_attach Dom1]
        refine Finset.sum_congr rfl fun x _ => hinj_Tgt (g x.1 x.2) (hg_mem x.1 x.2) x.1 x.2 (hg_eq x.1 x.2)
      rw [hsum_g]
      let gSub : {x // x ∈ Dom1} → (ℕ × ℕ) × ℕ := fun x => g x.1 x.2
      have hinj_g : Set.InjOn gSub (Dom1.attach : Set _) := by
        intro x _ y _ hxy
        apply Subtype.ext
        have h1 := hg_eq x.1 x.2
        have h2 := hg_eq y.1 y.2
        rw [← h1, ← h2]
        exact congrArg emb hxy
      rw [← Finset.sum_image (f := fun t : (ℕ × ℕ) × ℕ =>
        Real.log (t.1.1 : ℝ) / (((t.1.1 : ℝ) ^ (t.1.2 + 1)) * (t.2 : ℝ))) hinj_g]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t ht _ => ?_)
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact hg_mem x.1 x.2
      · rw [Finset.mem_product, Finset.mem_product, Finset.mem_filter] at ht
        have hp1 : (1 : ℝ) ≤ (t.1.1 : ℝ) := by exact_mod_cast ht.1.1.2.one_le
        exact div_nonneg (Real.log_nonneg hp1) (by positivity)
    -- Factor the sum over Tgt = (Pbig x [1, log_2 U0 + 1]) x [1, U0]
    have hfactor : ∑ t ∈ Tgt, Real.log (t.1.1 : ℝ) / (((t.1.1 : ℝ) ^ (t.1.2 + 1)) * (t.2 : ℝ)) =
        (∑ p ∈ Pbig, Real.log (p : ℝ) / ((p : ℝ) ^ 2) *
          ∑ j ∈ Finset.Icc 1 (Nat.log 2 U₀ + 1), ((p : ℝ)⁻¹) ^ (j - 1)) *
        (∑ d' ∈ Finset.Icc 1 U₀, (1 : ℝ) / (d' : ℝ)) := by
      dsimp only [Tgt]
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow : (p : ℝ) ^ (j + 1) = (p : ℝ) ^ 2 * (p : ℝ) ^ (j - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, inv_pow]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have hgeom_p : ∀ p ∈ Pbig, ∑ j ∈ Finset.Icc 1 (Nat.log 2 U₀ + 1), ((p : ℝ)⁻¹) ^ (j - 1) ≤ 2 := by
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hsh : Finset.Icc 1 (Nat.log 2 U₀ + 1) =
          (Finset.range (Nat.log 2 U₀ + 1)).image (fun k => k + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; omega
      rw [hsh, Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp only [Nat.add_sub_cancel]
      have hpinv : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_iff_one_le_mul₀' hp_pos]
        linarith
      exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (inv_nonneg.mpr hp_pos.le) hpinv j).trans
        (sum_geometric_two_le _)
    have hPbig_sum : ∑ p ∈ Pbig, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Z : ℝ) := by
      have hsub : Pbig ⊆ Finset.Ioc Z (max Z U₀) := by
        intro p hp
        have hle := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Ioc.mpr ⟨hle.1, hle.2.trans (le_max_right _ _)⟩
      simp only [one_div]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      exact (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : Z ≠ 0)
        (le_max_left Z U₀)).trans (sub_le_self _ (by positivity))
    have hlogU : 1 + Real.log (U₀ : ℝ) ≤ 2 * L := by
      have h1 : Real.log (U₀ : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast hU₀1) (by exact_mod_cast hU₀N)
      linarith
    have hP_part : ∑ p ∈ Pbig, Real.log (p : ℝ) / ((p : ℝ) ^ 2) *
          ∑ j ∈ Finset.Icc 1 (Nat.log 2 U₀ + 1), ((p : ℝ)⁻¹) ^ (j - 1) ≤
        2 * L / (Z : ℝ) := by
      calc _ ≤ ∑ p ∈ Pbig, (L / ((p : ℝ) ^ 2)) * 2 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
            have hlogp : Real.log (p : ℝ) ≤ L :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast (hpI.2.trans hU₀N))
            exact mul_le_mul (div_le_div_of_nonneg_right hlogp (by positivity)) (hgeom_p p hp)
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 2 * L * ∑ p ∈ Pbig, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 2 * L * (1 / (Z : ℝ)) := mul_le_mul_of_nonneg_left hPbig_sum (by positivity)
        _ = 2 * L / (Z : ℝ) := by ring
    -- Handle U0 = 2 & N = 2 separately if needed: actually if N = 2 then Pbig = empty so hP_part = 0 <= 4 * L^2 / Z!
    have hharm := (harmonic_Icc_le_one_add_log hU₀1).trans hlogU
    calc ∑ x ∈ Dom1, Λ x.2 / ((x.1 * x.2 : ℕ) : ℝ)
        ≤ _ := hle_img
      _ = _ := hfactor
      _ ≤ (2 * L / (Z : ℝ)) * (2 * L) :=
          mul_le_mul hP_part hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 4 * L ^ 2 / (Z : ℝ) := by ring
  have h1 : (q₂ : ℝ) * L * (∑ d ∈ Finset.Icc 1 U₀, ∑ ℓ ∈ (Finset.Icc 1 U₀).filter (fun ℓ => ¬ Nat.Coprime d ℓ),
        if ∀ p ∈ (d * ℓ).primeFactors, Z < p then Λ ℓ / ((d * ℓ : ℕ) : ℝ) else 0) ≤
      4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) := by
    calc _ ≤ (q₂ : ℝ) * L * (4 * L ^ 2 / (Z : ℝ)) :=
          mul_le_mul_of_nonneg_left hfirst (by positivity)
      _ = 4 * (q₂ : ℝ) * L ^ 3 / (Z : ℝ) := by ring
  linarith

end

end KcThm16.TypeI
