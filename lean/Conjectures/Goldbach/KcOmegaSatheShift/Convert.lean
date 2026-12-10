import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec

/-!
# Conversion from `BlkDecomp` to `BlkMain` and `FrozenStmt`

Because the shift `b : ℤ` is fixed, `s_b` is constant and `s_b, s_b^2 = o(log log x)`
holds directly from `log log x -> atTop`.
-/

namespace KcSatheShift

namespace ConvertAux

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Elementary facts on the objects -/

lemma sb_nonneg (b : ℤ) : 0 ≤ sb b := by
  unfold sb
  exact Finset.sum_nonneg (fun p _ => by positivity)

lemma C2_nonneg : 0 ≤ C2 := by
  unfold C2
  apply tprod_nonneg
  intro p
  split_ifs with h
  · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
    have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1
    linarith
  · norm_num

lemma Sb_nonneg (b : ℤ) : 0 ≤ Sb b := by
  unfold Sb
  apply mul_nonneg (mul_nonneg (by norm_num) C2_nonneg)
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  apply div_nonneg <;> linarith

lemma lt_pR (R : ℝ) : R < (pR R : ℝ) := by
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (⌈R⌉₊ + 1)
    refine ⟨p, hp2, ?_⟩
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    push_cast at h2
    linarith
  exact (Nat.sInf_mem hne).2

/-- Common lower bound `Q` for `Rq`. -/
def Qr (R : ℝ) : ℝ := min (R + 1) ((R + (pR R : ℝ)) / 2)

lemma R_lt_Qr (R : ℝ) : R < Qr R := by
  unfold Qr
  have := lt_pR R
  apply lt_min <;> linarith

lemma Qr_le_Rq (flat : Bool) (R : ℝ) : Qr R ≤ Rq flat R := by
  unfold Qr Rq
  cases flat
  · simp only [Bool.false_eq_true, ite_false]; exact min_le_right _ _
  · simp only [ite_true]; exact min_le_left _ _

lemma R_le_Rq (flat : Bool) (R : ℝ) : R ≤ Rq flat R :=
  (R_lt_Qr R).le.trans (Qr_le_Rq flat R)

/-! ## Smallness of constant `s_b` relative to `log log x` -/

lemma sb_small (b : ℤ) (τ : ℝ) (hτ : 0 < τ) : ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    1 ≤ Real.log (Real.log (x : ℝ)) ∧
    sb b ≤ τ * Real.log (Real.log (x : ℝ)) ∧
    sb b ^ 2 ≤ τ * Real.log (Real.log (x : ℝ)) := by
  set Lmin : ℝ := max 1 (max (sb b / τ) (sb b ^ 2 / τ)) with hLmin
  have htend : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (htend.eventually (eventually_ge_atTop Lmin))
  refine ⟨x₀, fun x hx => ?_⟩
  have hL : Lmin ≤ Real.log (Real.log (x : ℝ)) := hx₀ x hx
  have h1 : 1 ≤ Real.log (Real.log (x : ℝ)) := (le_max_left _ _).trans hL
  have h2 : sb b / τ ≤ Real.log (Real.log (x : ℝ)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have h3 : sb b ^ 2 / τ ≤ Real.log (Real.log (x : ℝ)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  refine ⟨h1, ?_, ?_⟩
  · rw [mul_comm]; exact (div_le_iff₀ hτ).mp h2
  · rw [mul_comm]; exact (div_le_iff₀ hτ).mp h3

/-- `alpha = r' / m <= Rq` once `s_b <= tau_R * L2`. -/
lemma alpha_le (R : ℝ) (hR : 0 < R) (flat : Bool) {L s r : ℝ} (hL : 1 ≤ L)
    (hs : s ≤ (Qr R - R) / Qr R * L) (hr : r ≤ R * L) :
    0 < L - s ∧ r / (L - s) ≤ Rq flat R := by
  have hQ := R_lt_Qr R
  have hQ0 : 0 < Qr R := by linarith
  have hkey : Qr R * s ≤ (Qr R - R) * L := by
    have := mul_le_mul_of_nonneg_left hs hQ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hQ0.ne'] at this
  have hm : 0 < L - s := by nlinarith
  refine ⟨hm, ?_⟩
  rw [div_le_iff₀ hm]
  have : r ≤ Qr R * (L - s) := by nlinarith
  exact this.trans (mul_le_mul_of_nonneg_right (Qr_le_Rq flat R) hm.le)

/-! ## `main_of_decomp` -/

lemma lam_bound (lam : ℝ) (hlam : 0 < lam) :
    lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) ≤ 162 * lam := by
  set u : ℝ := 1 / (3 * lam) with hu
  have hu0 : 0 < u := by positivity
  have he : u ^ 3 / 6 ≤ Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu0.le 3
    simpa [Nat.factorial] using this
  have hneg : Real.exp (-1 / (3 * lam)) = (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg, hu, neg_div]
  rw [hneg, ← div_eq_mul_inv]
  calc lam⁻¹ ^ 2 / Real.exp u ≤ lam⁻¹ ^ 2 / (u ^ 3 / 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) he
    _ = 162 * lam := by
        rw [hu]; field_simp; ring

lemma main_core {π S H A η err K K1 ε' : ℝ} (hH : 0 ≤ H) (hA0 : 0 ≤ A) (hA1 : A ≤ K1)
    (hη : 0 ≤ η) (herr : 0 ≤ err) (hK : 0 ≤ K)
    (h1 : |S - H * ((1 - η) * A)| ≤ (err + ε') * H) (h2 : S ≤ π + ε' * H)
    (h3 : π ≤ S + (err + K * η + ε') * H) :
    |π - H * A| ≤ (2 * err + (K + K1) * η + 2 * ε') * H := by
  have h1' := abs_le.mp h1
  have hp1 : 0 ≤ η * (H * A) := mul_nonneg hη (mul_nonneg hH hA0)
  have hp2 : η * (H * A) ≤ η * (H * K1) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 hH) hη
  have hp3 : 0 ≤ err * H := mul_nonneg herr hH
  have hp4 : 0 ≤ K * η * H := mul_nonneg (mul_nonneg hK hη) hH
  have hp5 : 0 ≤ K1 * η * H := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

theorem main_of_decomp_proof (hE : BlkEuler) (hD : BlkDecomp) : BlkMain := by
  intro b hb flat R hR hRC
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  obtain ⟨γ, hγ, K, hK, hD'⟩ := hD b hb flat R hR hRC
  refine ⟨γ / 3, by positivity, 2 * K, by positivity, ?_⟩
  intro ε hε
  set η : ℝ := min (1 / 4) (ε / (4 * (K + K1))) with hηdef
  set lam : ℝ := min (1 / 8) (ε / (1296 * K)) with hlamdef
  have hK0 : 0 < K := by linarith
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  obtain ⟨x₁, hx₁⟩ := hD' η hη0 (min_le_left _ _) lam hlam0 (min_le_left _ _) (ε / 8)
    (by positivity)
  set τ : ℝ := (Qr R - R) / Qr R with hτdef
  have hQ := R_lt_Qr R
  have hτ0 : 0 < τ := div_pos (by linarith) (by linarith)
  obtain ⟨x₂, hx₂⟩ := sb_small b τ hτ0
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx j hj1 hjR
  obtain ⟨hL1, hsτ, _⟩ := hx₂ x (le_of_max_le_right hx)
  obtain ⟨W, _, h1120, hle, hge⟩ := hx₁ x (le_of_max_le_left hx) j hj1 hjR
  set r : ℕ := j - 1 - varpi b with hr
  have hrR : (r : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    have : ((r : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi b : ℝ) := by
      rw [hr]
      have h3 : varpi b + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; exact hjR
  obtain ⟨hm, hαR⟩ := alpha_le R hR flat hL1 hsτ hrR
  have hmb : mb b x = Real.log (Real.log (x : ℝ)) - sb b := rfl
  have hα0 : 0 ≤ (r : ℝ) / mb b x := by rw [hmb]; positivity
  obtain ⟨_, hAlo, hAhi⟩ := (hE' flat b hb hRC).1 ((r : ℝ) / mb b x) hα0 (by rw [hmb]; exact hαR)
  have hK1pos : 0 < 1 / K1 := by positivity
  have hH : 0 ≤ Hstar b x r := by
    unfold Hstar
    apply div_nonneg
    · apply mul_nonneg (mul_nonneg (Sb_nonneg b) (Nat.cast_nonneg _))
      apply pow_nonneg; rw [← hmb] at hm; exact hm.le
    · positivity
  have herr0 : 0 ≤ errOf K γ lam r := by unfold errOf; positivity
  have hcore := main_core (π := (piSel flat b j x : ℝ)) hH (hK1pos.le.trans hAlo) hAhi hη0.le
    herr0 hK0.le h1120 hle hge
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hH)
  have hlb := lam_bound lam hlam0
  have hlam1 : lam ≤ ε / (1296 * K) := min_le_right _ _
  have hη1 : η ≤ ε / (4 * (K + K1)) := min_le_right _ _
  have hA : 2 * (K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))) ≤ ε / 4 := by
    have : 2 * (K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam))) ≤ 2 * K * (162 * lam) := by
      rw [mul_assoc K, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hlb (by positivity)
    have h2 : 2 * K * (162 * lam) ≤ 2 * K * (162 * (ε / (1296 * K))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 2 * K * (162 * (ε / (1296 * K))) = ε / 4 := by field_simp; ring
    linarith
  have hB : (K + K1) * η ≤ ε / 4 := by
    have hpos : 0 < K + K1 := by linarith
    calc (K + K1) * η ≤ (K + K1) * (ε / (4 * (K + K1))) :=
          mul_le_mul_of_nonneg_left hη1 hpos.le
      _ = ε / 4 := by field_simp
  have hexp : Real.exp (-γ * (r : ℝ) / 3) = Real.exp (-(γ / 3) * (r : ℝ)) := by
    congr 1; ring
  unfold errOf
  rw [hexp]
  linarith

/-! ## `convert` -/

lemma one_sub_pow_le_exp (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    (1 - t) ^ n ≤ Real.exp (-((n : ℝ) * t)) := by
  have h : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  calc (1 - t) ^ n ≤ Real.exp (-t) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-((n : ℝ) * t)) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma exp_mul_le_one_sub_pow (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    Real.exp (-((n : ℝ) * t)) * (1 - (n : ℝ) * t ^ 2 / (1 - t)) ≤ (1 - t) ^ n := by
  have h1t : 0 < 1 - t := by linarith
  have hb : Real.exp (-(t / (1 - t))) ≤ 1 - t := by
    have h := Real.add_one_le_exp (t / (1 - t))
    have heq : t / (1 - t) + 1 = (1 - t)⁻¹ := by field_simp; ring
    rw [heq] at h
    rw [Real.exp_neg]
    calc (Real.exp (t / (1 - t)))⁻¹ ≤ ((1 - t)⁻¹)⁻¹ :=
          inv_anti₀ (by positivity) h
      _ = 1 - t := inv_inv _
  have hpow : Real.exp (-((n : ℝ) * (t / (1 - t)))) ≤ (1 - t) ^ n := by
    calc Real.exp (-((n : ℝ) * (t / (1 - t)))) = Real.exp (-(t / (1 - t))) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - t) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hb n
  have hsplit : -((n : ℝ) * (t / (1 - t))) = -((n : ℝ) * t) + -((n : ℝ) * t ^ 2 / (1 - t)) := by
    field_simp; ring
  rw [hsplit, Real.exp_add] at hpow
  have hl : 1 - (n : ℝ) * t ^ 2 / (1 - t) ≤ Real.exp (-((n : ℝ) * t ^ 2 / (1 - t))) := by
    linarith [Real.add_one_le_exp (-((n : ℝ) * t ^ 2 / (1 - t)))]
  calc Real.exp (-((n : ℝ) * t)) * (1 - (n : ℝ) * t ^ 2 / (1 - t))
      ≤ Real.exp (-((n : ℝ) * t)) * Real.exp (-((n : ℝ) * t ^ 2 / (1 - t))) :=
        mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
    _ ≤ _ := hpow

lemma convert_core {π X μ E Aα Aξ K1 e ε' D δ : ℝ}
    (hX : 0 ≤ X) (hK1 : 1 ≤ K1) (hE0 : 0 ≤ E) (_hμ0 : 0 ≤ μ) (hμE : μ ≤ E)
    (hμlow : E * (1 - D) ≤ μ) (hD : D ≤ δ)
    (hAα0 : 0 ≤ Aα) (hAα1 : Aα ≤ K1) (hAξ : 1 / K1 ≤ Aξ) (hLip : |Aα - Aξ| ≤ K1 * δ)
    (he : 0 ≤ e) (hε' : 0 ≤ ε')
    (hmain : |π - X * μ * Aα| ≤ (e + ε') * (X * μ)) :
    |π - X * (E * Aξ)| ≤ (K1 * e + K1 * ε' + 2 * K1 ^ 2 * δ) * (X * (E * Aξ)) := by
  have hK0 : 0 < K1 := by linarith
  have hAξ1 : 1 ≤ K1 * Aξ := by
    have := mul_le_mul_of_nonneg_left hAξ hK0.le
    rwa [mul_one_div_cancel hK0.ne'] at this
  have hAξ0 : 0 ≤ Aξ := le_trans (by positivity) hAξ
  set P := E * Aξ with hP
  have hEP : E ≤ K1 * P := by
    calc E = E * 1 := (mul_one E).symm
      _ ≤ E * (K1 * Aξ) := mul_le_mul_of_nonneg_left hAξ1 hE0
      _ = K1 * P := by rw [hP]; ring
  have hP0 : 0 ≤ P := mul_nonneg hE0 hAξ0
  have hdiff : |μ * Aα - P| ≤ 2 * K1 ^ 2 * δ * P := by
    have hE_mu : E - μ ≤ E * δ := by nlinarith
    have hδ0 : 0 ≤ δ := by
      have : 0 ≤ D ∨ D < 0 := le_or_gt 0 D
      rcases this with h | h
      · linarith
      · have := abs_nonneg (Aα - Aξ)
        nlinarith
    have h1 : |(μ - E) * Aα| ≤ E * δ * K1 := by
      rw [abs_mul, abs_of_nonneg hAα0, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact mul_le_mul hE_mu hAα1 hAα0 (by positivity)
    have h2 : |E * (Aα - Aξ)| ≤ E * (K1 * δ) := by
      rw [abs_mul, abs_of_nonneg hE0]
      exact mul_le_mul_of_nonneg_left hLip hE0
    have heq : μ * Aα - P = (μ - E) * Aα + E * (Aα - Aξ) := by rw [hP]; ring
    rw [heq]
    calc |(μ - E) * Aα + E * (Aα - Aξ)| ≤ |(μ - E) * Aα| + |E * (Aα - Aξ)| := abs_add_le _ _
      _ ≤ E * δ * K1 + E * (K1 * δ) := add_le_add h1 h2
      _ = 2 * K1 * δ * E := by ring
      _ ≤ 2 * K1 * δ * (K1 * P) := mul_le_mul_of_nonneg_left hEP (by positivity)
      _ = 2 * K1 ^ 2 * δ * P := by ring
  have hXμ : X * μ ≤ K1 * (X * P) := by
    calc X * μ ≤ X * E := mul_le_mul_of_nonneg_left hμE hX
      _ ≤ X * (K1 * P) := mul_le_mul_of_nonneg_left hEP hX
      _ = K1 * (X * P) := by ring
  have hsplit : π - X * P = (π - X * μ * Aα) + X * (μ * Aα - P) := by ring
  rw [hsplit]
  calc |(π - X * μ * Aα) + X * (μ * Aα - P)|
      ≤ |π - X * μ * Aα| + |X * (μ * Aα - P)| := abs_add_le _ _
    _ ≤ (e + ε') * (X * μ) + X * (2 * K1 ^ 2 * δ * P) := by
        refine add_le_add hmain ?_
        rw [abs_mul, abs_of_nonneg hX]
        exact mul_le_mul_of_nonneg_left hdiff hX
    _ ≤ (e + ε') * (K1 * (X * P)) + X * (2 * K1 ^ 2 * δ * P) :=
        (add_le_add (mul_le_mul_of_nonneg_left hXμ (by linarith)) le_rfl)
    _ = (K1 * e + K1 * ε' + 2 * K1 ^ 2 * δ) * (X * P) := by ring

/-- Conversion in terms of the Spec objects, with right-hand error normalized by `M`. -/
theorem convert_clean (hE : BlkEuler) (hM : BlkMain) :
    ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ,
      ∀ x : ℕ, x₀ ≤ x →
      ∀ j : ℕ, 1 ≤ j - 1 - varpi b →
        ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
        Tendsto (fun y : ℕ => GpSel flat b
            (((j - 1 - varpi b : ℕ) : ℝ) / Real.log (Real.log (x : ℝ))) y) atTop
          (nhds (Glim flat b (((j - 1 - varpi b : ℕ) : ℝ) / Real.log (Real.log (x : ℝ))))) ∧
        |(piSel flat b j x : ℝ) - Sb b / Real.Gamma (1 +
            ((j - 1 - varpi b : ℕ) : ℝ) / Real.log (Real.log (x : ℝ))) *
            Glim flat b (((j - 1 - varpi b : ℕ) : ℝ) / Real.log (Real.log (x : ℝ))) *
            ((x : ℝ) * Real.log (Real.log (x : ℝ)) ^ (j - 1 - varpi b) /
              (((Nat.factorial (j - 1 - varpi b) : ℝ)) * (Real.log (x : ℝ)) ^ 2))|
          ≤ (K * Real.exp (-c * ((j - 1 - varpi b : ℕ) : ℝ)) + ε) *
            ((x : ℝ) * Real.log (Real.log (x : ℝ)) ^ (j - 1 - varpi b) /
              (((Nat.factorial (j - 1 - varpi b) : ℝ)) * (Real.log (x : ℝ)) ^ 2)) := by
  intro b hb flat R hR hRC
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  obtain ⟨c, hc, K, hK, hM'⟩ := hM b hb flat R hR hRC
  set B : ℝ := max 1 (Sb b * K1) with hBdef
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := by linarith
  have hSbK1_le_B : Sb b * K1 ≤ B := le_max_right _ _
  refine ⟨c, hc, K * K1 * B, by positivity, ?_⟩
  intro ε hε
  have hK0 : 0 < K1 := by linarith
  set ε' : ℝ := ε / B with hε'def
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨x₁, hx₁⟩ := hM' (ε' / (2 * K1)) (by positivity)
  have hQ := R_lt_Qr R
  set τ : ℝ := min (min (1 / 2) ((Qr R - R) / Qr R)) (ε' / (8 * R * K1 ^ 2)) with hτdef
  have hτ0 : 0 < τ := lt_min (lt_min (by norm_num) (div_pos (by linarith) (by linarith)))
    (by positivity)
  have hτ1 : τ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ2 : τ ≤ (Qr R - R) / Qr R := (min_le_left _ _).trans (min_le_right _ _)
  have hτ3 : τ ≤ ε' / (8 * R * K1 ^ 2) := min_le_right _ _
  obtain ⟨x₂, hx₂⟩ := sb_small b τ hτ0
  refine ⟨max x₁ x₂, ?_⟩
  intro x hx j hj1 hjR
  obtain ⟨hL1, hsτ, hs2⟩ := hx₂ x (le_of_max_le_right hx)
  have hmainX := hx₁ x (le_of_max_le_left hx) j hj1 hjR
  set r : ℕ := j - 1 - varpi b with hr
  set L : ℝ := Real.log (Real.log (x : ℝ)) with hLdef
  set s : ℝ := sb b with hsdef
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ s := sb_nonneg b
  have hrR : (r : ℝ) ≤ R * L := by
    have : ((r : ℕ) : ℝ) = (j : ℝ) - 1 - (varpi b : ℝ) := by
      rw [hr]
      have h3 : varpi b + 1 ≤ j := by omega
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [this]; exact hjR
  have hsτ' : s ≤ (Qr R - R) / Qr R * L :=
    hsτ.trans (mul_le_mul_of_nonneg_right hτ2 hL0.le)
  obtain ⟨hm, hαR⟩ := alpha_le R hR flat hL1 hsτ' hrR
  have hmb : mb b x = L - s := rfl
  set ξ : ℝ := (r : ℝ) / L with hξ
  set α : ℝ := (r : ℝ) / mb b x with hα
  have hξ0 : 0 ≤ ξ := by positivity
  have hξR : ξ ≤ R := by rw [hξ, div_le_iff₀ hL0]; exact hrR
  have hξq : ξ ≤ Rq flat R := hξR.trans (R_le_Rq flat R)
  have hα0 : 0 ≤ α := by rw [hα, hmb]; positivity
  have hαq : α ≤ Rq flat R := by rw [hα, hmb]; exact hαR
  have hEul := hE' flat b hb hRC
  obtain ⟨hTend, hAξlo, hAξhi⟩ := hEul.1 ξ hξ0 hξq
  obtain ⟨_, hAαlo, hAαhi⟩ := hEul.1 α hα0 hαq
  have hLip := hEul.2 α ξ hα0 hαq hξ0 hξq
  refine ⟨hTend, ?_⟩
  set t : ℝ := s / L with ht
  have ht0 : 0 ≤ t := by positivity
  have htτ : t ≤ τ := by rw [ht, div_le_iff₀ hL0]; exact hsτ
  have ht1 : t ≤ 1 / 2 := htτ.trans hτ1
  set M : ℝ := (x : ℝ) * L ^ r / (((Nat.factorial r : ℝ)) * (Real.log (x : ℝ)) ^ 2) with hMdef
  have hM0 : 0 ≤ M := by positivity
  set X : ℝ := Sb b * M with hX
  have hX0 : 0 ≤ X := mul_nonneg (Sb_nonneg b) hM0
  set E : ℝ := Real.exp (-(s * ξ)) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnt : (r : ℝ) * t = s * ξ := by rw [ht, hξ]; field_simp
  have hHstar : Hstar b x r = X * (1 - t) ^ r := by
    rw [hX, hMdef]
    unfold Hstar
    rw [hmb]
    have : L - s = L * (1 - t) := by rw [ht]; field_simp
    rw [this, mul_pow]
    field_simp
  have hμE : (1 - t) ^ r ≤ E := by
    have := one_sub_pow_le_exp t ht0 (by linarith) r
    rwa [hnt] at this
  have hμlow : E * (1 - (r : ℝ) * t ^ 2 / (1 - t)) ≤ (1 - t) ^ r := by
    have := exp_mul_le_one_sub_pow t ht0 (by linarith) r
    rwa [hnt] at this
  have hRt : (r : ℝ) * t ^ 2 ≤ R * τ := by
    have h1 : (r : ℝ) * s ^ 2 ≤ (R * L) * (τ * L) :=
      calc (r : ℝ) * s ^ 2 ≤ (R * L) * s ^ 2 := mul_le_mul_of_nonneg_right hrR (sq_nonneg _)
        _ ≤ (R * L) * (τ * L) := mul_le_mul_of_nonneg_left hs2 (by positivity)
    rw [ht, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have he : (R * L) * (τ * L) = R * τ * L ^ 2 := by ring
    linarith
  have hD : (r : ℝ) * t ^ 2 / (1 - t) ≤ 2 * R * τ := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ R * τ := by positivity
    have h2 : 0 ≤ R * τ * (1 - 2 * t) := mul_nonneg this (by linarith)
    linarith
  have hαξ : |α - ξ| ≤ 2 * R * τ := by
    have hdiff : α - ξ = (r : ℝ) * s / ((L - s) * L) := by
      rw [hα, hξ, hmb]; field_simp; ring
    rw [hdiff, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : (r : ℝ) * s ≤ (R * L) * (τ * L) :=
      mul_le_mul hrR hsτ hs0 (by positivity)
    have h2 : L ≤ 2 * (L - s) := by
      have : s ≤ L / 2 := by
        calc s ≤ τ * L := hsτ
          _ ≤ (1 / 2) * L := mul_le_mul_of_nonneg_right hτ1 hL0.le
          _ = L / 2 := by ring
      linarith
    have : 0 ≤ R * τ * L := by positivity
    have h3 : 0 ≤ R * τ * L * (2 * (L - s) - L) := mul_nonneg this (by linarith)
    have he : (R * L) * (τ * L) = R * τ * L * L := by ring
    linarith
  have hLip' : |Afun flat b α - Afun flat b ξ| ≤ K1 * (2 * R * τ) :=
    hLip.trans (mul_le_mul_of_nonneg_left hαξ hK0.le)
  have hmain : |(piSel flat b j x : ℝ) - X * (1 - t) ^ r * Afun flat b α|
      ≤ (K * Real.exp (-c * (r : ℝ)) + ε' / (2 * K1)) * (X * (1 - t) ^ r) := by
    rw [← hHstar]; exact hmainX
  have hcore := convert_core (π := (piSel flat b j x : ℝ)) hX0 hK1 hE0 (pow_nonneg (by linarith) r)
    hμE hμlow hD (le_trans (by positivity) hAαlo) hAαhi hAξlo hLip' (by positivity) (by positivity) hmain
  have hFM : Sb b / Real.Gamma (1 + ξ) * Glim flat b ξ * M = X * (E * Afun flat b ξ) := by
    have hexp : Real.exp (-(s * ξ)) * Real.exp (s * ξ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hA : E * Afun flat b ξ = Glim flat b ξ / Real.Gamma (1 + ξ) := by
      unfold Afun
      rw [← hsdef, hEdef, ← mul_div_assoc, ← mul_assoc, hexp, one_mul]
    rw [hA, hX]
    ring
  rw [hFM]
  have hXEA_le : X * (E * Afun flat b ξ) ≤ B * M := by
    have hEA : E * Afun flat b ξ ≤ K1 := by
      calc E * Afun flat b ξ ≤ 1 * K1 := mul_le_mul hE1 hAξhi (le_trans (by positivity) hAξlo) zero_le_one
        _ = K1 := one_mul K1
    calc X * (E * Afun flat b ξ) ≤ X * K1 := mul_le_mul_of_nonneg_left hEA hX0
      _ = (Sb b * K1) * M := by rw [hX]; ring
      _ ≤ B * M := mul_le_mul_of_nonneg_right hSbK1_le_B hM0
  have hcoeff : K1 * (K * Real.exp (-c * (r : ℝ))) + K1 * (ε' / (2 * K1)) + 2 * K1 ^ 2 * (2 * R * τ)
      ≤ K * K1 * Real.exp (-c * (r : ℝ)) + ε' := by
    have h1 : K1 * (ε' / (2 * K1)) = ε' / 2 := by field_simp
    have h2 : 2 * K1 ^ 2 * (2 * R * τ) ≤ ε' / 2 := by
      have : 2 * K1 ^ 2 * (2 * R * τ) ≤ 2 * K1 ^ 2 * (2 * R * (ε' / (8 * R * K1 ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ3 (by positivity)) (by positivity)
      have h3 : 2 * K1 ^ 2 * (2 * R * (ε' / (8 * R * K1 ^ 2))) = ε' / 2 := by
        field_simp; ring
      linarith
    have h3 : K1 * (K * Real.exp (-c * (r : ℝ))) = K * K1 * Real.exp (-c * (r : ℝ)) := by ring
    linarith
  have hXEA0 : 0 ≤ X * (E * Afun flat b ξ) :=
    mul_nonneg hX0 (mul_nonneg hE0 (le_trans (by positivity) hAξlo))
  have hstep1 : |(piSel flat b j x : ℝ) - X * (E * Afun flat b ξ)| ≤
      (K * K1 * Real.exp (-c * (r : ℝ)) + ε') * (X * (E * Afun flat b ξ)) :=
    hcore.trans (mul_le_mul_of_nonneg_right hcoeff hXEA0)
  have hstep2 : (K * K1 * Real.exp (-c * (r : ℝ)) + ε') * (X * (E * Afun flat b ξ)) ≤
      (K * K1 * Real.exp (-c * (r : ℝ)) + ε') * (B * M) :=
    mul_le_mul_of_nonneg_left hXEA_le (by positivity)
  have hstep3 : (K * K1 * Real.exp (-c * (r : ℝ)) + ε') * (B * M) =
      (K * K1 * B * Real.exp (-c * (r : ℝ)) + ε) * M := by
    rw [hε'def]
    field_simp
  exact (hstep1.trans hstep2).trans hstep3.le

theorem convert_proof (hE : BlkEuler) (hM : BlkMain) : FrozenStmt := by
  have hC := convert_clean hE hM
  unfold FrozenStmt
  intro C₂' Sb' vp' Pb' Ph' Phb' pb' pbb' b hb
  constructor
  · intro R hR hRPb
    obtain ⟨c, hc, K, hK, h⟩ := hC b hb false R hR (Or.inr hRPb)
    refine ⟨c, hc, K, hK, fun ε hε => ?_⟩
    obtain ⟨x₀, hx₀⟩ := h ε hε
    refine ⟨x₀, fun x hx j hj1 hjR => ?_⟩
    obtain ⟨h1, h2⟩ := hx₀ x hx j hj1 hjR
    exact ⟨_, h1, h2⟩
  · intro R hR
    obtain ⟨c, hc, K, hK, h⟩ := hC b hb true R hR (Or.inl rfl)
    refine ⟨c, hc, K, hK, fun ε hε => ?_⟩
    obtain ⟨x₀, hx₀⟩ := h ε hε
    refine ⟨x₀, fun x hx j hj1 hjR => ?_⟩
    obtain ⟨h1, h2⟩ := hx₀ x hx j hj1 hjR
    exact ⟨_, h1, h2⟩

theorem frozen_of_parts (hE : BlkEuler) (hW : Blk1110W) (hA : Blk1110A) (hU : Blk1110U) :
    FrozenStmt :=
  convert_proof hE (main_of_decomp_proof hE (blkDecomp_of_parts hW hA hU))

end

end ConvertAux

noncomputable section

theorem main_of_decomp_proof (hE : BlkEuler) (hD : BlkDecomp) : BlkMain :=
  ConvertAux.main_of_decomp_proof hE hD

theorem convert_proof (hE : BlkEuler) (hM : BlkMain) : FrozenStmt :=
  ConvertAux.convert_proof hE hM

theorem frozen_of_parts (hE : BlkEuler) (hW : Blk1110W) (hA : Blk1110A) (hU : Blk1110U) :
    FrozenStmt :=
  ConvertAux.frozen_of_parts hE hW hA hU

end

end KcSatheShift
