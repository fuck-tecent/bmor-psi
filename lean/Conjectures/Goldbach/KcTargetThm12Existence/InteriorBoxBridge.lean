import Conjectures.Goldbach.KcTargetThm12Existence.InteriorNormalizedBoxes
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorMeanSquare
import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeIIAdapter

namespace KcSieveInterior

open Finset Filter

/-- A normalized Type II bound for each dyadic box that can meet the middle half.
The exponent `a` includes the available saving from the actual cofactor weight `c`. -/
def InteriorBoxBound (ζ ε : ℝ) (c : ℕ → ℕ → ℂ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ M R : ℕ,
    (N : ℝ) ^ (1 / 20 : ℝ) ≤ (M : ℝ) → (N : ℝ) ^ (1 / 20 : ℝ) ≤ (R : ℝ) →
    BoxCanMeet N M R → ∀ β : ℕ → ℂ, (∀ r, ‖β r‖ ≤ 1) →
    (∀ r, β r ≠ 0 → R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r N ∧ (r = 1 ∨ zz ζ N < (r.minFac : ℝ))) →
    ‖interiorBilinearBox ζ ε N 7 M R (c N) β‖ ≤ C * (N : ℝ) * Real.log (N : ℝ) ^ (-a)

private theorem norm_active_box_sum_le {N D R n : ℕ} (hD : 0 < D) (hR : 0 < R)
    {B : ℝ} (hB : 0 ≤ B) (F : ℕ → ℕ → ℂ)
    (hzero : ∀ i j, ¬ BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j) → F i j = 0)
    (hbound : ∀ i j, BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j) → ‖F i j‖ ≤ B) :
    ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j‖ ≤ 5 * (n : ℝ) * B := by
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.range n, ‖∑ j ∈ Finset.range n, F i j‖ ≤ ∑ _i ∈ Finset.range n, 5 * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      let A := (Finset.range n).filter (fun j => BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j))
      have hA : (A.card : ℝ) ≤ 5 := by
        exact_mod_cast active_box_card (N := N) (n := n) (Nat.mul_pos hD (Nat.two_pow_pos i)) hR
      have hsum : (∑ j ∈ Finset.range n, F i j) = ∑ j ∈ A, F i j := by
        rw [show A = (Finset.range n).filter (fun j => BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j)) by rfl,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j)
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, hzero i j hj]
      rw [hsum]
      calc
        ‖∑ j ∈ A, F i j‖ ≤ ∑ j ∈ A, ‖F i j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ A, B := Finset.sum_le_sum fun j hj => hbound i j (Finset.mem_filter.mp hj).2
        _ = (A.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 * B := mul_le_mul_of_nonneg_right hA hB
    _ = 5 * (n : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Restoring the normalized Vaughan coefficient costs one logarithm. Summing
all active dyadic boxes costs one further logarithm. -/
theorem interiorTypeII_error_of_box_bound {ζ ε a : ℝ} {c : ℕ → ℕ → ℂ}
    (hA : ∀ᶠ N : ℕ in atTop, Even N → AGood ζ ε N 7)
    (hc0 : ∀ N n, ¬ Nat.Coprime n N → c N n = 0)
    (hblock : InteriorBoxBound ζ ε c a) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ‖T3 ζ N (Fc ε (1 / 4) N 7 (c N))‖ ≤ C' * (N : ℝ) * Real.log (N : ℝ) ^ (-(a - 2)) := by
  obtain ⟨C, hC, hbox⟩ := hblock
  obtain ⟨N₀, hN₀⟩ := typeII_eventually
  refine ⟨15 * C, by positivity, ?_⟩
  filter_upwards [hA, hbox, eventually_ge_atTop N₀] with N hAN hboxN hlarge hEven
  obtain ⟨hN, hD, hR, hL⟩ := hN₀ N hlarge
  let D := D0 N
  let R := R0 N
  let n := Nat.log 2 N + 1
  let L : ℝ := Real.log (N : ℝ)
  have hLp : 0 < L := by dsimp [L]; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hDpos : 0 < D := by exact_mod_cast show (1 : ℝ) ≤ (D : ℝ) from hpow.trans hD
  have hRpos : 0 < R := by exact_mod_cast show (1 : ℝ) ≤ (R : ℝ) from hpow.trans hR
  have hv : v0 (1 / 4) N ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsize : N < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) N
  let f : ℕ → ℕ → ℂ := fun d r =>
    nu (zz ζ N) d * cV (V0 N) r * Rz (zz ζ N) r * Fc ε (1 / 4) N 7 (c N) (d * r)
  have hvanish : ∀ d r, 1 ≤ d → 1 ≤ r → (N < d ∨ N < r) → f d r = 0 := by
    intro d r hd hr h
    have hdr : N < d * r := h.elim
      (fun h' => h'.trans_le (Nat.le_mul_of_pos_right d hr))
      (fun h' => h'.trans_le (Nat.le_mul_of_pos_left r hd))
    have hout : ¬ (u0 (1 / 4) N ≤ d * r ∧ d * r ≤ v0 (1 / 4) N) :=
      fun hh => (not_le.mpr hdr) (hh.2.trans hv)
    simp only [f, Fc, ite_eq_right hout, mul_zero]
  let F : ℕ → ℕ → ℂ := fun i j => ∑ d ∈ Finset.Ioc (D * 2 ^ i) (2 * (D * 2 ^ i)),
    ∑ r ∈ Finset.Ioc (R * 2 ^ j) (2 * (R * 2 ^ j)), f d r
  have hT : T3 ζ N (Fc ε (1 / 4) N 7 (c N)) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j :=
    typeII_sum_dyadic2 f D R N n (hsize.le.trans (Nat.le_mul_of_pos_left _ hDpos))
      (hsize.le.trans (Nat.le_mul_of_pos_left _ hRpos)) hvanish
  have hzero : ∀ i j, ¬ BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j) → F i j = 0 := by
    intro i j hij
    unfold F
    refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
    have hout : ¬ (u0 (1 / 4) N ≤ d * r ∧ d * r ≤ v0 (1 / 4) N) :=
      fun hh => hij (boxCanMeet_of_product hd hr hh.1 hh.2)
    simp only [f, Fc, ite_eq_right hout, mul_zero]
  have hF : ∀ i j, BoxCanMeet N (D * 2 ^ i) (R * 2 ^ j) → ‖F i j‖ ≤
      L * (C * (N : ℝ) * L ^ (-a)) := by
    intro i j hij
    have hi : (N : ℝ) ^ (1 / 20 : ℝ) ≤ ((D * 2 ^ i : ℕ) : ℝ) :=
      hD.trans (by exact_mod_cast Nat.le_mul_of_pos_right D (Nat.two_pow_pos i))
    have hj : (N : ℝ) ^ (1 / 20 : ℝ) ≤ ((R * 2 ^ j : ℕ) : ℝ) :=
      hR.trans (by exact_mod_cast Nat.le_mul_of_pos_right R (Nat.two_pow_pos j))
    have hb := hboxN hEven _ _ hi hj hij (vaughanBeta ζ N (R * 2 ^ j))
      (vaughanBeta_norm_le_one hN _) (fun _ => vaughanBeta_support)
    unfold F f
    rw [typeII_normalized_box_eq hN (hAN hEven) (c N) (hc0 N), norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hLp.le]
    exact mul_le_mul_of_nonneg_left hb hLp.le
  have hB : 0 ≤ L * (C * (N : ℝ) * L ^ (-a)) := by positivity
  have hcount : (n : ℝ) ≤ 3 * L := typeII_count N hN hL
  have hpow' : L * (L * L ^ (-a)) = L ^ (-(a - 2)) := by
    calc
      L * (L * L ^ (-a)) = (L ^ (1 : ℝ) * L ^ (1 : ℝ)) * L ^ (-a) := by simp [Real.rpow_one, mul_assoc]
      _ = L ^ (-(a - 2)) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
        congr 1
        ring
  rw [hT]
  calc
    ‖∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F i j‖ ≤ 5 * (n : ℝ) * (L * (C * (N : ℝ) * L ^ (-a))) :=
      norm_active_box_sum_le hDpos hRpos hB F hzero hF
    _ ≤ 5 * (3 * L) * (L * (C * (N : ℝ) * L ^ (-a))) := by gcongr
    _ = 15 * C * (N : ℝ) * L ^ (-(a - 2)) := by rw [← hpow']; ring

/-- The two normalized dyadic bounds with exponents above `3` and `2` suffice
for seven almost-equal interior products and the fixed parameter `η = 1/4`. -/
theorem interiorTypeII_of_box_bounds {ζ ε a b : ℝ}
    (hA : ∀ᶠ N : ℕ in atTop, Even N → AGood ζ ε N 7)
    (ha : 3 < a) (hb : 2 < b)
    (hprime : InteriorBoxBound ζ ε c1 a) (hmodel : InteriorBoxBound ζ ε c2 b) : InteriorTypeII ζ ε := by
  obtain ⟨C₁, _, h₁⟩ := interiorTypeII_error_of_box_bound hA c1_eq_zero_of_not_coprime hprime
  obtain ⟨C₂, _, h₂⟩ := interiorTypeII_error_of_box_bound hA c2_eq_zero_of_not_coprime hmodel
  exact interiorTypeII_of_log_bounds (by linarith : 1 < a - 2) (by linarith : 0 < b - 2) h₁ h₂

/-- A supply of the improved normalized box estimates, in the form needed by
seven-factor existence. -/
def EventualSevenBoxes : Prop :=
  ZeroFree → ∀ ε : ℝ, 0 < ε → ε < 1 / 9 → ∃ ζ a b : ℝ,
    0 < ζ ∧ ζ < 1 ∧ ε / 2 < ζ ∧ 3 < a ∧ 2 < b ∧
    InteriorBoxBound ζ ε c1 a ∧ InteriorBoxBound ζ ε c2 b

theorem eventualSevenTypeII_of_boxes (hMertens : ZeroFree → MertensBand)
    (hboxes : EventualSevenBoxes) : EventualSevenTypeII := by
  intro hZ ε hε hε9
  obtain ⟨ζ, a, b, hζ0, hζ1, hscale, ha, hb, hprim, hmodel⟩ := hboxes hZ ε hε hε9
  obtain ⟨N₀, hN₀⟩ := aGood_eventually (hMertens hZ) ε hε (by linarith) hscale 7 (by norm_num)
  exact ⟨ζ, hζ0, hζ1, hscale, interiorTypeII_of_box_bounds (eventually_atTop.mpr ⟨N₀, hN₀⟩) ha hb hprim hmodel⟩

end KcSieveInterior
