import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleLink
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleGcd
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleSmall
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.ScheduleDegenerate
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BadSteps
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselBounds

/- Uniformly in a stage, the mean row has a main term from a complete
difference average, and an error of order 1/B. Constants are fixed before
the block size, the pre-sieve and the global step lengths. -/
namespace GBDiag.Schedule
open Finset Filter GreenTao
open scoped BigOperators Classical
noncomputable section

theorem narrow_prob {Z Y P Q B : ℕ} (j a b C : ℕ)
    (hB : 0 < B) (hY : B^3 ≤ Y) (hP : 0 < P) (hQ : 0 < Q) :
    (𝔼 s ∈ space Z Y P Q, if Regular j a b C B s ∧ ¬Wide j B Y s then (1:ℝ) else 0)
      ≤ 3 / (B:ℝ)^2 := by
  let tiny (h g : ℤ) := ∃ i ∈ band B, B^4 *
    ((i:ℤ) * (if j = 3 then h else 1) + g).natAbs < Y
  let big (h g : ℤ) := h ≠ 0 ∧ g ≠ 0 ∧ B^2 < h.gcd g
  have he (s : Sample) :
      (if Regular j a b C B s ∧ ¬Wide j B Y s then (1:ℝ) else 0) ≤
        (if big s.1.1 s.1.2 then (1:ℝ) else 0) +
        (if tiny s.1.1 s.1.2 then (1:ℝ) else 0) := by
    split
    case isFalse => positivity
    case isTrue h =>
      by_cases ht : tiny s.1.1 s.1.2
      · rw [ite_eq_left ht]
        exact le_add_of_nonneg_left (by positivity)
      · have hg : big s.1.1 s.1.2 := by
          refine ⟨h.1.1, h.1.2.1, lt_of_not_ge fun hl => h.2 ⟨hl, ?_⟩⟩
          exact fun i hi => le_of_not_gt fun he' => ht ⟨i,hi,he'⟩
        rw [ite_eq_left hg]
        exact le_add_of_nonneg_right (by positivity)
  refine (expect_le_expect (s := space Z Y P Q) fun s _ => he s).trans ?_
  have proj (f : ℤ → ℤ → ℝ) :
      (𝔼 s ∈ space Z Y P Q, f s.1.1 s.1.2) = 𝔼 h ∈ rad Z, 𝔼 g ∈ rad Y, f h g := by
    rw [expect_space]
    simp only [expect_const (Bessel.seg_ne hP), expect_const (Bessel.seg_ne hQ)]
  rw [expect_add_distrib, proj (fun h g => if big h g then 1 else 0),
    proj (fun h g => if tiny h g then 1 else 0)]
  have hg := gcd_prob Z Y (G := B^2) (Nat.one_le_pow _ _ hB)
  rw [Nat.cast_pow] at hg
  exact (add_le_add hg (short_prob (j := j) (Z := Z) hB hY)).trans (le_of_eq (by ring))

theorem stage :
    ∃ K : ℝ, 0 < K ∧ ∀ (B j a b C : ℕ), 0 < B → 0 < a → 0 < b → 0 < C →
      ∀ᶠ w : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ∀ t ∈ unitsOf (gtW w),
      ∀ Z Y P Q N M L : ℕ,
      0 < H w m → m ≤ Z → m ≤ Y → m ≤ P → m ≤ Q → m ≤ N → m ≤ M →
      Z ≤ m^6 → Y ≤ m^6 → P ≤ m^6 → Q ≤ m^6 → (j = 3 → B * Z ≤ Y) →
      Scales B (H w m) Y C N M L m →
      front j a b C B Z Y P Q (H w m) N (bal w t m) ≤
        2 * back j a b Z Y P Q (H w m) M L (bal w t m) + K / B := by
  obtain ⟨C₁, hc₁, hgood⟩ := Bessel.rows_good (ι := ℕ)
  obtain ⟨C₂, hc₂, hbad⟩ := Bessel.rows_bad (ι := ℕ)
  have hp₁ : 0 ≤ C₁ := by linarith
  have hp₂ : 0 ≤ C₂ := by linarith
  refine ⟨35*(C₁+C₂), by linarith, ?_⟩
  intro B j a b C hB ha hb hC
  filter_upwards [hgood, hbad, disc_moment B j a b C ha hb hC] with w hw₁ hw₂ hw₃
  filter_upwards [hw₁, hw₂, hw₃, trivial_cost w B hB, eventually_ge_atTop (B^3)] with
    m hm₁ hm₂ hm₃ ht hbm
  intro t ht' Z Y P Q N M L hH hZ hY hP hQ hN hM hz hy hp hq h₃ hscale
  have hm : 1 ≤ m := (Nat.one_le_pow _ _ hB).trans hbm
  have hby : B ≤ Y := (Nat.le_self_pow (by decide : 3 ≠ 0) B).trans (hbm.trans hY)
  have hn : 0 < N := hm.trans hN
  have hm' : 0 < M := hm.trans hM
  have hg := irregular_prob (B := B) (j := j) hm ha hb hC hZ hY hP hQ
  have hu := narrow_prob (Z := Z) j a b C hB (hbm.trans hY) (hm.trans hP) (hm.trans hQ)
  have he := hm₃ Z Y P Q hZ hY hP hQ hz hy hp hq
  have hmean := mean_cost hB (show 1 ≤ C₁+C₂ by linarith) (by positivity) ht.2 hg hu he
  unfold front back
  refine le_trans ?_ (add_le_add le_rfl hmean)
  rw [mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun s hs => ?_
  have hsteps : ∀ i ∈ band B, (k j C s i).natAbs * N ≤ 100 * H w m :=
    fun _ hi => (Nat.mul_le_mul_right _ (k_le hby h₃ hs hi)).trans hscale.support
  have hres := hscale.residual hB hn
  refine cost_bound hB hc₁ hc₂ (ell_ge_one _ (by norm_num) _)
    (Bessel.row_nonneg _ _ _ _ (Bessel.quad_bal_support _ _ _ _ _)) ?_ ?_ ?_
  · exact expect_le (band_ne hB) fun i _ => row_le hH hn (ht.1 t ht') (k j C s i) _ _
  · intro hr
    apply (hm₂ t ht' _ _ _ _ _ hr.2.2 hH hn (band_ne hB) hsteps).trans
    have h₁ : 1 / (B:ℝ) ≤ 1 := div_le_self (by norm_num) (by exact_mod_cast hB)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hp₂)
      (by positivity)
  · intro hr hw
    have hshift := hscale.shift hB hC hby h₃ hs hr hw
    have hh := hm₁ t ht' _ _ _ _ _ M L (3 / B) hr.2.2 hH hn hm' (band_ne hB)
      (by positivity) hsteps hscale.length hshift
    rw [band_card] at hh
    refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hp₁) (by positivity)))
    calc
      _ ≤ 1 / (B:ℝ) + 3 / B + 1 / B := add_le_add le_rfl hres
      _ = 5 / B := by ring

end
end GBDiag.Schedule
