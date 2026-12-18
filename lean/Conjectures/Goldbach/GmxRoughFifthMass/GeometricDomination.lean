import Conjectures.Goldbach.GmxRoughFifthMass.BernoulliAtoms
import Conjectures.Goldbach.GmxRoughFifthMass.PrimeCells

/-!
Dominate all incomplete prime intervals by one geometric step. Within a prime
interval, the scaled distribution at u is affine in u. Its slope is the
distribution after the hit. The no-hit probability between two cuts is
their ratio. Keeping this affine expression avoids introducing an infinite
product space or enumerating the primes in any grid cell.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium
open Real Products Atoms

theorem survival_eq (q : ℕ) : survival q = V q := rfl

def piece (q : ℕ) (x u : ℝ) :=
  t q * G q x + (u - t q) * G q (x - log ((q : ℝ) - 2))

/-- A lower bound simultaneously at the start, every full earlier prime
interval and every incomplete interval up to the moving cut. -/
def Covers (a x y : ℝ) : Prop :=
  y ≤ G 101 x ∧ ∀ q : ℕ, 101 ≤ q → q.Prime →
    ∀ u : ℝ, t q ≤ u → u ≤ t (q+1) → u ≤ a → u * y ≤ piece q x u

variable {q r : ℕ} {a b u x y z old prev new : ℝ}

lemma G_gap (hqr : q ≤ r)
    (h : ∀ p : ℕ, 3 ≤ p → p.Prime → q ≤ p → p < r → False) : G q = G r :=
  expect_gap hqr h pulse

lemma piece_start (q : ℕ) (x : ℝ) : piece q x (t q) = t q * G q x := by
  simp [piece]

lemma piece_end (hq : 3 ≤ q) (hp : q.Prime) (x : ℝ) :
    piece q x (t (q+1)) = t (q+1) * G (q+1) x := by
  have h := t_width hq hp
  have he : G (q+1) x = (1 - g q) * G q x + g q * G q (x - log ((q : ℝ)-2)) :=
    G_succ hq hp x
  rw [piece, he]
  linear_combination -G q x * h + G q (x - log ((q : ℝ)-2)) * h

lemma piece_mono (hu : t q ≤ u) : Monotone (fun x => piece q x u) := by
  intro x y hxy
  exact add_le_add (mul_le_mul_of_nonneg_left (G_mono _ hxy) (t_pos _).le)
    (mul_le_mul_of_nonneg_left (G_mono _ (sub_le_sub hxy le_rfl)) (sub_nonneg.mpr hu))

lemma covers_zero (a x : ℝ) : Covers a x 0 := by
  refine ⟨G_nonneg _ _, fun q _ _ u hu _ _ => ?_⟩
  rw [mul_zero, piece]
  exact add_nonneg (mul_nonneg (t_pos _).le (G_nonneg _ _))
    (mul_nonneg (sub_nonneg.mpr hu) (G_nonneg _ _))

lemma Covers.mono (h : Covers a x y) (hxy : x ≤ z) : Covers a z y := by
  refine ⟨h.1.trans (G_mono _ hxy), fun q hq hp u hu hu' ha => ?_⟩
  exact (h.2 q hq hp u hu hu' ha).trans (piece_mono hu hxy)

lemma Covers.weaken (h : Covers a x y) (hz : z ≤ y) : Covers a x z := by
  refine ⟨hz.trans h.1, fun q hq hp u hu hu' ha => ?_⟩
  exact (mul_le_mul_of_nonneg_left hz ((t_pos _).le.trans hu)).trans
    (h.2 q hq hp u hu hu' ha)

theorem Covers.prime (h : Covers a x y) (hq : 101 ≤ q) (hp : q.Prime)
    (ht : t q ≤ a) : y ≤ G q x := by
  have hh := h.2 q hq hp _ le_rfl (t_mono (Nat.le_succ q)) ht
  rw [piece_start] at hh
  exact (mul_le_mul_iff_right₀ (t_pos _)).mp hh

set_option maxRecDepth 2048 in
lemma covers_initial (ha : a ≤ t 101) (h : y ≤ G 101 x) : Covers a x y := by
  refine ⟨h, fun q hq hp u hu _ hu' => ?_⟩
  have he : q = 101 := by
    by_contra! hn
    have ht := t_lt_succ (q := 101) (by decide) (by norm_num)
    exact ht.not_ge ((t_mono (show 101+1 ≤ q by omega)).trans (hu.trans (hu'.trans ha)))
  subst q
  have : u = t 101 := le_antisymm (hu'.trans ha) hu
  rw [this, piece_start]
  exact mul_le_mul_of_nonneg_left h (t_pos _).le

/-- On each successive prime interval the slope is at least the shifted
lower bound. The comparison starts at the cut a, even inside a prime. -/
private lemma extend_piece (ho : Covers a x old) (hpv : Covers b (x-b) prev)
    (hq : 101 ≤ q) (hp : q.Prime) (hu : t q ≤ u) (hu' : u ≤ t (q+1))
    (hau : a ≤ u) (hub : u ≤ b)
    (hs : a ≤ t q → a*old + (t q-a)*prev ≤ t q*G q x) :
    a*old + (u-a)*prev ≤ piece q x u := by
  have hshift : prev ≤ G q (x - log ((q : ℝ)-2)) :=
    (hpv.prime hq hp (hu.trans hub)).trans
      (G_mono _ (sub_le_sub le_rfl ((log_shift_le_t (by omega) hp).trans (hu.trans hub))))
  rcases le_total a (t q) with h|h
  · rw [piece]
    linarith only [hs h, mul_le_mul_of_nonneg_left hshift (sub_nonneg.mpr hu)]
  · have ht := ho.2 q hq hp a h (hau.trans hu') le_rfl
    unfold piece at ht ⊢
    linarith only [ht, mul_le_mul_of_nonneg_left hshift (sub_nonneg.mpr hau)]

private lemma extend_start (ha : 0 < a) (ho : Covers a x old)
    (hpv : Covers b (x-b) prev) (hq : 101 ≤ q) (hl : a ≤ t q) (hu : t q ≤ b) :
    a*old + (t q-a)*prev ≤ t q*G q x := by
  induction q, hq using Nat.le_induction with
  | base =>
    have hb := (t_pos _).trans_le hu
    have hh := hpv.1.trans (G_mono _ (sub_le_self x hb.le))
    linarith only [mul_le_mul_of_nonneg_left ho.1 ha.le,
      mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hl)]
  | succ q hq ih =>
    by_cases hp : q.Prime
    · rw [← piece_end (by omega) hp]
      exact extend_piece ho hpv hq hp (t_mono (Nat.le_succ _)) le_rfl hl hu
        (fun h => ih h ((t_mono (Nat.le_succ _)).trans hu))
    · have hgap : ∀ p : ℕ, 3 ≤ p → p.Prime → q ≤ p → p < q+1 → False := by
        intro p _ hp' h1 h2
        exact hp ((show p = q by omega) ▸ hp')
      have ht : t q = t (q+1) := by rw [t, t, V_gap (Nat.le_succ q) hgap]
      rw [← ht, ← G_gap (Nat.le_succ q) hgap]
      exact ih (by rwa [ht]) (by rwa [ht])

/-- The in-place recurrence lower bounds every touched prime, including
the two incomplete intervals. It suffices to have a lower bound at x-b for
the previous hit, so any finite number of iterations starting at zero works. -/
theorem split_domination (ha : 0 < a) (hab : a ≤ b) (ho : Covers a x old)
    (hpv : Covers b (x-b) prev)
    (hstep : b*new ≤ a*old + (b-a)*prev) : Covers b x new := by
  have hb := ha.trans_le hab
  rcases le_total new prev with h|h
  · exact (hpv.mono (sub_le_self _ hb.le)).weaken h
  have decrease : new ≤ old := by
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith only [hstep, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)]
  refine ⟨decrease.trans ho.1, fun q hq hp u hu hu' hub => ?_⟩
  rcases le_total u a with hul|hau
  · exact (ho.weaken decrease).2 q hq hp u hu hu' hul
  have hs := extend_piece ho hpv hq hp hu hu' hau hub
    (fun h => extend_start ha ho hpv hq h (hu.trans hub))
  linarith only [hs, hstep, mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hub)]

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
