import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxShell
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MinorScale

/- Choose the radial mesh after fixing the desired logarithmic saving.
The mode estimate can then be applied at an arbitrarily stronger saving. -/
open NumberField Filter
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

private lemma box_log_balance {A B T S : ℕ} {L Q P C Y : ℝ}
    (hL : 1 ≤ L) (hq : Q ≤ L^A) (hp : L^(A+1+(B+1)) ≤ P) (hu : P ≤ L^S)
    (hC : 1 ≤ C) (hc : 3*C ≤ L) (hy : 0 ≤ Y) :
    C * Y * ((Q+1)*L/P + P^T / L^(S*T+(B+1))) ≤ Y / L^B := by
  have hq' : Q+1 ≤ 2 * L^A := by linarith only [hq, one_le_pow₀ (n := A) hL]
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h₁ : (Q+1)*L/P ≤ 2 / L^(B+1) := by
    calc
      _ ≤ 2*L^(A+1) / L^(A+1+(B+1)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hp
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by rw [pow_add L (A+1)]; field_simp
  have h₂ : P^T / L^(S*T+(B+1)) ≤ 1 / L^(B+1) := by
    calc
      _ ≤ (L^S)^T / L^(S*T+(B+1)) := by gcongr
      _ = _ := by rw [pow_add, pow_mul]; field_simp
  calc
    _ ≤ C * Y * (2 / L^(B+1) + 1 / L^(B+1)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = (3*C) * Y / L^(B+1) := by ring
    _ ≤ L * Y / L^(B+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

variable [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]

/-- Uniform character estimate, also valid for the trivial modulus. -/
theorem box_character_estimate {κ : ℝ} (hm : ModeEstimate K κ) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (A B J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {h : Fr K}, near (scale A X) X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → (nrm d : ℝ) ≤ Real.log (X:ℝ)^J →
      ∀ χ : QChar d, ‖boxCharError c X h κ χ‖ ≤ skipBound K B X := by
  obtain ⟨T, ht⟩ := BoxGrid.character_bound hm hc
  let D := max (A+1+(B+1)) J
  obtain ⟨C, hC, he⟩ := ht ((D+1)*T+(B+1))
  filter_upwards [eventually_ge_atTop 2, Minor.log_ge 1, Minor.log_ge (3*C),
    Minor.scale_large D 1] with X hX hl hcl hp
  rw [one_mul] at hp
  intro h hh d hd hn χ
  have hnd : nrm d ≤ scale (D+1) X :=
    Nat.cast_le (α := ℝ) |>.mp (hn.trans
      ((pow_le_pow_right₀ hl (le_max_right _ _)).trans hp))
  exact (he hX hl (Minor.scale_pos (D+1) hl) hh hd hnd χ).trans
    (box_log_balance hl (Minor.scale_le A X)
      ((pow_le_pow_right₀ hl (le_max_left _ J)).trans hp)
      (Minor.scale_le (D+1) X) hC hcl (by positivity))

/-- A major arc is described by a Ramanujan coefficient and the unweighted
lattice sum, uniformly for every fixed pair of logarithmic exponents. -/
theorem box_major_estimate {κ : ℝ} (hm : ModeEstimate K κ) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) : MajorEstimate K c κ := by
  intro A B
  let J := A * deg K
  filter_upwards [Minor.log_ge 3, box_character_estimate hm hc A (B+(J+1)) J] with X hL he
  intro r h hr hrA hh
  let q := addOrderOf r
  have hq : (q : 𝓞 K) ≠ 0 := by exact_mod_cast hr.ne'
  have hl : 1 ≤ Real.log (X:ℝ) := by linarith only [hL]
  have hqJ : (q:ℝ)^deg K ≤ Real.log (X:ℝ)^J := by
    rw [show J = A * deg K from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr hrA).trans (Minor.scale_le A X)) _
  have hn : (nrm (q : 𝓞 K) : ℝ) ≤ Real.log (X:ℝ)^J := by
    rwa [nrm_natCast, Nat.cast_pow]
  have h1 : (nrm (1 : 𝓞 K) : ℝ) ≤ Real.log (X:ℝ)^J := by
    have heq : nrm (1 : 𝓞 K) = 1 := by simpa using nrm_natCast K 1
    simpa only [heq, Nat.cast_one] using (one_le_pow₀ (n := J) hl)
  have h0 : near (scale A X) X (0:Fr K) := by
    rw [near, width_zero]
    positivity
  have hq' : (q:ℝ)^deg K + 2 ≤ Real.log (X:ℝ)^(J+1) := by
    rw [pow_succ]
    have hp := one_le_pow₀ (n := J) hl
    linarith only [hqJ, hp, mul_le_mul_of_nonneg_left hL (zero_le_one.trans hp)]
  refine (box_major_reduction c X r h κ (q := q) rfl hr
    (Minor.skip_nonneg K (B+(J+1)) X) (he hh hq hn)
    (he h0 one_ne_zero h1 1) (he h0 hq hn 1)).trans ?_
  exact (mul_le_mul_of_nonneg_right hq' (Minor.skip_nonneg _ _ _)).trans_eq
    (Minor.skip_mul K B (J+1) (zero_lt_one.trans_le hl))

end CMGoldNine
end
