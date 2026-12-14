import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMQCharBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def liftWave (r : Fr K) (q : ℕ) (x : QMod (q : 𝓞 K)) : ℂ :=
  wave r (Quotient.out x)

lemma liftWave_mk {r : Fr K} {q : ℕ} (hq : q • r = 0) (x : 𝓞 K) :
    liftWave r q (qModMk (q:𝓞 K) x) = wave r x := by
  unfold liftWave wave
  have he : qModMk (q:𝓞 K) (Quotient.out (qModMk (q:𝓞 K) x)) = qModMk (q:𝓞 K) x :=
    Quotient.out_eq _
  obtain ⟨u,hu⟩ := qModMk_eq_iff.mp he
  have h0 : r (Quotient.out (qModMk (q:𝓞 K) x)) - r x = 0 := by
    rw [← map_sub, hu, ← nsmul_eq_mul, map_nsmul, ← AddMonoidHom.smul_apply, hq]
    rfl
  rw [sub_eq_zero.mp h0]

lemma norm_liftWave (r : Fr K) (q : ℕ) (x : QMod (q:𝓞 K)) :
    ‖liftWave r q x‖ = 1 := by
  simp [liftWave, wave]

def unitMean {R : Type} [CommRing R] (f : R → ℂ) : ℂ :=
  (∑ᶠ u : Rˣ, f u) / (Nat.card Rˣ : ℂ)

lemma unitMean_eq {R : Type} [CommRing R] [Fintype Rˣ] (f : R → ℂ) :
    unitMean f = (∑ u : Rˣ, f u) / (Fintype.card Rˣ : ℂ) := by
  rw [unitMean, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

def ram (r : Fr K) : ℂ := unitMean (liftWave r (addOrderOf r))

lemma ram_eq (r : Fr K) {q : ℕ} (hq : addOrderOf r = q) [Fintype (QMod (q : 𝓞 K))ˣ] :
    ram r = (∑ u : (QMod (q : 𝓞 K))ˣ, liftWave r q u) /
      (Fintype.card (QMod (q : 𝓞 K))ˣ : ℂ) := by
  rw [ram, hq, unitMean_eq]

lemma norm_ram_le_one (r : Fr K) (hr : 0 < addOrderOf r) : ‖ram r‖ ≤ 1 := by
  let _ := fintypeQMod (show (addOrderOf r : 𝓞 K) ≠ 0 by exact_mod_cast hr.ne')
  rw [ram_eq r rfl, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  apply (norm_sum_le _ _).trans
  simp [norm_liftWave]

lemma ram_zero (K : Type) [Field K] [NumberField K] : ram (0 : Fr K) = 1 := by
  let _ := fintypeQMod (show ((1:ℕ) : 𝓞 K) ≠ 0 by simp)
  rw [ram_eq 0 addOrderOf_zero]
  simp [liftWave, wave, Fintype.card_ne_zero]

end CMGold
end
