import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstLogProofs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstExpUpperProofs
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2CertDyadicRounding.Sieve.Regime2SlabBridge.SlabCertInstExpLowerProofs

namespace BuchstabSwitching.SieveInst

noncomputable section

def invFact64Ub : List ℕ := [
  18446744073709551616, 18446744073709551616, 9223372036854775808, 3074457345618258603,
  768614336404564651, 153722867280912931, 25620477880152156, 3660068268593166,
  457508533574146, 50834281508239, 5083428150824, 462129831894,
  38510819325, 2962370718, 211597909, 14106528
]

private def checkInvFact : ℕ → List ℕ → Bool
  | _, [] => true
  | j, c :: rest => decide (q64Scale ≤ c * j.factorial) && checkInvFact (j + 1) rest

private lemma invFact64Ub_ok : checkInvFact 0 invFact64Ub = true := by decide

def invFactUb (j : ℕ) : Dyadic := Dyadic.ofQ64 (invFact64Ub.getD j q64Scale)

lemma invFactUb_le {j : ℕ} (hj : j < 16) :
    (1 : ℝ) / (j.factorial : ℝ) ≤ (invFactUb j).toReal := by
  have hchk : ∀ (cs : List ℕ) (m : ℕ), checkInvFact m cs = true →
      ∀ i (hi : i < cs.length), q64Scale ≤ cs[i] * (m + i).factorial := by
    intro cs; induction cs with
    | nil => intro _ _ i hi; simp at hi
    | cons c rest ih =>
      intro m h i hi
      simp only [checkInvFact, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ k =>
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using
          ih (m + 1) h.2 k (by simpa using Nat.lt_of_succ_lt_succ hi)
  have hlen : invFact64Ub.length = 16 := rfl
  have hi := hchk invFact64Ub 0 invFact64Ub_ok j (hlen ▸ hj)
  rw [zero_add] at hi
  unfold invFactUb
  rw [Dyadic.ofQ64_toReal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hj), Option.getD_some]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j)) q64Scale_pos, one_mul]
  exact_mod_cast hi

def sumPowDivFactUb (x : Dyadic) : ℕ → Dyadic
  | 0 => Dyadic.one
  | k + 1 => (sumPowDivFactUb x k).add ((Dyadic.powUb x (k + 1)).mulUb (invFactUb (k + 1)))

lemma sumPowDivFactUb_sound (x : Dyadic) {k : ℕ} (hk : k < 16) :
    ∑ j ∈ Finset.range (k + 1), x.toReal ^ j / (j.factorial : ℝ) ≤
      (sumPowDivFactUb x k).toReal := by
  induction k with
  | zero => simp [sumPowDivFactUb, Dyadic.one_toReal]
  | succ k ih =>
    rw [Finset.sum_range_succ, sumPowDivFactUb, Dyadic.add_toReal]
    have hinv := invFactUb_le hk
    have hpow := Dyadic.powUb_sound x (k + 1)
    have hterm : x.toReal ^ (k + 1) / ((k + 1).factorial : ℝ) ≤
        ((Dyadic.powUb x (k + 1)).mulUb (invFactUb (k + 1))).toReal := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul hpow hinv (by positivity) (Dyadic.toReal_nonneg _)).trans (Dyadic.le_mulUb _ _)
    exact add_le_add (ih (by omega)) hterm

end

end BuchstabSwitching.SieveInst
