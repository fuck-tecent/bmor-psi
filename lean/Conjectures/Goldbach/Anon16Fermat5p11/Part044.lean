import Conjectures.Goldbach.Anon16Fermat5p11.Part032
import Mathlib.Data.Nat.Prime.Basic

namespace Fermat511.NormCert

theorem run_prime {k p : ℕ} {ds : List ℕ} (ok : compositeRun k ds = true)
    (hp : p.Prime) (h : k ≤ p) : k + ds.length ≤ p := by
  induction ds generalizing k with
  | nil => simpa
  | cons d ds ih =>
    simp only [compositeRun, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have hn : k ≠ p := by
      intro hkp
      subst k
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero ok.1.2) with he|he <;> omega
    have hv := ih ok.2 (by omega)
    simp only [List.length_cons]
    omega

theorem powers_sound {p q n : ℕ} {us : List (ℕ × List ℤ)} (hp : p.Prime)
    (ok : checkPowers p q us n = true) (f : ℕ) (hb : q*p^f ≤ 8001) :
    rootCheck p (q*p^f) us = true := by
  induction n generalizing q f with
  | zero =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, decide_eq_true_eq] at ok
    omega
  | succ n ih =>
    have hh := Nat.le_mul_of_pos_right q (Nat.pow_pos (n:=f) hp.pos)
    simp only [checkPowers, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with hh'|⟨hr,ht⟩
    · omega
    cases f with
    | zero => simpa using hr
    | succ f =>
      rw [pow_succ', ← mul_assoc] at hb ⊢
      exact ih ht f hb

def Covered (lo hi : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → lo ≤ p → p < hi → ∀ f : ℕ, p^(f+1) ≤ 8001 →
    ∃ us : List (ℕ × List ℤ), us.length ≤ 11 ∧
      (∀ u ∈ us, validNorm u = true) ∧ rootCheck p (p^(f+1)) us = true

theorem rows_sound {a b : ℕ} {rs : List (ℕ × List ℕ × List (ℕ × List ℤ))}
    (ok : rowsOK a b rs = true) : Covered a b := by
  intro p hp hl hu f hf
  induction rs generalizing a with
  | nil =>
    simp only [rowsOK, beq_iff_eq] at ok
    omega
  | cons r rs ih =>
    obtain ⟨r,ds,us⟩ := r
    simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl, hds⟩,hlen⟩,hvs⟩,hpow⟩,htail⟩ := ok
    by_cases he : r = p
    · subst r
      refine ⟨us, hlen, List.all_eq_true.mp hvs, ?_⟩
      rw [pow_succ'] at hf ⊢
      exact powers_sound hp hpow f hf
    · exact ih htail (run_prime hds hp (by omega))

theorem Covered.join {a b c : ℕ} (u : Covered a b) (v : Covered b c) : Covered a c := by
  intro p hp hl hu
  by_cases h : p < b
  · exact u p hp hl h
  · exact v p hp (by omega) hu

theorem full_coverage : Covered 2 8002 := by
  exact (((((((((((((((((((((((((((((((((rows_sound slice00_ok).join (rows_sound slice01_ok)).join (rows_sound slice02_ok)).join (rows_sound slice03_ok)).join (rows_sound slice04_ok)).join (rows_sound slice05_ok)).join (rows_sound slice06_ok)).join (rows_sound slice07_ok)).join (rows_sound slice08_ok)).join (rows_sound slice09_ok)).join (rows_sound slice10_ok)).join (rows_sound slice11_ok)).join (rows_sound slice12_ok)).join (rows_sound slice13_ok)).join (rows_sound slice14_ok)).join (rows_sound slice15_ok)).join (rows_sound slice16_ok)).join (rows_sound slice17_ok)).join (rows_sound slice18_ok)).join (rows_sound slice19_ok)).join (rows_sound slice20_ok)).join (rows_sound slice21_ok)).join (rows_sound slice22_ok)).join (rows_sound slice23_ok)).join (rows_sound slice24_ok)).join (rows_sound slice25_ok)).join (rows_sound slice26_ok)).join (rows_sound slice27_ok)).join (rows_sound slice28_ok)).join (rows_sound slice29_ok)).join (rows_sound slice30_ok)).join (rows_sound slice31_ok)).join (rows_sound slice32_ok)).join (rows_sound slice33_ok)

end Fermat511.NormCert
