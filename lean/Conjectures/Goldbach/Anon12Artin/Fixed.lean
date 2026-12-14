import Conjectures.Goldbach.Anon12Artin.Distribution
import Conjectures.Goldbach.Anon12Artin.Local

namespace Conjectures.Goldbach.Anon12Artin_aux

open Finset Filter Ogp12FiWeighted_aux

noncomputable section

def sifted (bad : Finset ℕ) (M a X : ℕ) :=
  count (block X) (fun p => Nat.ModEq M p a ∧ ∀ q ∈ bad, ¬ Nat.ModEq q p 1)

lemma sifted_insert (bad : Finset ℕ) {M q a c : ℕ} (hcop : M.Coprime q)
    (ha : Nat.ModEq M c a) (hc : Nat.ModEq q c 1) :
    sifted (insert q bad) M a = fun X => sifted bad M a X - sifted bad (M*q) c X := by
  funext X
  let base := select (block X) (fun p => Nat.ModEq M p a ∧ ∀ r ∈ bad, ¬ Nat.ModEq r p 1)
  let test := fun p => Nat.ModEq q p 1
  have hcrt (p : ℕ) : Nat.ModEq (M*q) p c ↔ Nat.ModEq M p a ∧ test p := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact and_congr ⟨fun h => h.trans ha, fun h => h.trans ha.symm⟩
      ⟨fun h => h.trans hc, fun h => h.trans hc.symm⟩
  have hkeep : select (block X) (fun p => Nat.ModEq M p a ∧
      ∀ r ∈ insert q bad, ¬ Nat.ModEq r p 1) = base.filter (fun p => ¬ test p) := by
    ext p
    simp only [base, test, mem_filter, mem_select, forall_mem_insert]
    tauto
  have hdrop : select (block X) (fun p => Nat.ModEq (M*q) p c ∧
      ∀ r ∈ bad, ¬ Nat.ModEq r p 1) = base.filter test := by
    ext p
    rw [mem_select, mem_filter, hcrt, show p ∈ base ↔ _ from mem_select]
    tauto
  rw [sifted, sifted, sifted, count, count, count, hkeep, hdrop,
    eq_sub_iff_add_eq, add_comm, ← Nat.cast_add, card_filter_add_card_filter_not]

lemma approx_sifted (bad : Finset ℕ) {M : ℕ} (hm : 0 < M) (a : ℕ)
    (hbad : ∀ q ∈ bad, q.Prime ∧ M.Coprime q) :
    approximates (sifted bad M a) (density M a * ∏ q ∈ bad, (1-loss q)) := by
  induction bad using Finset.induction_on generalizing M a with
  | empty =>
    unfold sifted
    simpa using approx_class hm a
  | @insert q bad hq ih =>
    obtain ⟨hp, hcop⟩ := hbad q (mem_insert_self _ _)
    obtain ⟨c, ha, hc⟩ := Nat.chineseRemainder hcop a 1
    have hprev := fun r hr => hbad r (mem_insert_of_mem hr)
    have hnew : ∀ r ∈ bad, r.Prime ∧ (M*q).Coprime r := by
      intro r hr
      obtain ⟨hprime, hcoprime⟩ := hprev r hr
      exact ⟨hprime, hcoprime.mul_left ((Nat.coprime_primes hp hprime).mpr
        (by rintro rfl; exact hq hr))⟩
    have hdiff := approx_difference (ih hm a hprev) (ih (Nat.mul_pos hm hp.pos) c hnew)
    rw [density_crt hm hp hcop ha hc] at hdiff
    rw [sifted_insert bad hcop ha hc, prod_insert hq]
    convert hdiff using 1
    ring

lemma fixed (M a : ℕ) (had : admissible M a) : 0 < coefficient M a ∧
    ∀ A : ℕ, 2 ≤ A → M.primeFactors ⊆ range (A+1) →
    ∀ B : ℕ, A ≤ B → ∀ᶠ X : ℕ in atTop,
      coefficient M a * (∏ q ∈ primes A B, (1-coefficient q 1)) * scale X ≤
        count (block X) (fun p => Nat.ModEq M p a ∧ avoid A B p) := by
  have hd := density_pos had
  have hm : 0 < M := lt_of_lt_of_le (by decide : 0 < 4) had.1
  rw [coefficient, ite_eq_left had.2.1]
  refine ⟨by positivity, fun A ha hfac B _ => ?_⟩
  have hbad : ∀ q ∈ primes A B, q.Prime ∧ M.Coprime q := by
    intro q hq
    obtain ⟨⟨hlo, _⟩, hp⟩ := mem_primes.mp hq
    refine ⟨hp, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
    intro hdiv
    have hle := mem_range.mp (hfac (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hm.ne'⟩))
    omega
  let main := density M a * ∏ q ∈ primes A B, (1-coefficient q 1)
  have hpos : 0 < main := by
    apply mul_pos hd
    exact prod_pos fun q hq => by rw [prime_coefficient (hbad q hq).1]; exact retain_pos (hbad q hq).1
  have hmain : main ≤ density M a * ∏ q ∈ primes A B, (1-loss q) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    refine prod_le_prod₀ (fun q hq => ?_) (fun q hq => ?_)
    · rw [prime_coefficient (hbad q hq).1]
      exact (retain_pos (hbad q hq).1).le
    · rw [prime_coefficient (hbad q hq).1]
      exact sub_le_sub_left (loss_le (hbad q hq).1 (ha.trans_lt (mem_primes.mp hq).1.1)) _
  have heq (p : ℕ) : avoid A B p ↔ ∀ q ∈ primes A B, ¬ Nat.ModEq q p 1 := by
    simp only [avoid, mem_primes]
    exact ⟨fun h q hq => h q hq.2 hq.1.1 hq.1.2, fun h q hp hlo hhi => h q ⟨⟨hlo,hhi⟩,hp⟩⟩
  filter_upwards [eventually_ge_atTop 16,
    approx_sifted _ hm a hbad (main/1024) (by positivity)] with X hx herr
  have hs : 0 ≤ scale X := by unfold scale; positivity
  have hl : scale X / 64 ≤ annulus X := disk_lower (by exact_mod_cast hx)
  have hle := mul_le_mul hmain hl (by positivity) (hpos.le.trans hmain)
  simp_rw [heq]
  change _ ≤ sifted (primes A B) M a X
  rw [div_mul_eq_mul_div]
  change main / 1024 * scale X ≤ _
  linarith only [(abs_le.mp herr).1, hle, mul_nonneg hpos.le hs]

end

end Conjectures.Goldbach.Anon12Artin_aux
