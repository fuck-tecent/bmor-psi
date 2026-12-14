import Mathlib

/-!
# Quadratic Polynomial Arithmetic and Coprime Shift Reduction

For any admissible irreducible quadratic `f(n) = a n^2 + b n + c` (`1 ≤ a`, non-square
discriminant `b^2 - 4ac`, no fixed prime divisor), we construct a coprime progression shift
`g(k) = f(M₀ k + n₀)` whose values are always coprime to `2 A Δ`, establish CRT
multiplicativity of the root count `ρ_g(d)` and its Legendre symbol formula at unramified
primes, and set up the canonical bijection between roots of `g(k) ≡ 0 (mod d)` and
half-discriminant lifts `B^2 ≡ Δ (mod 4 d)`.
-/

noncomputable section

open Finset
open scoped BigOperators Classical

namespace Iwaniec1978

/-- An admissible irreducible integer quadratic polynomial `a n^2 + b n + c`. -/
structure QuadPoly where
  a : ℕ
  b : ℤ
  c : ℤ
  ha : 1 ≤ a
  hdisc : ∀ d : ℤ, d ^ 2 ≠ b ^ 2 - 4 * (a : ℤ) * c
  hloc : ∀ p : ℕ, p.Prime →
    ∃ m : ℕ, ¬((p : ℤ) ∣ ((a : ℤ) * ((m : ℤ) ^ 2) + b * (m : ℤ) + c))

namespace QuadPoly

/-- Evaluate the quadratic polynomial at an integer `n`. -/
def eval (f : QuadPoly) (n : ℤ) : ℤ :=
  (f.a : ℤ) * n ^ 2 + f.b * n + f.c

/-- Discriminant `b^2 - 4ac`. -/
def disc (f : QuadPoly) : ℤ :=
  f.b ^ 2 - 4 * (f.a : ℤ) * f.c

lemma a_pos (f : QuadPoly) : 0 < f.a := f.ha

lemma a_ne_zero (f : QuadPoly) : f.a ≠ 0 := by
  have := f.ha; omega

lemma disc_ne_zero (f : QuadPoly) : f.disc ≠ 0 := by
  intro h
  have h0 := f.hdisc 0
  unfold disc at h
  simp only [sq, mul_zero] at h0
  rw [sq] at h
  exact h0 h.symm

lemma disc_natAbs_pos (f : QuadPoly) : 0 < f.disc.natAbs :=
  Int.natAbs_pos.mpr f.disc_ne_zero

/-- Completing the square: `4 a f(n) = (2 a n + b)^2 - Δ`. -/
lemma four_mul_a_mul_eval (f : QuadPoly) (n : ℤ) :
    4 * (f.a : ℤ) * f.eval n = (2 * (f.a : ℤ) * n + f.b) ^ 2 - f.disc := by
  unfold eval disc
  ring

/-- Bad modulus `2 * a * |Δ|`. -/
def badMod (f : QuadPoly) : ℕ :=
  2 * f.a * f.disc.natAbs

lemma badMod_pos (f : QuadPoly) : 0 < f.badMod := by
  unfold badMod
  have h1 := f.a_pos
  have h2 := f.disc_natAbs_pos
  positivity

/-- The canonical `n^2 + 1` quadratic. -/
def sqPlusOne : QuadPoly where
  a := 1
  b := 0
  c := 1
  ha := le_rfl
  hdisc := by
    intro d hd
    have h1 : d ^ 2 = -4 := by norm_num at hd; exact hd
    nlinarith [sq_nonneg d]
  hloc := by
    intro p hp
    refine ⟨0, ?_⟩
    simp only [Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, zero_add]
    intro h
    have h1 : p ∣ 1 := by exact_mod_cast h
    exact hp.not_dvd_one h1

lemma sqPlusOne_eval (n : ℤ) : sqPlusOne.eval n = n ^ 2 + 1 := by
  unfold eval sqPlusOne
  ring

lemma sqPlusOne_disc : sqPlusOne.disc = -4 := by
  unfold disc sqPlusOne
  norm_num

/-- Shift `f` along the arithmetic progression `k ↦ M * k + n₀`, assuming `f(n₀)` avoids
every prime factor of `M`. -/
def shift (f : QuadPoly) (M : ℕ) (hM : 1 ≤ M) (n₀ : ℕ)
    (hn₀ : ∀ p : ℕ, p.Prime → p ∣ M → ¬((p : ℤ) ∣ f.eval (n₀ : ℤ))) : QuadPoly where
  a := f.a * M ^ 2
  b := 2 * (f.a : ℤ) * (M : ℤ) * (n₀ : ℤ) + f.b * (M : ℤ)
  c := f.eval (n₀ : ℤ)
  ha := by
    have h1 := f.ha
    have h2 : 1 ≤ M ^ 2 := by nlinarith
    exact Nat.mul_le_mul h1 h2
  hdisc := by
    intro d hd
    have hEq :
        (2 * (f.a : ℤ) * (M : ℤ) * (n₀ : ℤ) + f.b * (M : ℤ)) ^ 2 -
          4 * ((f.a * M ^ 2 : ℕ) : ℤ) * f.eval (n₀ : ℤ) =
        (M : ℤ) ^ 2 * f.disc := by
      unfold eval disc
      push_cast
      ring
    rw [hEq] at hd
    have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hdiv : (M : ℤ) ^ 2 ∣ d ^ 2 := ⟨f.disc, hd⟩
    have hdivM : (M : ℤ) ∣ d := (Int.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdiv
    rcases hdivM with ⟨q, rfl⟩
    have hq : (M : ℤ) ^ 2 * q ^ 2 = (M : ℤ) ^ 2 * f.disc := by
      calc (M : ℤ) ^ 2 * q ^ 2 = ((M : ℤ) * q) ^ 2 := by ring
        _ = (M : ℤ) ^ 2 * f.disc := hd
    have hM2 : (M : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hM0
    exact f.hdisc q (mul_left_cancel₀ hM2 hq)
  hloc := by
    intro p hp
    by_cases hMp : p ∣ M
    · refine ⟨0, ?_⟩
      simpa [eval] using hn₀ p hp hMp
    · obtain ⟨m, hm⟩ := f.hloc p hp
      have : Fact p.Prime := ⟨hp⟩
      have hMp_z : (M : ZMod p) ≠ 0 := by
        intro h0
        exact hMp ((ZMod.natCast_eq_zero_iff M p).mp h0)
      let kZ : ZMod p := ((m : ZMod p) - (n₀ : ZMod p)) * (M : ZMod p)⁻¹
      let k : ℕ := kZ.val
      refine ⟨k, ?_⟩
      have heval_eq :
          ((f.a * M ^ 2 : ℕ) : ℤ) * (k : ℤ) ^ 2 +
            (2 * (f.a : ℤ) * (M : ℤ) * (n₀ : ℤ) + f.b * (M : ℤ)) * (k : ℤ) +
            f.eval (n₀ : ℤ) =
          f.eval ((M : ℤ) * (k : ℤ) + (n₀ : ℤ)) := by
        unfold eval
        push_cast
        ring
      rw [heval_eq]
      have hcong : (((M : ℤ) * (k : ℤ) + (n₀ : ℤ)) : ZMod p) = (m : ZMod p) := by
        have hk : (k : ZMod p) = kZ := ZMod.natCast_zmod_val kZ
        push_cast
        rw [hk]
        dsimp only [kZ]
        have hmul : (M : ZMod p) * (M : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hMp_z
        calc (M : ZMod p) * (((m : ZMod p) - (n₀ : ZMod p)) * (M : ZMod p)⁻¹) +
              (n₀ : ZMod p)
            = ((m : ZMod p) - (n₀ : ZMod p)) * ((M : ZMod p) * (M : ZMod p)⁻¹) +
              (n₀ : ZMod p) := by ring
          _ = (m : ZMod p) := by rw [hmul]; ring
      intro hdvd
      have hz : (f.eval ((M : ℤ) * (k : ℤ) + (n₀ : ℤ)) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
      have hm_z : (f.eval (m : ℤ) : ZMod p) = 0 := by
        have h1 : (f.eval (m : ℤ) : ZMod p) = (f.eval ((M : ℤ) * (k : ℤ) + (n₀ : ℤ)) : ZMod p) := by
          unfold eval
          push_cast
          have hcong' : (M : ZMod p) * (k : ZMod p) + (n₀ : ZMod p) = (m : ZMod p) := by
            simpa using hcong
          rw [hcong']
        exact h1.trans hz
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hm_z)

lemma shift_eval (f : QuadPoly) (M : ℕ) (hM : 1 ≤ M) (n₀ : ℕ)
    (hn₀ : ∀ p : ℕ, p.Prime → p ∣ M → ¬((p : ℤ) ∣ f.eval (n₀ : ℤ))) (k : ℤ) :
    (f.shift M hM n₀ hn₀).eval k = f.eval ((M : ℤ) * k + (n₀ : ℤ)) := by
  simp only [eval, shift]
  push_cast
  ring

lemma shift_disc (f : QuadPoly) (M : ℕ) (hM : 1 ≤ M) (n₀ : ℕ)
    (hn₀ : ∀ p : ℕ, p.Prime → p ∣ M → ¬((p : ℤ) ∣ f.eval (n₀ : ℤ))) :
    (f.shift M hM n₀ hn₀).disc = (M : ℤ) ^ 2 * f.disc := by
  simp only [disc, eval, shift]
  push_cast
  ring

/-- Chinese Remainder Theorem over a finite set of primes: given a residue `r p` for each
prime `p ∈ S`, there exists `n₀ : ℕ` with `n₀ ≡ r p [MOD p]` for all `p ∈ S`. -/
lemma exists_crt_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ → ℕ) :
    ∃ n₀ : ℕ, ∀ p ∈ S, n₀ ≡ r p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨n₁, hn₁⟩ := ih hs
    let P := ∏ q ∈ s, q
    have hcop : Nat.Coprime p P := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := hs q hq
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact (Nat.coprime_primes hp hq').mpr hne
    let x := Nat.chineseRemainder hcop (r p) n₁
    refine ⟨x.val, ?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hqs
    · exact x.property.1
    · have hqP : q ∣ P := dvd_prod_of_mem _ hqs
      exact (x.property.2.of_dvd hqP).trans (hn₁ q hqs)

/-- Every admissible quadratic `f` admits a progression shift `g(k) = f(M₀ k + n₀)` whose
values `g(k)` are ALWAYS coprime to `g.badMod = 2 * g.a * |g.disc|` and `2 ∣ g.b` (by
including `2` in `M₀`). -/
theorem exists_coprime_shift (f : QuadPoly) :
    ∃ (M₀ n₀ : ℕ) (hM₀ : 1 ≤ M₀)
      (hn₀ : ∀ p : ℕ, p.Prime → p ∣ M₀ → ¬((p : ℤ) ∣ f.eval (n₀ : ℤ))),
      let g := f.shift M₀ hM₀ n₀ hn₀
      (∀ k : ℤ, Nat.Coprime (g.eval k).natAbs g.badMod) ∧ Even g.b := by
  let S := f.badMod.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let M₀ := ∏ p ∈ S, p
  have hM₀_pos : 0 < M₀ := Finset.prod_pos fun p hp => (hS p hp).pos
  have hM₀ : 1 ≤ M₀ := hM₀_pos
  have h2_mem : 2 ∈ S := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, f.badMod_pos.ne'⟩
    unfold badMod
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 f.a) _
  have h2_dvd_M₀ : 2 ∣ M₀ := dvd_prod_of_mem _ h2_mem
  let r : ℕ → ℕ := fun p => if hp : p.Prime then Classical.choose (f.hloc p hp) else 0
  obtain ⟨n₀, hn₀_crt⟩ := exists_crt_primes S hS r
  have hp_prod_mem : ∀ {p : ℕ}, p.Prime → p ∣ M₀ → p ∈ S := by
      intro p hp hpM
      have h1 : ∃ q ∈ S, p ∣ q := by
        have haux : ∀ T : Finset ℕ, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            intro h
            rw [Finset.prod_empty] at h
            exact absurd h hp.not_dvd_one
          | insert q t hqt ih =>
            intro h
            rw [Finset.prod_insert hqt] at h
            rcases hp.dvd_mul.mp h with h1 | h2
            · exact ⟨q, mem_insert_self q t, h1⟩
            · rcases ih h2 with ⟨r, hrt, hpr⟩
              exact ⟨r, mem_insert_of_mem hrt, hpr⟩
        exact haux S hpM
      rcases h1 with ⟨q, hqS, hpq⟩
      have hqp := hS q hqS
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
      exact heq ▸ hqS
  have hn₀ : ∀ p : ℕ, p.Prime → p ∣ M₀ → ¬((p : ℤ) ∣ f.eval (n₀ : ℤ)) := by
    intro p hp hpM
    have hpS : p ∈ S := hp_prod_mem hp hpM
    have hmod : n₀ ≡ r p [MOD p] := hn₀_crt p hpS
    have hrp : ¬((p : ℤ) ∣ f.eval (r p : ℤ)) := by
      dsimp only [r]
      rw [dif_pos hp]
      exact Classical.choose_spec (f.hloc p hp)
    have hZ : (n₀ : ZMod p) = (r p : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff n₀ (r p) p).mpr hmod
    intro hdvd
    have hz : (f.eval (n₀ : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have hz' : (f.eval (r p : ℤ) : ZMod p) = 0 := by
      unfold eval at hz ⊢
      push_cast at hz ⊢
      rw [← hZ]
      exact hz
    exact hrp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz')
  refine ⟨M₀, n₀, hM₀, hn₀, ?_, ?_⟩
  · intro k
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
    have hpM : p ∣ M₀ := by
      have hp_bad : p ∣ f.badMod := by
        unfold badMod at hp2 ⊢
        rw [shift_disc] at hp2
        dsimp only [shift] at hp2
        have hEq : (M₀ : ℤ) ^ 2 * f.disc = (((M₀ ^ 2 : ℕ) : ℤ) * f.disc) := by push_cast; rfl
        rw [hEq, Int.natAbs_mul, Int.natAbs_natCast] at hp2
        rcases hp.dvd_mul.mp hp2 with hleft | hright
        · rcases hp.dvd_mul.mp hleft with h2 | haM2
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
          · rcases hp.dvd_mul.mp haM2 with ha | hM2
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _
            · exact Nat.dvd_of_mem_primeFactors (hp_prod_mem hp (hp.dvd_of_dvd_pow hM2))
        · rcases hp.dvd_mul.mp hright with hM2 | hdisc
          · exact Nat.dvd_of_mem_primeFactors (hp_prod_mem hp (hp.dvd_of_dvd_pow hM2))
          · exact dvd_mul_of_dvd_right hdisc _
      exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hp_bad, f.badMod_pos.ne'⟩)
    have hp_eval : (p : ℤ) ∣ (f.shift M₀ hM₀ n₀ hn₀).eval k := Int.natCast_dvd.mpr hp1
    rw [shift_eval] at hp_eval
    have hZ : (M₀ : ZMod p) * (k : ZMod p) + (n₀ : ZMod p) = (n₀ : ZMod p) := by
      have hM0Z : (M₀ : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M₀ p).mpr hpM
      rw [hM0Z, zero_mul, zero_add]
    have hz : (f.eval ((M₀ : ℤ) * k + (n₀ : ℤ)) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_eval
    have hz0 : (f.eval (n₀ : ℤ) : ZMod p) = 0 := by
      unfold eval at hz ⊢
      push_cast at hz ⊢
      rw [← hZ]
      exact hz
    exact hn₀ p hp hpM ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz0)
  · rcases h2_dvd_M₀ with ⟨t, ht⟩
    dsimp only [shift]
    refine ⟨(f.a : ℤ) * (M₀ : ℤ) * (n₀ : ℤ) + f.b * (t : ℤ), ?_⟩
    rw [ht]
    push_cast
    ring

/-- The set of residue roots `r ∈ [0, d)` of `g(r) ≡ 0 (mod d)`. -/
def rootSet (g : QuadPoly) (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => (d : ℤ) ∣ g.eval (r : ℤ))

/-- Number of roots of `g(r) ≡ 0 (mod d)`. -/
def rho (g : QuadPoly) (d : ℕ) : ℕ :=
  (g.rootSet d).card

lemma eval_mod_eq (g : QuadPoly) {d : ℕ} {x y : ℤ} (h : (x : ZMod d) = (y : ZMod d)) :
    (g.eval x : ZMod d) = (g.eval y : ZMod d) := by
  unfold eval
  push_cast
  rw [h]

lemma mem_rootSet_iff (g : QuadPoly) {d r : ℕ} :
    r ∈ g.rootSet d ↔ r < d ∧ (d : ℤ) ∣ g.eval (r : ℤ) := by
  simp [rootSet]

lemma rho_one (g : QuadPoly) : g.rho 1 = 1 := by
  unfold rho rootSet
  have h : (Finset.range 1).filter (fun r : ℕ => ((1 : ℕ) : ℤ) ∣ g.eval (r : ℤ)) = {0} := by
    ext r
    simp
  rw [h, card_singleton]

/-- CRT multiplicativity of `rho` for coprime moduli `m, n`. -/
theorem rho_mul_coprime (g : QuadPoly) {m n : ℕ} (hcop : Nat.Coprime m n) :
    g.rho (m * n) = g.rho m * g.rho n := by
  by_cases hm : m = 0
  · subst hm; simp [rho, rootSet]
  by_cases hn : n = 0
  · subst hn; simp [rho, rootSet]
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  unfold rho
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % m, r % n)) ?_ ?_ ?_
  · intro r hr
    rw [mem_rootSet_iff] at hr
    rw [Finset.mem_product, mem_rootSet_iff, mem_rootSet_iff]
    refine ⟨⟨Nat.mod_lt r hm0, ?_⟩, ⟨Nat.mod_lt r hn0, ?_⟩⟩
    · have hd1 : (m : ℤ) ∣ g.eval (r : ℤ) := dvd_trans (by exact_mod_cast dvd_mul_right m n) hr.2
      have hcong : (((r % m : ℕ) : ℤ) : ZMod m) = ((r : ℤ) : ZMod m) := by
        exact_mod_cast (ZMod.natCast_mod r m)
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hd1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ((g.eval_mod_eq hcong).trans hz)
    · have hd2 : (n : ℤ) ∣ g.eval (r : ℤ) := dvd_trans (by exact_mod_cast dvd_mul_left n m) hr.2
      have hcong : (((r % n : ℕ) : ℤ) : ZMod n) = ((r : ℤ) : ZMod n) := by
        exact_mod_cast (ZMod.natCast_mod r n)
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hd2
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp ((g.eval_mod_eq hcong).trans hz)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [mem_rootSet_iff] at hr₁ hr₂
    have h1 : r₁ ≡ r₂ [MOD m] := congrArg Prod.fst heq
    have h2 : r₁ ≡ r₂ [MOD n] := congrArg Prod.snd heq
    have hmn : r₁ ≡ r₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    have hm1 : r₁ % (m * n) = r₁ := Nat.mod_eq_of_lt hr₁.1
    have hm2 : r₂ % (m * n) = r₂ := Nat.mod_eq_of_lt hr₂.1
    calc r₁ = r₁ % (m * n) := hm1.symm
      _ = r₂ % (m * n) := hmn
      _ = r₂ := hm2
  · intro ⟨r₁, r₂⟩ hp
    rw [Finset.mem_product, mem_rootSet_iff, mem_rootSet_iff] at hp
    let x := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨x.val % (m * n), ?_, ?_⟩
    · rw [mem_rootSet_iff]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos hm0 hn0), ?_⟩
      have hx1 : (x.val % (m * n)) ≡ r₁ [MOD m] :=
        (Nat.ModEq.of_dvd (dvd_mul_right m n) (Nat.mod_modEq x.val (m * n))).trans x.property.1
      have hx2 : (x.val % (m * n)) ≡ r₂ [MOD n] :=
        (Nat.ModEq.of_dvd (dvd_mul_left n m) (Nat.mod_modEq x.val (m * n))).trans x.property.2
      have hdm : (m : ℤ) ∣ g.eval ((x.val % (m * n) : ℕ) : ℤ) := by
        have hc : ((((x.val % (m * n) : ℕ) : ℤ)) : ZMod m) = ((r₁ : ℤ) : ZMod m) := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ m).mpr hx1
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
          ((g.eval_mod_eq hc).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hp.1.2))
      have hdn : (n : ℤ) ∣ g.eval ((x.val % (m * n) : ℕ) : ℤ) := by
        have hc : ((((x.val % (m * n) : ℕ) : ℤ)) : ZMod n) = ((r₂ : ℤ) : ZMod n) := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ n).mpr hx2
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
          ((g.eval_mod_eq hc).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr hp.2.2))
      have hcopZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have hmul := hcopZ.mul_dvd hdm hdn
      simpa [Nat.cast_mul] using hmul
    · have hx1 : (x.val % (m * n)) % m = r₁ := by
        have h := (Nat.ModEq.of_dvd (dvd_mul_right m n) (Nat.mod_modEq x.val (m * n))).trans x.property.1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hp.1.1] at h
        exact h
      have hx2 : (x.val % (m * n)) % n = r₂ := by
        have h := (Nat.ModEq.of_dvd (dvd_mul_left n m) (Nat.mod_modEq x.val (m * n))).trans x.property.2
        rw [Nat.ModEq, Nat.mod_eq_of_lt hp.2.1] at h
        exact h
      exact Prod.ext hx1 hx2

/-- For any prime `p ∤ g.badMod`, the number of roots of `g(r) ≡ 0 (mod p)` equals
`1 + legendreSym p g.disc`. -/
theorem rho_prime_eq_legendre (g : QuadPoly) {p : ℕ} [Fact p.Prime]
    (hp_bad : ¬(p ∣ g.badMod)) :
    (g.rho p : ℤ) = 1 + legendreSym p g.disc := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    intro h
    apply hp_bad
    rw [h]
    unfold badMod
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 g.a) _
  have hpa : ¬(p ∣ g.a) := by
    intro h
    apply hp_bad
    unfold badMod
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) _
  have hpD : ¬(p ∣ g.disc.natAbs) := by
    intro h
    apply hp_bad
    unfold badMod
    exact dvd_mul_of_dvd_right h _
  have h2a_ne : (2 * (g.a : ZMod p)) ≠ 0 := by
    intro h
    have hmul := mul_eq_zero.mp h
    rcases hmul with h2 | ha
    · have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
    · exact hpa ((ZMod.natCast_eq_zero_iff g.a p).mp ha)
  have hD_ne : (g.disc : ZMod p) ≠ 0 := by
    intro h
    have hd : (p : ℤ) ∣ g.disc := (ZMod.intCast_zmod_eq_zero_iff_dvd g.disc p).mp h
    exact hpD (Int.natCast_dvd.mp hd)
  -- Bijection between `g.rootSet p` and `{y : ZMod p | y ^ 2 = (g.disc : ZMod p)}`
  have hcard : g.rho p = (Finset.univ.filter (fun y : ZMod p => y ^ 2 = (g.disc : ZMod p))).card := by
    unfold rho
    refine Finset.card_bij (fun r _ => 2 * (g.a : ZMod p) * (r : ZMod p) + (g.b : ZMod p)) ?_ ?_ ?_
    · intro r hr
      rw [mem_rootSet_iff] at hr
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hz : (g.eval (r : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr.2
      have hsq := congrArg (Int.cast (R := ZMod p)) (g.four_mul_a_mul_eval (r : ℤ))
      push_cast at hsq
      rw [hz, mul_zero] at hsq
      exact sub_eq_zero.mp hsq.symm
    · intro r₁ hr₁ r₂ hr₂ heq
      rw [mem_rootSet_iff] at hr₁ hr₂
      have h1 : 2 * (g.a : ZMod p) * (r₁ : ZMod p) = 2 * (g.a : ZMod p) * (r₂ : ZMod p) := by
        exact add_right_cancel heq
      have h2 : (r₁ : ZMod p) = (r₂ : ZMod p) := mul_left_cancel₀ h2a_ne h1
      have hmod : r₁ ≡ r₂ [MOD p] := (ZMod.natCast_eq_natCast_iff r₁ r₂ p).mp h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmod
      exact hmod
    · intro y hy
      rw [Finset.mem_filter] at hy
      let rZ : ZMod p := (y - (g.b : ZMod p)) * (2 * (g.a : ZMod p))⁻¹
      refine ⟨rZ.val, ?_, ?_⟩
      · rw [mem_rootSet_iff]
        refine ⟨ZMod.val_lt rZ, ?_⟩
        have hrZ : (rZ.val : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
        have hlin : 2 * (g.a : ZMod p) * (rZ.val : ZMod p) + (g.b : ZMod p) = y := by
          rw [hrZ]
          dsimp only [rZ]
          have hmul : (2 * (g.a : ZMod p)) * (2 * (g.a : ZMod p))⁻¹ = 1 :=
            mul_inv_cancel₀ h2a_ne
          calc 2 * (g.a : ZMod p) * ((y - (g.b : ZMod p)) * (2 * (g.a : ZMod p))⁻¹) + (g.b : ZMod p)
              = (y - (g.b : ZMod p)) * ((2 * (g.a : ZMod p)) * (2 * (g.a : ZMod p))⁻¹) + (g.b : ZMod p) := by ring
            _ = y := by rw [hmul]; ring
        have hsq := congrArg (Int.cast (R := ZMod p)) (g.four_mul_a_mul_eval (rZ.val : ℤ))
        push_cast at hsq
        rw [hlin, hy.2, sub_self] at hsq
        have h4a_ne : (4 * (g.a : ZMod p)) ≠ 0 := by
          have : (4 * (g.a : ZMod p)) = 2 * (2 * (g.a : ZMod p)) := by ring
          rw [this]
          refine mul_ne_zero ?_ h2a_ne
          intro h2
          have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
        have hev : (g.eval (rZ.val : ℤ) : ZMod p) = 0 := by
          rcases mul_eq_zero.mp hsq with h4 | he
          · exact absurd h4 h4a_ne
          · exact he
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hev
      · have hrZ : (rZ.val : ZMod p) = rZ := ZMod.natCast_zmod_val rZ
        rw [hrZ]
        dsimp only [rZ]
        have hmul : (2 * (g.a : ZMod p)) * (2 * (g.a : ZMod p))⁻¹ = 1 :=
          mul_inv_cancel₀ h2a_ne
        calc 2 * (g.a : ZMod p) * ((y - (g.b : ZMod p)) * (2 * (g.a : ZMod p))⁻¹) + (g.b : ZMod p)
            = (y - (g.b : ZMod p)) * ((2 * (g.a : ZMod p)) * (2 * (g.a : ZMod p))⁻¹) + (g.b : ZMod p) := by ring
          _ = y := by rw [hmul]; ring
  rw [hcard]
  by_cases hsq : IsSquare (g.disc : ZMod p)
  · rcases hsq with ⟨u, hu⟩
    have hu_sq : u ^ 2 = (g.disc : ZMod p) := by rw [sq, hu]
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hu_sq; exact hD_ne hu_sq.symm
    have hne : u ≠ -u := by
      intro heq
      have h2u : (2 : ZMod p) * u = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h2u with h2 | hu0
      · have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
      · exact hu_ne hu0
    have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = (g.disc : ZMod p)) = {u, -u} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hu_sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hne]
    have hleg : legendreSym p g.disc = 1 :=
      (legendreSym.eq_one_iff p hD_ne).mpr ⟨u, hu⟩
    rw [hleg]; norm_num
  · have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = (g.disc : ZMod p)) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hy
      exact hsq ⟨y, by rw [← sq, hy]⟩
    rw [hset, Finset.card_empty]
    have hleg : legendreSym p g.disc = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr hsq
    rw [hleg]; norm_num

lemma rho_prime_le_two (g : QuadPoly) {p : ℕ} (hp : p.Prime) (hp_bad : ¬(p ∣ g.badMod)) :
    g.rho p ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := g.rho_prime_eq_legendre hp_bad
  have hle : legendreSym p g.disc ≤ 1 := by
    change quadraticCharFun (ZMod p) (g.disc : ZMod p) ≤ 1
    unfold quadraticCharFun
    split_ifs <;> norm_num
  omega

lemma rho_prime_lt_prime (g : QuadPoly) {p : ℕ} (hp : p.Prime) (hp_bad : ¬(p ∣ g.badMod)) :
    g.rho p < p := by
  have hp2 : p ≠ 2 := by
    intro h; apply hp_bad; rw [h]; unfold badMod
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 g.a) _
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have := g.rho_prime_le_two hp hp_bad
  omega

lemma rho_squarefree_le_divisors (g : QuadPoly) {d : ℕ} (hd : Squarefree d)
    (hcop : Nat.Coprime d g.badMod) :
    g.rho d ≤ d.divisors.card := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst hd0; exact absurd hd (by simp)
    by_cases hd1 : d = 1
    · subst hd1; simp [rho_one]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
    rcases hpd with ⟨m, rfl⟩
    have hpm : Nat.Coprime p m := by
      refine hp.coprime_iff_not_dvd.mpr fun hpm => ?_
      have hsq : p * p ∣ p * m := mul_dvd_mul_left p hpm
      exact hp.not_isUnit (hd p hsq)
    have hm_sq : Squarefree m := hd.of_mul_right
    have hp_bad : ¬(p ∣ g.badMod) := by
      intro h
      have hg := Nat.dvd_gcd (dvd_mul_right p m) h
      rw [hcop.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    have hm_cop : Nat.Coprime m g.badMod := (Nat.coprime_mul_iff_left.mp hcop).2
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by
      intro hm0; rw [hm0, mul_zero] at hd0; exact hd0 rfl)
    have hm_lt : m < p * m := by nlinarith [hp.two_le]
    rw [g.rho_mul_coprime hpm, hpm.card_divisors_mul]
    have hdiv_p : p.divisors.card = 2 := by
      rw [hp.divisors, card_pair hp.ne_one.symm]
    rw [hdiv_p]
    exact Nat.mul_le_mul (g.rho_prime_le_two hp hp_bad) (ih m hm_lt hm_sq hm_cop)

/-- Canonical half-discriminant root lift `B ∈ [0, 2 d)` associated to `ν ∈ g.rootSet d`,
satisfying `B ≡ 2 a ν + b (mod 2 d)`. -/
def rootLift (g : QuadPoly) (d ν : ℕ) : ℤ :=
  (2 * (g.a : ℤ) * (ν : ℤ) + g.b) % (2 * (d : ℤ))

lemma rootLift_nonneg (g : QuadPoly) {d : ℕ} (hd : 0 < d) (ν : ℕ) :
    0 ≤ g.rootLift d ν := by
  unfold rootLift
  exact Int.emod_nonneg _ (by positivity)

lemma rootLift_lt (g : QuadPoly) {d : ℕ} (hd : 0 < d) (ν : ℕ) :
    g.rootLift d ν < 2 * (d : ℤ) := by
  unfold rootLift
  exact Int.emod_lt_of_pos _ (by positivity)

lemma rootLift_modEq (g : QuadPoly) (d ν : ℕ) :
    g.rootLift d ν ≡ 2 * (g.a : ℤ) * (ν : ℤ) + g.b [ZMOD (2 * (d : ℤ))] := by
  unfold rootLift
  exact Int.mod_modEq _ _

lemma rootLift_even (g : QuadPoly) (hb : Even g.b) (d ν : ℕ) :
    Even (g.rootLift d ν) := by
  rcases hb with ⟨b₀, hb₀⟩
  have hcong := g.rootLift_modEq d ν
  have h2d : (2 * (d : ℤ)) ∣ (2 * (g.a : ℤ) * (ν : ℤ) + g.b - g.rootLift d ν) :=
    Int.modEq_iff_dvd.mp hcong
  rcases h2d with ⟨k, hk⟩
  refine ⟨(g.a : ℤ) * (ν : ℤ) + b₀ - (d : ℤ) * k, ?_⟩
  linarith

lemma rootLift_sq_sub_disc_dvd (g : QuadPoly) (hb : Even g.b) {d ν : ℕ}
    (hν : ν ∈ g.rootSet d) :
    (4 * (d : ℤ)) ∣ (g.rootLift d ν) ^ 2 - g.disc := by
  have hdvd : (d : ℤ) ∣ g.eval (ν : ℤ) := (g.mem_rootSet_iff.mp hν).2
  have h4a : (4 * (d : ℤ)) ∣ (2 * (g.a : ℤ) * (ν : ℤ) + g.b) ^ 2 - g.disc := by
    rw [← g.four_mul_a_mul_eval (ν : ℤ)]
    rcases hdvd with ⟨q, hq⟩
    exact ⟨(g.a : ℤ) * q, by rw [hq]; ring⟩
  have hcong := g.rootLift_modEq d ν
  rcases Int.modEq_iff_dvd.mp hcong with ⟨k, hk⟩
  have hdiff : 2 * (g.a : ℤ) * (ν : ℤ) + g.b = g.rootLift d ν + 2 * (d : ℤ) * k := by linarith
  have hev : Even (g.rootLift d ν) := g.rootLift_even hb d ν
  rcases hev with ⟨r, hr⟩
  have hsq : (2 * (g.a : ℤ) * (ν : ℤ) + g.b) ^ 2 - (g.rootLift d ν) ^ 2 =
      4 * (d : ℤ) * (2 * r * k + (d : ℤ) * k ^ 2) := by
    rw [hdiff, hr]; ring
  rcases h4a with ⟨u, hu⟩
  refine ⟨u - (2 * r * k + (d : ℤ) * k ^ 2), ?_⟩
  linarith

lemma rootLift_injOn (g : QuadPoly) {d : ℕ} (hcop : Nat.Coprime d g.badMod)
    {ν₁ ν₂ : ℕ} (h1 : ν₁ ∈ g.rootSet d) (h2 : ν₂ ∈ g.rootSet d)
    (heq : g.rootLift d ν₁ = g.rootLift d ν₂) : ν₁ = ν₂ := by
  have hlt1 : ν₁ < d := (g.mem_rootSet_iff.mp h1).1
  have hlt2 : ν₂ < d := (g.mem_rootSet_iff.mp h2).1
  have hc1 := g.rootLift_modEq d ν₁
  have hc2 := g.rootLift_modEq d ν₂
  rw [heq] at hc1
  have hc := hc1.symm.trans hc2
  rcases Int.modEq_iff_dvd.mp hc with ⟨k, hk⟩
  have hd_mul : (d : ℤ) ∣ (g.a : ℤ) * ((ν₂ : ℤ) - (ν₁ : ℤ)) := ⟨k, by linarith⟩
  have hcop_a : Nat.Coprime d g.a := by
    unfold badMod at hcop
    exact (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hcop).1).2
  have hcop_int : IsCoprime (d : ℤ) (g.a : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_a)
  have hd_sub : (d : ℤ) ∣ (ν₂ : ℤ) - (ν₁ : ℤ) :=
    hcop_int.dvd_of_dvd_mul_left hd_mul
  have hmod : ν₁ ≡ ν₂ [MOD d] := (Int.natCast_modEq_iff).mp (Int.modEq_iff_dvd.mpr hd_sub)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  exact hmod

lemma rootLift_modEq_factor (g : QuadPoly) {m ν : ℕ} :
    2 * (g.a : ℤ) * (ν : ℤ) + g.b ≡ g.rootLift m (ν % m) [ZMOD (2 * (m : ℤ))] := by
  have h1 : g.rootLift m (ν % m) ≡ 2 * (g.a : ℤ) * ((ν % m : ℕ) : ℤ) + g.b [ZMOD (2 * (m : ℤ))] :=
    g.rootLift_modEq m (ν % m)
  have h2 : 2 * (g.a : ℤ) * (ν : ℤ) + g.b ≡
      2 * (g.a : ℤ) * ((ν % m : ℕ) : ℤ) + g.b [ZMOD (2 * (m : ℤ))] := by
    have hdiv : (m : ℤ) ∣ ((ν % m : ℕ) : ℤ) - (ν : ℤ) := by
      refine ⟨-((ν / m : ℕ) : ℤ), ?_⟩
      have hdm : m * (ν / m) + ν % m = ν := Nat.div_add_mod ν m
      have hdmZ : (m : ℤ) * ((ν / m : ℕ) : ℤ) + ((ν % m : ℕ) : ℤ) = (ν : ℤ) := by exact_mod_cast hdm
      linarith
    rcases hdiv with ⟨q, hq⟩
    exact Int.modEq_iff_dvd.mpr ⟨(g.a : ℤ) * q, by linear_combination 2 * (g.a : ℤ) * hq⟩
  exact h2.trans h1.symm

lemma rootLift_mem_rootSet_mod (g : QuadPoly) {m n ν : ℕ} (hm : 0 < m)
    (hν : ν ∈ g.rootSet (m * n)) : ν % m ∈ g.rootSet m := by
  refine g.mem_rootSet_iff.mpr ⟨Nat.mod_lt ν hm, ?_⟩
  have hmn : ((m * n : ℕ) : ℤ) ∣ g.eval (ν : ℤ) := (g.mem_rootSet_iff.mp hν).2
  have hm_eval : (m : ℤ) ∣ g.eval (ν : ℤ) := dvd_trans (by push_cast; exact dvd_mul_right _ _) hmn
  have hdiff : (m : ℤ) ∣ g.eval ((ν % m : ℕ) : ℤ) - g.eval (ν : ℤ) := by
    have hq : (m : ℤ) ∣ ((ν % m : ℕ) : ℤ) - (ν : ℤ) := by
      refine ⟨-((ν / m : ℕ) : ℤ), ?_⟩
      have hdm : m * (ν / m) + ν % m = ν := Nat.div_add_mod ν m
      have hdmZ : (m : ℤ) * ((ν / m : ℕ) : ℤ) + ((ν % m : ℕ) : ℤ) = (ν : ℤ) := by exact_mod_cast hdm
      linarith
    rcases hq with ⟨q, hq⟩
    refine ⟨q * ((g.a : ℤ) * (((ν % m : ℕ) : ℤ) + (ν : ℤ)) + g.b), ?_⟩
    unfold eval
    linear_combination ((g.a : ℤ) * (((ν % m : ℕ) : ℤ) + (ν : ℤ)) + g.b) * hq
  rcases hm_eval with ⟨u, hu⟩
  rcases hdiff with ⟨v, hv⟩
  exact ⟨u + v, by linarith⟩

end QuadPoly

end Iwaniec1978
