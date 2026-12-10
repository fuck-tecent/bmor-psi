import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- Adapted from lean/Conjectures/Goldbach/KcTargetLem31DivisorSums.lean
-- in the Goldbach Proofs project, Apache-2.0, revision ab23f51302aa74b43b4d5486768e6b49b2c6d06f.
-- The module paths have been adjusted for this proof package.

namespace Conjectures.Goldbach
namespace KcDivisorSumsAux

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def tprod (t : Triple) : ℕ := t.1 * t.2.1 * t.2.2

private def triples (N : ℕ) : Finset Triple :=
  (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N))

private def smallTriples (N n : ℕ) : Finset Triple :=
  (triples N).filter fun t => tprod t ∣ n ∧ tprod t ^ 4 ≤ n ^ 3

-- A pair of divisors determines a four-factor factorization via gcd and lcm.
private def encode (n : ℕ) (uv : ℕ × ℕ) : Quad :=
  (uv.1.gcd uv.2, uv.1 / (uv.1.gcd uv.2), uv.2 / (uv.1.gcd uv.2),
    n / (uv.1.lcm uv.2))

-- Move a largest factor last and retain a tag so the omitted factor can be recovered.
private def pack (a b c d : ℕ) : ℕ × Triple :=
  if b ≤ a ∧ c ≤ a ∧ d ≤ a then (0, d, b, c)
  else if a ≤ b ∧ c ≤ b ∧ d ≤ b then (1, a, d, c)
  else if a ≤ c ∧ b ≤ c ∧ d ≤ c then (2, a, b, d)
  else (3, a, b, c)

private def unpack (n : ℕ) (p : ℕ × Triple) : Quad :=
  let (a,b,c) := p.2
  let d := n / tprod p.2
  if p.1 = 0 then (d,b,c,a)
  else if p.1 = 1 then (a,d,c,b)
  else if p.1 = 2 then (a,b,d,c)
  else (a,b,c,d)

private theorem goodTriple {N n a b c d : ℕ}
    (hN : n ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a*b*c*d = n) (had : a ≤ d) (hbd : b ≤ d) (hcd : c ≤ d) :
    (a,b,c) ∈ smallTriples N n ∧ n / tprod (a,b,c) = d := by
  have hn : 0 < n := he ▸ Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd
  have hdiv : a*b*c ∣ n := ⟨d, he.symm⟩
  have hda : a ∣ n := ((Nat.dvd_mul_right a b).trans (Nat.dvd_mul_right (a*b) c)).trans hdiv
  have hdb : b ∣ n := ((Nat.dvd_mul_left b a).trans (Nat.dvd_mul_right (a*b) c)).trans hdiv
  have hdc : c ∣ n := (Nat.dvd_mul_left c (a*b)).trans hdiv
  have hprod : a*b*c ≤ d^3 := by
    calc
      a*b*c ≤ d*d*d := Nat.mul_le_mul (Nat.mul_le_mul had hbd) hcd
      _ = d^3 := by ring
  have hpow : (a*b*c)^4 ≤ n^3 := by
    calc
      (a*b*c)^4 = (a*b*c)^3*(a*b*c) := by ring
      _ ≤ (a*b*c)^3*d^3 := Nat.mul_le_mul_left _ hprod
      _ = n^3 := by rw [← he]; ring
  refine ⟨?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn hda).trans hN⟩,
       Finset.mem_product.mpr
         ⟨Finset.mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn hdb).trans hN⟩,
          Finset.mem_Icc.mpr ⟨hc, (Nat.le_of_dvd hn hdc).trans hN⟩⟩⟩,
      hdiv, hpow⟩
  · rw [← he]
    exact Nat.mul_div_cancel_left d (Nat.mul_pos (Nat.mul_pos ha hb) hc)

private theorem pack_spec {N n a b c d : ℕ}
    (hN : n ≤ N) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a*b*c*d = n) :
    pack a b c d ∈ (Finset.range 4) ×ˢ smallTriples N n ∧
      unpack n (pack a b c d) = (a,b,c,d) := by
  rw [pack]
  split <;> rename_i h₁
  · obtain ⟨h, hm⟩ := goodTriple hN hd hb hc ha
      (show d*b*c*a = n by rw [← he]; ring) h₁.2.2 h₁.1 h₁.2.1
    simp [h, unpack, hm]
  split <;> rename_i h₂
  · obtain ⟨h, hm⟩ := goodTriple hN ha hd hc hb
      (show a*d*c*b = n by rw [← he]; ring) h₂.1 h₂.2.2 h₂.2.1
    simp [h, unpack, hm]
  split <;> rename_i h₃
  · obtain ⟨h, hm⟩ := goodTriple hN ha hb hd hc
      (show a*b*d*c = n by rw [← he]; ring) h₃.1 h₃.2.1 h₃.2.2
    simp [h, unpack, hm]
  · obtain ⟨h, hm⟩ := goodTriple hN ha hb hc hd he
      (by omega) (by omega) (by omega)
    simp [h, unpack, hm]

private theorem card_divisors_sq_le {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    n.divisors.card ^ 2 ≤ 4*(smallTriples N n).card := by
  let D := n.divisors ×ˢ n.divisors
  let f : ℕ × ℕ → ℕ × Triple := fun uv =>
    let q := encode n uv
    pack q.1 q.2.1 q.2.2.1 q.2.2.2
  have key (uv : ℕ × ℕ) (huv : uv ∈ D) :
      f uv ∈ (Finset.range 4) ×ˢ smallTriples N n ∧
      unpack n (f uv) = encode n uv := by
    have hu := (Nat.mem_divisors.mp (Finset.mem_product.mp huv).1).1
    have hv := (Nat.mem_divisors.mp (Finset.mem_product.mp huv).2).1
    have hup := Nat.pos_of_dvd_of_pos hu hn
    have hvp := Nat.pos_of_dvd_of_pos hv hn
    let g := uv.1.gcd uv.2
    let l := uv.1.lcm uv.2
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hup
    have hl : 0 < l := Nat.lcm_pos hup hvp
    have hgu : g ∣ uv.1 := Nat.gcd_dvd_left _ _
    have hgv : g ∣ uv.2 := Nat.gcd_dvd_right _ _
    have hld : l ∣ n := Nat.lcm_dvd hu hv
    have hu' : g*(uv.1/g) = uv.1 := Nat.mul_div_cancel' hgu
    have hv' : g*(uv.2/g) = uv.2 := Nat.mul_div_cancel' hgv
    have hl' : g*(uv.1/g)*(uv.2/g) = l := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*(g*(uv.1/g)*(uv.2/g)) = (g*(uv.1/g))*(g*(uv.2/g)) := by ring
        _ = uv.1*uv.2 := by rw [hu', hv']
        _ = g*l := (Nat.gcd_mul_lcm _ _).symm
    exact pack_spec hN hg (Nat.div_pos (Nat.le_of_dvd hup hgu) hg)
      (Nat.div_pos (Nat.le_of_dvd hvp hgv) hg)
      (Nat.div_pos (Nat.le_of_dvd hn hld) hl)
      (show g*(uv.1/g)*(uv.2/g)*(n/l) = n by rw [hl']; exact Nat.mul_div_cancel' hld)
  have hcard := Finset.card_le_card_of_injOn f
      (s := D) (t := (Finset.range 4) ×ˢ smallTriples N n)
      (fun uv huv => (key uv huv).1) ?_
  · simpa [D,pow_two] using hcard
  · intro uv huv uv' huv' he
    have eqn : encode n uv = encode n uv' := (key uv huv).2.symm.trans <|
      (congrArg (unpack n) he).trans (key uv' huv').2
    let recover : Quad → ℕ × ℕ := fun t => (t.1*t.2.1,t.1*t.2.2.1)
    have recovers (z : ℕ × ℕ) : recover (encode n z) = z := by
      apply Prod.ext
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    simpa only [recovers] using congrArg recover eqn

private def indices (N l : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun q => l*q < N

private theorem coprime_modEq_of_mul_modEq {l a i j : ℕ}
    (hc : a.Coprime l) (h : l*i ≡ l*j [MOD a]) : i ≡ j [MOD a] := by
  wlog hij : i ≤ j generalizing i j with H
  · exact (H h.symm (by omega)).symm
  apply (Nat.modEq_iff_dvd' hij).mpr
  have hh := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left l hij)).mp h
  rw [← Nat.mul_sub] at hh
  exact hc.dvd_of_dvd_mul_left hh

private theorem smallMul_le {N l a : ℕ} (hN : 1 ≤ N)
    (hl : l^8 ≤ N) (ha : a^4 ≤ N^3) : a*l ≤ N := by
  apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).mp
  have h₁ : a^8 ≤ N^6 := by
    calc
      a^8 = a^4*a^4 := by ring
      _ ≤ N^3*N^3 := Nat.mul_le_mul ha ha
      _ = N^6 := by ring
  calc
    (a*l)^8 = a^8*l^8 := mul_pow _ _ _
    _ ≤ N^6*N := Nat.mul_le_mul h₁ hl
    _ = N^7*1 := by ring
    _ ≤ N^7*N := Nat.mul_le_mul_left _ hN
    _ = N^8 := by ring

-- For a fixed triple of product a, q / a injects its admissible progression fibre
-- into a finite range: coprimality makes the residue modulo a unique.
private theorem fibre_bound {N l : ℕ} (hN : 1 ≤ N) (hl : 0 < l)
    (hpow : l^8 ≤ N) (hcop : l.Coprime N) {t : Triple} (ht : t ∈ triples N) :
    (({q ∈ indices N l | t ∈ smallTriples N (N-l*q)} : Finset ℕ).card : ℝ) ≤
      2*((N : ℝ)/(l : ℝ))*(tprod t : ℝ)⁻¹ := by
  let a := tprod t
  let S : Finset ℕ := {q ∈ indices N l | t ∈ smallTriples N (N-l*q)}
  have hpa : 0 < a := by
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    exact Nat.mul_pos (Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1)
      (Finset.mem_Icc.mp h3).1
  have hrpa : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hpa
  have hrpl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hrpN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  change (S.card : ℝ) ≤ 2*((N : ℝ)/(l : ℝ))*(a : ℝ)⁻¹
  by_cases he : S.Nonempty
  · have member (q : ℕ) (hq : q ∈ S) : l*q < N ∧ a ∣ N-l*q ∧ a^4 ≤ (N-l*q)^3 := by
      obtain ⟨hqi,hqt⟩ := Finset.mem_filter.mp hq
      exact ⟨(Finset.mem_filter.mp hqi).2,(Finset.mem_filter.mp hqt).2⟩
    obtain ⟨q,hq⟩ := he
    have haq : a*l ≤ N := smallMul_le hN hpow
      ((member q hq).2.2.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    have hcopA : a.Coprime l := by
      have hh : l.Coprime (N-l*q + l*q) := by
        rwa [Nat.sub_add_cancel (member q hq).1.le]
      exact Nat.Coprime.coprime_dvd_left (member q hq).2.1
        ((Nat.coprime_add_mul_left_right l (N-l*q) q).mp hh).symm
    have hcard : S.card ≤ N/(l*a)+1 := by
      rw [← Finset.card_range (N/(l*a)+1)]
      apply Finset.card_le_card_of_injOn (fun q : ℕ => q/a)
      · intro q hq
        apply Finset.mem_range.mpr
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right
          ((Nat.le_div_iff_mul_le hl).mpr (by simpa [mul_comm] using (member q hq).1.le)))
      · intro i hi j hj hdiv
        have eh (j : ℕ) (hj : j ∈ S) : l*j ≡ N [MOD a] :=
          (Nat.modEq_iff_dvd' (member j hj).1.le).mpr (member j hj).2.1
        have hmod : i ≡ j [MOD a] := coprime_modEq_of_mul_modEq hcopA
          ((eh i hi).trans (eh j hj).symm)
        have e₁ := Nat.div_add_mod i a
        have e₂ := Nat.div_add_mod j a
        change i % a = j % a at hmod
        change i/a = j/a at hdiv
        rw [hmod, hdiv] at e₁
        exact e₁.symm.trans e₂
    have hdiv1 : (1 : ℝ) ≤ (N : ℝ)/((l : ℝ)*(a : ℝ)) := by
      apply (le_div_iff₀ (mul_pos hrpl hrpa)).mpr
      rw [one_mul, ← Nat.cast_mul]
      exact_mod_cast (show l*a ≤ N by simpa [mul_comm] using haq)
    calc
      (S.card : ℝ) ≤ (↑(N/(l*a)) : ℝ)+1 := by exact_mod_cast hcard
      _ ≤ (N : ℝ)/((l : ℝ)*(a : ℝ))+1 := by
        gcongr
        rw [← Nat.cast_mul]
        exact Nat.cast_div_le
      _ ≤ (N : ℝ)/((l : ℝ)*(a : ℝ)) + (N : ℝ)/((l : ℝ)*(a : ℝ)) :=
        by linarith only [hdiv1]
      _ = 2*((N : ℝ)/(l : ℝ))*(a : ℝ)⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp
    positivity

-- A direct harmonic estimate using log(1 + 1/k) >= 1/(k+1).
private theorem harmonic_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ ≤ 1+Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simp
    have hnp : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hz)
    have hn1p : 0 < (n : ℝ)+1 := by linarith
    have he := Real.log_le_sub_one_of_pos (div_pos hnp hn1p)
    rw [Real.log_div hnp.ne' hn1p.ne', div_sub_one hn1p.ne'] at he
    have hr : ((n : ℝ)-((n : ℝ)+1))/((n : ℝ)+1) = -((n : ℝ)+1)⁻¹ := by
      rw [show (n : ℝ)-((n : ℝ)+1) = -1 by ring, neg_div, one_div]
    rw [hr] at he
    rw [Finset.sum_Icc_succ_top (by omega),Nat.cast_succ]
    linarith [ih (by omega)]

private theorem harmonic_le_log (n : ℕ) (hn : 4 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ ≤ 2*Real.log (n : ℝ) := by
  have hl₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1/2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hl₂
  have hl₄ : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hlN := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ n by exact_mod_cast hn)
  linarith [harmonic_le n (by omega)]

private theorem triple_harmonic (N : ℕ) :
    ∑ t ∈ triples N, (tprod t : ℝ)⁻¹ =
      (∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹)^3 := by
  have eqn (t : Triple) : (tprod t : ℝ)⁻¹ =
      (t.1 : ℝ)⁻¹*((t.2.1 : ℝ)⁻¹*(t.2.2 : ℝ)⁻¹) := by
    simp only [tprod,Nat.cast_mul,mul_inv_rev]
    ring
  rw [pow_succ, pow_two]
  simp_rw [eqn, triples, Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem swap_counts (N l : ℕ) :
    ∑ q ∈ indices N l, ((smallTriples N (N-l*q)).card : ℝ) =
      ∑ t ∈ triples N,
        (({q ∈ indices N l | t ∈ smallTriples N (N-l*q)} : Finset ℕ).card : ℝ) := by
  calc
    _ = ∑ q ∈ indices N l, ∑ t ∈ triples N,
        (if t ∈ smallTriples N (N-l*q) then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_boole]
      have he : (triples N).filter (fun t => t ∈ smallTriples N (N-l*q)) =
          smallTriples N (N-l*q) := by
        ext t
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
      rw [he]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_boole]

private theorem divisor_progression_le (N l : ℕ) (hN : 4 ≤ N) (hl : 1 ≤ l)
    (hls : (l : ℝ) ≤ (N : ℝ)^((1 : ℝ)/8)) (hcop : l.Coprime N) :
    (∑ q ∈ indices N l, ((Nat.divisors (N-l*q)).card : ℝ)^2) ≤
      64*((N : ℝ)/(l : ℝ))*(Real.log (N : ℝ))^3 := by
  have hpN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hpl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hpow : l^8 ≤ N := by
    have he : ((N : ℝ)^((1 : ℝ)/8)) ^ (8 : ℕ) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpN]
      norm_num [Real.rpow_one]
    have h := (pow_le_pow_left₀ hpl hls 8).trans_eq he
    exact_mod_cast h
  have hQ : 0 ≤ (N : ℝ)/(l : ℝ) := div_nonneg hpN hpl
  have hH : 0 ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹ :=
    Finset.sum_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg j)
  calc
    _ ≤ ∑ q ∈ indices N l, 4*((smallTriples N (N-l*q)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqN := (Finset.mem_filter.mp hq).2
      exact_mod_cast card_divisors_sq_le (Nat.sub_pos_of_lt hqN) (Nat.sub_le N (l*q))
    _ = 4*∑ q ∈ indices N l, ((smallTriples N (N-l*q)).card : ℝ) := by
      rw [Finset.mul_sum]
    _ = 4*∑ t ∈ triples N,
          (({q ∈ indices N l | t ∈ smallTriples N (N-l*q)} : Finset ℕ).card : ℝ) := by
      rw [swap_counts]
    _ ≤ 4*∑ t ∈ triples N, 2*((N : ℝ)/(l : ℝ))*(tprod t : ℝ)⁻¹ := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun t ht => fibre_bound (by omega) hl hpow hcop ht) (by norm_num)
    _ = 8*((N : ℝ)/(l : ℝ))*(∑ j ∈ Finset.Icc 1 N, (j : ℝ)⁻¹)^3 := by
      rw [← Finset.mul_sum, triple_harmonic]
      ring
    _ ≤ 8*((N : ℝ)/(l : ℝ))*(2*Real.log (N : ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH (harmonic_le_log N hN) 3)
        (mul_nonneg (by norm_num) hQ)
    _ = 64*((N : ℝ)/(l : ℝ))*(Real.log (N : ℝ))^3 := by ring

end KcDivisorSumsAux
/-- A second divisor moment in a coprime progression, Lemma 3.1. -/
theorem KcTargetLem31DivisorSums :
(∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ℓ : ℕ, N₀ ≤ N → 1 ≤ ℓ → (ℓ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) → Nat.Coprime ℓ N →
  (∑ q ∈ (Finset.Icc 1 N).filter (fun q : ℕ => ℓ * q < N), ((Nat.divisors (N - ℓ * q)).card : ℝ) ^ 2) ≤
    C * ((N : ℝ) / (ℓ : ℝ)) * (Real.log (N : ℝ)) ^ 3) := by
  refine ⟨64, by norm_num, 4, ?_⟩
  intro N l hN hl hlo hcop
  exact KcDivisorSumsAux.divisor_progression_le N l hN hl hlo hcop

end Conjectures.Goldbach
