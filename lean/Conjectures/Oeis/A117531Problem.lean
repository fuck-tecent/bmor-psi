import Mathlib
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.Determinant
import Conjectures.Goldbach.HeegnerStark1967ClassNumberOneImaginaryQuadratic.AnalyticSetting

-- Statement from Formal Conjectures, OEIS A117531, under Apache 2.0.
-- Large discriminants use the verified Heegner argument based on
-- Peter W. Murphy, Tenth Discriminant, DOI 10.5281/zenodo.23665245.

namespace A117531

private lemma primeBounds (n : ℕ) (hn : 13 < n) :
    42 ≤ Nat.nth Nat.Prime (n-1) ∧ Nat.nth Nat.Prime (n-1) ≤ n^2 := by
  constructor
  · apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    have hc : Nat.count Nat.Prime 42 = 13 := by decide
    rw [hc]
    omega
  · have hpow : ∀ m : ℕ, 4 ≤ m → m^2 ≤ 2^m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ (2 : ℕ) m]; nlinarith
    have hx : 4 ≤ n^2 := by nlinarith
    have hl : Real.log ((n^2 : ℕ) : ℝ) ≤ (n:ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast hpow n (by omega)
    have hb : (n:ℝ) ≤ (Nat.primeCounting (n^2) : ℝ) := by
      apply le_trans _ (Chebyshev.pi_ge_of_four_le hx)
      rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n^2 by omega)))]
      exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)).trans_eq (by push_cast; ring)
    have hcnt : n ≤ Nat.primeCounting (n^2) := by exact_mod_cast hb
    apply Nat.le_of_lt_succ
    apply Nat.nth_lt_of_lt_count
    change n - 1 < Nat.primeCounting (n^2)
    omega

private def Good (p n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → Nat.Prime (k ^ 2 - k + p)

private lemma noSmallFactor {p n k q : ℕ} (h : Good p n)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hq : 1 < q) (hqp : q < p)
    (hd : q ∣ k ^ 2 - k + p) : False := by
  have := (h k hk hkn).eq_one_or_self_of_dvd q hd
  omega


-- For residue five modulo six, each pair records an index and a proper divisor.
private def pairs : List (ℕ × ℕ) :=
  [(1,5),(2,5),(3,5),(1,7),(2,7),(3,7),(4,7),(1,11),(2,11),(3,11),
   (4,11),(5,11),(6,11),(1,13),(2,13),(3,13),(4,13),(5,13),(6,13),(7,13),
   (1,17),(2,17),(3,17),(4,17),(5,17),(6,17),(7,17),(8,17),(9,17),(2,19),
   (4,19),(5,19),(7,19),(8,19),(9,19),(2,23),(4,23),(6,23),(7,23),(8,23),
   (11,23),(8,29),(11,29),(13,29),(4,31),(9,31),(1,41)]

private def test (p : ℕ) := pairs.any fun x =>
  Nat.mod (x.1 ^ 2 - x.1 + p) x.2 == 0

private theorem pairLimits : ∀ x ∈ pairs,
    1 ≤ x.1 ∧ x.1 ≤ 13 ∧ 1 < x.2 ∧ x.2 ≤ 41 := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block0 : ∀ i : Fin 64, test (6 * (64 * 0 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block1 : ∀ i : Fin 64, test (6 * (64 * 1 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block2 : ∀ i : Fin 64, test (6 * (64 * 2 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block3 : ∀ i : Fin 64, test (6 * (64 * 3 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block4 : ∀ i : Fin 64, test (6 * (64 * 4 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block5 : ∀ i : Fin 64, test (6 * (64 * 5 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block6 : ∀ i : Fin 64, test (6 * (64 * 6 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block7 : ∀ i : Fin 64, test (6 * (64 * 7 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block8 : ∀ i : Fin 64, test (6 * (64 * 8 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block9 : ∀ i : Fin 64, test (6 * (64 * 9 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block10 : ∀ i : Fin 64, test (6 * (64 * 10 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block11 : ∀ i : Fin 64, test (6 * (64 * 11 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block12 : ∀ i : Fin 64, test (6 * (64 * 12 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block13 : ∀ i : Fin 64, test (6 * (64 * 13 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block14 : ∀ i : Fin 64, test (6 * (64 * 14 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block15 : ∀ i : Fin 64, test (6 * (64 * 15 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block16 : ∀ i : Fin 64, test (6 * (64 * 16 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block17 : ∀ i : Fin 64, test (6 * (64 * 17 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block18 : ∀ i : Fin 64, test (6 * (64 * 18 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block19 : ∀ i : Fin 64, test (6 * (64 * 19 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block20 : ∀ i : Fin 64, test (6 * (64 * 20 + i.val) + 5) = true := by
  decide

set_option maxHeartbeats 1000000 in
private theorem block21 : ∀ i : Fin 64, test (6 * (64 * 21 + i.val) + 5) = true := by
  decide

private lemma covered (p : ℕ) (hu : p ≤ 8192) (hm : p = 6 * (p/6) + 5) :
    test p = true := by
  let j : Fin 22 := ⟨p / 6 / 64, by omega⟩
  let i : Fin 64 := ⟨p / 6 - 64 * (p / 6 / 64), by omega⟩
  have he : 6 * (64 * j.val + i.val) + 5 = p := by dsimp [i, j]; omega
  rw [← he]
  suffices hh : ∀ j : Fin 22, test (6 * (64 * j.val + i.val) + 5) = true from hh j
  intro j
  fin_cases j
  · exact block0 i
  · exact block1 i
  · exact block2 i
  · exact block3 i
  · exact block4 i
  · exact block5 i
  · exact block6 i
  · exact block7 i
  · exact block8 i
  · exact block9 i
  · exact block10 i
  · exact block11 i
  · exact block12 i
  · exact block13 i
  · exact block14 i
  · exact block15 i
  · exact block16 i
  · exact block17 i
  · exact block18 i
  · exact block19 i
  · exact block20 i
  · exact block21 i

private theorem large {p n : ℕ} (h : Good p n) (hn : 13 < n) (hp : 42 ≤ p) :
    8193 ≤ p := by
  by_contra! hs
  have po : ¬ 2 ∣ p := fun hd =>
    noSmallFactor (k := 1) (q := 2) h le_rfl (by omega) (by decide) (by omega)
      (by simpa using hd)
  have p3 : ¬ 3 ∣ p := fun hd =>
    noSmallFactor (k := 1) (q := 3) h le_rfl (by omega) (by decide) (by omega)
      (by simpa using hd)
  have p4 : ¬ 3 ∣ 2+p := fun hd =>
    noSmallFactor (k := 2) (q := 3) h (by decide) (by omega) (by decide) (by omega)
      hd
  have hc : test p = true := by
    apply covered p (by omega)
    let t := p / 6
    have hcases : p = 6*t ∨ p = 6*t+1 ∨ p = 6*t+2 ∨
        p = 6*t+3 ∨ p = 6*t+4 ∨ p = 6*t+5 := by
      dsimp [t]
      omega
    rcases hcases with h0|h1|h2|h3|h4|h5
    · exact (po ⟨3*t, by omega⟩).elim
    · exact (p4 ⟨2*t+1, by omega⟩).elim
    · exact (po ⟨3*t+1, by omega⟩).elim
    · exact (p3 ⟨2*t+1, by omega⟩).elim
    · exact (po ⟨3*t+2, by omega⟩).elim
    · exact h5
  obtain ⟨⟨k,q⟩, hx, ht⟩ := List.any_eq_true.mp hc
  obtain ⟨hk, hk', hq, hq'⟩ := pairLimits _ hx
  change 1 ≤ k at hk
  change k ≤ 13 at hk'
  change 1 < q at hq
  change q ≤ 41 at hq'
  exact noSmallFactor h hk (by omega) hq (by omega)
    (Nat.dvd_of_mod_eq_zero (eq_of_beq ht))


private theorem primeDiscr {p n d : ℕ} (h : Good p n) (hp : 8193 ≤ p)
    (hpn : p ≤ n^2) (hd : d + 1 = 4*p) : Nat.Prime d := by
  by_contra hc
  let q := d.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hdq : q ∣ d := Nat.minFac_dvd d
  have hs : q^2 ≤ d := Nat.minFac_sq_le_self (by omega) hc
  have hq_odd : Odd q := by
    rcases hq.eq_two_or_odd with he | ho
    · rw [he] at hdq
      omega
    · exact Nat.odd_iff.mpr ho
  obtain ⟨r, hr⟩ := hq_odd
  have hqn : r + 1 ≤ n := by
    by_contra! hge
    nlinarith
  have hqp : q < p := by
    by_contra! hge
    nlinarith
  have eq : 4 * ((r+1)^2 - (r+1) + p) = q^2 + d := by
    have ha : (r+1)^2 - (r+1) = r*r+r := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [ha,hr]
    nlinarith
  have hv : q ∣ 4 * ((r+1)^2 - (r+1) + p) :=
    eq.symm ▸ dvd_add (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)) hdq
  have h4 : ¬ q ∣ 4 := by
    rw [show (4:ℕ) = 2 * 2 by rfl]
    intro ha
    have hb : q ∣ 2 := (hq.dvd_mul.mp ha).elim id id
    have := Nat.le_of_dvd (by decide : 0 < 2) hb
    omega
  exact noSmallFactor h (by omega) hqn hq2 hqp ((hq.dvd_mul.mp hv).resolve_left h4)


-- An integral reduced form of discriminant 1 - 4p gives a tested product.
private lemma principalAux {p n a b c : ℕ} (h : Good p n) (hpn : p ≤ n^2)
    (ha : 0 < a) (hb : b ≤ a) (hac : a ≤ c)
    (he : b^2 + 4*p = 4*a*c + 1) : a = 1 ∧ b = 1 ∧ c = p := by
  have hodd : Odd b := by
    rcases Nat.even_or_odd b with heven|ho
    · obtain ⟨s, hs⟩ := heven
      have hx : (s+s)^2 = 4*(s*s) := by ring
      rw [hs,hx,mul_assoc (4:ℕ) a c] at he
      omega
    · exact ho
  obtain ⟨r,hr⟩ := hodd
  have hb2 : b^2 ≤ a^2 := by gcongr
  have hac2 : a*a ≤ a*c := by gcongr
  have hrn : r+1 ≤ n := by
    by_contra! hh
    have hai : 2*n+1 ≤ a := by omega
    have : (2*n+1)^2 ≤ a^2 := by gcongr
    nlinarith
  have hsub : (r+1)^2-(r+1) = r*r+r := by
    apply Nat.sub_eq_of_eq_add
    ring
  have hf := h (r+1) (by omega) hrn
  have hprod : (r+1)^2-(r+1)+p = a*c := by
    rw [hsub]
    rw [hr] at he
    nlinarith
  rw [hprod] at hf
  have ha1 : a = 1 := by
    rcases hf.eq_one_or_self_of_dvd a (dvd_mul_right a c) with eq|eq
    · exact eq
    · have : c = 1 := Nat.eq_of_mul_eq_mul_left ha
        (show a*c = a*1 by rw [← eq, mul_one])
      omega
  have hb1 : b = 1 := by omega
  rw [ha1,hb1] at he
  norm_num at he
  exact ⟨ha1,hb1,by omega⟩

private theorem unique {p n d : ℕ} (h : Good p n) (hpn : p ≤ n^2) (hp : 8193 ≤ p)
    (hd : d+1 = 4*p) : ∃! t, HeegnerForm.Reduced d t := by
  refine ⟨(1,1,(p:ℤ)),?_,?_⟩
  · norm_num [HeegnerForm.Reduced]
    omega
  rintro ⟨a,b,c⟩ ht
  change HeegnerForm.Reduced d (a,b,c) at ht
  simp only [HeegnerForm.Reduced] at ht
  obtain ⟨ha,hc,_,he,hba,hb,hac,_⟩ := ht
  have hh : b.natAbs ^ 2 + 4*p = 4*a.natAbs*c.natAbs + 1 := by
    zify
    simp only [sq_abs, abs_of_pos ha, abs_of_pos hc]
    linarith
  obtain ⟨a1,b1,c1⟩ := principalAux h hpn (by omega) (by omega) (by omega) hh
  have : a = 1 := by omega
  have : b = 1 := by omega
  have : c = p := by omega
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))


theorem finish (n : ℕ) (hn : 13 < n) :
    ((Finset.Icc 1 n).filter fun k =>
      (k ^ 2 - k + Nat.nth Nat.Prime (n - 1)).Prime).card < n := by
  let p := Nat.nth Nat.Prime (n - 1)
  have hsub : ((Finset.Icc 1 n).filter fun k =>
      (k ^ 2 - k + p).Prime) ⊂ Finset.Icc 1 n := by
    rw [Finset.filter_ssubset]
    by_contra hnex
    have h : Good p n := fun k hk hkn =>
      Classical.byContradiction fun hbad => hnex ⟨k,Finset.mem_Icc.mpr ⟨hk,hkn⟩,hbad⟩
    obtain ⟨hp0,hpn⟩ := primeBounds n hn
    have hp : 8193 ≤ p := large h hn hp0
    have hprime : p.Prime := Nat.prime_nth_prime _
    let d := 4*p-1
    have hd : d+1 = 4*p := by dsimp [d]; omega
    have h8 : Nat.mod d 8 = 3 := by
      have hodd : Odd p := hprime.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hodd
      have ht8 : d = 3 + 8*t := by omega
      rw [ht8]
      exact Nat.add_mul_mod_self_left 3 8 t
    exact ELEM.impossible (HeegnerForm.analytic_setting (by omega : 32768 ≤ d)
      (primeDiscr h hp hpn hd).squarefree h8 (unique h hpn hp hd))
  have res := Finset.card_lt_card hsub
  rw [Nat.card_Icc] at res
  simpa [p] using res

end A117531

theorem Conjectures.Oeis.A117531Problem : (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      let pn : ℕ := Nat.nth Nat.Prime (n - 1)
      Finset.card ((Finset.Icc 1 n).filter fun k => (k ^ 2 - k + pn).Prime)
    ∀ (n : ℕ) (h : n > 13), a n < n) := by
  intro a n hn
  exact A117531.finish n hn
