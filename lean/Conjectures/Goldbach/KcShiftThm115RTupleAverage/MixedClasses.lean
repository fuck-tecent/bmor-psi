import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Brun

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

private theorem pin_residue {m d c : ℕ} {S : Finset ℕ} (hm : m ≠ 0) (hd : d ≠ 0)
    (hcop : m.Coprime d) (hc : c < m) (hcm : c.Coprime m)
    (hS : ∀ s ∈ S, s < d ∧ s.Coprime d) :
    ∃ T : Finset ℕ, T.card = S.card ∧ (∀ t ∈ T, t < m * d ∧ t.Coprime (m * d)) ∧
      ∀ q : ℕ, q % (m * d) ∈ T ↔ q % m = c ∧ q % d ∈ S := by
  classical
  let f (s : ℕ) := (Nat.chineseRemainder hcop c s).val
  have flt (s : ℕ) : f s < m * d := Nat.chineseRemainder_lt_mul hcop _ _ hm hd
  have hf (s : ℕ) : f s ≡ c [MOD m] ∧ f s ≡ s [MOD d] := (Nat.chineseRemainder hcop c s).property
  have cop_of_congr {n x y : ℕ} (h : x ≡ y [MOD n]) (hy : y.Coprime n) : x.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime] at hy ⊢
    rwa [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  refine ⟨S.image f, card_image_iff.mpr ?_, ?_, ?_⟩
  · intro s hs t ht heq
    have h1 := (hf s).2
    rw [heq] at h1
    exact (h1.symm.trans (hf t).2).eq_of_lt_of_lt (hS s hs).1 (hS t ht).1
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    exact ⟨flt s, Nat.coprime_mul_iff_right.mpr
      ⟨cop_of_congr (hf s).1 hcm, cop_of_congr (hf s).2 (hS s hs).2⟩⟩
  · intro q
    constructor
    · intro hq
      obtain ⟨s, hs, he⟩ := mem_image.mp hq
      have hmod : q ≡ f s [MOD m * d] := he.symm.trans (Nat.mod_eq_of_lt (flt s)).symm
      have h₁ := (hmod.of_dvd (dvd_mul_right m d)).trans (hf s).1
      have h₂ := (hmod.of_dvd (dvd_mul_left d m)).trans (hf s).2
      have hqs : q % d = s := Eq.trans h₂ (Nat.mod_eq_of_lt (hS s hs).1)
      exact ⟨Eq.trans h₁ (Nat.mod_eq_of_lt hc), hqs.symm ▸ hs⟩
    · rintro ⟨h₁, h₂⟩
      refine mem_image.mpr ⟨q % d, h₂, ?_⟩
      have hqm : q ≡ c [MOD m] := h₁.trans (Nat.mod_eq_of_lt hc).symm
      have hh := Nat.chineseRemainder_modEq_unique hcop hqm (Nat.mod_modEq q d).symm
      exact (Nat.mod_eq_of_lt (flt (q % d))).symm.trans hh.symm

/-- Equation (10.6) with two rough divisor moduli. Each local root class at e
lifts to one reduced class at the combined modulus, with its two linear
divisibility conditions imposed at the original cofactor. -/
theorem mixed_classes {a b h k e : ℕ} (N : ℤ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (he : Squarefree e) (hhke : h.Coprime (k * e)) (hke : k.Coprime e)
    (hah : a.Coprime h) (hbk : b.Coprime k) (hNh : N.gcd h = 1) (hNk : N.gcd k = 1) :
    ∃ S : Finset ℕ, S.card = ∏ p ∈ e.primeFactors, (roots N ![a, b] p).card ∧
    (∀ s ∈ S, s < h * (k * e) ∧ s.Coprime (h * (k * e))) ∧
    ∀ q : ℕ, q % (h * (k * e)) ∈ S ↔
      (h : ℤ) ∣ (a : ℤ) * q + N ∧ (k : ℤ) ∣ (b : ℤ) * q + N ∧
      q.Coprime e ∧ (e : ℤ) ∣ ((a : ℤ) * q + N) * ((b : ℤ) * q + N) := by
  obtain ⟨c, hc, hch, hq₁⟩ := residue_of_dvd a h N hh hah hNh
  obtain ⟨v, hv, hvk, hq₂⟩ := residue_of_dvd b k N hk hbk hNk
  have hS (s : ℕ) (hs : s ∈ roots N ![a,b] e) : s < e ∧ s.Coprime e := by
    simp only [roots, mem_filter, mem_range] at hs
    exact ⟨hs.1, hs.2.1⟩
  obtain ⟨T, hTcard, hT, hTmem⟩ := pin_residue (by omega : k ≠ 0) he.ne_zero hke hv hvk hS
  obtain ⟨S, hCard, hS', hMem⟩ := pin_residue (by omega : h ≠ 0)
    (Nat.mul_ne_zero (by omega) he.ne_zero) hhke hc hch hT
  refine ⟨S, hCard.trans (hTcard.trans (card_roots_squarefree N ![a,b] he)), hS', ?_⟩
  intro q
  change ∀ q : ℕ, (h : ℤ) ∣ (a : ℤ) * q + N ↔ q % h = c at hq₁
  change ∀ q : ℕ, (k : ℤ) ∣ (b : ℤ) * q + N ↔ q % k = v at hq₂
  rw [hMem, hTmem, ← hq₁ q, ← hq₂ q, mem_roots_mod (Nat.pos_of_ne_zero he.ne_zero), ← Int.ofNat_dvd_left]
  simp [Fin.prod_univ_two]

/-- The weighted prime progression estimate at the combined modulus of Section
10.4, with all three divisibility tests on the same prime cofactor. -/
theorem mixed_progressions {a b h k e : ℕ} (N : ℤ) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (he : Squarefree e) (hhke : h.Coprime (k * e)) (hke : k.Coprime e)
    (hah : a.Coprime h) (hbk : b.Coprime k) (hNh : N.gcd h = 1) (hNk : N.gcd k = 1)
    {lo hi : ℕ} (hlh : lo ≤ hi) {Y B : ℝ} (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y) (hB : 0 ≤ B)
    (w : ℕ → ℝ) (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n)
    (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1)) :
    let m := h * (k * e)
    let nr : ℝ := ↑(∏ p ∈ e.primeFactors, (roots N ![a,b] p).card)
    |(∑ q ∈ Ioc lo hi, if q.Prime ∧ (h : ℤ) ∣ (a : ℤ) * q + N ∧ (k : ℤ) ∣ (b : ℤ) * q + N ∧
        q.Coprime e ∧ (e : ℤ) ∣ ((a : ℤ) * q + N) * ((b : ℤ) * q + N) then w q else 0) -
      nr / m.totient * ∑ q ∈ Ioc lo hi, (if q.Prime then w q else 0)| ≤
      nr * (4 * B * (ChenCore.maxPrimeAPError Y m + ChenCore.maxPrimeAPError Y 1 / m.totient)) := by
  obtain ⟨S, hcard, hS, hmem⟩ := mixed_classes N hh hk he hhke hke hah hbk hNh hNk
  have hepos := Nat.pos_of_ne_zero he.ne_zero
  have hm : 1 ≤ h * (k * e) := Nat.mul_pos hh (Nat.mul_pos hk hepos)
  simpa only [hcard, hmem] using weighted_reduced_progressions S hm hS hlh hY hhi hB w hw0 hwB hmono

end KcShiftTuple
