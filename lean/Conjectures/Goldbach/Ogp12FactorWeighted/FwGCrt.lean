import Conjectures.Goldbach.Ogp12FactorWeighted.FwGPrime

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

lemma red_iff {q : ℕ} {w z : Pt} :
    red q w = red q z ↔ w.1 ≡ z.1 [ZMOD (q : ℤ)] ∧ w.2 ≡ z.2 [ZMOD (q : ℤ)] := by
  simp only [red, Prod.mk.injEq,ZMod.intCast_eq_intCast_iff]

lemma red_card {a b : ℕ} (hab : a.Coprime b) (S : Finset Pt) :
    (S.image (red (a*b))).card ≤ (S.image (red a)).card * (S.image (red b)).card := by
  let f := fun w : Pt => (red a w, red b w)
  have hab' : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs := by simpa
  have he : ∀ x ∈ S.image (red (a*b)), ∃ z ∈ S, red (a*b) z = x := by
    intro x hx
    exact mem_image.mp hx
  choose! v hv hve using he
  rw [← card_product]
  apply card_le_card_of_injOn (f ∘ v)
  · intro x hx
    exact mem_product.mpr ⟨mem_image_of_mem _ (hv x hx),mem_image_of_mem _ (hv x hx)⟩
  · intro x hx y hy heq
    have hk : red (a*b) (v x) = red (a*b) (v y) := by
      obtain ⟨ha,hb⟩ := Prod.mk.inj (show f (v x) = f (v y) from heq)
      rw [red_iff] at ha hb ⊢
      rw [Nat.cast_mul]
      exact ⟨(Int.modEq_and_modEq_iff_modEq_mul hab').mp ⟨ha.1,hb.1⟩,
        (Int.modEq_and_modEq_iff_modEq_mul hab').mp ⟨ha.2,hb.2⟩⟩
    exact (hve x hx).symm.trans (hk.trans (hve y hy))

lemma g_pos {q : ℕ} (hq : 0 < q) (u : Pt) : 0 < g q u := Nat.gcd_pos_of_pos_right _ hq

lemma prime_bound {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p) (u : Pt) (b : ℤ)
    (S : Finset Pt) (h : ∀ z ∈ S, norm z ≡ a [ZMOD (p : ℤ)] ∧
      2 * dot u z ≡ b [ZMOD (p : ℤ)]) :
    (S.image (red p)).card ≤ p.divisors.card ^ 2 * g p u := by
  have : Fact p.Prime := ⟨hp⟩
  have hg := g_pos hp.pos u
  have hdiv : p.divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 1)
  rw [hdiv]
  rcases eq_or_lt_of_le hp.two_le with he | hp'
  · refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod,ZMod.card]
    subst p
    omega
  have hs : (a : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff a p).not.mpr
    ((Nat.Prime.coprime_iff_not_dvd hp).mp ha.symm)
  have hh : ∀ z ∈ S.image (red p), z.1 ^ 2 + z.2 ^ 2 = (a : ZMod p) ∧
      (u.1 : ZMod p) * z.1 + (u.2 : ZMod p) * z.2 = (b : ZMod p) / 2 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂⟩ := h w hw
    have hne : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast ((ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp'))
    constructor
    · simpa [red,norm] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr h₁
    · rw [eq_div_iff hne,mul_comm]
      simpa [red,dot] using (ZMod.intCast_eq_intCast_iff _ _ p).mpr h₂
  by_cases hne : (u.1 : ZMod p) ≠ 0 ∨ (u.2 : ZMod p) ≠ 0
  · exact (prime_line hp' _ hs _ _ _ hne _ hh).trans (by omega)
  push Not at hne
  have hd {z : ℤ} (hz : (z : ZMod p) = 0) : p ∣ z.natAbs := by
    have h' := (ZMod.intCast_eq_intCast_iff 0 z p).mp (by simpa using hz.symm)
    rw [Int.modEq_iff_dvd,sub_zero] at h'
    simpa using Int.natAbs_dvd_natAbs.mpr h'
  have hhg : g p u = p := Nat.gcd_eq_right (Nat.dvd_gcd (hd hne.1) (hd hne.2))
  exact (prime_circle hp' _ hs _ (fun z hz => (hh z hz).1)).trans (by rw [hhg]; omega)

theorem red_bound {q a : ℕ} (hq : 0 < q) (hs : Squarefree q) (ha : a.Coprime q)
    (u : Pt) (b : ℤ) (S : Finset Pt) (h : ∀ z ∈ S, norm z ≡ a [ZMOD (q : ℤ)] ∧
      2 * dot u z ≡ b [ZMOD (q : ℤ)]) :
    (S.image (red q)).card ≤ q.divisors.card ^ 2 * g q u := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    refine (card_le_univ _).trans ?_
    simp [g]
  | prime_pow p e hp he =>
    obtain rfl := ((Nat.squarefree_pow_iff hp.ne_one he.ne').mp hs).2
    rw [pow_one] at ha h ⊢
    exact prime_bound hp ha u b S h
  | coprime m n hm hn hmn ih₁ ih₂ =>
    have hd {k : ℕ} (hk : k ∣ m*n) : ∀ z ∈ S, norm z ≡ a [ZMOD (k : ℤ)] ∧
        2 * dot u z ≡ b [ZMOD (k : ℤ)] := by
      intro z hz
      have hk' : (k : ℤ) ∣ (↑(m*n) : ℤ) := by exact_mod_cast hk
      exact ⟨(h z hz).1.of_dvd hk',(h z hz).2.of_dvd hk'⟩
    obtain ⟨ha₁,ha₂⟩ := Nat.coprime_mul_iff_right.mp ha
    refine (red_card hmn S).trans ((Nat.mul_le_mul
      (ih₁ (by omega) hs.of_mul_left ha₁ (hd (dvd_mul_right _ _)))
      (ih₂ (by omega) hs.of_mul_right ha₂ (hd (dvd_mul_left _ _)))).trans_eq ?_)
    rw [hmn.card_divisors_mul,mul_pow,g,g,g,Nat.Coprime.gcd_mul _ hmn]
    ring

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
