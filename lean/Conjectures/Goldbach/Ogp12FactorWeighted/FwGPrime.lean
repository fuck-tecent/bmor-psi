import Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace Difference
open Finset
noncomputable section

abbrev Pt := ℤ × ℤ

def red (q : ℕ) (z : Pt) : ZMod q × ZMod q := (z.1,z.2)

def norm (z : Pt) := z.1 ^ 2 + z.2 ^ 2

def dot (u z : Pt) := u.1 * z.1 + u.2 * z.2

def g (q : ℕ) (u : Pt) := Nat.gcd (u.1.gcd u.2) q

lemma prime_line {p : ℕ} [Fact p.Prime] (hp : 2 < p) (s : ZMod p) (hs : s ≠ 0)
    (u v b : ZMod p) (hu : u ≠ 0 ∨ v ≠ 0) (S : Finset (ZMod p × ZMod p))
    (h : ∀ z ∈ S, z.1^2 + z.2^2 = s ∧ u * z.1 + v * z.2 = b) : S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  have hdir : v ≠ 0 ∨ -u ≠ 0 := by simpa [or_comm] using hu
  have hcard := (Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp.2.2.2.2.1
    p s x.1 x.2 v (-u) hp hs hdir).2
  let f := fun t : ZMod p => (x.1 + t*v,x.2 + t*(-u))
  refine le_trans ?_ hcard
  refine le_trans (card_le_card (t :=
    (univ.filter fun n : ZMod p => (x.1+n*v)^2 + (x.2+n*(-u))^2 = s).image f) ?_) card_image_le
  intro z hz
  obtain ⟨hs',hl⟩ := h z hz
  have hl' := (h x hx).2
  have hex : ∃ t : ZMod p, f t = z := by
    rcases hu with hu | hv
    · refine ⟨(x.2-z.2)/u, Prod.ext ?_ ?_⟩ <;> dsimp [f] <;> field_simp
      · linear_combination hl' - hl
      · ring
    · refine ⟨(z.1-x.1)/v, Prod.ext ?_ ?_⟩ <;> dsimp [f] <;> field_simp
      · ring
      · linear_combination hl' - hl
  obtain ⟨t,rfl⟩ := hex
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hs'⟩,rfl⟩

lemma prime_circle {p : ℕ} [Fact p.Prime] (hp : 2 < p) (s : ZMod p) (hs : s ≠ 0)
    (S : Finset (ZMod p × ZMod p)) (h : ∀ z ∈ S, z.1^2 + z.2^2 = s) : S.card ≤ 2*p := by
  have hcard : (S.image Prod.fst).card ≤ p := by
    simpa only [ZMod.card] using card_le_univ (S.image Prod.fst)
  refine (card_le_mul_card_image (f := Prod.fst) S 2 ?_).trans (Nat.mul_le_mul_left _ hcard)
  intro a _
  refine prime_line hp s hs 1 0 a (Or.inl one_ne_zero) _ ?_
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact ⟨h z hz,by simpa using he⟩

end
end Difference
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
