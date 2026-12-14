import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Multiplicity
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.QuadEq

open Finset

namespace ProbeSieve

private lemma zero_inj {N x y z : ℕ}
    (h : (edges N x y).1 * (edges N x y).2 = 0)
    (h' : (edges N x z).1 * (edges N x z).2 = 0)
    (hs : x = y ↔ x = z) : y = z := by
  rw [Nat.mul_eq_zero] at h h'
  simp only [edges] at h h'
  omega

private lemma matched {A B C D : ℕ} (he : A * B = C * D)
    (h : A * B ≠ 0) (hr : ¬ Regular ((A,B),(C,D))) :
    (C,D) = if A = C then (A,B) else (B,A) := by
  have ha : 0 < A := Nat.pos_of_ne_zero fun e => h (by rw [e, zero_mul])
  have hb : 0 < B := Nat.pos_of_ne_zero fun e => h (by rw [e, mul_zero])
  split
  · next e =>
      subst C
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha he.symm)
  · next e =>
      have ed : A = D := by_contra fun h' => hr ⟨ha,hb,e,h'⟩
      subst D
      rw [mul_comm C] at he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left ha he.symm) rfl

private def key (N : ℕ) (t : Quad) : (ℕ × ℕ) × Bool × Bool × Bool × Bool :=
  if (frame N t).1.1 * (frame N t).1.2 = 0 then
    (t.1, true, false, decide (t.1.1 = t.2.1), decide (t.1.2 = t.2.2))
  else
    ((t.1.1, t.2.1), false, decide ((frame N t).1.1 = (frame N t).2.1),
      edgeSigns N t.1.2 t.2.2)

private lemma key_inj {N : ℕ} : Set.InjOn (key N) ↑(quad N \ off N) := by
  classical
  rintro ⟨⟨a,b⟩,c,d⟩ ht ⟨⟨a',b'⟩,c',d'⟩ ht' he
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
  obtain ⟨ht',hn'⟩ := mem_sdiff.mp ht'
  have eq := quad_eq ht
  have eq' := quad_eq ht'
  have hr : ¬ Regular (frame N ((a,b),(c,d))) :=
    fun h => hn (mem_filter.mpr ⟨ht,h⟩)
  have hr' : ¬ Regular (frame N ((a',b'),(c',d'))) :=
    fun h => hn' (mem_filter.mpr ⟨ht',h⟩)
  simp only [key, frame] at he eq eq' hr hr'
  by_cases h : (edges N a c).1 * (edges N a c).2 = 0 <;>
    by_cases h' : (edges N a' c').1 * (edges N a' c').2 = 0 <;>
      simp [h, h'] at he
  · obtain ⟨⟨rfl,rfl⟩,hc,hd⟩ := he
    exact Prod.ext rfl (Prod.ext (zero_inj h h' hc)
      (zero_inj (eq.symm.trans h) (eq'.symm.trans h') hd))
  · obtain ⟨⟨rfl,rfl⟩,hc,hs⟩ := he
    erw [decide_eq_decide] at hc
    have e : edges N b d = edges N b' d' := by
      refine (matched eq h hr).trans (Eq.trans ?_ (matched eq' h' hr').symm)
      simp only [hc]
    obtain ⟨rfl,rfl⟩ := edges_inj e hs
    rfl

theorem diagonal (N : ℕ) : (quad N).card ≤ (off N).card + 64 * (pairs N).card^2 := by
  let B := (univ : Finset (Bool × Bool × Bool × Bool))
  have hb : B.card = 16 := by decide
  have h : (quad N \ off N).card ≤ ((pairs N ×ˢ pairs N) ×ˢ B).card := by
    apply card_le_card_of_injOn (key N) _ key_inj
    intro t ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp (mem_sdiff.mp ht).1).1
    unfold key
    split
    · exact mem_product.mpr ⟨h₁, mem_univ _⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨(mem_product.mp h₁).1,
        (mem_product.mp h₂).1⟩, mem_univ _⟩
  rw [card_product, card_product, hb] at h
  have h' := card_le_card_sdiff_add_card (s := quad N) (t := off N)
  rw [sq]
  omega

end ProbeSieve
