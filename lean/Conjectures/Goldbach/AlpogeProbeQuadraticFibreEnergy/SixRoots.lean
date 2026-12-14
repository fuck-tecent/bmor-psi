import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.SixDefs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.SixOrder

noncomputable section
namespace ProbeSieve
open Finset

private def signedVals {p : ℕ} (x : ZMod p) : Finset ℕ := {x.val, (-x).val}

private lemma signed_card {p : ℕ} [Fact p.Prime] {x w : ZMod p}
    (h2 : (2 : ZMod p) ≠ 0) (hx : x * w ≠ 0) : (signedVals x).card = 2 := by
  have hx' : x ≠ 0 := fun e => hx (by rw [e, zero_mul])
  have hn : x ≠ -x := by
    intro e
    exact (mul_ne_zero h2 hx') (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e)
  exact card_pair ((ZMod.val_injective p).ne hn)

private lemma signed_disjoint {p : ℕ} [Fact p.Prime] {x y w : ZMod p}
    (hd : y * w - x * w ≠ 0) (hs : y * w + x * w ≠ 0) :
    Disjoint (signedVals x) (signedVals y) := by
  rw [disjoint_left]
  intro z hz hz'
  simp only [signedVals, mem_insert, mem_singleton] at hz hz'
  rcases hz with rfl|rfl <;> rcases hz' with e|e <;> replace e := ZMod.val_injective p e
  · exact hd (by rw [e, sub_self])
  · exact hs (by rw [e, neg_mul, add_neg_cancel])
  · exact hs (by rw [← e, neg_mul, neg_add_cancel])
  · exact hd (by rw [neg_inj.mp e, sub_self])

private lemma signed_subset {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    signedVals x ⊆ range p := by
  intro n hn
  simp only [signedVals, mem_insert, mem_singleton] at hn
  rcases hn with rfl|rfl <;> exact mem_range.mpr (ZMod.val_lt _)

private lemma separate {p u v i j k : ℕ} [Fact p.Prime]
    (hij : i*v < j*v) (hjk : j*v < k*u)
    (hD : ¬ p ∣ badProduct u v (i*v) (j*v) (k*u)) :
    let F := rootPair p i u ∪ rootPair p j u ∪ rootPair p k v
    F ⊆ range p ∧ F.card = 6 := by
  have nz : (badProduct u v (i*v) (j*v) (k*u) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp hD
  unfold badProduct at nz
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hij.le,
    Nat.cast_sub hjk.le, Nat.cast_sub (hij.trans hjk).le, Nat.cast_add, mul_ne_zero_iff] at nz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,hu⟩,hv⟩,hi⟩,hj⟩,hk⟩,hji⟩,hki⟩,hkj⟩,hji'⟩,hki'⟩,hkj'⟩ := nz
  have hp : p ≠ 2 := by
    intro e
    apply h2
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff]
    exact e ▸ dvd_refl _
  have hu' : ¬p ∣ u := mt (ZMod.natCast_eq_zero_iff _ _).mpr hu
  have hv' : ¬p ∣ v := mt (ZMod.natCast_eq_zero_iff _ _).mpr hv
  let x := (i : ZMod p) * (u : ZMod p)⁻¹
  let y := (j : ZMod p) * (u : ZMod p)⁻¹
  let z := (k : ZMod p) * (v : ZMod p)⁻¹
  let w := (u : ZMod p) * v
  have hx : x * w = (i : ZMod p) * v := by
    unfold x w
    rw [mul_assoc, ← mul_assoc _ (u : ZMod p), inv_mul_cancel₀ hu, one_mul]
  have hy : y * w = (j : ZMod p) * v := by
    unfold y w
    rw [mul_assoc, ← mul_assoc _ (u : ZMod p), inv_mul_cancel₀ hu, one_mul]
  have hz : z * w = (k : ZMod p) * u := by
    unfold z w
    rw [mul_comm (u : ZMod p), mul_assoc, ← mul_assoc _ (v : ZMod p), inv_mul_cancel₀ hv, one_mul]
  have hxy : Disjoint (signedVals x) (signedVals y) :=
    signed_disjoint (w := w) (by rw [hx,hy]; exact hji) (by rw [hx,hy]; exact hji')
  have hxz : Disjoint (signedVals x) (signedVals z) :=
    signed_disjoint (w := w) (by rw [hx,hz]; exact hki) (by rw [hx,hz]; exact hki')
  have hyz : Disjoint (signedVals y) (signedVals z) :=
    signed_disjoint (w := w) (by rw [hy,hz]; exact hkj) (by rw [hy,hz]; exact hkj')
  simp only [rootPair, hp, hu', hv', or_self, ite_false]
  let F := signedVals x ∪ signedVals y ∪ signedVals z
  change F ⊆ range p ∧ F.card = 6
  refine ⟨union_subset (union_subset (signed_subset _) (signed_subset _)) (signed_subset _), ?_⟩
  unfold F
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hxz,hyz⟩), card_union_of_disjoint hxy,
    signed_card h2 (w := w) (x := x) (by rw [hx]; exact mul_ne_zero_iff.mpr hi),
    signed_card h2 (w := w) (x := y) (by rw [hy]; exact mul_ne_zero_iff.mpr hj),
    signed_card h2 (w := w) (x := z) (by rw [hz]; exact mul_ne_zero_iff.mpr hk)]

theorem six_valid {N u v h : ℕ} (hn : 10 ≤ N) (hb : ValidBase N u v h) :
    ∃ D : ℕ, 0 < D ∧ D ≤ N^100 ∧ Valid (ps N D) (six N u v h) 6 := by
  obtain ⟨hij,hjk,hD,hD'⟩ := bad_bounds hn hb
  refine ⟨_,hD,hD',?_⟩
  intro p hp
  obtain ⟨hp,_,hne⟩ := mem_filter.mp hp
  let : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
  exact separate hij hjk hne

end ProbeSieve
