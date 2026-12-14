import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDefs

/-! Coordinates for the two integral unipotent translations of a matrix.
The same congruence describes the identity cusp (r = 1) and the Fricke cusp. -/
noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom
abbrev Triple (r : ℕ) := {t : ℤ × ℤ × ℤ // t.2.1 ≠ 0 ∧ t.2.1 ∣ (r:ℤ) * t.1 * t.2.2 - 1}
abbrev CuspC (r : ℕ) := {c : ℤ // c ≠ 0 ∧ r.Coprime c.natAbs}
abbrev TripleIndex (r : ℕ) := Σ c : CuspC r, ↥(units c.val.natAbs) × ℤ × ℤ

private theorem repr_spec {d r : ℕ} {c : ℤ}
    (h : (d*r).Coprime c.natAbs) :
    c ∣ (r:ℤ) * (d*r).gcdA c.natAbs * d - 1 := by
  have he := Nat.gcd_eq_gcd_ab (d*r) c.natAbs
  rw [h.gcd_eq_one] at he
  rw [Nat.cast_one, Nat.cast_mul] at he
  apply Int.natAbs_dvd.mp
  refine ⟨-(d*r).gcdB c.natAbs, ?_⟩
  linear_combination -he

private def tripleMap (r : ℕ) (x : TripleIndex r) : Triple r :=
  let c := x.1
  let d := x.2.1
  let i := x.2.2.1
  let j := x.2.2.2
  ⟨((d.val*r).gcdA c.val.natAbs + c.val * i, c.val, (d.val:ℤ) + c.val * j), c.property.1, by
    have hd := (mem_filter.mp d.property).2
    obtain ⟨k, hk⟩ := repr_spec (c := c.val) (hd.mul_left c.property.2)
    refine ⟨k + r * i * (d.val + c.val*j) + r * (d.val*r).gcdA c.val.natAbs * j, ?_⟩
    dsimp only
    linear_combination hk⟩

private theorem repr_emod {c : ℤ} {d : ℕ} (hd : d ∈ units c.natAbs) (j : ℤ) :
    ((d:ℤ) + c * j) % c = d := by
  rw [Int.add_mul_emod_self_left]
  have h := mem_range.mp (mem_filter.mp hd).1
  have hc : ((d:ℤ) % c) % c = (d:ℤ) % c := Int.emod_emod _ _
  have hl : (d:ℤ) < c.natAbs := by exact_mod_cast h
  have h0 : 0 ≤ (d:ℤ) % c := Int.emod_nonneg _ (Int.natAbs_pos.mp (Nat.zero_le _ |>.trans_lt h))
  have h1 := Int.emod_lt (d:ℤ) (Int.natAbs_pos.mp (Nat.zero_le _ |>.trans_lt h))
  change ((d:ℤ) % c) ≡ (d:ℤ) [ZMOD c] at hc
  have hm := Int.modEq_natAbs.mpr hc
  unfold Int.ModEq at hm
  rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt (Int.natCast_nonneg d) hl] at hm

private theorem tripleMap_injective (r : ℕ) : Function.Injective (tripleMap r) := by
  rintro ⟨c, d, i, j⟩ ⟨c', d', i', j'⟩ he
  have h := congrArg Subtype.val he
  simp only [tripleMap, Prod.mk.injEq] at h
  obtain ⟨hi, hc, hj⟩ := h
  have hce : c = c' := Subtype.ext hc
  subst c'
  have hd := congrArg (fun x => x % c.val) hj
  rw [repr_emod d.property, repr_emod d'.property] at hd
  have hde : d = d' := Subtype.ext (Int.ofNat_inj.mp hd)
  subst d'
  have hi' := mul_left_cancel₀ c.property.1 (add_left_cancel hi)
  have hj' := mul_left_cancel₀ c.property.1 (add_left_cancel hj)
  rw [hi', hj']

private theorem tripleMap_surjective (r : ℕ) : Function.Surjective (tripleMap r) := by
  rintro ⟨⟨a,c,b⟩,hc,hb⟩
  dsimp only at hc hb
  obtain ⟨k, hk⟩ := hb
  let d := (b % c).toNat
  let j := b / c
  have hd : (d:ℤ) = b % c := Int.toNat_of_nonneg (Int.emod_nonneg _ hc)
  have hd' : d < c.natAbs := by
    have hlt := Int.emod_lt b hc
    rw [← hd] at hlt
    exact_mod_cast hlt
  have he : (d:ℤ) + c*j = b := by rw [hd]; exact Int.emod_add_mul_ediv b c
  have hz : (r:ℤ)*a*d - 1 = c*(k - r*a*j) := by
    linear_combination hk + r*a*he
  have hcp : IsCoprime ((d:ℤ)*r) c := by
    refine ⟨a, -(k-r*a*j), ?_⟩
    linear_combination hz
  have hcp' : (d*r).Coprime c.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_mul] at hcp
    exact hcp
  obtain ⟨hdc,hrc⟩ := Nat.coprime_mul_iff_left.mp hcp'
  obtain ⟨w,hw⟩ := repr_spec (c := c) hcp'
  let g := (d*r).gcdA c.natAbs
  let i := (k-r*a*j)*g - w*a
  have ha : g + c * i = a := by
    unfold i g
    linear_combination -((d*r).gcdA c.natAbs)*hz + a*hw
  have hm : d ∈ units c.natAbs := mem_filter.mpr ⟨mem_range.mpr hd',hdc⟩
  refine ⟨⟨⟨c,hc,hrc⟩,⟨d,hm⟩,i,j⟩, Subtype.ext ?_⟩
  exact Prod.ext ha (Prod.ext rfl he)

def tripleEquiv (r : ℕ) : TripleIndex r ≃ Triple r :=
  Equiv.ofBijective (tripleMap r) ⟨tripleMap_injective r, tripleMap_surjective r⟩

theorem tripleEquiv_apply (r : ℕ) (c : CuspC r) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    (tripleEquiv r ⟨c,d,i,j⟩).val =
      ((d.val*r).gcdA c.val.natAbs + c.val * i, c.val, (d.val:ℤ) + c.val * j) := rfl

end Dwork.Tau.Mean.Geom
