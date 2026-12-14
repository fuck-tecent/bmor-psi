import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEWeights
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra

/-!
The square of the shifted reciprocal sum, grouped by the product of
the two denominators and the signed numerator of their difference.
Both signs of the orbital modulus are included.
-/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Dwork.Tau.Mean.Geom

private lemma mult_phase {m d x y : ℕ} (a : ℤ) (h k : ℕ)
    (hd : d.Coprime m) (hx : x.Coprime m) (hy : y.Coprime m) :
    (a : ZMod m) * h * (d : ZMod m)⁻¹ * (x : ZMod m)⁻¹ -
      a * k * (d : ZMod m)⁻¹ * (y : ZMod m)⁻¹ =
      ((a * ((h : ℤ) * y - k * x) * (d * (x*y)).gcdA m : ℤ) : ZMod m) := by
  have hp := hd.mul_left (hx.mul_left hy)
  have hc : ((d * (x*y) : ℕ) : ZMod m) * ((d * (x*y)).gcdA m : ZMod m) = 1 := by
    rw [CharP.intCast_mul_natCast_gcdA_eq_gcd, hp, Nat.cast_one]
  apply ((ZMod.isUnit_iff_coprime _ _).mpr hp).mul_right_inj.mp
  rw [Int.cast_mul, mul_left_comm _ _ ((d * (x*y)).gcdA m : ZMod m), hc, mul_one]
  push_cast
  calc
    _ = (a : ZMod m) * h * y * (d * (d : ZMod m)⁻¹) * (x * (x : ZMod m)⁻¹) -
      a * k * x * (d * (d : ZMod m)⁻¹) * (y * (y : ZMod m)⁻¹) := by ring
    _ = _ := by
      rw [ZMod.coe_mul_inv_eq_one _ hd, ZMod.coe_mul_inv_eq_one _ hx,
        ZMod.coe_mul_inv_eq_one _ hy]
      ring

private lemma wave_pair {m d x y : ℕ} (a : ℤ) (h k : ℕ) (hm : 1 ≤ m)
    (hd : d.Coprime m) (hx : x.Coprime m) (hy : y.Coprime m) :
    wave a m d h x * conj (wave a m d k y) =
    expo (((a : ℝ) * (h * (y : ℝ) - k * x) * ((d * (x*y)).gcdA m : ℝ)) / m) := by
  have : NeZero m := ⟨by omega⟩
  simp only [wave, NeZero.ne m, ↓reduceDIte, phase]
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    mult_phase a h k hd hx hy, ZMod.stdAddChar_coe, expo]
  push_cast
  congr 1
  ring

private def atom (a : ℤ) (m d : ℕ) (α : ℕ → ℕ → ℂ) (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  α p.1 p.2 * wave a m d p.1 p.2 * expo (-(a : ℝ) * p.1 * t / p.2)

private lemma atom_pair {c : ℤ} {d : ℕ} (a : ℤ) (hc : 1 ≤ c.natAbs)
    (hd : d.Coprime c.natAbs) (α : ℕ → ℕ → ℂ) (t : ℝ) (p q : ℕ × ℕ)
    (hx : 0 < p.2) (hy : 0 < q.2) (hxc : p.2.Coprime c.natAbs) (hyc : q.2.Coprime c.natAbs) :
    atom (if 0 < c then a else -a) c.natAbs d α (if 0 < c then t else -t) p *
      conj (atom (if 0 < c then a else -a) c.natAbs d α (if 0 < c then t else -t) q) =
    α p.1 p.2 * conj (α q.1 q.2) *
      expo (-(freq a p q : ℝ) * (-((d * (p.2*q.2)).gcdA c.natAbs : ℝ) /
        (c : ℝ) + t / (↑(p.2*q.2 : ℕ) : ℝ))) := by
  let b := if 0 < c then a else -a
  let s := if 0 < c then t else -t
  let m := c.natAbs
  have hc₀ : c ≠ 0 := by omega
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc₀
  have hm : (m : ℝ) = |(c : ℝ)| := by
    unfold m
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hp : 0 < (p.2 : ℝ) := by exact_mod_cast hx
  have hq : 0 < (q.2 : ℝ) := by exact_mod_cast hy
  calc
    _ = (α p.1 p.2 * conj (α q.1 q.2)) * ((wave b m d p.1 p.2 *
        conj (wave b m d q.1 q.2)) * (expo (-(b : ℝ) * p.1 * s / p.2) *
        conj (expo (-(b : ℝ) * q.1 * s / q.2)))) := by
      simp only [atom, map_mul, b, m, s]
      ring
    _ = _ := by
      rw [wave_pair b p.1 q.1 hc hd hxc hyc, ← expo_sub, ← expo_add, hm]
      congr 2
      unfold freq b s
      by_cases h : 0 < c
      · rw [ite_eq_left h, ite_eq_left h, abs_of_pos (by exact_mod_cast h : (0:ℝ) < c)]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right h, ite_eq_right h,
          abs_of_nonpos (by exact_mod_cast le_of_not_gt h : (c:ℝ) ≤ 0)]
        push_cast
        field_simp
        ring

private def pieces (m U H : ℕ) :=
  (Icc 1 H) ×ˢ Recip.units m (U/2) U

private lemma mem_pieces {m U H : ℕ} {p : ℕ × ℕ} :
    p ∈ pieces m U H ↔ p ∈ pairs U H ∧ p.2.Coprime m := by
  simp only [pieces, pairs, mem_product, Recip.units, mem_filter, and_assoc]

private lemma in_rows {U H : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ pairs U H) (hq : q ∈ pairs U H) : p.2 * q.2 ∈ rows U := by
  obtain ⟨hp₁,hp₂⟩ := mem_Ioc.mp (mem_product.mp hp).2
  obtain ⟨hq₁,hq₂⟩ := mem_Ioc.mp (mem_product.mp hq).2
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), ?_⟩, ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul hp₂ hq₂
  · rw [sq]
    exact (Nat.mul_le_mul (show U ≤ 2 * p.2 by omega)
      (show U ≤ 2 * q.2 by omega)).trans_eq (by ring)

private lemma in_freq (a : ℤ) {U H : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ pairs U H) (hq : q ∈ pairs U H) :
    freq a p q ∈ insert 0 (ns a U H) := by
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_product.mp hq
  have h₁ : (p.1 : ℤ) * q.2 ≤ (U : ℤ) * H := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_le_mul (mem_Ioc.mp hq₂).2 (mem_Icc.mp hp₁).2
  have h₂ : (q.1 : ℤ) * p.2 ≤ (U : ℤ) * H := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_le_mul (mem_Ioc.mp hp₂).2 (mem_Icc.mp hq₁).2
  have h₃ := abs_sub_le_of_le_of_le (by positivity) h₁ (by positivity) h₂
  have hf : |freq a p q| ≤ ((a.natAbs * U * H : ℕ) : ℤ) := by
    rw [freq, abs_mul]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using h₃) (abs_nonneg _)
  by_cases he : freq a p q = 0
  · exact mem_insert.mpr (Or.inl he)
  exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨he, mem_Icc.mpr (abs_le.mp hf)⟩))

private lemma group_all (a : ℤ) (U H m : ℕ)
    (F : ℕ → ℤ → ((ℕ × ℕ) × (ℕ × ℕ)) → ℂ) :
    (∑ r ∈ (rows U).filter (fun r => r.Coprime m),
      ∑ n ∈ insert 0 (ns a U H), ∑ z ∈ fibre a U H r n, F r n z) =
    ∑ z ∈ pieces m U H ×ˢ pieces m U H,
      F (z.1.2 * z.2.2) (freq a z.1 z.2) z := by
  let S := pieces m U H ×ˢ pieces m U H
  let g := fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.2 * z.2.2
  let f := fun z : (ℕ × ℕ) × (ℕ × ℕ) => freq a z.1 z.2
  have hr : ∀ z ∈ S, g z ∈ (rows U).filter (fun r => r.Coprime m) := by
    intro z hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    obtain ⟨hp,cp⟩ := mem_pieces.mp hp
    obtain ⟨hq,cq⟩ := mem_pieces.mp hq
    exact mem_filter.mpr ⟨in_rows hp hq, cp.mul_left cq⟩
  rw [← sum_fiberwise_of_maps_to hr]
  refine sum_congr rfl fun r hr' => ?_
  have hn : ∀ z ∈ S.filter (fun z => g z = r), f z ∈ insert 0 (ns a U H) := by
    intro z hz
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hz).1
    exact in_freq a (mem_pieces.mp hp).1 (mem_pieces.mp hq).1
  rw [← sum_fiberwise_of_maps_to hn]
  refine sum_congr rfl fun n _ => ?_
  have ht : fibre a U H r n =
      (S.filter (fun z => g z = r)).filter (fun z => f z = n) := by
    ext z
    simp only [fibre, S, mem_filter, mem_product, mem_pieces, g, f]
    constructor
    · rintro ⟨⟨hp,hq⟩,he,hn⟩
      have hcop := (mem_filter.mp hr').2
      rw [← he, Nat.coprime_mul_iff_left] at hcop
      exact ⟨⟨⟨⟨hp,hcop.1⟩,⟨hq,hcop.2⟩⟩,he⟩,hn⟩
    · rintro ⟨⟨⟨⟨hp,_⟩,⟨hq,_⟩⟩,he⟩,hn⟩
      exact ⟨⟨hp,hq⟩,he,hn⟩
  refine sum_congr ht fun z hz => ?_
  rw [← (mem_filter.mp (mem_filter.mp hz).1).2, ← (mem_filter.mp hz).2]

private lemma combine_freq (a : ℤ) (U H r : ℕ) (α : ℕ → ℕ → ℂ) (θ : ℝ) :
    cSum a U H α r 0 + trig (ns a U H) (cSum a U H α r) θ =
      ∑ n ∈ insert 0 (ns a U H), ∑ z ∈ fibre a U H r n,
        α z.1.1 z.1.2 * conj (α z.2.1 z.2.2) * expo (-(n : ℝ) * θ) := by
  rw [sum_insert (by simp [ns] : (0 : ℤ) ∉ ns a U H), trig]
  have he : expo 0 = 1 := by simp [expo]
  simp only [Int.cast_zero, neg_zero, zero_mul, he, mul_one, cSum, sum_mul]

private lemma sum_atoms (a : ℤ) (m d U H : ℕ) (α : ℕ → ℕ → ℂ) (t : ℝ) :
    (‖shifted a m d U H α t‖ ^ 2 : ℝ) =
      ‖∑ p ∈ pieces m U H, atom a m d α t p‖ ^ 2 := by
  rw [pieces, sum_product]
  rfl

theorem shifted_eq {c : ℤ} {d U : ℕ} (a : ℤ) (H : ℕ) (hc : 1 ≤ c.natAbs)
    (hd : d ∈ units c.natAbs) (_hU : 1 ≤ U) (α : ℕ → ℕ → ℂ) (t : ℝ) :
    (∑ r ∈ (rows U).filter (fun r => r.Coprime c.natAbs),
      (cSum a U H α r 0 + trig (ns a U H) (cSum a U H α r)
        (-((d*r).gcdA c.natAbs : ℝ) / (c : ℝ) + t/r))) =
      ((‖shifted (if 0 < c then a else -a) c.natAbs d U H α
        (if 0 < c then t else -t)‖ ^ 2 : ℝ) : ℂ) := by
  let F := fun (r : ℕ) (n : ℤ) (z : (ℕ × ℕ) × (ℕ × ℕ)) =>
    α z.1.1 z.1.2 * conj (α z.2.1 z.2.2) *
      expo (-(n : ℝ) * (-((d*r).gcdA c.natAbs : ℝ) / (c : ℝ) + t/r))
  simp_rw [combine_freq]
  refine (group_all a U H c.natAbs F).trans ?_
  rw [sum_atoms, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  obtain ⟨hp,hxc⟩ := mem_pieces.mp hp
  obtain ⟨hq,hyc⟩ := mem_pieces.mp hq
  have hx := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_product.mp hp).2).1
  have hy := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_product.mp hq).2).1
  exact (atom_pair a hc (mem_filter.mp hd).2 α t p q hx hy hxc hyc).symm

end Dwork.Tau.Mean.Geom
