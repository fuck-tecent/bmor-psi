import Conjectures.Goldbach.FctQuartic.Certified
import Conjectures.Goldbach.FctQuartic.Dyadic
import Conjectures.Goldbach.FctQuartic.Part2Split

namespace Quartic
open FctQuarticProof Check FctNearCheck
variable {a b x y z u v k : ℕ}

lemma excluded {odd i j : Bool} {w l : ℕ}
    (hk : k ≠ 8) (ha : Odd a) (hb : 0 < b) (hc : a.Coprime b)
    (ho : odd → b < a ∧ Odd b) (hw : a ≤ w) (hl : b ≤ l) (hx : 1 < x)
    (he : relation i j (x^2) ((scale odd*a)^k) (term odd k b))
    (h : block odd k w 1 l i j) : False := by
  have h0 := Nat.odd_iff.mp ha
  have hm := List.all_eq_true.mp h b (List.mem_range'.mpr ⟨b-1, by omega, by omega⟩)
  have hn : (odd && b % 2 == 0) = false := by
    cases odd
    · rfl
    · simp [Nat.odd_iff.mp (ho rfl).2]
  rw [hn] at hm
  exact row_ok hk (by omega) hc (fun e => (ho e).1) ha hw hx he hm

theorem no_odd (ha : Odd a) (hb : Odd b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (he : a^k+b^k=2*y^2 ∨ a^k = b^k+2*y^2) (hlt : b^k < a^k)
    (hp : k.Prime) (hk : 11 ≤ k) : False := by
  have bd := (twice ha hb hy hc he hlt (by omega)).2 hk
  have hb0 : 0 < b := by have := Nat.odd_iff.mp hb;omega
  have hba : b < a := lt_of_not_ge fun e => hlt.not_ge (Nat.pow_le_pow_left e k)
  have kle : k ≤ 127 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.pow_le_pow_left (show 2 ≤ a by omega) k).trans bd)
  obtain ⟨w,v,l,hh⟩ := certified hp hk kle
  simp only [Check.suite,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨hw,_⟩,_⟩,h1⟩,h2⟩,_⟩,_⟩,_⟩ := hh
  have haw : a ≤ w := by
    by_contra! h
    exact hw.not_ge ((Nat.pow_le_pow_left h k).trans bd)
  have hodd : Odd k := hp.odd_of_ne_two (by omega)
  obtain ⟨m,hm⟩ := hodd
  have id : (2^(m+1)*y)^2=2^k*(2*y^2) := by
    rw [mul_pow,←pow_mul,show (m+1)*2=k+1 by omega,pow_succ];ring
  have hx : 1 < 2^(m+1)*y := hy.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
  rcases he with h|h
  · apply excluded (by omega) ha hb0 hc (fun _ => ⟨hba,hb⟩) haw (by omega : b ≤ w) hx _ h1
    refine .inl ⟨rfl,rfl,?_⟩
    simp only [scale,term,ite_true,id,mul_pow,←h]
    ring
  · apply excluded (by omega) ha hb0 hc (fun _ => ⟨hba,hb⟩) haw (by omega : b ≤ w) hx _ h2
    refine .inr (.inr ⟨rfl,rfl,?_⟩)
    simp only [scale,term,ite_true,id,mul_pow,h]
    ring

theorem no_dyad (ha : Odd a) (hb : 0 < b) (hy : 1 < y) (hc : Nat.Coprime a b)
    (he : Split a b y k) (hp : k.Prime) (hk : 11 ≤ k) : False := by
  have bd := (dyad_bound ha hb hy hc he (by omega)).2 hk
  obtain ⟨ba,bb⟩ := max_le_iff.mp bd
  have kle : k ≤ 127 := by
    have h : k-2 ≤ 119 := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      ((Nat.le_mul_of_pos_right _ (pow_pos hb k)).trans bb)
    omega
  obtain ⟨w,v,l,hh⟩ := certified hp hk kle
  simp only [Check.suite,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hv⟩,hl⟩,_⟩,_⟩,h1⟩,h2⟩,h3⟩ := hh
  have hav : a ≤ v := by
    by_contra! h
    exact hv.not_ge ((Nat.pow_le_pow_left h k).trans ba)
  have hbl : b ≤ l := by
    by_contra! h
    exact hl.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)).trans bb)
  have ho : false = true → b < a ∧ Odd b := by simp
  have hs : scale false*a=a := one_mul _
  rcases he with h|h|h
  · exact excluded (by omega) ha hb hc ho hav hbl hy (.inl ⟨rfl,rfl,by rw [hs];exact h.symm⟩) h1
  · exact excluded (by omega) ha hb hc ho hav hbl hy (.inr (.inr ⟨rfl,rfl,by rw [hs];exact h.symm⟩)) h2
  · exact excluded (by omega) ha hb hc ho hav hbl hy (.inr (.inl ⟨rfl,rfl,by rw [hs];exact h.symm⟩)) h3

lemma no_difference (hu : 0 < u) (hv : 0 < v) (hy : 1 < y) (hz : 1 < z)
    (hc : Nat.Coprime u v) (he : v^2 + z^k = u^2) (hs : u = y^2 ∨ v = y^2)
    (hp : k.Prime) (hk : 11 ≤ k) : False := by
  have hlt : v < u := by
    have hpos : 0 < z^k := by positivity
    nlinarith only [he,hpos]
  rcases split_diff hu hv hz (by omega) hc he with
    ⟨a,b,hab,ha,hb,h₁,h₂,_⟩ | ⟨a,b,hab,ha,hz',h⟩
  · exact no_odd ha hb hy hab (by omega) (by omega) hp hk
  · have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hz'; omega)
    have hn : 2^(k-1)*b^k = 2*(2^(k-2)*b^k) := by
      rw [← mul_assoc, ← pow_succ', show k-2+1=k-1 by omega]
    exact no_dyad ha hb hy hab (by unfold Split; omega) hp hk
end Quartic
