import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.LowerDefs

/-! Counting overlaps of periodic arcs by their remainders. For different
primes, the pair of remainders determines the point in one common period.
Once the first is fixed, the second is known modulo the common step. -/

noncomputable section
namespace TFI.ArcTile
open Finset

def tile (J D L : ℕ) [NeZero J] : Finset (ZMod J) := univ.filter fun x => x.val % D < L

variable {J : ℕ} [NeZero J]

theorem mem_tile {D L : ℕ} {x : ZMod J} : x ∈ tile J D L ↔ x.val % D < L := by simp [tile]

private theorem reconstruct {x y D : ℕ} (hq : x / D = y / D) (hr : x ≡ y [MOD D]) :
    x = y := by
  change x % D = y % D at hr
  exact (Nat.div_add_mod x D).symm.trans (by rw [hq,hr,Nat.div_add_mod])

theorem card_tile {D k : ℕ} (hD : 0 < D) (h : J = k * D) (L : ℕ) :
    (tile J D L).card ≤ k * L := by
  rw [show k * L = (range k ×ˢ range L).card by simp]
  apply card_le_card_of_injOn fun x : ZMod J => (x.val / D, x.val % D)
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr
      (x.val_lt.trans_eq h)), mem_range.mpr (mem_tile.mp hx)⟩
  · intro x _ y _ he
    exact ZMod.val_injective J (reconstruct (Prod.mk.inj he).1 (Prod.mk.inj he).2)

private theorem crt {x y m n : ℕ} (ha : x ≡ y [MOD m]) (hb : x ≡ y [MOD n]) :
    x ≡ y [MOD Nat.lcm m n] := by
  rcases le_total x y with h|h
  · rw [Nat.modEq_iff_dvd' h] at *
    exact Nat.lcm_dvd ha hb
  · exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' h).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' h).mp ha.symm) ((Nat.modEq_iff_dvd' h).mp hb.symm)))

theorem card_overlap {q t u G : ℕ} (hG : 0 < G) (htu : t.Coprime u)
    (ht : 0 < t) (hu : 0 < u) (hJ : J = q * (G * (t * u))) (L : ℕ) :
    ((tile J (G*t) L) ∩ (tile J (G*u) L)).card ≤ q * (L * (L/G+1)) := by
  let f (x : ZMod J) := (x.val / (G * (t*u)), x.val % (G*t), x.val % (G*u) / G)
  let S := range q ×ˢ (range L ×ˢ range (L/G + 1))
  have hcard : S.card = q * (L * (L/G+1)) := by simp [S]
  rw [← hcard]
  apply card_le_card_of_injOn f
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have hq := (Nat.div_lt_iff_lt_mul (by positivity : 0 < G*(t*u))).mpr
      (x.val_lt.trans_eq hJ)
    have hlast := Nat.lt_succ_of_le (Nat.div_le_div_right (mem_tile.mp hb).le (c:=G))
    exact mem_product.mpr ⟨mem_range.mpr hq, mem_product.mpr
      ⟨mem_range.mpr (mem_tile.mp ha), mem_range.mpr hlast⟩⟩
  · intro x _ y _ hxy
    simp only [f, Prod.mk.injEq] at hxy
    have ha : x.val ≡ y.val [MOD G*t] := hxy.2.1
    have hb : x.val ≡ y.val [MOD G*u] := by
      apply reconstruct hxy.2.2
      exact ((Nat.mod_modEq _ _).of_dvd (dvd_mul_right G u)).trans
        ((ha.of_dvd (dvd_mul_right G t)).trans
          ((Nat.mod_modEq _ _).of_dvd (dvd_mul_right G u)).symm)
    have he := crt ha hb
    rw [Nat.lcm_mul_left, htu.lcm_eq_mul] at he
    exact ZMod.val_injective J (reconstruct hxy.1 he)

variable {q : ℕ} [NeZero q]

open scoped Classical in
def hits (t L : ℕ) (α : ZMod J) (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter fun j => ∃ u n : ℕ, n < L ∧ shift α j = arcPoint J ⟨t,u,n⟩

private theorem hit_mod {t D L : ℕ} (ht : 0 < t) (hJ : J = D * (q*t)) (hL : L ≤ D)
    {α : ZMod J} {j : ZMod q} (hj : j ∈ hits t L α q) :
    α ∈ tile J D L ∧ α.val + D * (t * j.val) ≡ α.val % D [MOD D*q] := by
  classical
  obtain ⟨u,n,hn,he⟩ : ∃ u n : ℕ, n < L ∧ shift α j = arcPoint J ⟨t,u,n⟩ :=
    (mem_filter.mp hj).2
  have hq : J/q = D*t := by
    apply Nat.div_eq_of_eq_mul_right (NeZero.pos q)
    rw [hJ]
    ring
  have ht' : J/t = D*q := by rw [hJ,← mul_assoc, Nat.mul_div_cancel _ ht]
  have h : α.val + D * (t*j.val) ≡ u * (D*q) + n [MOD J] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [← ht']
    simpa only [shift, arcPoint, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      hq, mul_assoc] using he
  have hd : D*q ∣ J := by rw [hJ, ←mul_assoc]; exact dvd_mul_right _ _
  have hs : α.val + D * (t * j.val) ≡ n [MOD D*q] := by
    apply (h.of_dvd hd).trans
    rw [Nat.ModEq, add_comm, Nat.add_mul_mod_self_right]
  have hr := hs.of_dvd (dvd_mul_right D q)
  rw [Nat.ModEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hn.trans_le hL)] at hr
  exact ⟨mem_tile.mpr (hr.trans_lt hn), hr.symm ▸ hs⟩

theorem hits_card {t D L : ℕ} (ht : 0 < t) (hJ : J = D * (q*t)) (hL : L ≤ D)
    (hc : q.Coprime t) (α : ZMod J) :
    (hits t L α q).card ≤ if α ∈ tile J D L then 1 else 0 := by
  have hd : D ≠ 0 := fun h => NeZero.ne J (hJ.trans (by rw [h, zero_mul]))
  split
  · apply Finset.card_le_one.mpr
    intro j hj j' hj'
    have hs := (hit_mod ht hJ hL hj).2.trans (hit_mod ht hJ hL hj').2.symm
    have htj := Nat.ModEq.mul_left_cancel' hd (Nat.ModEq.add_left_cancel' _ hs)
    exact ZMod.val_injective q ((Nat.ModEq.cancel_left_of_coprime hc htj).eq_of_lt_of_lt
      j.val_lt j'.val_lt)
  · rename_i hx
    exact le_of_not_gt fun h => (Finset.card_pos.mp h).elim fun _ hj =>
      hx (hit_mod ht hJ hL hj).1

omit [NeZero J] in
theorem orbit_cover (K q : ℕ) [NeZero q] (α : ZMod J) :
    (arcOrbit K q α).card ≤ ∑ t ∈ Ts K, (hits t (width K J) α q).card := by
  classical
  refine le_trans (card_le_card ?_) card_biUnion_le
  intro j hj
  obtain ⟨v,hv,he⟩ := mem_image.mp (mem_filter.mp hj).2
  obtain ⟨hv₁,hv₂⟩ := mem_sigma.mp hv
  exact mem_biUnion.mpr ⟨v.1,hv₁,mem_filter.mpr ⟨mem_univ j,
    v.2.1,v.2.2,mem_range.mp (mem_product.mp hv₂).2,he.symm⟩⟩

theorem sq_cover {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Fintype β]
    (S : Finset ι) (P : ι → Finset β) (f : β → ℕ) (A B : ℕ)
    (hf : ∀ x, f x ≤ ∑ i ∈ S, if x ∈ P i then 1 else 0)
    (ha : ∀ i ∈ S, (P i).card ≤ A)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (P i ∩ P j).card ≤ B) :
    (∑ x, f x ^ 2) ≤ S.card * (A + S.card * B) := by
  let g (i : ι) (x : β) := if x ∈ P i then (1:ℕ) else 0
  have he (i j : ι) : (∑ x, g i x * g j x) = (P i ∩ P j).card := by
    rw [show P i ∩ P j = univ.filter (fun x => x ∈ P i ∩ P j) by ext; simp, card_filter]
    exact sum_congr rfl fun x _ => by
      by_cases h : x ∈ P i <;> simp [g,h]
  calc
    _ ≤ ∑ x, (∑ i ∈ S, g i x)^2 :=
      sum_le_sum fun x _ => Nat.pow_le_pow_left (hf x) _
    _ = ∑ i ∈ S, ∑ j ∈ S, (P i ∩ P j).card := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by simpa only [inter_comm (P j) (P i)] using he j i
    _ ≤ ∑ _i ∈ S, (A + S.card * B) := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ j ∈ S, ((if i = j then A else 0) + B) := by
          refine sum_le_sum fun j hj => ?_
          by_cases h : i = j
          · subst j; simpa using (ha i hi).trans (Nat.le_add_right A B)
          · simpa [h] using hb i hi j hj h
        _ = A + S.card * B := by simp [sum_add_distrib,hi]
    _ = _ := by simp

end TFI.ArcTile
