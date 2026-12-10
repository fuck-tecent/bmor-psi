import Conjectures.Goldbach.KcTargetThm113Powers.TypeIIBoxes
import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Defs

namespace GoldbachPreparation.TypeIIBoxes
open Finset Filter TypeICombined
open scoped Classical
noncomputable section

def leftEnd (lo : ℕ) (b : Axis) := max lo (⌈bottom b⌉₊-1)
def rightEnd (hi : ℕ) (b : Axis) := min hi (⌈top b⌉₊-1)

theorem side_Ioc {lo hi : ℕ} {b : Axis} (h8 : 8 ≤ b.2) (h16 : b.2 < 16) (hp : 0<bottom b)
    (ht : 0<top b) : side lo hi b = Ioc (leftEnd lo b) (rightEnd hi b) := by
  rw [side_eq_interval h8 h16]
  ext n
  have cp := Nat.ceil_pos.mpr hp
  have ct := Nat.ceil_pos.mpr ht
  simp only [Finset.mem_filter,Finset.mem_Ioc,leftEnd,rightEnd,max_lt_iff,le_min_iff]
  rw [← Nat.ceil_le,← Nat.lt_ceil]
  omega

/-- Natural-number endpoints ready for Theorem 2.6: M=a=leftEnd U and
B=u=leftEnd V; both upper endpoints are rightEnd N. -/
theorem spectral_ranges : ∀ᶠ N : ℕ in atTop, ∀ b ∈ boxes N,
    let a := leftEnd (Ucut N) b.1
    let u := leftEnd (Vcut N) b.2
    let a' := rightEnd N b.1
    let u' := rightEnd N b.2
    side (Ucut N) N b.1 = Ioc a a' ∧ side (Vcut N) N b.2 = Ioc u u' ∧
      KcThm26.Ranges N (3/100) (1/32) a u a a' u u' := by
  have gr := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [vaughan_cutoffs,gr.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)] with N hc h2 hN
  change 2 ≤ (N:ℝ)^(3/100:ℝ) at h2
  have oneN : (1:ℝ)≤N := by exact_mod_cast hN
  have uv : Ucut N ≤ Vcut N := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le oneN (by norm_num : (3/50:ℝ) ≤ 2/5))
  intro b hb
  dsimp only
  have tik := box_ticks hb
  have shp := box_shape hb
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp hb
  obtain ⟨pa,tl,tu⟩ := Finset.mem_filter.mp ht
  have mem := Finset.mem_product.mp pa
  have md : t.1 ∈ side (Ucut N) N b.1 := Finset.mem_filter.mpr ⟨mem.1,congrArg Prod.fst eq⟩
  have mr : t.2 ∈ side (Vcut N) N b.2 := Finset.mem_filter.mpr ⟨mem.2,congrArg Prod.snd eq⟩
  have d := side_range md
  have r := side_range mr
  have dt : 0 < top b.1 := lt_of_le_of_lt (Nat.cast_nonneg _) d.2
  have rt : 0 < top b.2 := lt_of_le_of_lt (Nat.cast_nonneg _) r.2
  have de := side_Ioc (lo:=Ucut N) (hi:=N) tik.1.1 tik.1.2 shp.1 dt
  have re := side_Ioc (lo:=Vcut N) (hi:=N) tik.2.1 tik.2.2 shp.2.1 rt
  have dl := Finset.mem_Ioc.mp (de ▸ md)
  have rl := Finset.mem_Ioc.mp (re ▸ mr)
  have expo {lo:ℕ} (b' : Axis) (hle : Ucut N ≤ lo) : (N:ℝ)^(3/100:ℝ) ≤ leftEnd lo b' :=
    hc.1.trans (by exact_mod_cast hle.trans (le_max_left lo (⌈bottom b'⌉₊-1)))
  have dob {lo : ℕ} (b' : Axis) (hle : Ucut N ≤ lo) (bp : 0 < bottom b') (tp : 0 < top b')
      (short : top b' ≤ (9/8:ℝ)*bottom b') : rightEnd N b' ≤ 2*leftEnd lo b' := by
    let m := leftEnd lo b'
    have m2 : (2:ℝ) ≤ m := h2.trans (expo b' hle)
    have cp : 0 < ⌈bottom b'⌉₊ := Nat.ceil_pos.mpr bp
    have order : ⌈bottom b'⌉₊ ≤ m+1 := by have e := le_max_right lo (⌈bottom b'⌉₊-1); dsimp [m,leftEnd]; omega
    have z := (Nat.le_ceil (bottom b')).trans (show (⌈bottom b'⌉₊:ℝ) ≤ (m:ℝ)+1 by exact_mod_cast order)
    have ce : rightEnd N b' < ⌈top b'⌉₊ := by have e := Nat.ceil_pos.mpr tp; unfold rightEnd; omega
    have up := Nat.lt_ceil.mp ce
    change (rightEnd N b' : ℕ) ≤ 2*m
    exact_mod_cast (show (rightEnd N b':ℝ) ≤ 2*m by linarith)
  have dd := dob b.1 (le_refl _) shp.1 dt shp.2.2.1
  have rr := dob b.2 uv shp.2.1 rt shp.2.2.2.1
  refine ⟨de,re,expo _ le_rfl,expo _ uv,?_,?_,le_rfl,dd,le_rfl,rr,?_⟩
  · have low := tl.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (dl.2.trans dd) (rl.2.trans rr)))
    push_cast at *
    have e : (N:ℝ) ≤ 4*((2*(leftEnd (Ucut N) b.1:ℝ))*(2*(leftEnd (Vcut N) b.2:ℝ))) := by exact_mod_cast low
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  · have u := Nat.mul_le_mul dl.1.le rl.1.le
    have sl : t.1*t.2 ≤ N := by omega
    exact_mod_cast u.trans sl
  · intro m hm n hn
    have md := (side_range (de.symm ▸ hm)).2
    have nr := (side_range (re.symm ▸ hn)).2
    calc (m:ℝ)*n ≤ top b.1*top b.2 := mul_le_mul md.le nr.le (by positivity) dt.le
         _ ≤ (1-(1/32:ℝ))*N := shp.2.2.2.2.trans (by linarith [Nat.cast_nonneg (α:=ℝ) N])

end
end GoldbachPreparation.TypeIIBoxes
