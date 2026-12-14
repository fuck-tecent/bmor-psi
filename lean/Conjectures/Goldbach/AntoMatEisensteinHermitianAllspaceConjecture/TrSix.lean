import Mathlib

namespace TrSix

open Finset
open scoped Classical

abbrev Vec := Fin 3 → ℕ
abbrev Pair := Vec × Vec
abbrev Dir := Fin 3 → ℤ

def cube (T : ℕ) := Fintype.piFinset (fun _ : Fin 3 => range T)

def val (a b : ℤ) (x : Vec) := ∑ i, (a*(x i : ℤ)^2 + b*(x i : ℤ))

def pairs (T : ℕ) (a b : ℤ) :=
  ((cube T) ×ˢ (cube T)).filter fun z => val a b z.1 = val a b z.2

def diff (z : Pair) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : ℤ :=
  z.1 (σ i) - (z.2 (σ i) : ℤ)

def fibre (T : ℕ) (a b : ℤ) (σ : Equiv.Perm (Fin 3)) (d : ℕ) (u : Dir) :=
  (pairs T a b).filter fun z => ∀ i, diff z σ i = (d : ℤ) * u i

def primitive (u : Dir) : Prop := ∃ x y z : ℤ, u 0 * x + u 1 * y + u 2 * z = 1

theorem linear {T d : ℕ} {a b : ℤ} {σ : Equiv.Perm (Fin 3)} {u : Dir}
    (ha : a ≠ 0) (hd : 0 < d) {z w : Pair}
    (hz : z ∈ fibre T a b σ d u) (hw : w ∈ fibre T a b σ d u) :
    ∑ i, u i * ((z.2 (σ i) : ℤ) - w.2 (σ i)) = 0 := by
  obtain ⟨hz',hzu⟩ := mem_filter.mp hz
  obtain ⟨hw',hwu⟩ := mem_filter.mp hw
  have valzero {p : Pair} (hp : p ∈ pairs T a b) :
      (∑ i, ((a*(p.1 (σ i) : ℤ)^2 + b*(p.1 (σ i) : ℤ)) -
        (a*(p.2 (σ i) : ℤ)^2 + b*(p.2 (σ i) : ℤ)))) = 0 := by
    rw [sum_sub_distrib,Equiv.sum_comp σ (fun i => a*(p.1 i : ℤ)^2 + b*(p.1 i : ℤ)),
      Equiv.sum_comp σ (fun i => a*(p.2 i : ℤ)^2 + b*(p.2 i : ℤ))]
    exact sub_eq_zero.mpr (mem_filter.mp hp).2
  apply mul_left_cancel₀ (show 2*a*(d : ℤ) ≠ 0 by positivity)
  rw [mul_zero,mul_sum]
  have h := congrArg₂ (fun i j : ℤ => i-j) (valzero hz') (valzero hw')
  simp only [sub_zero, ← sum_sub_distrib] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  rw [sub_eq_iff_eq_add.mp (hzu i),sub_eq_iff_eq_add.mp (hwu i)]
  ring

theorem match_pair {T d : ℕ} {a b : ℤ} {σ : Equiv.Perm (Fin 3)} {u : Dir}
    (ha : a ≠ 0) (hd : 0 < d) (hu : u 0 ≠ 0) {z w : Pair}
    (hz : z ∈ fibre T a b σ d u) (hw : w ∈ fibre T a b σ d u)
    (h₁ : z.2 (σ 1) = w.2 (σ 1)) (h₂ : z.2 (σ 2) = w.2 (σ 2)) : z = w := by
  have hl := linear ha hd hz hw
  simp only [Fin.sum_univ_three,h₁,h₂,sub_self,mul_zero,add_zero] at hl
  have h₀ : z.2 (σ 0) = w.2 (σ 0) := by
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hl).resolve_left hu)
  have he : z.2 = w.2 := by
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  refine Prod.ext ?_ he
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  have he' := ((mem_filter.mp hz).2 i).trans ((mem_filter.mp hw).2 i).symm
  unfold diff at he'
  rw [he] at he'
  omega

theorem fibre_bound {T d h : ℕ} {a b : ℤ} {σ : Equiv.Perm (Fin 3)} {u : Dir}
    (ha : a ≠ 0) (hd : 0 < d) (hp : primitive u)
    (hu : (u 0).natAbs = h) (hh : 0 < h) (hhT : h ≤ T) :
    (fibre T a b σ d u).card * h ≤ 4*T^2 := by
  let : NeZero h := ⟨hh.ne'⟩
  obtain ⟨r,s,t,hpr⟩ := hp
  have hu' : (u 0 : ZMod h) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (u 0) h).mpr
    rw [← hu]
    rcases Int.natAbs_eq (u 0) with he|he
    · exact ⟨1,by rw [mul_one];exact he⟩
    · exact ⟨-1,by rw [mul_neg_one];exact he⟩
  have hst : (u 1 : ZMod h)*s + (u 2 : ZMod h)*t = 1 := by
    have H : (u 0 : ZMod h)*r + (u 1 : ZMod h)*s + (u 2 : ZMod h)*t = 1 := by
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_one] using congrArg (fun n : ℤ => (n : ZMod h)) hpr
    simpa only [hu',zero_mul,zero_add] using H
  let f : Pair × ZMod h → ℕ × ℕ := fun ze =>
    (ze.1.2 (σ 1) + ((s : ZMod h)*ze.2).val, ze.1.2 (σ 2) + ((t : ZMod h)*ze.2).val)
  have hin : Set.MapsTo f ↑(fibre T a b σ d u ×ˢ (univ : Finset (ZMod h)))
      ↑(range (2*T) ×ˢ range (2*T)) := by
    rintro ⟨z,e⟩ he
    have hz := (mem_product.mp he).1
    have hv := (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2
    have hy (i : Fin 3) : z.2 (σ i) < T := mem_range.mp (Fintype.mem_piFinset.mp hv (σ i))
    apply mem_product.mpr
    exact ⟨mem_range.mpr (by dsimp [f]; have := ((s : ZMod h)*e).val_lt; have := hy 1; omega),
      mem_range.mpr (by dsimp [f]; have := ((t : ZMod h)*e).val_lt; have := hy 2; omega)⟩
  have hinj : Set.InjOn f ↑(fibre T a b σ d u ×ˢ (univ : Finset (ZMod h))) := by
    rintro ⟨z,e⟩ hz ⟨w,g⟩ hw heq
    have hz' := (mem_product.mp hz).1
    have hw' := (mem_product.mp hw).1
    have hl := linear ha hd hz' hw'
    rw [Fin.sum_univ_three] at hl
    have hl' := congrArg (fun n : ℤ => (n : ZMod h)) hl
    simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_zero,hu',
      zero_mul,zero_add] at hl'
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    have hs := congrArg (fun n : ℕ => (n : ZMod h)) h₁
    have ht := congrArg (fun n : ℕ => (n : ZMod h)) h₂
    simp only [Nat.cast_add,ZMod.natCast_zmod_val] at hs ht
    have heg : e = g := by
      change (z.2 (σ 1) : ZMod h) + (s : ZMod h)*e = (w.2 (σ 1) : ZMod h) + (s : ZMod h)*g at hs
      change (z.2 (σ 2) : ZMod h) + (t : ZMod h)*e = (w.2 (σ 2) : ZMod h) + (t : ZMod h)*g at ht
      linear_combination (u 1 : ZMod h) * hs + (u 2 : ZMod h) * ht - hl' - (e-g) * hst
    subst g
    have h0 : u 0 ≠ 0 := by omega
    exact Prod.ext (match_pair ha hd h0 hz' hw' (Nat.add_right_cancel h₁) (Nat.add_right_cancel h₂)) rfl
  have hb := card_le_card_of_injOn f hin hinj
  rw [card_product,card_univ,ZMod.card,card_product,card_range] at hb
  exact hb.trans_eq (by ring)

end TrSix


namespace TrSix

open Finset
open scoped Classical
noncomputable section

theorem extract {v : Dir} (hv : v 0 ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ u : Dir, primitive u ∧ ∀ i, v i = (d : ℤ)*u i := by
  let g := Int.gcd (v 0) (v 1)
  let d := Int.gcd (g : ℤ) (v 2)
  have hgd : (d : ℤ) ∣ g := Int.gcd_dvd_left _ _
  obtain ⟨x,hx⟩ := hgd.trans (Int.gcd_dvd_left (v 0) (v 1))
  obtain ⟨y,hy⟩ := hgd.trans (Int.gcd_dvd_right (v 0) (v 1))
  obtain ⟨z,hz⟩ := Int.gcd_dvd_right (g : ℤ) (v 2)
  change v 2 = (d : ℤ)*z at hz
  have hd : d ≠ 0 := by
    intro h
    apply hv
    simpa only [h,Nat.cast_zero,zero_mul] using hx
  refine ⟨d,Nat.pos_of_ne_zero hd,![x,y,z],?_,?_⟩
  · let r := Int.gcdA (v 0) (v 1)
    let s := Int.gcdB (v 0) (v 1)
    let t := Int.gcdA (g : ℤ) (v 2)
    let l := Int.gcdB (g : ℤ) (v 2)
    have hg : (g : ℤ) = v 0*r + v 1*s := Int.gcd_eq_gcd_ab _ _
    have he : (d : ℤ) = (g : ℤ)*t + v 2*l := Int.gcd_eq_gcd_ab _ _
    rw [hg,hx,hy,hz] at he
    refine ⟨r*t,s*t,l,?_⟩
    change x*(r*t) + y*(s*t) + z*l = 1
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd)
    rw [mul_one]
    exact Eq.trans (by ring) he.symm
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

def directions (h : ℕ) : Finset Dir :=
  let I := Icc (-(h:ℤ)) (h:ℤ)
  ((({(h:ℤ),-(h:ℤ)} : Finset ℤ) ×ˢ (I ×ˢ I)).image
    (fun z => (![z.1,z.2.1,z.2.2] : Dir))).filter primitive

theorem directions_size {h : ℕ} (hh : 0 < h) : (directions h).card ≤ 18*h^2 := by
  unfold directions
  dsimp only
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  rw [card_product,card_product,Int.card_Icc]
  have hc : ({(h:ℤ),-(h:ℤ)} : Finset ℤ).card ≤ 2 :=
    (card_insert_le ..).trans (by rw [card_singleton])
  refine le_trans (Nat.mul_le_mul hc (Nat.mul_le_mul
    (show ((h:ℤ)+1-(-(h:ℤ))).toNat ≤ 3*h by omega)
    (show ((h:ℤ)+1-(-(h:ℤ))).toNat ≤ 3*h by omega))) ?_
  exact le_of_eq (by ring)

theorem directions_first {h : ℕ} {u : Dir} (hu : u ∈ directions h) :
    (u 0).natAbs = h := by
  obtain ⟨⟨x,y,z⟩,he,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  change x.natAbs = h
  have : x ∈ ({(h:ℤ),-(h:ℤ)} : Finset ℤ) := (mem_product.mp he).1
  simp only [mem_insert,mem_singleton] at this
  omega

theorem directions_mem {h : ℕ} {u : Dir} (hp : primitive u)
    (hu : (u 0).natAbs = h) (hm : ∀ i, (u i).natAbs ≤ h) : u ∈ directions h := by
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(u 0,u 1,u 2),?_,?_⟩,hp⟩
  · simp only [mem_product,mem_Icc,mem_insert,mem_singleton]
    have := hm 1
    have := hm 2
    omega
  · funext i
    fin_cases i <;> rfl

def layer (T : ℕ) (a b : ℤ) (j : Fin 3) (h : ℕ) :=
  (directions h).biUnion fun u =>
    (Icc 1 (T/h)).biUnion fun d => fibre T a b (Equiv.swap 0 j) d u

theorem layer_size {T h : ℕ} {a b : ℤ} (j : Fin 3)
    (ha : a ≠ 0) (hh : 1 ≤ h) (hT : h ≤ T) : (layer T a b j h).card ≤ 72*T^3 := by
  have hb (u : Dir) (hu : u ∈ directions h) (d : ℕ) (hd : d ∈ Icc 1 (T/h)) :
      (fibre T a b (Equiv.swap 0 j) d u).card ≤ 4*T^2/h := by
    rw [Nat.le_div_iff_mul_le hh]
    exact fibre_bound ha (mem_Icc.mp hd).1 (mem_filter.mp hu).2 (directions_first hu) hh hT
  unfold layer
  refine (card_biUnion_le_card_mul _ _ _ (fun u hu =>
    card_biUnion_le_card_mul _ _ _ (hb u hu))).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  refine (Nat.mul_le_mul_right _ (directions_size hh)).trans ?_
  calc
    _ = 18 * (T/h*h) * (4*T^2/h*h) := by ring
    _ ≤ 18 * T * (4*T^2) := Nat.mul_le_mul
      (Nat.mul_le_mul_left 18 (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _)
    _ = _ := by ring

theorem cover (T : ℕ) (a b : ℤ) :
    pairs T a b ⊆ ((cube T).image fun x => (x,x)) ∪
      ((univ : Finset (Fin 3)).biUnion fun j => (Icc 1 T).biUnion (layer T a b j)) := by
  intro z hz
  have hz' := mem_product.mp (mem_filter.mp hz).1
  by_cases he : z.1 = z.2
  · exact mem_union_left _ (mem_image.mpr ⟨z.1,hz'.1,Prod.ext rfl he⟩)
  obtain ⟨j,_,hj⟩ := exists_max_image univ
    (fun i => ((z.1 i : ℤ) - z.2 i).natAbs) univ_nonempty
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let v := diff z σ
  have hmax (i : Fin 3) : (v i).natAbs ≤ (v 0).natAbs := by
    unfold v diff
    rw [show σ 0 = j from Equiv.swap_apply_left ..]
    exact hj _ (mem_univ _)
  have hv : v 0 ≠ 0 := by
    intro h
    apply he
    funext k
    obtain ⟨i,rfl⟩ := σ.surjective k
    have hh := hmax i
    rw [h] at hh
    unfold v diff at hh
    omega
  have hT : (v 0).natAbs ≤ T := by
    have hx := mem_range.mp (Fintype.mem_piFinset.mp hz'.1 (σ 0))
    have hy := mem_range.mp (Fintype.mem_piFinset.mp hz'.2 (σ 0))
    unfold v diff
    omega
  obtain ⟨d,hd,u,hp,hu⟩ := extract hv
  let h := (u 0).natAbs
  have hm (i : Fin 3) : (v i).natAbs = d * (u i).natAbs := by
    rw [hu i,Int.natAbs_mul,Int.natAbs_natCast]
  have hh : 0 < h := by
    have := hm 0
    by_contra! he'
    have : (u 0).natAbs = 0 := Nat.eq_zero_of_le_zero he'
    have h' := hm 0
    rw [this,mul_zero] at h'
    omega
  rw [hm] at hT
  have hhT : h ≤ T := (Nat.le_mul_of_pos_left h hd).trans hT
  have hdir : u ∈ directions h := by
    refine directions_mem hp rfl fun i => ?_
    have hi := hmax i
    rw [hm,hm] at hi
    exact le_of_mul_le_mul_left hi hd
  apply mem_union_right
  refine mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨h,mem_Icc.mpr ⟨hh,hhT⟩,?_⟩⟩
  exact mem_biUnion.mpr ⟨u,hdir,mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd,
    (Nat.le_div_iff_mul_le hh).mpr hT⟩,mem_filter.mpr ⟨hz,hu⟩⟩⟩

theorem count (T : ℕ) (a b : ℤ) (ha : a ≠ 0) :
    let U := Fintype.piFinset (fun _ : Fin 3 => Finset.range T)
    let P := fun x : Fin 3 → ℕ => ∑ i, (a*(x i : ℤ)^2 + b*(x i : ℤ))
    ((U ×ˢ U).filter fun z => P z.1 = P z.2).card ≤ 10000*T^4 := by
  change (pairs T a b).card ≤ _
  have hcube : (cube T).card = T^3 := by
    rw [cube,Fintype.card_piFinset_const,card_range]
  have hcmp : T^3 ≤ T^4 := by
    by_cases h : T = 0
    · simp [h]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (by decide)
  refine (card_le_card (cover T a b)).trans (card_union_le .. |>.trans ?_)
  refine (Nat.add_le_add card_image_le (card_biUnion_le_card_mul _ _ _ (fun j _ =>
    card_biUnion_le_card_mul _ _ (72*T^3) (fun h hh =>
      layer_size j ha (mem_Icc.mp hh).1 (mem_Icc.mp hh).2)))).trans ?_
  rw [hcube,card_univ,Fintype.card_fin,Nat.card_Icc,Nat.add_sub_cancel]
  nlinarith [show 0 ≤ T^4 by positivity]

end
end TrSix
