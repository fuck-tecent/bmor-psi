import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPackBasic

/- Four-digit exception regions for the prime-pair upper sieve.
   New allocation and correction thresholds using the geometry
   of PortWangSieveS3SingleMarkUpperPremise/Feasible.lean.
   Goldbach-Proofs contributors, Apache-2.0. -/

noncomputable section
namespace WuChen.Pack

structure FourData (x y z t D : ℝ) : Prop where
  limit : D ≤ ceiling
  first : x ≤ 244501/1000000
  second : y ≤ 152001/1000000
  xy : y ≤ x
  yz : z ≤ y
  zt : t ≤ z
  pos : 0 < t
  cube : x+y+3*z ≤ D

def HighFour (P z t : ℝ) : Prop :=
  8305/100000 < t ∧ 499835/1000000 < P+z/2

def LowFour (P z : ℝ) : Prop :=
  z ≤ 8305/100000 ∧ 499835/1000000 < P

def CutThree (D s z : ℝ) : Prop :=
  z ≤ 8305/100000 ∧ 499835/1000000 < s+2*z ∧ D ≤ s+3065/1000*z

variable {α : Type*} {v : α → ℝ} {x y z t : α} {D ν R B : ℝ}

theorem swap_middle : [x,y,z,t].Perm [x,z,t,y] := by
  exact ((List.Perm.swap z y [t]).trans ((List.Perm.swap t y []).cons z)).cons x

theorem swap_last : [x,y,z,t].Perm [x,y,t,z] :=
  ((List.Perm.swap t z []).cons y).cons x

theorem mass_four : mass v [x,y,z,t] = v x+v y+v z+v t := by
  simp only [mass_cons,mass_nil,add_zero,add_assoc]

theorem FourData.third (h : FourData (v x) (v y) (v z) (v t) D) :
    v z ≤ 11650/100000 := by
  have hl := h.limit
  unfold ceiling at hl
  linarith only [h.xy,h.yz,h.cube,hl]

/-- When the first pair is too large and the third is large, exchange
the second and the third, splitting the second into two halves. -/
theorem big_left (h : FourData (v x) (v y) (v z) (v t) D) (hν : 333/1000 ≤ ν)
    (hz : 8305/100000 < v z) (ha : ν-135/1000000 < v x+v y) :
    Packed v [x,y,z,t] ν := by
  have hd := h.limit
  unfold ceiling at hd
  refine ⟨[x,z],[t],[y],[],swap_middle,?_,?_,le_max_of_le_right ?_⟩
  all_goals simp only [mass_cons,mass_nil,add_zero,zero_add]
  · linarith only [h.first,h.cube,hd,ha,hν]
  · linarith only [h.second]
  · linarith only [h.second,h.cube,h.zt,hd,ha,hz]

theorem four_cross (h : FourData (v x) (v y) (v z) (v t) D) (hν : 333/1000 ≤ ν)
    (hz : 8305/100000 < v z) (ht : v t ≤ 8305/100000) :
    Packed v [x,y,z,t] ν := by
  have hd := h.limit
  unfold ceiling at hd
  by_cases ha : v x+v y ≤ ν-135/1000000
  · by_cases hb : v x+v y+v t ≤ ν-135/1000000
    · by_cases hc : v x+v y+v z ≤ ν-135/1000000
      · refine ⟨[x,y,z],[],[],[t],List.Perm.refl _,?_,?_,?_⟩
        · simp only [mass_cons,mass_nil,add_zero,zero_add]; linarith only [hc]
        · simpa only [mass_cons,mass_nil,zero_div,add_zero] using ht
        · simpa only [mass_nil,zero_div,add_zero] using le_max_left 0 (49997/100000-ν)
      refine ⟨[x,y,t],[],[z],[],swap_last,?_,?_,le_max_of_le_right ?_⟩
      all_goals simp only [mass_cons,mass_nil,add_zero,zero_add]
      · linarith only [hb]
      · linarith only [h.third]
      · linarith only [hc,hz,h.cube,hd]
    refine ⟨[x,y],[z],[],[t],List.Perm.refl _,?_,?_,le_max_of_le_right ?_⟩
    all_goals simp only [mass_cons,mass_nil,add_zero,zero_add,zero_div]
    · exact ha
    · exact ht
    · linarith only [hb,h.zt,hz,h.cube,hd]
  exact big_left h hν hz (lt_of_not_ge ha)

theorem four_high_good (h : FourData (v x) (v y) (v z) (v t) D)
    (hν : 333/1000 ≤ ν) (ht : 8305/100000 < v t)
    (hp : mass v [x,y,z,t]+v z/2 ≤ 499835/1000000) : Packed v [x,y,z,t] ν := by
  rw [mass_four] at hp
  by_cases ha : v x+v y ≤ ν-135/1000000
  · by_cases hb : v x+v y+v z ≤ ν-135/1000000
    · by_cases hc : mass v [x,y,z,t] ≤ ν-135/1000000
      · exact packed_all hc
      rw [mass_four] at hc
      refine ⟨[x,y,z],[],[t],[],List.Perm.refl _,?_,?_,le_max_of_le_right ?_⟩
      all_goals simp only [mass_cons,mass_nil,add_zero,zero_add]
      · linarith only [hb]
      · linarith only [h.third,h.zt]
      · linarith only [hc,h.zt,hp]
    refine ⟨[x,y],[t],[z],[],swap_last,?_,?_,le_max_of_le_right ?_⟩
    all_goals simp only [mass_cons,mass_nil,add_zero,zero_add]
    · exact ha
    · linarith only [h.third]
    · linarith only [hb,hp]
  exact big_left h hν (ht.trans_le h.zt) (lt_of_not_ge ha)

theorem four_low_good (h : FourData (v x) (v y) (v z) (v t) D)
    (hν : 333/1000 ≤ ν) (hz : v z ≤ 8305/100000)
    (hp : mass v [x,y,z,t] ≤ 499835/1000000) : Packed v [x,y,z,t] ν := by
  rw [mass_four] at hp
  by_cases ha : v x+v y ≤ ν-135/1000000
  · by_cases hb : v x+v y+v t ≤ ν-135/1000000
    · refine ⟨[x,y,t],[],[],[z],swap_last,?_,?_,?_⟩
      · simp only [mass_cons,mass_nil,add_zero,zero_add]; linarith only [hb]
      · simpa only [mass_cons,mass_nil,zero_div,add_zero] using hz
      · simpa only [mass_nil,zero_div,add_zero] using le_max_left 0 (49997/100000-ν)
    refine ⟨[x,y],[t],[],[z],swap_last,?_,?_,le_max_of_le_right ?_⟩
    all_goals simp only [mass_cons,mass_nil,add_zero,zero_add,zero_div]
    · exact ha
    · exact hz
    · linarith only [hb,h.zt,hp]
  by_cases hb : v x+v z+v t ≤ ν-135/1000000
  · refine ⟨[x,z,t],[],[y],[],swap_middle,?_,?_,le_max_of_le_right ?_⟩
    all_goals simp only [mass_cons,mass_nil,add_zero,zero_add]
    · linarith only [hb]
    · linarith only [h.second]
    · linarith only [ha,h.first,h.second]
  refine ⟨[x,z],[t],[y],[],swap_middle,?_,?_,le_max_of_le_right ?_⟩
  all_goals simp only [mass_cons,mass_nil,add_zero,zero_add]
  · linarith only [h.first,hz,hν]
  · linarith only [h.second]
  · linarith only [ha,hb,h.zt,hp]

theorem failed_four (h : FourData (v x) (v y) (v z) (v t) D)
    (hν : 333/1000 ≤ ν) (hf : ¬ Packed v [x,y,z,t] ν) :
    HighFour (mass v [x,y,z,t]) (v z) (v t) ∨ LowFour (mass v [x,y,z,t]) (v z) := by
  by_cases hz : v z ≤ 8305/100000
  · exact Or.inr ⟨hz,lt_of_not_ge fun hp => hf (four_low_good h hν hz hp)⟩
  by_cases ht : v t ≤ 8305/100000
  · exact False.elim (hf (four_cross h hν (lt_of_not_ge hz) ht))
  exact Or.inl ⟨lt_of_not_ge ht,lt_of_not_ge fun hp =>
    hf (four_high_good h hν (lt_of_not_ge ht) hp)⟩

theorem packed_three (h : FourData (v x) (v y) (v z) (v t) D) (hν : 333/1000 ≤ ν) :
    Packed v [x,y,z] ν := by
  have hd := h.limit
  unfold ceiling at hd
  apply Packed.step (xs := [x,y]) (x := z) (packed_two hν h.first h.second)
  simp only [mass_cons,mass_nil,add_zero]
  linarith only [h.cube,h.pos,h.zt,hd]

theorem highLevel_pos {a b : ℝ} (ha : a ≤ R) (hb : b ≤ a)
    (h : 0 < b) (hu : a ≤ 11650/100000) : 0 < highLevel R a b := by
  simp only [highLevel,baseLevel,lt_min_iff]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem high_conditions {s a b e r : ℝ} (hd : D ≤ ceiling) (hr : R = D-s)
    (ha : a ≤ R) (hu : a ≤ 11650/100000) (hb : b ≤ a)
    (hB : B ≤ highLevel R a b)
    (he : e ≤ (a+b)/2) (hh : ν+r ≤ s+a+135/1000000) :
    r ≤ 582635/1000000-ν ∧ e ≤ 124/1000 ∧
    e+2*(s+B) ≤ 1248617/1000000 ∧
    e+(s+B)/2+3/2*(ν+r) ≤ 124882/100000 := by
  unfold ceiling at hd
  simp only [highLevel,le_min_iff] at hB
  exact ⟨by linarith only [hh,ha,hr,hd],by linarith only [he,hu,hb],
    by linarith only [he,hr,hd,hB.2.1],by linarith only [he,hr,hd,hB.2.2,hh]⟩

/-- The last inequality in highLevel also limits the left-factor slack. -/
theorem high_repair (h : FourData (v x) (v y) (v z) (v t) D) (hν : 333/1000 ≤ ν)
    (hr : R = D - mass v [x,y,z,t])
    (ha : HighFour (mass v [x,y,z,t]) (v z) (v t))
    (hb : B ≤ highLevel R (v z) (v t)) : Ready v [x,y,z,t] ν B := by
  have hl := h.limit
  unfold ceiling at hl
  have hm : v z ≤ R := by
    rw [mass_four] at hr
    linarith only [h.zt,h.cube,hr]
  have hu : R ≤ 15/100 := by
    linarith only [ha.2,h.third,hr,hl]
  refine ready h.limit hr hu (le_min_iff.mp hb).1 ?_
  have haux {e r : ℝ} := high_conditions h.limit hr hm h.third h.zt hb (ν := ν) (e := e) (r := r)
  by_cases hq : v x+v y ≤ ν-135/1000000
  · by_cases hw : v x+v y+v z ≤ ν-135/1000000
    · by_cases hc : mass v [x,y,z,t] ≤ ν-135/1000000
      · exact (packed_all hc).elastic _
      refine ⟨[x,y,z],[],[],[t],List.Perm.refl _,?_,?_,Or.inr (haux ?_ ?_)⟩
      · simp only [mass_cons,mass_nil,add_zero,zero_add]; linarith only [hw]
      · simpa only [mass_nil,zero_div,add_zero] using le_max_left 0 (49997/100000-ν)
      · simp only [mass_cons,mass_nil]; linarith only [h.zt]
      · simp only [mass_cons,mass_nil] at hc ⊢
        linarith only [hc,h.zt]
    refine ⟨[x,y],[],[z,t],[],List.Perm.refl _,?_,le_max_of_le_right ?_,Or.inr (haux ?_ ?_)⟩
    · simpa only [mass_cons,mass_nil,add_zero,zero_add] using hq
    · simp only [mass_cons,mass_nil]
      linarith only [hw,h.zt,h.cube,hl,ha.1]
    · simp only [mass_cons,mass_nil]; linarith only
    · simp only [mass_cons,mass_nil]; linarith only [hw]
  exact (big_left h hν (ha.1.trans_le h.zt) (lt_of_not_ge hq)).elastic _

theorem fourth_low_repair (h : FourData (v x) (v y) (v z) (v t) D) (hν : 333/1000 ≤ ν)
    (hr : R = D - mass v [x,y,z,t])
    (hl : LowFour (mass v [x,y,z,t]) (v z))
    (hc : ¬ CutThree D (v x+v y) (v z))
    (hh : Hard (mass v [x,y,z,t]) (v t))
    (hb : B ≤ lowLevel R (v t)) : Ready v [x,y,z,t] ν B := by
  have cut : v x+v y+3065/1000*v z < D := by
    by_contra! hf
    refine hc ⟨hl.1,?_,hf⟩
    have hp := hl.2
    rw [mass_four] at hp
    linarith only [hp,h.zt]
  have hs : 1065/1000*v t ≤ R := by
    rw [mass_four] at hr
    linarith only [cut,h.zt,hr]
  have ht : v t ≤ 8321/100000 := by linarith only [h.zt,hl.1]
  exact low_repair (xs := [x,y,z]) (x := t) (packed_three h hν)
    h.limit hr hs h.pos.le ht hh hb

end WuChen.Pack
end
