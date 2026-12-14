import Mathlib

/-
Four-colour sieve geometry for the prime-pair upper bound.

The mass, Packed and Elastic interfaces are the zero-mark specializations
of WangS3.Geometry in PortWangSieveS3SingleMarkUpperPremise/Feasible.lean
and PortWangSieveS2SecondCutoffBaseLower/Products.lean. The insertion
argument adapts the latter project's Settlement.lean to a guard on the
previous digit. Source revision acd786e73c02e7cfeba4e7cda998230a839c7413.
Goldbach-Proofs contributors, Apache-2.0.
-/

noncomputable section
namespace WuChen.Pack

variable {α : Type*} {v : α → ℝ} {xs : List α} {ν D P R H B : ℝ} {x y : α}

/-- The module-level bound includes room for upward rounding of the prime tags. -/
def ceiling : ℝ := 582451/1000000

def mass (v : α → ℝ) (xs : List α) : ℝ := (xs.map v).sum

@[simp] theorem mass_nil : mass v [] = 0 := by simp [mass]

@[simp] theorem mass_cons : mass v (x :: xs) = v x + mass v xs := by simp [mass]

@[simp] theorem mass_append (v : α → ℝ) (a b : List α) :
    mass v (a ++ b) = mass v a + mass v b := by simp [mass]

def Packed (v : α → ℝ) (xs : List α) (ν : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    0 + mass v q ≤ ν - 135/1000000 ∧
    mass v u + mass v t / 2 ≤ 8305/100000 ∧
    mass v w + mass v t / 2 ≤ max 0 (49997/100000 - ν)

def Elastic (v : α → ℝ) (xs : List α) (ν H : ℝ) : Prop :=
  ∃ q w t u : List α, xs.Perm (q ++ (w ++ (t ++ u))) ∧
    0 + mass v q ≤ ν - 135/1000000 ∧
    mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
    (mass v u + mass v t/2 ≤ 8305/100000 ∨
      (mass v w + mass v t + mass v u ≤ 582635/1000000-ν ∧
        mass v u + mass v t/2 ≤ 124/1000 ∧
        mass v u + mass v t/2 + 2*H ≤ 1248617/1000000 ∧
        mass v u + mass v t/2 + H/2 +
          3/2*(ν + (mass v w + mass v t + mass v u)) ≤ 124882/100000))

/-- Low corrected levels can be rounded down without changing the assignment. -/
def baseLevel (R : ℝ) : ℝ := min R (9473/10000*R + 33/100000)

def lowLevel (R t : ℝ) : ℝ :=
  min (baseLevel R) (min (3/2*R - 3/4*t + 54/100000)
    (6*(R-t) + 215/100000))

def highLevel (R z t : ℝ) : ℝ :=
  min (baseLevel R) (min (R + 4185/100000 - (z+t)/4)
    (4*R - 4*z - t + 16742/100000))

def Hard (P t : ℝ) : Prop := 582885/1000000 < P + 3/2*t

/-- The data required by the tail extension for an upper sieve of level B. -/
structure Ready (v : α → ℝ) (xs : List α) (ν B : ℝ) : Prop where
  elastic : Elastic v xs ν (mass v xs + B)
  small : B ≤ 15/100
  total : mass v xs + B ≤ 5825/10000
  slack : 3*(mass v xs+B)+B/6 ≤ 174845/100000

theorem Packed.elastic (hp : Packed v xs ν) (H : ℝ) : Elastic v xs ν H := by
  obtain ⟨q,w,t,u,ha,hq,he,hw⟩ := hp
  exact ⟨q,w,t,u,ha,hq,hw,Or.inl he⟩

theorem ready (hD : D ≤ ceiling) (hr : R = D - mass v xs) (hr' : R ≤ 15/100)
    (hb : B ≤ baseLevel R) (he : Elastic v xs ν (mass v xs + B)) : Ready v xs ν B := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
  unfold ceiling at hD
  exact ⟨he, h₁.trans hr', by linarith only [hD,hr,h₁], by linarith only [hD,hr,h₁,h₂]⟩

theorem packed_all (hq : mass v xs ≤ ν - 135/1000000) : Packed v xs ν := by
  refine ⟨xs,[],[],[],by simp,by simpa only [zero_add] using hq,by norm_num,?_⟩
  simpa only [mass_nil,zero_div,add_zero] using le_max_left 0 (49997/100000 - ν)

theorem packed_one (hν : 333/1000 ≤ ν) (hx : v x ≤ 244501/1000000) :
    Packed v [x] ν := by
  apply packed_all
  simp only [mass_cons,mass_nil,add_zero]
  linarith

theorem packed_two (hν : 333/1000 ≤ ν) (hx : v x ≤ 244501/1000000)
    (hy : v y ≤ 152001/1000000) : Packed v [x,y] ν := by
  by_cases h : mass v [x,y] ≤ ν - 135/1000000
  · exact packed_all h
  simp only [mass_cons,mass_nil,add_zero] at h
  refine ⟨[x],[],[y],[],List.Perm.refl _,?_,?_,?_⟩
  · simp only [mass_cons,mass_nil,add_zero]; linarith
  · simp only [mass_cons,mass_nil,add_zero]; linarith
  exact le_max_of_le_right (by simp only [mass_nil,mass_cons,add_zero]; linarith)

/-- A failed step still supplies a partition with controlled overflow. -/
theorem spill (hp : Packed v xs ν) (hbad : ¬ Packed v (xs ++ [x]) ν) :
    ∃ q w t u : List α, (xs ++ [x]).Perm (q ++ (w ++ (t ++ u))) ∧
      0 + mass v q ≤ ν - 135/1000000 ∧
      mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν) ∧
      ν + (mass v w + mass v t + mass v u) ≤
        mass v (xs ++ [x]) + v x + 135/1000000 ∧
      mass v u + mass v t/2 ≤ mass v (xs ++ [x]) - 499835/1000000 + 3/2*v x := by
  obtain ⟨q,w,t,u,perm,hq,he,hw⟩ := hp
  have hs : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (perm.map v).sum_eq
    simpa only [mass_append] using this
  have hc : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (perm.append_left [x])
  have hq' : ν - 135/1000000 < 0 + mass v q + v x := by
    by_contra! ha
    exact hbad ⟨x::q,w,t,u,hc,by rw [mass_cons]; linarith only [ha],he,hw⟩
  have hw' : max 0 (49997/100000 - ν) < mass v w + mass v t/2 + v x := by
    by_contra! ha
    exact hbad ⟨q,x::w,t,u,hc.trans List.perm_middle.symm,hq,he,
      by rw [mass_cons]; linarith only [ha]⟩
  have hb := le_max_right 0 (49997/100000 - ν)
  by_cases ht : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · refine ⟨q,w,x::t,u,?_,hq,by rw [mass_cons]; linarith only [ht],?_,?_⟩
    · apply hc.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a := x) (l₁ := q ++ w) (l₂ := t ++ u)).symm
    · simp only [mass_cons,mass_append,mass_nil]; linarith only [hs,hq']
    · simp only [mass_cons,mass_append,mass_nil]; linarith only [hs,hq',hw',hb]
  refine ⟨q,w,t,x::u,?_,hq,hw,?_,?_⟩
  · apply hc.trans
    simpa only [List.append_assoc,List.cons_append] using
      (List.perm_middle (a := x) (l₁ := q ++ w ++ t) (l₂ := u)).symm
  · simp only [mass_cons,mass_append,mass_nil]; linarith only [hs,hq']
  · simp only [mass_cons,mass_append,mass_nil]; linarith only [hs,hq',ht,hb]

theorem Packed.step (hp : Packed v xs ν)
    (h : mass v xs + 5/2*v x ≤ 582885/1000000) : Packed v (xs ++ [x]) ν := by
  by_contra hb
  obtain ⟨q,w,t,u,perm,hq,hw,_,he⟩ := spill hp hb
  refine hb ⟨q,w,t,u,perm,hq,?_,hw⟩
  simp only [mass_append,mass_cons,mass_nil] at he
  linarith only [h,he]

theorem failed_step (hp : Packed v xs ν) (hf : ¬ Packed v (xs ++ [x]) ν) :
    Hard (mass v (xs ++ [x])) (v x) := by
  unfold Hard
  simp only [mass_append,mass_cons,mass_nil]
  by_contra! h
  exact hf (hp.step (by linarith only [h]))

theorem lowLevel_pos {t : ℝ} (ht : 0 < t) (hr : t ≤ R) : 0 < lowLevel R t := by
  simp only [lowLevel,baseLevel,lt_min_iff]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem low_repair (hp : Packed v xs ν) (hD : D ≤ ceiling)
    (hr : R = D - mass v (xs ++ [x])) (hcut : 1065/1000*v x ≤ R)
    (hpos : 0 ≤ v x) (hx : v x ≤ 8321/100000) (hbad : Hard (mass v (xs ++ [x])) (v x))
    (hb : B ≤ lowLevel R (v x)) : Ready v (xs ++ [x]) ν B := by
  have hu : R ≤ 15/100 := by
    unfold ceiling at hD
    unfold Hard at hbad
    linarith only [hr,hD,hbad,hx]
  simp only [lowLevel,le_min_iff] at hb
  refine ready hD hr hu hb.1 ?_
  by_cases hg : Packed v (xs ++ [x]) ν
  · exact hg.elastic _
  obtain ⟨q,w,t,u,perm,hq,hw,hc,he⟩ := spill hp hg
  unfold ceiling at hD
  refine ⟨q,w,t,u,perm,hq,hw,Or.inr ⟨?_,?_,?_,?_⟩⟩
  · linarith only [hr,hD,hcut,hc,hpos]
  · linarith only [hr,hD,hcut,hx,he]
  · linarith only [hr,hD,he,hb.2.1]
  · linarith only [hr,hD,hc,he,hb.2.2]

theorem failed_small {t : ℝ} (hD : D ≤ ceiling) (hs : P+t ≤ D) (hh : Hard P t) :
    8/10000 < t := by
  unfold ceiling at hD
  unfold Hard at hh
  linarith

end WuChen.Pack
end
