import Conjectures.Goldbach.FctQuartic.Part7Local
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.DyadicFive.Halving
open NumberField DyadicFive.Field
noncomputable section

variable {x y z g c : K} {i j : ℕ}

theorem vfour : V 10 4 := vtwo.sq.eq (by norm_num)

theorem V.norm (hx : V i (x-1)) : V 0 x := (hx.int.add vone).eq (by ring)

theorem V.unitMul (hx : V i (x-1)) (hy : V i (y-1)) : V i (x*y-1) :=
  ((hx.right hy.norm).add hy).eq (by ring)

theorem V.liftOdd (hx : V (i+i+1) (x^2-y^2)) (hi : i < 5) (hy : V 0 y) :
    V (i+i+2) (x^2-y^2) := by
  rw [sq_sub_sq,show i+i+1=i+(i+1) by omega] at hx
  have h : V (i+1) (x-y) := by
    rcases hx.split with h|h
    · exact (h.sub ((vtwo.down (by omega)).right hy)).eq (by ring)
    exact h
  have h' : V (i+1) (x+y) := (h.add ((vtwo.down (by omega)).right hy)).eq (by ring)
  rw [sq_sub_sq,show i+i+2=i+1+(i+1) by omega]
  exact h'.mul h

theorem oddObstruction (i : ℕ) (hi : i < 5) (hy : V 0 y)
    (h : V (i+i+2) (x^2-y^2-a^(i+i+1))) : False := by
  have hh : V (i+i+1) (x^2-y^2) :=
    ((h.down (by omega : i+i+1 ≤ i+i+2)).add (vpow _)).eq (by ring)
  exact exactPow _ (((hh.liftOdd hi hy).sub h).eq (by ring))

def PairSq (g : K) : Prop := ∃ x : K, g=x^2 ∨ g=5*x^2

theorem PairSq.approx (h : PairSq g) (hg : V 0 g) : ∃ x : K, V 10 (x^2-g) := by
  obtain ⟨x,h|h⟩ := h
  · exact ⟨x,(vzero _).eq (by rw [h]; ring)⟩
  · have h5 : V 10 ((5:K)-1) := vfour.eq (by norm_num)
    have hx : V 0 (x^2) := (hg.div h5).eq (by rw [h]; ring)
    exact ⟨x,(vfour.neg.right hx).eq (by rw [h]; ring)⟩

theorem PairSq.excl (h : PairSq g) (hg : V 0 g) (i : ℕ) (hi : i < 5)
    (hy : V 0 y) (he : V (i+i+2) (g-y^2-a^(i+i+1))) : False := by
  obtain ⟨x,hx⟩ := h.approx hg
  exact oddObstruction i hi hy (((hx.down (by omega)).add he).eq
    (show _ = x^2-y^2-a^(i+i+1) by ring))

theorem PairSq.square (h : PairSq g) (hg : V 11 (g-1)) : ∃ x : K, x^2=g := by
  obtain ⟨x,h|h⟩ := h
  · exact ⟨x,h.symm⟩
  have h5 : V 10 ((5:K)-1) := vfour.eq (by norm_num)
  have he : V (5+5) (x^2-1^2) :=
    (((hg.down (by decide : 10 ≤ 11)).sub h5).div h5).eq (by rw [h]; ring)
  have hx := (close (by decide) vone he).divpow (i:=5) (j:=0)
  rw [a_relation] at hx
  have hxx : V 11 (5*(x^2-1)) :=
    ((vfour.mul hx.even).left (vnat 5)).eq (by ring)
  apply False.elim
  exact exactPow 10 ((hg.sub hxx).eq (by rw [h,show a^10=(a^5)^2 by ring,a_relation]; ring))

-- Distinguish the independent units by their first odd coefficient.
set_option maxHeartbeats 1200000 in
theorem classSign (h : Class g) (hc : V 1 (c-1)) (hg : V 4 (g-c^2)) :
    PairSq g ∨ PairSq (-g) := by
  have gi : V 0 g := (hg.int.add (hc.norm.pow 2)).eq (by ring)
  have g1 : V 1 (g-1) :=
    ((hg.down (by decide : 1 ≤ 4)).add (hc.unitMul hc)).eq (by ring)
  have aux (d : K) (hi : V 0 d) (ht : V 2 (d-1-a) ∨ V 4 (d-(1+a)^2-a^3))
      (hp : PairSq (d*g)) : False := by
    have hdg := gi.left hi
    rcases ht with ht|ht
    · apply hp.excl hdg 0 (by decide) hc.norm
      have h2 := hg.down (by decide : 2 ≤ 4)
      exact (((ht.right gi).add ((va.mul g1).down (by decide : 2 ≤ 1+1))).add h2).eq (by ring)
    · apply hp.excl hdg 1 (by decide) (hc.norm.left (vone.add va.int))
      exact (((ht.right gi).add (((vpow 3).mul g1).down (by decide : 4 ≤ 3+1))).add
        (hg.left ((vone.add va.int).pow 2))).eq (by ring)
  have ve : V 2 (emb e-1-a) := (vtwo.neg.down (by decide : 2 ≤ 5)).eq
    (by unfold e; rw [map_sub,map_one,embA]; ring)
  have vf : V 4 (emb f-(1+a)^2-a^3) :=
    ((vtwo.down (by decide : 4 ≤ 5)).neg.right (vone.add va.int)).eq
      (by unfold f; rw [map_sub,map_add,map_pow,map_pow,map_one,embA]; ring)
  have vef : V 2 (emb (e*f)-1-a) := by
    have hf : V 2 (emb f-1) :=
      (((vpow 2).add ((vpow 3).down (by decide : 2 ≤ 3))).sub
        (vtwo.down (by decide))).eq (by unfold f; rw [map_sub,map_add,map_pow,map_pow,map_one,embA]; ring)
    exact ((hf.left (vint e)).add ve).eq (by rw [map_mul]; ring)
  have kill (d : 𝓞 K) (ht : V 2 (emb d-1-a) ∨ V 4 (emb d-(1+a)^2-a^3))
      (hp : PairSq (emb d*g) ∨ PairSq (-(emb d*g))) : False := by
    rcases hp with hp|hp
    · exact aux _ (vint d) ht hp
    rw [←neg_mul] at hp
    refine aux _ (vint d).neg ?_ hp
    rcases ht with ht|ht
    · left; exact (ht.sub ((vtwo.down (by decide : 2 ≤ 5)).right (vint d))).eq (by ring)
    · right; exact (ht.sub ((vtwo.down (by decide : 4 ≤ 5)).right (vint d))).eq (by ring)
  obtain ⟨u,z,hu,hz⟩ := h
  obtain ⟨w,hw⟩ := unit_cases u hu
  have pass (d : 𝓞 K) (hd : u=d*w^2 ∨ u= -(d*w^2)) :
      PairSq (emb d*g) ∨ PairSq (-(emb d*g)) := by
    change g=emb u*z^2 ∨ g=5*emb u*z^2 at hz
    rcases hd with hd|hd
    · left; refine ⟨emb d*emb w*z,?_⟩
      rcases hz with hz|hz
      · left; rw [hz,hd,map_mul,map_pow]; ring
      · right; rw [hz,hd,map_mul,map_pow]; ring
    · right; refine ⟨emb d*emb w*z,?_⟩
      rcases hz with hz|hz
      · left; rw [hz,hd,map_neg,map_mul,map_pow]; ring
      · right; rw [hz,hd,map_neg,map_mul,map_pow]; ring
  rcases hw with h|h|h|h|h|h|h|h
  · simpa using pass 1 (by rw [one_mul]; exact .inl h)
  · simpa using pass 1 (by rw [one_mul]; exact .inr h)
  · exact (kill e (.inl ve) (pass e (.inl h))).elim
  · exact (kill e (.inl ve) (pass e (.inr h))).elim
  · exact (kill f (.inr vf) (pass f (.inl h))).elim
  · exact (kill f (.inr vf) (pass f (.inr h))).elim
  · exact (kill (e*f) (.inl vef) (pass _ (.inl h))).elim
  · exact (kill (e*f) (.inl vef) (pass _ (.inr h))).elim

set_option maxHeartbeats 600000 in
theorem classPair (h : Class g) (hc : V 1 (c-1)) (hg : V 6 (g-c^2)) : PairSq g := by
  rcases classSign h hc (hg.down (by decide)) with hp|hp
  · exact hp
  have gi : V 0 g := (hg.int.add (hc.norm.pow 2)).eq (by ring)
  have hh : V 1 (g+1) := ((hg.down (by decide : 1 ≤ 6)).add
    ((hc.unitMul hc).add (vtwo.down (by decide)))).eq (by ring)
  exact (hp.excl gi.neg 2 (by decide) hc.norm
    ((hg.sub ((vtwo.mul hh).down (by decide : 6 ≤ 5+1))).eq (by norm_num; rw [a_relation]; ring))).elim

theorem classSquare (h : Class g) (hg : V 11 (g-1)) : ∃ x : K, x^2=g :=
  (classPair h (c:=1) (by simpa using vzero 1)
    ((hg.down (by decide : 6 ≤ 11)).eq (by ring))).square hg

end
end FctQuarticProof.DyadicFive.Halving
