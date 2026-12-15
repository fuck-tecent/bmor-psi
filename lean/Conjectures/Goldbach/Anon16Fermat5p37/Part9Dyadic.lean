import Conjectures.Goldbach.Anon16Fermat5p37.Part9Transfer
import Conjectures.Goldbach.Anon16Fermat5p37.Part9Masks

noncomputable section
namespace F537Curve
open NumberField IsDedekindDomain F513Half.Ideals
open scoped NumberField
local instance : Fact (Irreducible f) := ⟨irr⟩

open Polynomial F537Half F537Half.COverlap F537Half.CLocalTwo
open F537Half.LocalTwo (B up down upP)
local instance : IsDomain A := rationalDomain

def gapIndex : Disk → ℕ
  | .pole => 18
  | _ => 1

theorem switchRel {R I : Ideal A} {P : Pair} {m : ℕ} (h : Same (R*I) 1)
    (e : Same R (P.ideal^m) ∨ Same R ((bar P.ideal)^m)) :
    Same I (P.ideal^m) ∨ Same I ((bar P.ideal)^m) := by
  have hp := P.cancel.pow m
  rw [mul_pow,one_pow] at hp
  rcases e with e|e
  · exact .inr (h.cancel ((e.mul (Same.refl _)).trans hp))
  · rw [mul_comm] at hp
    exact .inl (h.cancel ((e.mul (Same.refl _)).trans hp))

theorem chart {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) :
    ∃ I : Ideal A, ∃ p H r, Origin I p H k r (gapIndex d) ∧
      (Same I (P.ideal^(2^n)) ∨ Same I ((bar P.ideal)^(2^n))) := by
  have e := c.classRel
  obtain ⟨hc,hx,hk,hd⟩ := h
  cases d with
  | pole =>
    obtain ⟨I,p,H,ho,hr⟩ := poleStart hc hk hd
    exact ⟨I,p,H,37,ho,switchRel hr e⟩
  | pos =>
    obtain ⟨p,H,ho⟩ := finiteStart hc hx hk hd.1 hd.2
    exact ⟨_,p,H,2,ho,e⟩
  | neg =>
    have hy : ‖((-y-1:ℚ):Padic 2)‖ ≤ (1:ℝ)/4 := by
      rw [show -y-1= -(y+1) by ring,Rat.cast_neg,norm_neg];exact hd.2
    obtain ⟨p,H,ho⟩ := finiteStart (y:=-y) (by rw [neg_sq];exact hc) hx hk hd.1 hy
    refine ⟨pt x (-y)*pt 1 (-1),p,H,2,ho,?_⟩
    have hm : bar (origin x y .neg) = pt x (-y)*pt 1 (-1) := by
      unfold origin bar
      rw [Ideal.map_mul];exact congrArg₂ (· * ·) (barPoint x y) (barPoint 1 1)
    rw [←hm]
    rcases e with e|e
    · right
      have hb := e.barMap
      unfold bar at *
      rwa [Ideal.map_pow] at hb
    · left
      have hb := e.barMap
      rw [show bar ((bar P.ideal)^(2^n)) = (bar (bar P.ideal))^(2^n) from Ideal.map_pow _ _ _,
        show bar (bar P.ideal) = P.ideal from doubleBar _] at hb
      exact hb

theorem chainData {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) :
    ∃ I : Ideal A, ∃ p H r, ∃ (L : Ideal A) (u : Integral),
      Origin I p H k r (gapIndex d) ∧ Good L ∧
      (Same L P.ideal ∨ Same L (bar P.ideal)) ∧ red u ≠ 0 ∧
      (∃ q : B[X], q.Monic ∧ u ∣ affine q) ∧
      (L.comap inc)^(2^n) = Ideal.span {u} * (I.comap inc) := by
  obtain ⟨I,p,H,r,ho,e⟩ := chart h c
  have hp := ho.2.2.1
  have hi := ho.2.2.2.2.1
  have hn : P.ideal * bar P.ideal ≠ ⊥ := by
    unfold bar Pair.ideal
    rw [F537Half.Ideals.pair_conj (f:=f) sep11 P.div,Ne,Ideal.span_singleton_eq_bot]
    exact fun he => P.mu.ne_zero (congrArg QuadraticAlgebra.re he)
  rcases e with e|e
  · obtain ⟨L,u,hL,hr,hu,hq,he⟩ :=
      liftPower hp hi (by positivity) (left_ne_zero_of_mul hn) e
    exact ⟨I,p,H,r,L,u,ho,hL,.inl hr,hu,hq,he⟩
  · obtain ⟨L,u,hL,hr,hu,hq,he⟩ :=
      liftPower hp hi (by positivity) (right_ne_zero_of_mul hn) e
    exact ⟨I,p,H,r,L,u,ho,hL,.inr hr,hu,hq,he⟩

/-- No class in this chain is divisible by 2^k from the center.
In the integral chart compare the first nonzero coefficient of the
normalized norm after killing the odd order of the special fiber. -/
theorem depth_bound {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) : n < k := by
  obtain ⟨I,p,H,r,L,u,ho,hL,_,hu,hq,he⟩ := chainData h c
  by_contra! hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  apply ho.not_deep (goodPower hL (2^m)) hu hq
  rw [pow_add,mul_comm (2^k : ℕ),pow_mul] at he
  exact (congrArg (fun J : Ideal Integral => J^(2^k)) (contractPow L (2^m))).trans he

open Local
local instance : CharZero B := baseZero

theorem profileCode (k n : ℕ) (d : Disk) :
    ∃ s : Finset ℕ, s ⊆ Finset.range 18 ∧
      (liftMask s).map down = target k n (gapIndex d) ∧
      (1+2*code s=1 ∨ 1+2*code s=loc (lastClass k d)) := by
  by_cases h : n+1=k
  · subst k
    have hf : ∃ s : Finset ℕ, s ⊆ Finset.range 18 ∧
        (liftMask s).map down = target (n+1) n 1 ∧
        (1+2*code s=1 ∨ 1+2*code s=loc (if n+1=1 then zOne else zTwo)) := by
      by_cases hn : n=0
      · subst n
        exact ⟨Finset.range 18,Finset.Subset.refl _,allRed,.inr codeOne.symm⟩
      refine ⟨selected,Finset.filter_subset _ _,?_,.inr ?_⟩
      · simp [target,hn,selectedRed]
      · simpa [hn] using codeTwo.symm
    cases d with
    | pos => exact hf
    | neg => exact hf
    | pole =>
      refine ⟨{17},by simp,?_,.inr codePole.symm⟩
      simp [liftRed,target,gapIndex]
  refine ⟨∅,Finset.empty_subset _,?_,.inl ?_⟩
  · simp [liftRed,target,h]
  · simp [Local.code]

theorem combineSquares {x y z : D} (hy : y ≠ 0) (h : IsSquare (y*x))
    (g : IsSquare (y/z)) : IsSquare (x/z) := by
  have e : y*x*(y/z)=y^2*(x/z) := by ring
  have t := (h.mul g).div (IsSquare.sq y)
  rw [e,mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)] at t
  exact t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem profileLift {L : Ideal A} {P : Pair} {q E : B[X]} {G : Integral}
    {s : Finset ℕ} (hs : s ⊆ Finset.range 18) (hq : q.Monic) (hpin : Pinned L q)
    (hP : Same L P.ideal ∨ Same L (bar P.ideal)) (a : Ready L q G E)
    (ht : Window 1 (q^exponent).natDegree (C G.norm.leadingCoeff*q^exponent)
      G.norm ((liftMask s).map down)) : IsSquare (loc P.value / (1+2*code s)) := by
  obtain ⟨E',he,hlo⟩ := ht
  rw [a.error,pow_one] at he
  have he' : E=E' := mul_left_cancel₀ (show (2:B[X]) ≠ 0 by norm_num) (add_left_cancel he)
  subst E'
  rw [liftRed] at hlo
  have hs' := windowSquare a.height a.vanish a.degree a.unit (liftDegree s)
    (liftEval hs) maskSmall (by rw [liftRed];exact hlo)
  exact combineSquares (signedNe hq) (sameSigned hq hpin hP) (imageSigned a hs' hq)

/-- At layers ≥ 2 the image is a local square. The last doubling into
layer two acts on the coefficient vector by the triangular halving
operator, hence the parity mask in zTwo. -/
theorem local_profile {x y : ℚ} {k n : ℕ} {d : Disk} {P : Pair}
    (h : Start x y k d) (c : Chain (origin x y d) n P) (hn : n < k) :
    IsSquare (loc P.value) ∨ IsSquare (loc P.value / loc (lastClass k d)) := by
  obtain ⟨I,p,H,r,L,u,ho,hL,hP,_,⟨l,hl,hlu⟩,he⟩ := chainData h c
  obtain ⟨_,_,_,q,_,_,_,_,hq,hpin,_⟩ := hL.normal
  obtain ⟨G,E,a⟩ := hpin.prepare hq
  have ht := a.window hq hpin ho hn (normUnit hl hlu) he
  obtain ⟨s,hs,hmask,hclass⟩ := profileCode k n d
  rw [←hmask] at ht
  have hsq := profileLift hs hq hpin hP a ht
  rcases hclass with heq|heq
  · left
    rwa [heq,div_one] at hsq
  · right
    rwa [heq] at hsq

theorem terminal {x y : ℚ} {k : ℕ} {d : Disk} (h : Start x y k d) :
    ∃ P : Pair, ¬ IsSquare P.value ∧
      (IsSquare (loc P.value) ∨ IsSquare (loc P.value / loc (lastClass k d))) := by
  let reached (n : ℕ) : Prop := ∃ P, Chain (origin x y d) n P
  have h0 : ∃ n, reached n := by
    obtain ⟨P,hP⟩ := represent _ (initial h)
    exact ⟨0,P,.base hP⟩
  have hb : ∀ n, reached n → n ≤ k := fun _ ⟨_,c⟩ => (depth_bound h c).le
  classical
  let n := Nat.findGreatest reached k
  obtain ⟨P,c⟩ : reached n := Nat.findGreatest_spec (hb _ (Classical.choose_spec h0))
    (Classical.choose_spec h0)
  refine ⟨P,?_,local_profile h c (depth_bound h c)⟩
  intro he
  have hnext : reached (n+1) := advance c (P.half he)
  exact Nat.not_succ_le_self n (Nat.le_findGreatest (hb _ hnext) hnext)

end F537Curve
