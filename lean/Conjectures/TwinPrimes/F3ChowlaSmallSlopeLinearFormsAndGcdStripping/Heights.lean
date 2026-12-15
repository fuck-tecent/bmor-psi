import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SixZero
import Mathlib.Tactic.Choose

/- SixPartition.lean -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {r v x y : ℕ} {B : CrtBase} {R : R3} {T : Finset CrtIndex}

/-- Conditions before removing the primes dividing both coefficients.
All these conditions are independent of the two variable columns. -/
def IndexOK (r v x y : ℕ) (B : CrtBase) (R : R3) (i : CrtIndex) : Prop :=
  i.1 ≠ (0,0) ∧ i.1 ∈ basisBox x ×ˢ basisBox y ∧ i.2.natDegree = v ∧
  ∃ S : Finset R3, i.2 = ∏ P ∈ S,P ∧
    ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ IsCoprime P R ∧ B P ≠ 0

def restore (U : R3) (j : CrtIndex) : CrtIndex := (Frame.liftPair U j.1, U*j.2)

structure Reduced (r v x y : ℕ) (B : CrtBase) (R U : R3) (j : CrtIndex)
    (I : Finset R3) : Prop where
  hm : U.Monic
  hd : U.natDegree ≤ v
  hc : IsCoprime j.2 U
  hn : j.1 ≠ (0,0)
  valid : CrtValid r (v-U.natDegree) (x-U.natDegree) (y-U.natDegree) B R j I

theorem trim_one {i : CrtIndex} (hi : IndexOK r v x y B R i) :
    ∃ U j I, restore U j = i ∧ Reduced r v x y B R U j I := by
  rcases i with ⟨⟨c,d⟩,Y⟩
  obtain ⟨hne,hbox,hy,S,hprod,hS⟩ := hi
  change Y.natDegree = v at hy
  obtain ⟨T,D,U,A,c₀,d₀,_,hD,_,_,_,hA,hY,hu,ha,hc,h₁,h₂,hbox',hn⟩ :=
    countTrim_pair (fun P hP => ⟨(hS P hP).1,(hS P hP).2.1⟩) hprod
      (show (c,d) ∈ basisBox x ×ˢ basisBox y from hbox)
  have hv : U.natDegree+A.natDegree = v := by rwa [← hu.natDegree_mul ha,← hY]
  have hs (P : R3) (hp : P ∈ D) : P ∈ S := sdiff_subset (hD ▸ hp : P ∈ S \ T)
  refine ⟨U,((c₀,d₀),A),D,Prod.ext (Prod.ext h₁.symm h₂.symm) hY.symm,?_⟩
  refine ⟨hu,by omega,hc.symm,?_,hbox',hA,?_,?_,?_,?_,hn⟩
  · intro he
    have he' : (c₀,d₀) = ((0:R3),0) := he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    apply hne
    exact Prod.ext (h₁.trans (mul_zero _)) (h₂.trans (mul_zero _))
  · rw [← hA]
    omega
  · intro P hp
    obtain ⟨hm,hi,hd,_⟩ := hS _ (hs P hp)
    exact ⟨hm,hi,hd⟩
  · exact fun P hp => (hS _ (hs P hp)).2.2.2.1
  · exact fun P hp => (hS _ (hs P hp)).2.2.2.2

/-- A lift recovers the original row. Thus one selected decomposition per
row suffices, without counting different possible witnesses as new indices. -/
theorem trim_partition (ht : ∀ i ∈ T, IndexOK r v x y B R i) :
    ∃ (U : Finset R3) (A : R3 → Finset CrtIndex) (I : R3 → CrtIndex → Finset R3),
      (∀ P ∈ U, P.Monic ∧ P.natDegree ≤ v) ∧
      (∀ P ∈ U, ∀ j ∈ A P, restore P j ∈ T ∧ Reduced r v x y B R P j (I P j)) ∧
      ∀ f : CrtIndex → ℂ, ∑ i ∈ T, f i = ∑ P ∈ U, ∑ j ∈ A P, f (restore P j) := by
  choose! cut red sub h using (fun i hi => trim_one (ht i hi))
  let U := T.image cut
  let A := fun P => (T.filter fun i => cut i = P).image red
  have hu (P : R3) (hp : P ∈ U) : P.Monic ∧ P.natDegree ≤ v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨(h i hi).2.hm,(h i hi).2.hd⟩
  have ha (P : R3) (j : CrtIndex) (hj : j ∈ A P) :
      restore P j ∈ T ∧ Reduced r v x y B R P j (sub (restore P j)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    rw [(h i hit).1]
    exact ⟨hit,(h i hit).2⟩
  refine ⟨U,A,fun P j => sub (restore P j),hu,fun P _ => ha P,?_⟩
  intro f
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ T, cut i ∈ U from
    fun i hi => mem_image_of_mem cut hi) f]
  refine sum_congr rfl fun P _ => ?_
  have he (i : CrtIndex) (hi : i ∈ T.filter (fun j => cut j = P)) :
      restore P (red i) = i := by
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    exact (h i hit).1
  have hinj : Set.InjOn red (↑(T.filter (fun i => cut i = P)) : Set CrtIndex) :=
    fun i hi j hj e => (he i hi).symm.trans ((congrArg (restore P) e).trans (he j hj))
  unfold A
  rw [sum_image hinj]
  exact sum_congr rfl fun i hi => congrArg f (he i hi).symm

end
end Chowla06.Dual

/- SixLayer.lean -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

/-- Numerical data for the two-column argument. -/
structure Layer (D : Frame) (n d e r k : ℕ) : Prop where
  wind : Window n d e r
  order : e ≤ d
  hr : 100 ≤ r
  hk : k = r/1000
  hq : D.q.natDegree ≤ 6*k
  hs : 200*n ≤ r*r
  hw : D.l+D.w = wideA n d e r+1
  hl : D.l ≤ D.w
  cost : D.δ + D.modulus.natDegree = boundCost n d e r k D.q.natDegree

namespace Frame
variable (D : Frame)

def clipped (T : Finset CrtIndex) (J : CrtIndex → Finset R3) (U : R3)
    (t : R3 × R3) : ℂ :=
  if t.1 ≠ 0 ∧ t.1.natDegree ≤ D.l then D.series T J U t else 0

def entry (E F : R3) (i : CrtIndex) (I A : R3) :=
  D.raw i.2 I A E F i.1

def ready (E F : R3) (i : CrtIndex) (I A : R3) : Prop :=
  D.Limits i.2 i.1 ∧ D.Valid i.2 E F A ∧
    i.2 ∣ I*(D.q^3*(D.p*derivative i.2)^2*(W E F)^2*D.L^2*D.M^2)-1

end Frame

variable {D : Frame} {n d e r k : ℕ} {T : Finset CrtIndex}
  {J : CrtIndex → Finset R3} {U : R3}

theorem Layer.single (H : Layer D n d e r k) (hu : U.natDegree ≤ wideV d e r)
    (ht : ∀ i ∈ T, Reduced r (wideV d e r)
      (coeffLen n d e r k D.l 0) (coeffLen n d e r k D.w 0) D.base D.modulus U i (J i)) :
    (∑ t ∈ columnBox D.l D.w, ‖D.clipped T J U t‖)*3^(2*r) ≤
      (3:ℝ)^(wideA n d e r+(wideV d e r-U.natDegree)+(D.w-D.l+2)/3) := by
  have hv (i : CrtIndex) (hi : i ∈ T) :
      CrtValid r (wideV d e r-U.natDegree)
        (coeffLen n d e r k D.l U.natDegree) (coeffLen n d e r k D.w U.natDegree)
        D.base D.modulus i (J i) := (ht i hi).valid
  rcases Nat.eq_zero_or_pos (coeffLen n d e r k D.w U.natDegree) with hy|hy
  · have hB := VarBudget.of_window H.wind H.order H.hr H.hk H.hq H.hw H.hl hu
      (Nat.zero_le _) (Nat.zero_le _)
    rw [hy] at hB
    have h0 (i : CrtIndex) (hi : i ∈ T) :
        CrtValid r (wideV d e r-U.natDegree) (coeffLen n d e r k D.l U.natDegree) 0
          D.base D.modulus i (J i) := by rw [← hy]; exact hv i hi
    have hz : D.l ≤ n := by
      have h := H.hw
      unfold wideA a s Window.v at h
      have hpos := H.wind.pos
      have := H.wind.budget
      omega
    apply mass_short (by have := H.hr; omega) H.hw
    intro t _
    rw [Frame.clipped]
    split
    next h =>
      exact zero_sum hB H.hr H.hs (H.wind.varSizes D.l U.natDegree 0 D.q.natDegree k).2.1
        h0 (fun i hi => (ht i hi).hn) _ (fun _ _ => D.coeff_bound _ _ _)
        h.1 (h.2.trans hz) t.2
    next => rw [norm_zero,zero_mul]; positivity
  · have hpoint (t : R3 × R3) : ‖D.clipped T J U t‖ ≤ ‖D.series T J U t‖ := by
      unfold Frame.clipped
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    refine (mul_le_mul_of_nonneg_right (sum_le_sum (s := columnBox D.l D.w)
      (fun t _ => hpoint t)) (by positivity : (0:ℝ) ≤ 3^(2*r))).trans ?_
    exact mass_long H.wind H.order H.hr H.hk H.hq H.hs H.hw H.hl hu hy _
      D.modulus_monic.ne_zero H.cost (fun X Y => D.series_on hv U X.val Y.val)

/-- No assumption about extending rows off the original locus. The only
representation required is the original residue sum, before trimming. -/
theorem Layer.aggregate (H : Layer D n d e r k) {S : Finset R3}
    (ht : ∀ i ∈ T, IndexOK r (wideV d e r) (coeffLen n d e r k D.l 0)
      (coeffLen n d e r k D.w 0) D.base D.modulus i)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = D.l ∧ F.natDegree = D.w)
    (f : R3 → ℂ)
    (hrep : ∀ Z ∈ S, ∀ E F : R3, W E F = Z → E.natDegree = D.l → F.natDegree = D.w →
      ∃ I A : CrtIndex → R3, (∀ i ∈ T, D.ready E F i (I i) (A i)) ∧
        f Z = ∑ i ∈ T, D.entry E F i (I i) (A i)) :
    (∑ Z ∈ S, ‖f Z‖)*3^(2*r) ≤
      ((wideV d e r+1:ℕ):ℝ)*(3:ℝ)^(wideA n d e r+wideV d e r+1) := by
  obtain ⟨V,B,J,hV,hB,hf⟩ := trim_partition ht
  apply mass_lift (b := (D.w-D.l+2)/3) (U := V) (by omega)
    (fun P hp => (hV P hp).2) hS f (fun P => D.clipped (B P) (J P) P)
  · intro Z hz t he hl hw
    obtain ⟨I,A,hdata,heq⟩ := hrep Z hz t.1 t.2 he hl hw
    rw [heq,hf]
    refine sum_congr rfl fun P hp => ?_
    have hE : t.1 ≠ 0 := (basis_ne (hS Z hz).1 he).1
    rw [Frame.clipped,ite_eq_left ⟨hE,hl.le⟩]
    symm
    refine D.series_eq (fun i hi => (hB P hp i hi).2.valid)
      (hV P hp).1 (fun i => I (restore P i)) (fun i => A (restore P i)) ?_
    intro i hi
    obtain ⟨hmem,hr⟩ := hB P hp i hi
    obtain ⟨hm,hv,hI⟩ := hdata _ hmem
    exact ⟨hm,hv,hr.hc,hI⟩
  · exact fun P hp => H.single (hV P hp).2 (fun i hi => (hB P hp i hi).2)

end
end Chowla06.Dual

/- SixRaw.lean -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

def asMonic (P : R3) : {p : R3 // p.Monic} :=
  if h : P.Monic then ⟨P,h⟩ else ⟨1,monic_one⟩

theorem asMonic_of_monic {P : R3} (h : P.Monic) : asMonic P = ⟨P,h⟩ := by
  rw [asMonic, dite_eq_left h]

namespace Frame
variable (D : Frame)

def remSum (Y Z : R3) := dualRemainder D.p D.M D.L D.a D.b (asMonic Z,asMonic Y) D.χ

def params (x y : ℕ) := ((basisBox x) ×ˢ (basisBox y)).erase ((0:R3),(0:R3))

def inputs (x y : ℕ) (Y : Finset R3) := params x y ×ˢ Y

/-- Data attached to a prime product in the second band. -/
structure RightBand (r v : ℕ) (Y : R3) : Prop where
  hm : Y.Monic
  hd : Y.natDegree = v
  hp : IsCoprime D.p Y
  primes : ∃ I : Finset R3, Y = ∏ P ∈ I,P ∧
    ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧
      IsCoprime P D.modulus ∧ D.base P ≠ 0

structure Denom (Z Y : R3) : Prop where
  sep : IsCoprime (Z*Y) (derivative (Z*Y))
  left : IsCoprime (Z*Y) D.M
  right : IsCoprime Y D.L
  axis : IsCoprime (Z*Y) (D.p*D.q)
  small : IsCoprime (D.M*D.q^3) D.p

structure Freq : Prop where
  hp : D.p.natDegree ≤ D.j
  hn : D.j + 3*D.q.natDegree ≤ D.N
  hχ : ∀ x : V3 D.N, (∃ v : R3, v.degree < ↑D.j ∧ x.val = D.q^3*v) → D.χ x = 1

variable {D} {x y r v : ℕ} {E F Y Z : R3} {S : Finset R3}

theorem right_indices (hs : ∀ Y ∈ S, D.RightBand r v Y) (x y : ℕ) :
    ∀ i ∈ inputs x y S, IndexOK r v x y D.base D.modulus i := by
  intro i hi
  obtain ⟨ht,hy⟩ := mem_product.mp hi
  obtain ⟨hn,hb⟩ := mem_erase.mp ht
  exact ⟨hn,hb,(hs _ hy).hd,(hs _ hy).primes⟩

theorem Denom.both (h : D.Denom Z Y) :
    IsCoprime (D.M*D.q^3) ((Z*Y)^2*(D.p*Y)) := by
  have ht : IsCoprime (D.M*D.q^3) (Z*Y) :=
    h.left.symm.mul_left h.axis.of_mul_right_right.symm.pow_left
  exact ht.pow_right.mul_right (h.small.mul_right ht.of_mul_right_right)

theorem nonzero_value {t : R3 × R3} (hz : W E F ≠ 0) :
    basisValue E F t ≠ 0 ↔ t ≠ (0,0) := by
  constructor
  · rintro h rfl
    exact h (by simp [basisValue])
  · intro h he
    apply h
    apply basis_unique hz rfl
    change basisValue E F t = basisValue E F (0,0)
    rw [he]
    simp [basisValue]

theorem raw_sum (hz : W E F ≠ 0) (hxy : basisParams E F
    (basisLength (W E F) Y D.p D.j) = basisBox x ×ˢ basisBox y)
    (I A : R3) :
    (∑ t ∈ basisSet (W E F) Y D.p D.q E F D.j D.χ,
      basisPhase (W E F) Y D.M D.L D.a D.b D.p I A E F t) =
      ∑ t ∈ params x y, D.raw Y I A E F t := by
  have hf : basisSet (W E F) Y D.p D.q E F D.j D.χ =
      (params x y).filter (fun t => D.hit Y t E F) := by
    ext t
    rw [basisSet,hxy,params,mem_filter,mem_filter,mem_erase]
    dsimp only [hit]
    rw [nonzero_value hz]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  rw [hf,sum_filter]
  rfl

theorem raw_one (hf : D.Freq) (hz : (W E F).Monic) (hd : (W E F).natDegree = D.z)
    (he : E.natDegree = D.l) (hw : F.natDegree = D.w) (hmod : D.l % 3 ≠ D.w % 3)
    (hy : D.RightBand r v Y) (hc : D.Denom (W E F) Y)
    (hxy : basisParams E F (basisLength (W E F) Y D.p D.j) = basisBox x ×ˢ basisBox y)
    (hlimit : ∀ t ∈ params x y, D.Limits Y t) :
    ∃ I A : R3, (∀ t ∈ params x y, D.ready E F (t,Y) I A) ∧
      D.remSum Y (W E F) = ∑ t ∈ params x y, D.raw Y I A E F t := by
  have hdeg : E.natDegree % 3 ≠ F.natDegree % 3 := by rwa [he,hw]
  obtain ⟨I,A,hi,ha,hval⟩ := dualRemainder_basis hz hy.hm D.hp hc.sep hc.left
    hc.right hc.axis rfl hdeg D.a D.b D.χ hf.hp hf.hn hf.hχ
  refine ⟨I,A,fun t ht => ⟨hlimit _ ht,⟨hz,hd,he.le,hw.le,hc.both,ha⟩,hi⟩,?_⟩
  rw [remSum,asMonic_of_monic hz,asMonic_of_monic hy.hm,hval]
  exact raw_sum hz.ne_zero hxy I A

theorem raw_many (hf : D.Freq) (hz : (W E F).Monic) (hd : (W E F).natDegree = D.z)
    (he : E.natDegree = D.l) (hw : F.natDegree = D.w) (hmod : D.l % 3 ≠ D.w % 3)
    (hy : ∀ Y ∈ S, D.RightBand r v Y) (hc : ∀ Y ∈ S, D.Denom (W E F) Y)
    (hxy : ∀ Y ∈ S, basisParams E F (basisLength (W E F) Y D.p D.j) = basisBox x ×ˢ basisBox y)
    (hlimit : ∀ Y ∈ S, ∀ t ∈ params x y, D.Limits Y t) :
    ∃ I A : CrtIndex → R3, (∀ i ∈ inputs x y S, D.ready E F i (I i) (A i)) ∧
      (∑ Y ∈ S, D.remSum Y (W E F)) =
        ∑ i ∈ inputs x y S, D.entry E F i (I i) (A i) := by
  choose! I A hv using (fun Y hY => raw_one hf hz hd he hw hmod (hy Y hY)
    (hc Y hY) (hxy Y hY) (hlimit Y hY))
  refine ⟨fun i => I i.2,fun i => A i.2,?_,?_⟩
  · intro i hi
    obtain ⟨ht,hY⟩ := mem_product.mp hi
    exact (hv _ hY).1 _ ht
  · rw [inputs,sum_product,sum_comm (s := params x y)]
    exact sum_congr rfl fun Y hY => (hv Y hY).2

end Frame
end
end Chowla06.Dual

/- SixHeight.lean -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {n d e r k : ℕ} {D : Frame} {Y Z E F : R3}

structure Height (D : Frame) (n d e r k : ℕ) : Prop extends Layer D n d e r k where
  hj : D.j = resLength r (m n d e r) k
  hd : D.δ = boundDelta n d e r k
  hp : D.p.natDegree = r
  hmod : D.l % 3 ≠ D.w % 3
  freq : D.Freq

theorem sizes (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000) :
    let j := resLength r (m n d e r) k
    let δ := boundDelta n d e r k
    δ ≤ wideA n d e r ∧ δ + j < 2*(wideA n d e r + wideV d e r) ∧
      wideA n d e r ≤ n := by
  have hb := H.budget
  have ht := H.wide_total
  have hδ := (H.boundWindow_delta hr hk).2
  have he := H.witness.2.2.1
  dsimp only
  simp only [wideA,wideV,a,s,Window.v,Δ,m,resLength] at ⊢ he
  omega

namespace Height

theorem hz (H : Height D n d e r k) : D.z = wideA n d e r := by
  have := D.hzw
  have := H.hw
  omega

theorem param_limits (H : Height D n d e r k) (hy : D.RightBand r (wideV d e r) Y)
    (t : R3 × R3) (ht : t ∈ Frame.params (coeffLen n d e r k D.l 0)
      (coeffLen n d e r k D.w 0)) : D.Limits Y t := by
  have h0 := (sizes H.wind H.hr H.hk).2.1
  have hs : D.δ+D.j < D.size Y := by
    rw [Frame.size,H.hz,hy.hd,H.hd,H.hj]
    omega
  have hm : D.size Y = 2*(wideA n d e r+wideV d e r)+(r+wideV d e r) := by
    rw [Frame.size,H.hz,D.hp.natDegree_mul hy.hm,H.hp,hy.hd]
  have hbox (x : R3) (l : ℕ) (hx : x ∈ basisBox (coeffLen n d e r k l 0)) :
      x = 0 ∨ 3*x.natDegree+l+D.j < D.size Y := by
    by_cases h : x = 0
    · exact Or.inl h
    right
    have hz' := (natDegree_lt_iff_degree_lt h).mpr ((basisBox_mem _ _).mp hx)
    unfold coeffLen wideLen at hz'
    rw [H.hj,hm]
    omega
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_erase.mp ht).2
  exact ⟨hy.hm,hy.hp,hs,hbox _ _ h₁,hbox _ _ h₂⟩

theorem param_boxes (H : Height D n d e r k) (hz : Z.Monic) (hd : Z.natDegree = D.z)
    (he : E.natDegree = D.l) (hw : F.natDegree = D.w)
    (hy : D.RightBand r (wideV d e r) Y) :
    basisParams E F (basisLength Z Y D.p D.j) =
      basisBox (coeffLen n d e r k D.l 0) ×ˢ basisBox (coeffLen n d e r k D.w 0) := by
  rw [basisLength,D.hp.natDegree_mul hy.hm,hz.natDegree_mul hy.hm,
    H.hp,hy.hd,hd,H.hz,H.hj,basisParams,he,hw]
  rfl

/-- Low-frequency estimate at a single reduced height, now for the
actual dual remainder. The second modulus is summed before taking norms. -/
theorem estimate (H : Height D n d e r k) (S T : Finset R3)
    (hS : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧
      ∃ E F : R3, W E F = Z ∧ E.natDegree = D.l ∧ F.natDegree = D.w)
    (hT : ∀ Y ∈ T, D.RightBand r (wideV d e r) Y)
    (hc : ∀ Z ∈ S, ∀ Y ∈ T, D.Denom Z Y) :
    (∑ Z ∈ S, ‖∑ Y ∈ T, D.remSum Y Z‖)*3^(2*r) ≤
      ((wideV d e r+1:ℕ):ℝ)*(3:ℝ)^(wideA n d e r+wideV d e r+1) := by
  refine H.toLayer.aggregate (Frame.right_indices hT _ _)
    (fun Z hz => ⟨(hS Z hz).1.ne_zero,(hS Z hz).2.2⟩) (fun Z => ∑ Y ∈ T,D.remSum Y Z) ?_
  rintro _ hZ E F rfl he hw
  obtain ⟨hz,hd,_⟩ := hS _ hZ
  rw [← H.hz] at hd
  exact Frame.raw_many H.freq hz hd he hw H.hmod hT (hc _ hZ)
    (fun _ hy => H.param_boxes hz hd he hw (hT _ hy)) (fun _ hy => H.param_limits (hT _ hy))

end Height
end
end Chowla06.Dual

/- SixAllHeights.lean -/
namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {n d e r k A : ℕ} {S T : Finset R3}

def HasHeight (A l w : ℕ) (Z : R3) : Prop :=
  l+w = A+1 ∧ l ≤ w ∧ l % 3 ≠ w % 3 ∧
    ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w

theorem find_height {Z : R3} (hm : Z.Monic) (hd : Z.natDegree = A)
    (hs : IsCoprime Z (derivative Z)) :
    ∃ l, HasHeight A l (A+1-l) Z := by
  obtain ⟨E,F,hw,hl,hmod⟩ := basisReduce hm.ne_zero (squarefree_W_exists _ hs)
  obtain ⟨he,hf⟩ := basis_ne hm.ne_zero hw
  have h := W_natDegree_add_one he hf hmod
  rw [hw,hd] at h
  refine ⟨E.natDegree,?_⟩
  rw [show A+1-E.natDegree = F.natDegree by omega]
  exact ⟨h.symm,hl,hmod,E,F,hw,rfl,rfl⟩

theorem sum_heights (hS : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = A ∧ IsCoprime Z (derivative Z))
    (f : R3 → ℂ) {B c : ℝ} (hB : 0 ≤ B)
    (hu : ∀ l w, l+w = A+1 → l ≤ w → l % 3 ≠ w % 3 →
      ∀ V ⊆ S, (∀ Z ∈ V, ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w) →
      (∑ Z ∈ V, ‖f Z‖)*c ≤ B) :
    (∑ Z ∈ S, ‖f Z‖)*c ≤ ((A+2:ℕ):ℝ)*B := by
  choose! u h using (fun Z hz => find_height (hS Z hz).1 (hS Z hz).2.1 (hS Z hz).2.2)
  have hm (Z : R3) (hz : Z ∈ S) : u Z ∈ range (A+2) := by
    have := (h Z hz).1
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hm, sum_mul]
  refine (sum_le_card_nsmul _ _ B ?_).trans_eq (by rw [card_range,nsmul_eq_mul])
  intro l _
  rcases (S.filter fun Z => u Z = l).eq_empty_or_nonempty with he|⟨Z,hz⟩
  · rw [he,sum_empty,zero_mul]
    exact hB
  obtain ⟨hz',hl⟩ := mem_filter.mp hz
  have hs := h Z hz'
  rw [hl] at hs
  apply hu _ _ hs.1 hs.2.1 hs.2.2.1 _ (filter_subset _ _)
  intro Z hZ
  obtain ⟨hZ',heq⟩ := mem_filter.mp hZ
  have hh := h Z hZ'
  rw [heq] at hh
  exact hh.2.2.2

/-- Data of a low-frequency character and two moduli pools. No size
assumption about the pools is needed for this absolute bound. -/
structure Scene (n d e r k : ℕ) where
  H : Window n d e r
  he : e ≤ d
  hr : 100 ≤ r
  hk : k = r/1000
  hs : 200*n ≤ r*r
  M : R3
  L : R3
  p : R3
  q : R3
  a : R3
  b : R3
  χ : AddChar (V3 (n-d-e)) ℂ
  hm : M.Monic
  hp : p.Monic
  hq : q.Monic
  dm : M.natDegree = e
  dp : p.natDegree = r
  dq : q.natDegree ≤ 6*k
  ha : a.natDegree ≤ n-d-e + M.natDegree
  hχ : ∀ x : V3 (n-d-e), (∃ v : R3,
    v.degree < dualLength r (m n d e r) k ∧ x.val = q*v) → χ x = 1

namespace Scene
variable (s : Scene n d e r k)

def frame {l w : ℕ} (h : l+w = wideA n d e r+1) : Frame where
  N := n-d-e
  j := resLength r (m n d e r) k
  δ := boundDelta n d e r k
  l := l
  w := w
  z := wideA n d e r
  M := s.M
  L := s.L
  p := s.p
  q := s.q
  a := s.a
  b := s.b
  χ := s.χ
  hm := s.hm
  hp := s.hp
  hq := s.hq
  ha := s.ha
  hzw := h.symm
  hδ := (sizes s.H s.hr s.hk).1
  hN := by unfold boundDelta; omega

theorem isHeight {l w : ℕ} (h : l+w = wideA n d e r+1) (hl : l ≤ w)
    (hmod : l % 3 ≠ w % 3) : Height (s.frame h) n d e r k := by
  obtain ⟨_,hn,hj⟩ := resLength_window s.H s.hr s.hk s.dq
  refine ⟨⟨s.H,s.he,s.hr,s.hk,s.dq,s.hs,h,hl,?_⟩,rfl,rfl,s.dp,hmod,?_,hn,?_⟩
  · rw [(s.frame h).modulus_degree]
    dsimp only [frame,boundCost]
    rw [s.dp,s.dm]
  · exact s.dp.le.trans hj
  · exact resLength_annihilator s.hr s.hk s.dq s.χ s.hχ

def okRight (Y : R3) : Prop :=
  Y.Monic ∧ Y.natDegree = wideV d e r ∧ IsCoprime s.p Y ∧
  ∃ I : Finset R3, Y = ∏ P ∈ I,P ∧
    ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧
      IsCoprime P ((s.p*(s.M*s.q^3))^2) ∧
      crtPhaseBase (s.q^3*s.p^2*s.L^2*s.M^2) (W (s.M*s.L*s.p) (s.M*s.b-s.L*s.a)) P ≠ 0

def okPair (Z Y : R3) : Prop :=
  IsCoprime (Z*Y) (derivative (Z*Y)) ∧ IsCoprime (Z*Y) s.M ∧
  IsCoprime Y s.L ∧ IsCoprime (Z*Y) (s.p*s.q) ∧ IsCoprime (s.M*s.q^3) s.p

theorem estimate (hS : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧
    IsCoprime Z (derivative Z)) (hT : ∀ Y ∈ T, s.okRight Y)
    (hc : ∀ Z ∈ S, ∀ Y ∈ T, s.okPair Z Y) :
    (∑ Z ∈ S, ‖∑ Y ∈ T, dualRemainder s.p s.M s.L s.a s.b (asMonic Z,asMonic Y) s.χ‖)*
        3^(2*r) ≤
      ((wideA n d e r+2:ℕ):ℝ) * (((wideV d e r+1:ℕ):ℝ)*(3:ℝ)^(wideA n d e r+wideV d e r+1)) := by
  apply sum_heights hS _ (by positivity)
  intro l w h hl hmod V hv hex
  apply (s.isHeight h hl hmod).estimate V T
  · exact fun Z hz => ⟨(hS _ (hv hz)).1,(hS _ (hv hz)).2.1,hex Z hz⟩
  · intro Y hy
    obtain ⟨hm,hd,hp,hpr⟩ := hT Y hy
    exact ⟨hm,hd,hp,hpr⟩
  · intro Z hz Y hy
    obtain ⟨hs,hm,hl,hp,hq⟩ := hc Z (hv hz) Y hy
    exact ⟨hs,hm,hl,hp,hq⟩

end Scene
end
end Chowla06.Dual
