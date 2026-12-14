import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Energy
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields
import Conjectures.Goldbach.PolynomialTripleCollisions.Grid
import Conjectures.Goldbach.PolynomialTripleCollisions.Limit

/-! # From a large fibre to separated tuples of primes and a generic point -/

section
open Finset Filter
open scoped Classical
namespace ReciprocalFloor
noncomputable section

abbrev Pt := Six ℚ

def recip {E : Type} [Field E] (x : Six E) : E := ∑ i, (x i)⁻¹

def vertex {P : Finset ℕ} (x : Six (↥P)) : Pt := fun i => ((x i : ℕ) : ℚ)

def InRange (k : ℕ) (x : Pt) : Prop :=
  ∀ i, ∃ p : ℕ, p.Prime ∧ k < p ∧ p ≤ 2*k ∧ x i = p

structure Packet (k : ℕ) (x : Pt) (S : Finset Pt) : Prop where
  largeK : 7 ≤ k
  centre : InRange k x
  mem : ∀ y ∈ S, InRange k y
  close : ∀ y ∈ S, |recip y - recip x| * (k : ℚ)^10 ≤ 1
  ne : ∀ y ∈ S, recip y ≠ recip x
  uniq : Set.InjOn (recip (E:=ℚ)) (↑S : Set Pt)
  prod : Set.InjOn (fun y : Pt => ∏ i, y i) ↑S
  sep : ∀ i, Set.InjOn (fun y => y i) (↑S : Set Pt)

section
variable {P : Finset ℕ} {K X : ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ K < r ∧ r ≤ 2*K)
include hP

lemma vertex_bound (y : Six (↥P)) : InRange K (vertex y) := by
  intro i
  obtain ⟨h,h',h''⟩ := hP _ (y i).property
  exact ⟨_,h,h',h'',rfl⟩

lemma vertex_recip (x : Six (↥P)) :
    recip (vertex x) = (num x : ℚ) / (base x : ℚ) := by
  have hb : (base x : ℚ) ≠ 0 := by exact_mod_cast (base_pos hP x).ne'
  apply (eq_div_iff hb).mpr
  rw [recip, sum_mul, num, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp := (hP _ (x i).property).1.pos
  rw [Nat.cast_div (base_dvd x i) (by exact_mod_cast hp.ne'), div_eq_inv_mul]
  rfl

lemma recip_eq_base {x y : Six (↥P)} (hx : Function.Injective x)
    (hy : Function.Injective y) (he : recip (vertex x) = recip (vertex y)) :
    base x = base y := by
  rw [vertex_recip hP, vertex_recip hP, div_eq_div_iff
    (by exact_mod_cast (base_pos hP x).ne') (by exact_mod_cast (base_pos hP y).ne')] at he
  have h : num x * base y = num y * base x := by exact_mod_cast he
  apply Nat.dvd_antisymm
  · apply (num_unit hP hx).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_mul_left _ _
  · apply (num_unit hP hy).dvd_of_dvd_mul_left
    rw [←h]
    exact dvd_mul_left _ _

lemma vertex_close (hk : 7 ≤ K) (hX : 65536*K^10 ≤ X)
    {x y : Six (↥P)} (he : total (weight X) x = total (weight X) y) :
    |recip (vertex y) - recip (vertex x)| * (K : ℚ)^10 ≤ 1 := by
  have hx := base_pos hP x
  have hy := base_pos hP y
  have ht : 0 < X := lt_of_lt_of_le (by positivity) hX
  have h1 : size K X * K^10 ≤ base y * base x := by
    have hi := (Nat.le_div_iff_mul_le ht).mp (show size K X ≤ 24576*K^12/X by rfl)
    have hu : size K X * K^10 ≤ K^12 := by
      have hj := Nat.mul_le_mul_left (size K X) hX
      rw [←mul_assoc, mul_comm _ 65536, mul_assoc] at hj
      omega
    exact hu.trans (by
      rw [show K^12 = K^6*K^6 by ring]
      exact Nat.mul_le_mul (base_range hP y).1 (base_range hP x).1)
  have hd : |(defect y x : ℚ)| ≤ (size K X : ℚ) := by
    have : |defect y x| ≤ (size K X:ℤ) := abs_le.mpr (mem_Icc.mp (defect_range ht hP he.symm))
    exact_mod_cast this
  rw [vertex_recip hP, vertex_recip hP, div_sub_div _ _
    (by exact_mod_cast hy.ne') (by exact_mod_cast hx.ne')]
  have h' : ((num y : ℚ)*base x - (base y : ℚ)*num x) = (defect y x : ℚ) := by
    unfold defect
    push_cast
    ring
  rw [h', abs_div, abs_of_pos (by positivity : (0:ℚ)<base y * (base x:ℚ)),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans (by exact_mod_cast h1)

omit hP in
lemma base_overlap {x y : Six (↥P)} (h5 : FiveRigid (weight X (P := P)))
    (hy : Function.Injective y)
    (he : total (weight X) x = total (weight X) y)
    {i : Fin 6} (hi : vertex x i = vertex y i) : base x = base y := by
  have hxy : x i = y i := Subtype.ext (Nat.cast_injective (R:=ℚ) hi)
  obtain ⟨f,hf⟩ := overlap_factors h5 he hxy
  have hi' : Function.Injective f := by
    intro a b hab
    apply hy
    rw [hf]
    exact congrArg x hab
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi')
  rw [hf]
  exact (Equiv.prod_comp e (fun i => (x i : ℕ))).symm

lemma get_packet (hk : 7 ≤ K) (hX : 65536*K^10 ≤ X)
    (x : Six (↥P)) (U : Finset (Six (↥P)))
    (hu : ∀ y ∈ U, total (weight X) x = total (weight X) y ∧ Fresh x y) :
    ∃ S, Packet K (vertex x) S ∧ U.card ≤ 6^6 * S.card := by
  have hs : Set.SurjOn (base (P:=P)) ↑U ↑(U.image base) := by
    rw [coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨T,hT,ht,hi⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have ht' : T ⊆ U := hT
  have hbase : U.card ≤ 6^6 * (U.image base).card := by
    apply card_le_mul_card_image
    intro n hn
    obtain ⟨y,_,rfl⟩ := mem_image.mp hn
    let V := (univ : Finset (Six (Fin 6))).image (fun f => y ∘ f)
    have hv : U.filter (fun z => base z = base y) ⊆ V := by
      intro z hz
      obtain ⟨f,hf⟩ := same_base_factor hP (mem_filter.mp hz).2
      exact mem_image.mpr ⟨f,mem_univ _,hf.symm⟩
    exact (card_le_card hv).trans (card_image_le.trans (by simp [Six]))
  have hv : Function.Injective (vertex (P:=P)) := by
    intro u v h
    funext i
    exact Subtype.ext (Nat.cast_injective (R:=ℚ) (congrFun h i))
  refine ⟨T.image vertex,⟨hk,vertex_bound hP _,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact vertex_bound hP _
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact vertex_close hP hk hX (hu _ (ht' hz)).1
  · intro y hy h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hz',hdis⟩ := (hu _ (ht' hz)).2
    obtain ⟨f,hf⟩ := same_base_factor hP (recip_eq_base hP hz' hx h)
    exact hdis (f 0) 0 (congrFun hf 0).symm
  · intro y hy z hz h
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
    exact congrArg vertex (ht hu' hv' (recip_eq_base hP (hu _ (ht' hu')).2.2.1
      (hu _ (ht' hv')).2.2.1 h))
  · intro y hy z hz h
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
    refine congrArg vertex (ht hu' hv' ?_)
    change (∏ i, ((u i : ℕ) : ℚ)) = ∏ i, ((v i : ℕ) : ℚ) at h
    unfold base
    exact_mod_cast h
  · intro i y hy z hz h
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hy
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
    have h5 := prime_five_rigid hk hX hP
    exact congrArg vertex (ht hu' hv' (base_overlap h5 (hu _ (ht' hv')).2.2.1
      ((hu _ (ht' hu')).1.symm.trans (hu _ (ht' hv')).1) h))
  · rw [card_image_of_injective _ hv,←card_image_of_injOn ht,hi]
    exact hbase
end

def PacketBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : Pt) (S : Finset Pt),
    Packet k x S → (S.card : ℝ) ≤ C * (k:ℝ)^ε

lemma distinct_of_packet (hb : PacketBound) : DistinctBound := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := hb ε hε
  refine ⟨6^6*C,by positivity,?_⟩
  intro K X P hk hX hP
  let W := weight X (P:=P)
  let U (x : Six (↥P)) :=
    (univ : Finset (Six (↥P))).filter (fun y => total W x = total W y ∧ Fresh x y)
  have hu (x : Six (↥P)) : ((U x).card:ℝ) ≤ 6^6*C*(K:ℝ)^ε := by
    obtain ⟨S, hS,hb⟩ := get_packet hP hk hX x (U x) (fun _ hy => (mem_filter.mp hy).2)
    rw [mul_assoc]
    exact (show ((U x).card:ℝ) ≤ (6:ℝ)^6*S.card by exact_mod_cast hb).trans
      (mul_le_mul_of_nonneg_left (h _ _ S hS) (by positivity))
  have hx : exceptional W ⊆ univ.biUnion (fun x => (U x).image (fun y => (x,y))) := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hh,hf⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr
      ⟨y,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2,hf⟩,rfl⟩⟩
  have hcard : (exceptional W).card ≤ ∑ x, (U x).card :=
    (card_le_card hx).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun x _ => hu x).trans ?_
  simp [Six, mul_comm]
end
end ReciprocalFloor
end

namespace ReciprocalFloor
open Finset Filter BLLarge BLBasisPick BLRowField
open scoped Classical
noncomputable section

lemma Packet.count {k : ℕ} {x : Pt} {S : Finset Pt} (h : Packet k x S) :
    S.card ≤ 2*k+1 := by
  let f := fun y : Pt => y 0
  have hs : S.image f ⊆ (range (2*k+1)).image (fun n : ℕ => (n : ℚ)) := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨p,_,_,hp,e⟩ := h.mem y hy 0
    exact mem_image.mpr ⟨p,mem_range.mpr (by omega),e.symm⟩
  rw [←card_image_of_injOn (h.sep 0)]
  exact (card_le_card hs).trans (card_image_le.trans (card_range _).le)

structure Family (l : Ultrafilter ℕ) (M : ℕ → ℕ) (w : ℕ → Pt) (T : ℕ → Finset Pt) : Prop where
  div : Tendsto M (l : Filter ℕ) atTop
  pack : ∀ i, Packet (M i) (w i) (T i)
  large : Large l M T
  stable : Stable l M T

lemma bound_of_family (h : ∀ l M w T, ¬ Family l M w T) : PacketBound := by
  have aux (d : ℕ) : ∃ n : ℕ, ∀ k : ℕ, n < k → ∀ x S, Packet k x S → S.card ^ d < k := by
    by_contra! hn
    choose M hm w S hp hc using hn
    obtain ⟨l,hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    have hh : Tendsto M (l : Filter ℕ) atTop :=
      (tendsto_atTop_mono (fun i => (hm i).le) tendsto_id).mono_left hl
    have hs : Large l M S := ⟨d,Eventually.of_forall hc⟩
    obtain ⟨E,he,ht⟩ := BLLarge.extract hs
    refine h l M w (cut l S E) ⟨hh,?_,he,ht⟩
    intro i
    have hu : cut l S E i ⊆ S i := filter_subset _ _
    exact ⟨(hp i).largeK,(hp i).centre,fun y hy => (hp i).mem y (hu hy),
      fun y hy => (hp i).close y (hu hy),fun y hy => (hp i).ne y (hu hy),
      (hp i).uniq.mono hu,(hp i).prod.mono hu,fun j => ((hp i).sep j).mono hu⟩
  intro ε he
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have hd' : 0 < d := by exact_mod_cast (show (0:ℝ) < d by exact lt_trans (by positivity) hd)
  have hde : 1 ≤ ε*(d:ℝ) := by rw [mul_comm]; exact ((div_lt_iff₀ he).mp hd).le
  obtain ⟨n,hn⟩ := aux d
  refine ⟨(2*(n:ℝ)+1),by positivity,?_⟩
  intro k x S hp
  have hk : 2 ≤ k := le_trans (by decide) hp.largeK
  rcases lt_or_ge n k with hh|hh
  · apply (BLPower.power d hd' ε hde _ k hk (hn k hh x S hp)).trans
    exact le_mul_of_one_le_left (by positivity) (by simp)
  · have hi := hp.count
    have hx : (S.card:ℝ) ≤ 2*(n:ℝ)+1 := by exact_mod_cast (show S.card ≤ 2*n+1 by omega)
    exact hx.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) he.le))

variable {l : Ultrafilter ℕ} {M : ℕ → ℕ} {w : ℕ → Pt} {T : ℕ → Finset Pt}

lemma inRange_height {k : ℕ} {x : Pt} (hk : 7 ≤ k) (hx : InRange k x) (j : Fin 6) :
    BLHeight.Within (k^2) (x j) := by
  obtain ⟨p,_,_,ha,e⟩ := hx j
  have hh : 2*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : 1 ≤ k^2 := by omega
  simpa [BLHeight.Within,e] using And.intro (ha.trans hh) h₁

lemma Family.uniform (A : Family l M w T) (j : Fin 6) :
    BLHeight.Uniform l M T (fun _ x => x j) :=
  ⟨2,Eventually.of_forall fun i y hy => inRange_height (A.pack i).largeK ((A.pack i).mem y hy) j⟩

lemma Family.integral (A : Family l M w T) :
    ∀ᶠ i in l, ∀ y ∈ T i, ∀ j, ∃ a : ℤ, y j = a := by
  refine Eventually.of_forall fun i y hy j => ?_
  obtain ⟨a,_,_,_,e⟩ := (A.pack i).mem y hy j
  exact ⟨a,by simpa using e⟩

lemma Family.growth (A : Family l M w T) {y : Six (K l)} (hy : y ∈ points l T)
    (j : Fin 6) : y j ∈ BLHeight.growthField A.div := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact (BLHeight.mem_growthField_iff A.div _).mpr ((A.uniform j).along hz)

lemma Family.centre (A : Family l M w T) (j : Fin 6) :
    point l w j ∈ BLHeight.growthField A.div := by
  apply (BLHeight.mem_growthField_iff A.div (fun i => w i j)).mpr
  exact ⟨2,Eventually.of_forall fun i => inRange_height (A.pack i).largeK (A.pack i).centre j⟩

lemma recip_point (l : Ultrafilter ℕ) (y : ℕ → Pt) :
    recip (point l y) = Germ.ofFun (fun i => recip (y i)) := by
  unfold recip point
  have e := Germ.coe_sum (l : Filter ℕ) ℚ (fun j : Fin 6 => (fun i => y i j)⁻¹) univ
  simp only [Germ.coe_inv] at e
  rw [←e]
  apply congrArg Germ.ofFun
  funext i
  simp only [Finset.sum_apply, Pi.inv_apply]

lemma inject_points {f : Six (K l) → K l} {g : Pt → ℚ}
    (hf : ∀ y : ℕ → Pt, f (point l y) = Germ.ofFun (fun i => g (y i)))
    (hg : ∀ i, Set.InjOn g ↑(T i)) : Set.InjOn f (points l T) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
  rw [hf,hf] at h
  funext j
  apply Germ.coe_eq.mpr
  filter_upwards [hx,hy,Germ.coe_eq.mp h] with i h₁ h₂ h₃
  exact congrFun (hg i h₁ h₂ h₃) j

structure Setup (l : Ultrafilter ℕ) (M : ℕ → ℕ) (w : ℕ → Pt) (T : ℕ → Finset Pt) where
  fam : Family l M w T
  s : Finset (Fin 6)
  F : IntermediateField ℚ (K l)
  card : 0 < s.card
  dense : Dense (points l T) s
  le : F ≤ BLHeight.growthField fam.div
  fg : F.FG
  countable : Countable ↥F
  hw : ∀ i, point l w i ∈ F
  rel : Relations (points l T) s F

theorem Family.setup (A : Family l M w T) : Nonempty (Setup l M w T) := by
  obtain ⟨s,hs,hx,hm⟩ := exists_maximal (points_infinite A.div A.large)
  obtain ⟨F,hF,hfg,hc,hB,hr⟩ := field_of_relations (BLHeight.growthField A.div)
    (fun _ hy => A.growth hy) (univ.image (point l w)) (by
      intro b hb
      obtain ⟨j,_,rfl⟩ := mem_image.mp hb
      exact A.centre j) hm
  exact ⟨⟨A,s,F,hs,hx,hF,hfg,hc,fun j => hB _ (mem_image_of_mem _ (mem_univ j)),hr⟩⟩

end
end ReciprocalFloor

/-
SPDX-License-Identifier: Apache-2.0
The grid argument adapts BLGridEnd.no_certificate by canmeng-fu,
Goldbach proofs 15638e9f764de930ec15a9dc857ec208f84beb09,
using the arithmetic limit results of OpenAI math,
0a7d702ba75db81ba09de7600adeefcd637588c1.
Here the dimension is arbitrary and the coordinate set has six elements.
-/
namespace ReciprocalFloor
open Filter BLLarge BLBasisPick BLRowField BLRowsFrame BLPrime
open MvPolynomial
open scoped Classical
noncomputable section

variable {l : Ultrafilter ℕ} {M : ℕ → ℕ} {w : ℕ → Pt} {T : ℕ → Finset Pt}

theorem Setup.sample (A : Setup l M w T) (ρ : Type) [Finite ρ]
    {F : IntermediateField ℚ (K l)} [Countable ↥F] (hf : A.F ≤ F)
    {U : ℕ → Finset Pt} (hu : ∀ᶠ i in (l : Filter ℕ), U i ⊆ T i) (hl : Large l M U) :
    ∃ x : ρ → Fin 6 → K l, (∀ i, x i ∈ points l U) ∧
      AlgebraicIndependent F (fun a : ↥A.s × ρ => x a.2 a.1.val) ∧
      ∀ i, Law F (points l T) (x i) ∧ Law A.F (points l T) (x i) ∧
        ∀ j, IsAlgebraic (IntermediateField.adjoin A.F
          (Set.range fun a : ↥A.s => x i a.val)) (x i j) :=
  sample_over ρ hf A.fam.div A.fam.stable hu hl A.dense A.rel

theorem Setup.generic (A : Setup l M w T) :
    ∃ x ∈ points l T, Law A.F (points l T) x ∧
      IsTranscendenceBasis A.F (coord A.F x ∘ (Subtype.val : ↥A.s → Fin 6)) := by
  let : Countable ↥A.F := A.countable
  obtain ⟨x,hx,_,hl⟩ := A.sample Unit (le_refl A.F)
    (Eventually.of_forall fun _ => Finset.Subset.refl _) A.fam.large
  exact ⟨x (),hx (),(hl ()).1, BLRowPlace.basis
    (Law.independent A.dense (hl ()).1) (hl ()).2.2⟩

lemma Setup.trans (A : Setup l M w T) {x : Six (K l)}
    (hl : Law A.F (points l T) x) {f : Six (K l) → K l} (hf : Set.InjOn f (points l T))
    (a : H A.F x)
    (he : ∀ φ : H A.F x →ₐ[A.F] K l, φ a = f (fun j => φ (coord A.F x j))) :
    Transcendental A.F a := by
  let : Countable ↥A.F := A.countable
  rintro ⟨p,hp,hz⟩
  have hn : p.map (algebraMap A.F (K l)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap A.F (K l)).injective).mpr hp
  let Z := {z : K l | (p.map (algebraMap A.F (K l))).IsRoot z}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hn
  let n := hZ.toFinset.card
  obtain ⟨y,hy,hi,hw⟩ := A.sample (Fin (n+1)) (le_refl A.F)
    (Eventually.of_forall fun _ => Finset.Subset.refl _) A.fam.large
  obtain ⟨j,hj⟩ := Finset.card_pos.mp A.card
  let b : ↥A.s := ⟨j,hj⟩
  have hy' : Function.Injective y := by
    intro i k h
    have hii := hi.injective
    exact congrArg Prod.snd (@hii (b,i) (b,k)
      (show y i b.val = y k b.val from congrFun h b.val))
  have hm (i : Fin (n+1)) : f (y i) ∈ hZ.toFinset := by
    obtain ⟨φ,hφ⟩ := BLRowField.embedding (F:=A.F) (x:=x) (y:=y i)
      (fun u => (hl u).trans ((hw i).1 u).symm)
    have hea := he φ
    rw [show (fun j => φ (coord A.F x j)) = y i from funext hφ] at hea
    rw [Set.Finite.mem_toFinset]
    change (p.map (algebraMap A.F (K l))).eval (f (y i)) = 0
    rw [←hea,Polynomial.eval_map_algebraMap,Polynomial.aeval_algHom_apply,hz,map_zero]
  have hh : (Finset.univ.image (fun j => f (y j))).card ≤ n :=
    Finset.card_le_card (by
      intro z h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact hm j)
  rw [Finset.card_image_of_injective _ (fun i j he => hy' (hf (hy i) (hy j) he)),
    Finset.card_univ, Fintype.card_fin] at hh
  omega

lemma Setup.trans_coord (A : Setup l M w T) {x : Six (K l)}
    (hl : Law A.F (points l T) x) (i : Fin 6) :
    Transcendental A.F (coord A.F x i) := by
  exact A.trans hl (f:=fun y => y i)
    (inject_points (g:=fun y => y i) (fun _ => rfl) (fun j => (A.fam.pack j).sep i))
    _ (fun _ => rfl)

end
end ReciprocalFloor

/-
SPDX-License-Identifier: Apache-2.0
This local certificate follows the interface of BLRowCert in
Goldbach-Proofs, PolynomialTripleCollisions/Columns.lean, by canmeng-fu
(15638e9f764de930ec15a9dc857ec208f84beb09).
-/
noncomputable section
namespace ReciprocalFloor
namespace Jet

variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Algebra ℚ H]
  [Fintype J] [DecidableEq J]

/-- Either all coordinates are integral, or the place comes from the archimedean
part of the rational approximants. In the latter case positivity precludes
cancellation in every nonempty complementary sum. -/
def Place (v : AbsoluteValue H ℝ) (x : Six H) (c : H) (u : Prop) (s : ℝ) : Prop :=
  (s = 0 ∧ ∀ i, v (x i) ≤ 1) ∨
  (0 < s ∧ ¬u ∧ (∀ i, v (x i) = Real.exp s) ∧
    v (c - recip x) ≤ Real.exp (-10 * s) ∧
    ∀ S : Finset (Fin 6), S ≠ Finset.univ →
      v (c - ∑ i ∈ S, (x i)⁻¹) = Real.exp (-s))

def Bound (d : J → Derivation F H H) (x : Six H) (c : H) (q a : ℕ) (f : H) : Prop :=
  ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
    (∀ t : ℚ, t ≠ 0 → v (algebraMap ℚ H t) = 1) →
    ∀ (u : Prop) (s : ℝ), Place v x c u s →
      ∀ R : ℝ, 0 ≤ R → BLRowCert.test v d u R →
        v f ≤ R ^ q * Real.exp ((a : ℝ) * s)

def Available (d : J → Derivation F H H) (x : Six H) (c : H) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q a : ℕ, 0 < q ∧ (a : ℝ)/q < ε ∧
    ∃ f : H, f ≠ 0 ∧ Bound d x c q a f

end Jet

open BLRowField BLLarge
variable {l : Ultrafilter ℕ} {M : ℕ → ℕ} {w : ℕ → Pt} {T : ℕ → Finset Pt}

def Setup.jetCenter (A : Setup l M w T) : A.F :=
  recip (fun k => (⟨_, A.hw k⟩ : A.F))

lemma Setup.jetCenter_eq (A : Setup l M w T) :
    (A.jetCenter : K l) = recip (point l w) := by
  unfold Setup.jetCenter
  change A.F.val (recip (fun k => (⟨_, A.hw k⟩ : A.F))) = _
  simp only [recip, map_sum, map_inv₀]
  rfl

def Setup.jetConst (A : Setup l M w T) (x : Six (K l)) : H A.F x :=
  algebraMap A.F (H A.F x) A.jetCenter

end ReciprocalFloor
end
