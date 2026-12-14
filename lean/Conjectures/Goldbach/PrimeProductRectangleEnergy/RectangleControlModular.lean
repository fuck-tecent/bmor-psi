import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlLift
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlSelect
import Conjectures.Goldbach.PrimeProductRectangleEnergy.SharpStFieldBridge

namespace RectangleControlModular
open Finset

variable (p : ℕ) [Fact p.Prime]

def nzSource (X : Finset ℤ) := X.filter (fun x : ℤ => (x : ZMod p)≠0)

def nzImage (X : Finset ℤ) := (nzSource p X).image (fun x : ℤ => (x : ZMod p))

def prodPairs (X Y : Finset (ZMod p)) (c : ZMod p) :=
  (X ×ˢ Y).filter (fun z=>z.1*z.2=c)

def prodWeight (X Y : Finset (ZMod p)) (c : ZMod p) := (prodPairs p X Y c).card

def moment (X Y : Finset (ZMod p)) : ℕ := ∑ c : ZMod p,(prodWeight p X Y c)^3

theorem weight_bound (X Y : Finset (ZMod p)) (c : ZMod p)
    (hX : ∀ x∈X,x≠0) (hY : ∀ y∈Y,y≠0) :
    prodWeight p X Y c ≤ min X.card Y.card := by
  apply le_min
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · intro v hv w hw e
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
      obtain ⟨_,h3⟩ := Finset.mem_filter.mp hw
      have e' : v.1*v.2=v.1*w.2 := h2.trans (by simpa only [←e] using h3.symm)
      exact Prod.ext e (mul_left_cancel₀ (hX _ (Finset.mem_product.mp h1).1) e')
  · apply Finset.card_le_card_of_injOn Prod.snd
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
    · intro v hv w hw e
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hv
      obtain ⟨_,h3⟩ := Finset.mem_filter.mp hw
      have e' : v.1*v.2=w.1*v.2 := h2.trans (by simpa only [←e] using h3.symm)
      exact Prod.ext (mul_right_cancel₀ (hY _ (Finset.mem_product.mp h1).2) e') e

theorem total_weights (X Y : Finset (ZMod p)) :
    (∑ c : ZMod p,prodWeight p X Y c) = X.card*Y.card := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (fun z (_ : z∈X ×ˢ Y) => Finset.mem_univ (z.1*z.2)) (fun _ => (1:ℕ))
  simpa [prodWeight,prodPairs] using h

theorem restricted_mass (X Y C : Finset (ZMod p)) :
    (∑ c∈C,prodWeight p X Y c) =
      ((X ×ˢ Y).filter (fun z=>z.1*z.2∈C)).card := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (fun z (hz : z∈(X ×ˢ Y).filter (fun w=>w.1*w.2∈C)) => (Finset.mem_filter.mp hz).2)
    (fun _ => (1:ℕ))
  have h0 (c : ZMod p) (hc : c∈C) :
      ((X ×ˢ Y).filter (fun z=>z.1*z.2∈C)).filter (fun z=>z.1*z.2=c) = prodPairs p X Y c := by
    ext z
    simp only [mem_filter,prodPairs]
    constructor
    · rintro ⟨⟨hz,_⟩,he⟩
      exact ⟨hz,he⟩
    · rintro ⟨hz,he⟩
      exact ⟨⟨hz,he.symm ▸ hc⟩,he⟩
  calc
    _ = ∑ c∈C, ∑ _z∈((X ×ˢ Y).filter (fun z=>z.1*z.2∈C)).filter (fun z=>z.1*z.2=c),(1:ℕ) := by
      apply Finset.sum_congr rfl
      intro c hc
      simp [h0 c hc,prodWeight]
    _ = _ := by simpa using h

theorem nz_nonzero (X : Finset ℤ) {c : ZMod p} (hc : c∈nzImage p X) : c≠0 := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  exact (Finset.mem_filter.mp hx).2

theorem nz_card (X : Finset ℤ) : (nzImage p X).card≤X.card :=
  Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset (fun x : ℤ => (x : ZMod p)≠0) X))

def hit (X : Finset ℤ) (Y C : Finset (ZMod p)) :=
  (nzSource p X ×ˢ Y).filter (fun z : ℤ × ZMod p => (z.1:ZMod p)*z.2∈C)

theorem hit_card (X : Finset ℤ) (Y C : Finset (ZMod p))
    (hX : Set.InjOn (fun x : ℤ => (x:ZMod p)) (↑X : Set ℤ)) :
    (hit p X Y C).card = ∑ c∈C,prodWeight p (nzImage p X) Y c := by
  rw [restricted_mass]
  symm
  let f (z : ℤ×ZMod p) := ((z.1:ZMod p),z.2)
  have e : (hit p X Y C).image f = ((nzImage p X ×ˢ Y).filter (fun z=>z.1*z.2∈C)) := by
    ext z
    constructor
    · rintro h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hv,hc⟩ := Finset.mem_filter.mp hv
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,hx,rfl⟩,hy⟩,hc⟩
    · rintro h
      obtain ⟨hz,hc⟩ := Finset.mem_filter.mp h
      obtain ⟨hX',hy⟩ := Finset.mem_product.mp hz
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hX'
      refine Finset.mem_image.mpr ⟨(x,z.2),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩,Prod.ext he rfl⟩
      change (x:ZMod p)*z.2∈C
      rwa [he]
  rw [←e]
  apply Finset.card_image_of_injOn
  intro v hv w hw he
  have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1
  have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).1).1
  have hval := congrArg (fun z : (ZMod p)×(ZMod p) => z.1) he
  have hval₂ := congrArg (fun z : (ZMod p)×(ZMod p) => z.2) he
  exact Prod.ext (hX h1 h2 hval) hval₂

theorem marks_lower (X J S : Finset ℤ) (Y C : Finset (ZMod p)) (t : ℕ)
    (hX : Set.InjOn (fun x : ℤ => (x:ZMod p)) (↑X : Set ℤ))
    (ht : ∀ x∈X,t≤(RectangleControlSelect.atX J S x).card) :
    t*(∑ c∈C,prodWeight p (nzImage p X) Y c) ≤ (RectangleControlLift.marked p X J S Y C).card := by
  classical
  rw [←hit_card p X Y C hX]
  let H := hit p X Y C
  let B (v : ℤ×ZMod p) := RectangleControlSelect.atX J S v.1
  have h1 : (H.sigma B).card≤(RectangleControlLift.marked p X J S Y C).card := by
    apply Finset.card_le_card_of_injOn (fun z : Sigma (fun _ : ℤ×ZMod p => ℤ) =>
      ((z.1.1,z.2),z.1.2))
    · intro z hz
      obtain ⟨hz,hj⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hz,hc⟩ := Finset.mem_filter.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hz
      obtain ⟨hx,_⟩ := Finset.mem_filter.mp hx
      obtain ⟨hj,hS⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx,hj⟩,hy⟩,hS,hc⟩
    · intro v _ w _ he
      have hkey : v.1=w.1 := Prod.ext (congrArg (fun z => z.1.1) he)
        (congrArg (fun z => z.2) he)
      exact Sigma.ext hkey (heq_of_eq (congrArg (fun z => z.1.2) he))
  refine le_trans ?_ h1
  rw [Finset.card_sigma]
  calc
    _ = ∑ _v∈H,t := by simp [H,Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun v hv =>
      ht _ (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).1).1)

theorem incidence_for_test (X J S : Finset ℤ) (Y C : Finset (ZMod p)) (t : ℕ)
    (hX : Set.InjOn (fun x : ℤ => (x:ZMod p)) (↑X : Set ℤ))
    (hJ : Set.InjOn (fun x : ℤ => (x:ZMod p)) (↑J : Set ℤ))
    (hY : ∀ y∈Y,y≠0) (ht : ∀ x∈X,t≤(RectangleControlSelect.atX J S x).card)
    (hsmall : J.card*Y.card≤p) :
    (t:ℝ)*(∑ c∈C,(prodWeight p (nzImage p X) Y c:ℝ)) ≤
      3*((S.card:ℝ)*C.card*J.card*Y.card)^((2:ℝ)/3)+(S.card:ℝ)*C.card+(J.card:ℝ)*Y.card := by
  classical
  let P := (S.image (fun z : ℤ => (z:ZMod p))) ×ˢ C
  let L := (Y ×ˢ (J.image (fun z : ℤ => (z:ZMod p)))).image
    (fun l => (l.1,-(l.1*l.2)))
  have hp : P.card≤S.card*C.card := by
    dsimp [P]
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ Finset.card_image_le
  have hl : L.card≤J.card*Y.card := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Nat.mul_comm J.card]
    exact Nat.mul_le_mul_left _ Finset.card_image_le
  have hp' : P.card≤p^2 := by
    have h := Finset.card_le_univ P
    simpa [Fintype.card_prod,ZMod.card,pow_two] using h
  have hscale : P.card*L.card≤p^3 := by
    calc
      _ ≤ p^2*p := Nat.mul_le_mul hp' (hl.trans hsmall)
      _ = _ := by ring
  have hEq : (RectangleControlLift.target p J S Y C).card =
      RectangleSTCount.I P L := by
    rw [RectanglePrimeField.count_pairs]
    unfold RectangleControlLift.target
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter] <;> rfl
  have hI := (marks_lower p X J S Y C t hX ht).trans
    (RectangleControlLift.integer_marks_to_modular_incidence p X J S Y C hX hJ hY)
  rw [hEq] at hI
  have hIr : (t:ℝ)*(∑ c∈C,(prodWeight p (nzImage p X) Y c:ℝ)) ≤
      (RectangleSTCount.I P L:ℝ) := by exact_mod_cast hI
  have hpr : (P.card:ℝ)≤(S.card:ℝ)*C.card := by exact_mod_cast hp
  have hlr : (L.card:ℝ)≤(J.card:ℝ)*Y.card := by exact_mod_cast hl
  have hP : (P.card:ℝ)*(L.card:ℝ)≤(S.card:ℝ)*C.card*J.card*Y.card := by
    calc
      _ ≤ ((S.card:ℝ)*C.card)*((J.card:ℝ)*Y.card) := by gcongr
      _ = _ := by ring
  have hpow := Real.rpow_le_rpow (by positivity : 0≤(P.card:ℝ)*(L.card:ℝ)) hP
    (by norm_num : 0≤(2:ℝ)/3)
  exact hIr.trans ((RectanglePrimeField.graphST_subcritical p (Fact.out : p.Prime).ne_zero P L hscale).trans
    (by linarith only [hpow,hpr,hlr]))

end RectangleControlModular
