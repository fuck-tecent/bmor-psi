import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleEnergyUnion
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectiveSplit

namespace RectangleFrozenTransport
open Finset
open RectangleProjectiveSplit (Cell Quad products solutions)

def sumEqSet {R : Type*} [Add R] [DecidableEq R] (V : Finset R) :=
  ((V×ˢV)×ˢ(V×ˢV)).filter (fun z=>z.1.1+z.1.2=z.2.1+z.2.2)

def coordMap {R S : Type*} (f : R→S) (z : (R×R)×(R×R)) : (S×S)×(S×S) :=
  ((f z.1.1,f z.1.2),(f z.2.1,f z.2.2))

theorem coord_mem {R S : Type*} [DecidableEq S] (f : R→S) {A : Finset R}
    {z : (R×R)×(R×R)} (hz : z∈(A×ˢA)×ˢ(A×ˢA)) :
    coordMap f z∈((A.image f)×ˢ(A.image f))×ˢ((A.image f)×ˢ(A.image f)) := by
  simp only [Finset.mem_product] at hz ⊢
  exact ⟨⟨Finset.mem_image_of_mem _ hz.1.1,Finset.mem_image_of_mem _ hz.1.2⟩,
    ⟨Finset.mem_image_of_mem _ hz.2.1,Finset.mem_image_of_mem _ hz.2.2⟩⟩

theorem coord_preimage {R S : Type*} [DecidableEq S] (f : R→S) {A : Finset R}
    {w : (S×S)×(S×S)} (hw : w∈((A.image f)×ˢ(A.image f))×ˢ((A.image f)×ˢ(A.image f))) :
    ∃ z∈(A×ˢA)×ˢ(A×ˢA), coordMap f z=w := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hw
  obtain ⟨ha,hb'⟩ := Finset.mem_product.mp ha
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hb
  obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp ha
  obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hb'
  obtain ⟨c,hc,hec⟩ := Finset.mem_image.mp hc
  obtain ⟨d,hd,hed⟩ := Finset.mem_image.mp hd
  exact ⟨((a,b),(c,d)),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,
    Finset.mem_product.mpr ⟨hc,hd⟩⟩,Prod.ext (Prod.ext hea heb) (Prod.ext hec hed)⟩

theorem coord_inj {R S : Type*} (f : R→S) {A : Finset R}
    (h : Set.InjOn f (↑A : Set R)) :
    Set.InjOn (coordMap f) (↑((A×ˢA)×ˢ(A×ˢA)):Set ((R×R)×(R×R))) := by
  intro z hz w hw he
  have hzm := Finset.mem_product.mp (show z∈(A×ˢA)×ˢ(A×ˢA) from hz)
  have hwm := Finset.mem_product.mp (show w∈(A×ˢA)×ˢ(A×ˢA) from hw)
  have hz₁ := Finset.mem_product.mp hzm.1
  have hz₂ := Finset.mem_product.mp hzm.2
  have hw₁ := Finset.mem_product.mp hwm.1
  have hw₂ := Finset.mem_product.mp hwm.2
  exact Prod.ext (Prod.ext (h hz₁.1 hw₁.1 (congrArg (fun t => t.1.1) he))
    (h hz₁.2 hw₁.2 (congrArg (fun t => t.1.2) he))) (Prod.ext
    (h hz₂.1 hw₂.1 (congrArg (fun t => t.2.1) he))
    (h hz₂.2 hw₂.2 (congrArg (fun t => t.2.2) he)))

theorem sumEq_image {R S : Type*} [AddMonoid R] [AddMonoid S] [DecidableEq R] [DecidableEq S]
    (g : R→+S) (hg : Function.Injective g) (V : Finset R) :
    (sumEqSet (V.image g)).card=(sumEqSet V).card := by
  symm
  apply Finset.card_bij (fun z _ => coordMap g z)
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨coord_mem g hm,?_⟩
    change g z.1.1+g z.1.2=g z.2.1+g z.2.2
    rw [←map_add,←map_add,he]
  · intro a ha b hb e
    exact coord_inj g hg.injOn (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 e
  · intro w hw
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz,rfl⟩ := coord_preimage g hm
    refine ⟨z,Finset.mem_filter.mpr ⟨hz,?_⟩,rfl⟩
    apply hg
    simpa only [coordMap,map_add] using he

theorem sumEq_energy {R : Type*} [AddCommGroup R] [DecidableEq R] (V : Finset R) :
    (sumEqSet V).card=RectangleEnergyUnion.energy V := by
  let f (u : (R×R)×(R×R)) := ((u.1.1,u.2.1),(u.2.2,u.1.2))
  let g (u : (R×R)×(R×R)) := ((u.1.1,u.2.2),(u.1.2,u.2.1))
  unfold RectangleEnergyUnion.energy
  apply Finset.card_bij' (fun u _ => f u) (fun u _ => g u)
  · intro z hz
    simp only [sumEqSet,mem_filter,mem_product] at hz
    simp only [RectangleEnergyUnion.collisionSet,mem_filter,mem_product,f]
    rcases hz with ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
    exact ⟨⟨⟨ha,hc⟩,hd,hb⟩,(sub_eq_sub_iff_add_eq_add).mpr (he.trans (add_comm _ _))⟩
  · intro z hz
    simp only [RectangleEnergyUnion.collisionSet,mem_filter,mem_product] at hz
    simp only [sumEqSet,mem_filter,mem_product,g]
    rcases hz with ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩
    exact ⟨⟨⟨ha,hd⟩,hb,hc⟩,((sub_eq_sub_iff_add_eq_add).mp he).trans (add_comm _ _)⟩
  · intros; rfl
  · intros; rfl

theorem solutions_eq {K : ℕ} (A B : Finset ℕ)
    (hA : ∀ a∈A,a.Prime ∧ K<a ∧ a≤2*K)
    (hB : ∀ b∈B,b.Prime ∧ 3*K<b ∧ b≤4*K) :
    (solutions A B).card=(sumEqSet (products A B)).card := by
  apply Finset.card_bij (fun z _ => coordMap RectangleProjectiveSplit.val z)
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨coord_mem RectangleProjectiveSplit.val hm,he⟩
  · intro z hz w hw eq
    exact coord_inj RectangleProjectiveSplit.val (RectangleProjectiveSplit.val_inj A B hA hB)
      (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hw).1 eq
  · intro w hw
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz,rfl⟩ := coord_preimage RectangleProjectiveSplit.val hm
    exact ⟨z,Finset.mem_filter.mpr ⟨hz,he⟩,rfl⟩

def intProd (A B : Finset ℕ) : Finset ℤ := (products A B).image (fun n : ℕ => (n:ℤ))

theorem unscaled_energy (A B : Finset ℕ) :
    (sumEqSet (products A B)).card=RectangleEnergyUnion.energy (intProd A B) :=
  (sumEq_image (Nat.castAddMonoidHom ℤ) Nat.cast_injective (products A B)).symm.trans
    (sumEq_energy _)

theorem frozen_count (A B : Finset ℕ) :
    (let T := (A.product B).image (fun u => 2*(u.1*u.2))
     let U := T.product T
     (((U.product U).filter (fun u =>
        u.1.1+u.1.2=u.2.1+u.2.2)).card)) = RectangleEnergyUnion.energy (intProd A B) := by
  let g : ℕ→+ℕ := ⟨⟨fun n => 2*n,by simp⟩,fun _ _ => Nat.mul_add _ _ _⟩
  have hg (a b : ℕ) : g a=g b → a=b := by change 2*a=2*b → _; omega
  have hT : (A.product B).image (fun u => 2*(u.1*u.2))=(products A B).image g := by
    rw [products,Finset.image_image]
    rfl
  rw [hT]
  exact (sumEq_image g hg (products A B)).trans (unscaled_energy A B)

theorem rectangle_cover {I J : Type*} (S : Finset I) (T : Finset J) (A B : Finset ℕ)
    (a : I→Finset ℕ) (b : J→Finset ℕ)
    (ha : ∀ p∈A,∃ i∈S,p∈a i) (hb : ∀ q∈B,∃ j∈T,q∈b j) :
    ∀ z∈intProd A B, ∃ ij∈S×ˢT,z∈intProd (a ij.1) (b ij.2) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨i,hi,hip⟩ := ha p hp
  obtain ⟨j,hj,hjq⟩ := hb q hq
  exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,
    Finset.mem_image.mpr ⟨RectangleProjectiveSplit.val (p,q),Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hip,hjq⟩,rfl⟩,rfl⟩⟩

end RectangleFrozenTransport
