import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleWeightedST
import Conjectures.Goldbach.PrimeProductRectangleEnergy.ProjectiveRatioAudit

namespace RectangleProjectiveField
open Finset ProjectiveEnergy RectangleSharp
variable {F : Type} [Field F] [DecidableEq F]

def supp (A : Finset F) := (triples A).image project

def weight (A : Finset F) (x : F×F) := (fiber A x).card

def blueFiber (B : Finset F) (x : F×F) := (triples B).filter (fun z => bluePoint z=x)

def flip (z : Triple F) : Triple F := (z.1,z.2.2,z.2.1)

omit [Field F] [DecidableEq F] in theorem flip_mem (A : Finset F) {z : Triple F} (h : z∈triples A) : flip z∈triples A := by
  simp only [triples,Finset.mem_product] at h ⊢
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem blue_mem (A : Finset F) {z : Triple F} (h : z∈triples A) : bluePoint z∈supp A :=
  Finset.mem_image.mpr ⟨flip z,flip_mem A h,rfl⟩

theorem blue_count (A : Finset F) (x : F×F) : (blueFiber A x).card = weight A x := by
  unfold weight
  apply Finset.card_bij' (fun z _ => flip z) (fun z _ => flip z)
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨flip_mem A hm,he⟩
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨flip_mem A hm,he⟩
  · intros; rfl
  · intros; rfl

theorem supp_cap (A : Finset F) : (supp A).card≤A.card^3 := by
  apply Finset.card_image_le.trans
  simp [triples,pow_succ,Nat.mul_assoc]

theorem weight_cap (A : Finset F) (hA : 0∉A) (x : F×F) : weight A x≤A.card := by
  unfold weight
  apply Finset.card_le_card_of_injOn (fun t : Triple F => t.2.2)
  · intro z hz
    exact (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2).2
  · intro z hz z' hz' eq
    change z.2.2=z'.2.2 at eq
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨_,he'⟩ := Finset.mem_filter.mp hz'
    have nz := fun h : z.2.2=0 => hA (h ▸ (Finset.mem_product.mp (Finset.mem_product.mp hz).2).2)
    have h1 : z.1/z.2.2=z'.1/z.2.2 := by
      have he0 := congrArg Prod.fst (he.trans he'.symm)
      change z.1/z.2.2=z'.1/z'.2.2 at he0
      rwa [←eq] at he0
    have h2 : z.2.1/z.2.2=z'.2.1/z.2.2 := by
      have he0 := congrArg Prod.snd (he.trans he'.symm)
      change z.2.1/z.2.2=z'.2.1/z'.2.2 at he0
      rwa [←eq] at he0
    exact Prod.ext ((div_left_inj₀ nz).mp h1) (Prod.ext ((div_left_inj₀ nz).mp h2) eq)

theorem weight_total (A : Finset F) : (∑ x∈supp A,weight A x)=A.card^3 := by
  have h := Finset.sum_fiberwise_of_maps_to (s:=triples A) (t:=supp A)
    (g:=project) (fun a ha => Finset.mem_image_of_mem _ ha) (fun _ => (1:ℕ))
  simpa [weight,fiber,triples,pow_succ,Nat.mul_assoc] using h

theorem exact_weight (A B : Finset F) (hA : 0∉A) (hB : 0∉B) :
    (modularDot A B).card =
      ∑ z∈RectangleWeightedST.incidences (supp B) (supp A),weight B z.1*weight A z.2 := by
  let H := RectangleWeightedST.incidences (supp B) (supp A)
  let f (w : Triple F×Triple F) := (bluePoint w.2,project w.1)
  have hGood (a b : Triple F) (ha : a∈triples A) (hb : b∈triples B) :
      (bluePoint b).2=(project a).1*(bluePoint b).1+(project a).2 ↔
      a.1*b.1+a.2.1*b.2.1=a.2.2*b.2.2 := by
    exact graph_iff_dot a b
      (fun e => hA (e ▸ (Finset.mem_product.mp (Finset.mem_product.mp ha).2).2))
      (fun e => hB (e ▸ (Finset.mem_product.mp (Finset.mem_product.mp hb).2).1))
  have hf : ∀ w∈modularDot A B, f w∈H := by
    intro w hw
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨blue_mem B hb,Finset.mem_image_of_mem _ ha⟩,(hGood w.1 w.2 ha hb).mpr he⟩
  have he := Finset.sum_fiberwise_of_maps_to hf (fun _ => (1:ℕ))
  have hcard : (∑ z∈H,((modularDot A B).filter (fun w => f w=z)).card) =
      (modularDot A B).card := by simpa using he
  rw [←hcard]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := (Finset.mem_filter.mp hz).2
  have hs : (modularDot A B).filter (fun w => f w=z) = fiber A z.2 ×ˢ blueFiber B z.1 := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw,hf⟩ := Finset.mem_filter.mp hw
      obtain ⟨hm,_⟩ := Finset.mem_filter.mp hw
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha,congrArg Prod.snd hf⟩,
        Finset.mem_filter.mpr ⟨hb,congrArg Prod.fst hf⟩⟩
    · intro hw
      obtain ⟨hm,hn⟩ := Finset.mem_product.mp hw
      obtain ⟨ha,hea⟩ := Finset.mem_filter.mp hm
      obtain ⟨hb,heb⟩ := Finset.mem_filter.mp hn
      have hd : w.1.1*w.2.1+w.1.2.1*w.2.2.1=w.1.2.2*w.2.2.2 := by
        apply (hGood w.1 w.2 ha hb).mp
        rwa [hea,heb]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hd⟩,
        Prod.ext heb hea⟩
  rw [hs,Finset.card_product,blue_count,Nat.mul_comm]
  rfl

theorem modular_dot_bound [Fintype F] (q M : ℕ) [CharP F q] (hq : q≠0)
    (A B : Finset F) (hA : 0∉A) (hB : 0∉B) (ha : A.card≤M) (hb : B.card≤M)
    (hscale : M^6≤q^3) :
    ((modularDot A B).card:ℝ) ≤ 4*((Nat.log 2 M+1:ℕ):ℝ)^2*
      (3*(M:ℝ)^2*root3 (∑ a : F, ((matchScale A a).card:ℝ)^3)*
        root3 (∑ b : F, ((matchScale B b).card:ℝ)^3)+2*(M:ℝ)^4) := by
  classical
  have h1 := (supp_cap A).trans (Nat.pow_le_pow_left ha 3)
  have h2 := (supp_cap B).trans (Nat.pow_le_pow_left hb 3)
  have hscale' : (supp B).card*(supp A).card≤q^3 := by
    calc
      _ ≤ M^3*M^3 := Nat.mul_le_mul h2 h1
      _ = M^6 := by ring
      _ ≤ _ := hscale
  have hA2 : (∑ a∈supp A,(weight A a)^2) = ∑ a : F,(matchScale A a).card^3 :=
    ratio_third_moment A hA
  have hB2 : (∑ b∈supp B,(weight B b)^2) = ∑ b : F,(matchScale B b).card^3 :=
    ratio_third_moment B hB
  have h := RectangleWeightedST.weighted q hq (supp B) (supp A) (weight B) (weight A) M
    (∑ b : F,(matchScale B b).card^3) (∑ a : F,(matchScale A a).card^3) hscale'
    (fun b _ => (weight_cap B hB b).trans hb) (fun a _ => (weight_cap A hA a).trans ha)
    ((weight_total B).le.trans (Nat.pow_le_pow_left hb 3)) hB2.le
    ((weight_total A).le.trans (Nat.pow_le_pow_left ha 3)) hA2.le
  rw [exact_weight A B hA hB]
  push_cast
  convert h using 1; push_cast; ring

end RectangleProjectiveField
