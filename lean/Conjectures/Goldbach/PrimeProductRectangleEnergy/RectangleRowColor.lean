import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleEnergyUnion

namespace RectangleRowColor
open Finset RectangleEnergyUnion

theorem color_count {I : Type*} (P : Finset I) (F : I → Finset ℤ) (V : Finset ℤ)
    (hV : ∀ z∈V, ∃ p∈P, z∈F p) (d : ℤ) :
    count V V d ≤ ∑ p∈P, count (F p) V d := by
  classical
  simp only [count,← Finset.card_sigma]
  apply Finset.card_le_card_of_surjOn (fun z : Sigma (fun _ : I => ℤ×ℤ) => z.2)
  intro z hz
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp hm
  obtain ⟨p,hp,hf⟩ := hV _ h1
  exact ⟨⟨p,z⟩,Finset.mem_sigma.mpr ⟨hp,Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hf,h2⟩,he⟩⟩,rfl⟩

theorem one_sided_cauchy {I : Type*} (P : Finset I) (F : I → Finset ℤ) (V : Finset ℤ)
    (hV : ∀ z∈V, ∃ p∈P, z∈F p) :
    energy V ≤ P.card*∑ p∈P,(collisionSet (F p) (F p) V V).card := by
  classical
  let T := diffs V V
  have hc (d : ℤ) : (count V V d)^2 ≤ P.card*∑ p∈P,(count (F p) V d)^2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq P (fun p => count (F p) V d) (fun _ => (1:ℕ))
    have hg : (∑ p∈P,count (F p) V d)^2 ≤ P.card*∑ p∈P,(count (F p) V d)^2 := by
      simpa [pow_two,Nat.mul_comm,Nat.mul_left_comm] using h
    exact (Nat.pow_le_pow_left (color_count P F V hV d) 2).trans hg
  have hf (p : I) : (∑ d∈T,(count (F p) V d)^2) ≤ (collisionSet (F p) (F p) V V).card := by
    let T' := T ∪ diffs (F p) V
    rw [← swap, count_matches (F p) V (F p) V T' Finset.subset_union_right]
    simpa only [pow_two] using (Finset.sum_le_sum_of_subset
      (f:=fun d => count (F p) V d*count (F p) V d) (show T ⊆ T' from Finset.subset_union_left))
  unfold energy
  rw [count_matches V V V V T Finset.Subset.rfl]
  calc
    _ = ∑ d∈T,(count V V d)^2 := by simp [pow_two]
    _ ≤ ∑ d∈T,P.card*∑ p∈P,(count (F p) V d)^2 := Finset.sum_le_sum fun d _ => hc d
    _ = P.card*∑ p∈P,∑ d∈T,(count (F p) V d)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => hf p)

def dilated (X : Finset ℤ) (p : ℤ) := X.image (fun x => p*x)

theorem diffs_dilated (X : Finset ℤ) (p : ℤ) :
    diffs (dilated X p) (dilated X p) = (diffs X X).image (fun h => p*h) := by
  ext h
  simp only [RectangleEnergyUnion.diffs,dilated,Finset.mem_image,Finset.mem_product]
  constructor
  · rintro ⟨z,⟨⟨a,ha,ea⟩,b,hb,eb⟩,he⟩
    exact ⟨a-b,⟨(a,b),⟨ha,hb⟩,rfl⟩,by rw [mul_sub,ea,eb,he]⟩
  · rintro ⟨u,⟨z,⟨ha,hb⟩,he⟩,rfl⟩
    exact ⟨(p*z.1,p*z.2),⟨⟨z.1,ha,rfl⟩,⟨z.2,hb,rfl⟩⟩,by rw [← mul_sub,he]⟩

theorem count_dilated (X : Finset ℤ) {p : ℤ} (hp : p ≠ 0) (h : ℤ) :
    count (dilated X p) (dilated X p) (p*h) = count X X h := by
  unfold count
  symm
  apply Finset.card_bij (fun z _ => (p*z.1,p*z.2))
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hy⟩,by
        change p*z.1-p*z.2=p*h
        rw [← mul_sub,show z.1-z.2=h from he]⟩
  · intro z hz w hw hh
    exact Prod.ext (mul_left_cancel₀ hp (congrArg Prod.fst hh))
      (mul_left_cancel₀ hp (congrArg Prod.snd hh))
  · intro z hz
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hm
    obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hb
    refine ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,?_⟩,Prod.ext ex ey⟩
    change x-y=h
    apply mul_left_cancel₀ hp
    rw [mul_sub,show p*x=z.1 from ex,show p*y=z.2 from ey]
    exact he

theorem dilation_correlation (X V : Finset ℤ) {p : ℤ} (hp : p ≠ 0) :
    (collisionSet (dilated X p) (dilated X p) V V).card =
      ∑ h∈diffs X X, count X X h*count V V (p*h) := by
  let W := dilated X p
  rw [count_matches W W V V (diffs W W) Finset.Subset.rfl]
  rw [show diffs W W = (diffs X X).image (fun h=>p*h) from diffs_dilated X p,
    Finset.sum_image (fun x _ y _ he => mul_left_cancel₀ hp he)]
  exact Finset.sum_congr rfl fun h _ => by rw [count_dilated X hp h]

theorem colored_dilation (X V : Finset ℤ) (P : Finset ℕ) (hP : ∀ p∈P, p≠0)
    (hV : ∀ z∈V, ∃ p∈P, z∈dilated X (p:ℤ)) :
    energy V ≤ P.card*∑ p∈P,∑ h∈diffs X X, count X X h*count V V ((p:ℤ)*h) := by
  refine (one_sided_cauchy P (fun p => dilated X (p:ℤ)) V hV).trans ?_
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro p hp
  rw [dilation_correlation X V (by exact_mod_cast hP p hp)]

end RectangleRowColor
