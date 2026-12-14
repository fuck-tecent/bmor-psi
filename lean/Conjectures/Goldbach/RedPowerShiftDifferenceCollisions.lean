import Mathlib
open Finset

namespace PowDiff

def p (i : ℕ) := (2:ℤ)^i

lemma pm : StrictMono p := pow_right_strictMono₀ (by norm_num)

lemma dom (a b i j : ℕ) (h : p a + p b = p i + p j) : a ≤ i ∨ a ≤ j := by
  by_contra! hn
  have hi := pm.monotone (show i+1 ≤ a from hn.1)
  have hj := pm.monotone (show j+1 ≤ a from hn.2)
  unfold p at *
  rw [pow_succ] at hi hj
  linarith [show 0 < (2:ℤ)^b by positivity]

lemma pair (a b i j : ℕ) (h : p a + p b = p i + p j) : s(a,b) = s(i,j) := by
  have h1 := dom a b i j h
  have h2 := dom b a i j (by linarith)
  have h3 := dom i j a b h.symm
  have h4 := dom j i a b (by linarith)
  rw [Sym2.eq_iff]
  have hu : a=i ∨ a=j ∨ b=i ∨ b=j := by omega
  rcases hu with rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,pm.injective (by linarith)⟩
  · exact Or.inr ⟨rfl,pm.injective (by linarith)⟩
  · exact Or.inr ⟨pm.injective (by linarith),rfl⟩
  · exact Or.inl ⟨pm.injective (by linarith),rfl⟩

def code : Sym2 ℕ → ℤ := Sym2.lift ⟨fun i j => p i+p j,fun _ _ => add_comm _ _⟩

lemma code_inj : Function.Injective code := by
  intro a b
  induction a using Sym2.inductionOn with | _ i j =>
  induction b using Sym2.inductionOn with | _ u v =>
  exact pair _ _ _ _

def mu (D : Finset ℤ) (h : ℤ) := ((D ×ˢ D).filter fun z => z.1-z.2=h).card

lemma energy (B D E : Finset ℤ) (h : ∀ n ∈ B, ∀ d ∈ D, n-d ∈ E) :
    (B.card*D.card)^2 ≤ E.card*(∑ n ∈ B, ∑ m ∈ B, mu D (n-m)) := by
  let f (a : ℤ × ℤ) := a.1-a.2
  let T := B ×ˢ D
  let r := fun y => (T.filter fun a => f a=y).card
  have hf : ∀ a ∈ T, f a ∈ E := fun a ha => h _ (mem_product.mp ha).1 _ (mem_product.mp ha).2
  have ht : ∑ y ∈ E, r y = B.card * D.card := by
    unfold r
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hf,card_product]
  have h2 : ∑ y ∈ E, (r y)^2 = ∑ n ∈ B, ∑ m ∈ B, mu D (n-m) := by
    calc
      _ = ∑ y ∈ E, ∑ a ∈ T with f a=y, r (f a) := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_congr rfl (fun a ha => congrArg r (mem_filter.mp ha).2)]
        simp [r,pow_two]
      _ = ∑ a ∈ T, r (f a) := sum_fiberwise_of_maps_to hf _
      _ = _ := by
        unfold r T mu
        simp only [card_filter,sum_product]
        refine sum_congr rfl (fun n hn => ?_)
        rw [sum_comm]
        simp only [f]
        refine sum_congr rfl (fun m hm => sum_congr rfl (fun i hi =>
          sum_congr rfl (fun j hj => ?_)))
        split_ifs <;> first | rfl | omega
  have hc := sum_mul_sq_le_sq_mul_sq E (fun _ => 1) r
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,ht,h2] using hc

lemma unique (A : Finset ℕ) (h : ℤ) (hh : h ≠ 0) :
    mu (A.image (fun i => 4 * p i)) h ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨x,y⟩ hx ⟨u,v⟩ hu
  simp only [mem_filter,mem_product,mem_image] at hx hu
  obtain ⟨⟨⟨a,_,rfl⟩,⟨b,_,rfl⟩⟩,h1⟩ := hx
  obtain ⟨⟨⟨i,_,rfl⟩,⟨j,_,rfl⟩⟩,h2⟩ := hu
  rcases Sym2.eq_iff.mp (pair a j i b (by linarith)) with ⟨rfl,rfl⟩|⟨rfl,_⟩
  · rfl
  · omega

lemma diagonal (D : Finset ℤ) : mu D 0 = D.card := by
  unfold mu
  rw [card_filter,sum_product]
  simp [sub_eq_zero]

lemma simplify (B D E : Finset ℤ) (L : ℕ) (hL : 2 ≤ L) (hB : B.Nonempty)
    (hc : D.card = L) (hu : ∀ h : ℤ, h ≠ 0 → mu D h ≤ 1)
    (he : (B.card*D.card)^2 ≤ E.card*(∑ n ∈ B, ∑ m ∈ B, mu D (n-m))) :
    B.card*L^2 ≤ E.card*(L+B.card-1) := by
  have hs (n : ℤ) (hn : n ∈ B) : (∑ m ∈ B, mu D (n-m)) ≤ L+B.card-1 := by
    calc
      _ ≤ ∑ m ∈ B, ((if m=n then L-1 else 0)+1) := by
        apply sum_le_sum
        intro m _
        by_cases h : m=n
        · subst m
          rw [sub_self,diagonal,hc,ite_eq_left rfl]
          omega
        · simpa [h] using hu (n-m) (sub_ne_zero.mpr (Ne.symm h))
      _ = _ := by simp [sum_add_distrib,hn]; omega
  have hc' := sum_le_sum hs
  rw [sum_const,smul_eq_mul] at hc'
  rw [hc] at he
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hB)
  convert he.trans (Nat.mul_le_mul_left E.card hc') using 1 <;> ring

end PowDiff

open PowDiff
theorem Conjectures.Goldbach.RedPowerShiftDifferenceCollisions : (by
  classical
  exact
    let mult := fun (D : Finset ℤ) (h : ℤ) =>
      ((D.product D).filter fun z => z.1-z.2=h).card
    ∀ L : ℕ, 2 ≤ L →
      let A := Finset.Icc 1 L
      let P := fun i : ℕ => (2:ℤ)^i
      let D₁ := A.image fun i => 4*P i
      let D₂ := (A.product A).image fun z => 2*P z.1+2*P z.2
      let D₃ := (A.product (A.product A)).image fun z => 2*P z.1+P z.2.1+P z.2.2
      (∀ h : ℤ, h ≠ 0 → mult D₁ h ≤ 1) ∧
      L ≤ mult D₂ 4 ∧ (L+1).choose 2 ≤ mult D₃ 4 ∧
      ∀ B E : Finset ℤ, ∀ D ∈ ({D₁,D₂,D₃} : Finset (Finset ℤ)),
        (∀ n ∈ B, ∀ d ∈ D, n-d ∈ E) →
        (B.card*D.card)^2 ≤ E.card*(∑ n ∈ B, ∑ m ∈ B, mult D (n-m)) ∧
        (D=D₁ → B.Nonempty → B.card*L^2 ≤ E.card*(L+B.card-1))) := by
  intro mult L hL A P D₁ D₂ D₃
  have h1 : 1 ∈ A := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h2 : 2 ∈ A := mem_Icc.mpr ⟨by norm_num,hL⟩
  have ha : A.card = L := by simp [A,Nat.card_Icc]
  have hc : D₁.card = L := by
    unfold D₁
    rw [card_image_of_injective, ha]
    intro a b h
    exact pm.injective (by change 4*p a = 4*p b at h;omega)
  refine ⟨unique A,?_,?_,?_⟩
  · change L ≤ mu D₂ 4
    rw [←ha]
    apply card_le_card_of_injOn (fun i => (2*P 2+2*P i,2*P 1+2*P i))
    · intro i hi
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image.mpr ⟨(2,i),mem_product.mpr ⟨h2,hi⟩,rfl⟩,
         mem_image.mpr ⟨(1,i),mem_product.mpr ⟨h1,hi⟩,rfl⟩⟩,by unfold P;ring⟩
    · intro i _ j _ he
      change (2*p 2+2*p i,2*p 1+2*p i) = (2*p 2+2*p j,2*p 1+2*p j) at he
      exact pm.injective (by have := congrArg Prod.fst he; simp only at this; omega)
  · change (L+1).choose 2 ≤ mu D₃ 4
    rw [← ha,← card_sym2]
    apply card_le_card_of_injOn (fun z => (8+PowDiff.code z,4+PowDiff.code z))
    · intro z hz
      induction z using Sym2.inductionOn with | _ i j =>
      have h := mk_mem_sym2_iff.mp hz
      change (8+(P i+P j),4+(P i+P j)) ∈ _
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image.mpr ⟨(2,i,j),mem_product.mpr ⟨h2,mem_product.mpr h⟩,by unfold P;ring⟩,
         mem_image.mpr ⟨(1,i,j),mem_product.mpr ⟨h1,mem_product.mpr h⟩,by unfold P;ring⟩⟩,by ring⟩
    · intro i _ j _ he
      exact code_inj (add_left_cancel (congrArg Prod.fst he))
  · intro B E D _ h
    have he := energy B D E h
    refine ⟨he,?_⟩
    rintro rfl hb
    exact simplify B D₁ E L hL hb hc (unique A) he
