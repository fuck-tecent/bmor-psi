import Mathlib

theorem Conjectures.Goldbach.AcantFreimanG3 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (A : Finset (ZMod n)), A.Nonempty → (((A ×ˢ A).image (fun x : ZMod n × ZMod n => x.1+x.2)).card = A.card) → ∃ (H : AddSubgroup (ZMod n)) (x : ZMod n), ∀ a : ZMod n, (a ∈ A ↔ a-x ∈ H)) := by
  classical
  intro n inst A hA hcard
  obtain ⟨x,hx⟩ := hA
  let S := (A ×ˢ A).image (fun z : ZMod n × ZMod n => z.1+z.2)
  have memS {a b : ZMod n} (ha : a∈A) (hb : b∈A) : a+b∈S :=
    Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  have cover {a : ZMod n} (ha : a∈A) {z : ZMod n} (hz : z∈S) : ∃ b∈A, a+b=z := by
    have hs : A.image (fun b => a+b) ⊆ S := by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact memS ha hb
    have hc : (A.image (fun b => a+b)).card = A.card := Finset.card_image_of_injective _ (add_right_injective a)
    have he : A.image (fun b => a+b) = S := Finset.eq_of_subset_of_card_le hs (by simpa only [hc] using hcard.le)
    exact Finset.mem_image.mp (he ▸ hz)
  let H : AddSubgroup (ZMod n) := by
    refine ⟨⟨⟨{t | t+x∈A},?_⟩,?_⟩,?_⟩
    · intro t s ht hs
      obtain ⟨b,hb,he⟩ := cover hx (memS ht hs)
      change t+s+x ∈ A
      convert hb using 1 <;> linear_combination -he
    · change 0+x ∈ A
      simpa using hx
    · intro t ht
      obtain ⟨b,hb,he⟩ := cover ht (memS hx hx)
      change -t+x ∈ A
      convert hb using 1 <;> linear_combination -he
  refine ⟨H,x,fun a => ?_⟩
  change a∈A ↔ a-x+x∈A
  simp
