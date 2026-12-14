import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectiveSplit

namespace RectangleProjectiveRepeat
open Finset RectangleProjectiveSplit

theorem product_range {K : ℕ} (A B : Finset ℕ)
    (hA : ∀ a∈A,a.Prime ∧ K<a ∧ a≤2*K)
    (hB : ∀ b∈B,b.Prime ∧ 3*K<b ∧ b≤4*K) :
    ∀ u∈products A B, 0 < u ∧ u≤8*K^2 := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  have aa := hA _ ha
  have bb := hB _ hb
  constructor
  · exact Nat.mul_pos aa.1.pos bb.1.pos
  · change z.1*z.2≤8*K^2
    calc
      _ ≤ (2*K)*(4*K) := Nat.mul_le_mul aa.2.2 bb.2.2
      _ = _ := by ring

theorem product_card {M K : ℕ} (A B : Finset ℕ)
    (hA : ∀ a∈A,a.Prime ∧ K<a ∧ a≤2*K)
    (hB : ∀ b∈B,b.Prime ∧ 3*K<b ∧ b≤4*K)
    (ha : A.card≤M) (hb : B.card≤M) :
    (products A B).card≤M^2 := by
  unfold products
  rw [Finset.card_image_of_injOn (val_inj A B hA hB),Finset.card_product,pow_two]
  exact Nat.mul_le_mul ha hb

theorem repeats {M K : ℕ} (A B : Finset ℕ) (hK : 32≤K) (hM : 1≤M)
    (hA : ∀ a∈A,a.Prime ∧ K<a ∧ a≤2*K)
    (hB : ∀ b∈B,b.Prime ∧ 3*K<b ∧ b≤4*K)
    (ha : A.card≤M) (hb : B.card≤M) :
    (solutions A B).card ≤ 9*M^5+∑ s∈B,(ProjectiveEnergy.integerPin A B s).card := by
  let V := products A B
  have hr := product_range A B hA hB
  have hc : V.card≤M^2 := product_card A B hA hB ha hb
  have hPrime : ∀ b∈B,b.Prime ∧ K≤b := fun b hz =>
    ⟨(hB b hz).1,by have h := (hB b hz).2.1; omega⟩
  have hK' : 0<K := by omega
  have hbig : 16*K^2<K^3 := by
    calc
      _ < K*K^2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  have hsize (i : ℕ×ℕ) (hi : i∈V×ˢV) :
      ((i.1:ℤ)+i.2).natAbs<K^3 ∧ ((i.1:ℤ)-i.2).natAbs<K^3 := by
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hi
    have h := Nat.add_le_add (hr _ h1).2 (hr _ h2).2
    have h' : i.1+i.2<K^3 := by
      exact (h.trans_eq (by ring : 8*K^2+8*K^2=16*K^2)).trans_lt hbig
    have hs : ((i.1:ℤ)+i.2).natAbs ≤ i.1+i.2 := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_add_le (i.1:ℤ) (i.2:ℤ)
    have hd : ((i.1:ℤ)-i.2).natAbs ≤ i.1+i.2 := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le (i.1:ℤ) (i.2:ℤ)
    exact ⟨hs.trans_lt h',hd.trans_lt h'⟩

  have hz (i : ℕ×ℕ) (hi : i∈V×ˢV) (h : (i.1:ℤ)+i.2=0) : i.1=i.2 := by
    have h0 := (hr _ (Finset.mem_product.mp hi).1).1
    omega
  have hh : 2*A.card*V.card^2+B.card*A.card*V.card≤3*M^5 := by
    have h1 : 1≤M := hM
    calc
      _ ≤ 2*M*(M^2)^2+M*M*M^2 := by gcongr
      _ = 2*M^5+M^4 := by ring
      _ ≤ 2*M^5+M^4*M := by
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (M^4) h1) _
      _ = _ := by ring
  have hp : (plus A B).card≤3*M^5 :=
    (plus_encode A B (val_inj A B hA hB)).trans
      ((RectangleEnergyLocal.signed_repeated_factor_total_le B A V 1 (by norm_num)
        hK' hPrime (fun j => (j.1:ℤ)+j.2) (fun i hi => (hsize i hi).1) hz).trans hh)
  have hd : (cross A B).card≤3*M^5 :=
    (cross_encode A B (val_inj A B hA hB)).trans
      ((RectangleEnergyLocal.signed_repeated_factor_total_le B A V (-1) (by norm_num)
        hK' hPrime (fun j => (j.1:ℤ)-j.2) (fun i hi => (hsize i hi).2) (by intro i _ h; omega)).trans hh)
  have hg := good_le_pins A B
  exact (split_count A B).trans (by omega)

end RectangleProjectiveRepeat
