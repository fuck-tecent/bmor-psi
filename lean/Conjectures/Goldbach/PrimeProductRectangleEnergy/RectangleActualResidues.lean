import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleActualRows

namespace RectangleActualResidues
open Finset
open RectangleFrozenAssembly (ints)
open RectangleFrozenTransport (intProd)
open RectangleExactResidue (dilate mass tier)
open RectangleActualRows (gaps keys residue row rowWeight)

theorem nat_abs_of_dvd {a : ℕ} {z : ℤ} (h : (a:ℤ)∣z) : a∣z.natAbs := by
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

theorem nonzero_int_cast {a : ℕ} {z : ℤ} (h : z≠0) (hb : z.natAbs < a) : (z:ZMod a)≠0 := by
  intro he
  exact (not_le_of_gt hb) (Nat.le_of_dvd (Int.natAbs_pos.mpr h)
    (nat_abs_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z a).mp he)))

theorem distinct_prime_cast {a p : ℕ} (ha : a.Prime) (hp : p.Prime) (hne : p≠a) :
    (p:ZMod a)≠0 := by
  intro hz
  exact hne (((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p a).mp hz)).resolve_left ha.ne_one).symm

theorem injective_on_ints {a K : ℕ} (X : Finset ℤ)
    (hw : ∀ x∈X,∀ y∈X,y-x < (K:ℤ)) (ha : K < a) :
    Set.InjOn (fun x : ℤ => (x:ZMod a)) (↑X : Set ℤ) := by
  intro x hx y hy he
  by_contra hn
  have hne : y-x≠0 := sub_ne_zero.mpr (Ne.symm hn)
  have hlt : (y-x).natAbs < a := by
    have h1 := hw x hx y hy
    have h2 := hw y hy x hx
    omega
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y a).mp he
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (nat_abs_of_dvd hd))

theorem residue_nonzero {K a : ℕ} {A B : Finset ℕ} (z : ℕ × ℤ)
    (hz : z∈keys A B) (ha : a.Prime) (haA : a∈A) (haK : K < a)
    (hB : ∀ p∈B,p.Prime) (hAB : Disjoint A B)
    (hwA : ∀ x∈ints A,∀ y∈ints A,y-x < (K:ℤ)) : residue a z≠0 := by
  letI : Fact a.Prime := ⟨ha⟩
  obtain ⟨hzB,hzg⟩ := Finset.mem_product.mp hz
  obtain ⟨hn,hH⟩ := RectangleActualRows.gap_small hwA z.2 hzg
  have hpa : z.1≠a := by
    intro e
    exact Finset.disjoint_left.mp hAB haA (e ▸ hzB)
  have hpz : (z.1:ZMod a)≠0 := distinct_prime_cast ha (hB _ hzB) hpa
  have hhz : (z.2:ZMod a)≠0 := nonzero_int_cast hn (hH.trans haK)
  intro he
  have hf : ((residue a z:ℤ):ZMod a) = -((z.1:ZMod a)*(z.2:ZMod a)) := by
    simp [residue,dilate,ZMod.intCast_mod]
  exact (neg_ne_zero.mpr (mul_ne_zero hpz hhz)) (hf.symm.trans (by simp [he]))


theorem mass_le {K a : ℕ} (A B : Finset ℕ) (ha : a.Prime) (haK : K < a)
    (hA : ∀ x∈A,x.Prime) (hwB : ∀ x∈ints B,∀ y∈ints B,y-x < (K:ℤ))
    {r : ℤ} (hr : r≠0) :
    mass (intProd A B) (a:ℤ) r ≤ A.card := by
  letI : Fact a.Prime := ⟨ha⟩
  let P := (A.product B).filter (fun u => ((u.1:ℤ)*(u.2:ℤ)) % a=r)
  have hsurj : mass (intProd A B) (a:ℤ) r ≤ P.card := by
    unfold mass
    apply Finset.card_le_card_of_surjOn (fun (u : ℕ×ℕ) => (u.1:ℤ)*(u.2:ℤ))
    intro y hy
    obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
    obtain ⟨x,hx,b,hb,rfl⟩ := RectangleRowRectangle.mem_prod.mp hy
    exact ⟨(x,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hb⟩,he⟩,rfl⟩
  refine hsurj.trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro u hu
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (show u∈P from hu)).1).1
  · intro u hu v hv he
    obtain ⟨hum,huR⟩ := Finset.mem_filter.mp (show u∈P from hu)
    obtain ⟨hvm,hvR⟩ := Finset.mem_filter.mp (show v∈P from hv)
    obtain ⟨huA,huB⟩ := Finset.mem_product.mp hum
    obtain ⟨hvA,hvB⟩ := Finset.mem_product.mp hvm
    change u.1=v.1 at he
    change ((u.1:ℤ)*(u.2:ℤ)) % (a:ℤ) = r at huR
    change ((v.1:ℤ)*(v.2:ℤ)) % (a:ℤ) = r at hvR
    have hua : u.1≠a := by
      intro e
      apply hr
      rw [e, Int.mul_emod] at huR
      simpa using huR.symm
    have hez := (ZMod.intCast_eq_intCast_iff' ((u.1:ℤ)*(u.2:ℤ))
      ((v.1:ℤ)*(v.2:ℤ)) a).mpr (huR.trans hvR.symm)
    have hez' : (u.1:ZMod a)*(u.2:ZMod a)=(u.1:ZMod a)*(v.2:ZMod a) := by
      simpa only [Int.cast_mul,Int.cast_natCast,← he] using hez
    have hvv := mul_left_cancel₀ (distinct_prime_cast ha (hA _ huA) hua) hez'
    have hi : (u.2:ℤ)=(v.2:ℤ) := (injective_on_ints (ints B) hwB haK)
      (Finset.mem_image_of_mem _ huB) (Finset.mem_image_of_mem _ hvB) (by simpa using hvv)
    exact Prod.ext he (by exact_mod_cast hi)

theorem row_residue {A B : Finset ℕ} {a : ℕ} {z : ℕ × ℤ} {w : ℤ × ℤ}
    (hw : w∈row A B a z) : w.2∈intProd A B ∧ w.2 % (a:ℤ)=residue a z := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hw
  have hV := (Finset.mem_product.mp hm).2
  change (a:ℤ)*w.1-w.2=dilate z at he
  have he' : w.2=(a:ℤ)*w.1-dilate z := by linarith
  refine ⟨hV,?_⟩
  apply (ZMod.intCast_eq_intCast_iff' w.2 (-dilate z) a).mp
  rw [he']
  simp

theorem mass_pos_of_row {A B : Finset ℕ} {a : ℕ} {z : ℕ × ℤ}
    (h : 0 < rowWeight A B a z) : 0 < mass (intProd A B) (a:ℤ) (residue a z) := by
  obtain ⟨w,hw⟩ := Finset.card_pos.mp h
  exact Finset.card_pos.mpr ⟨w.2,Finset.mem_filter.mpr (row_residue hw)⟩

end RectangleActualResidues
