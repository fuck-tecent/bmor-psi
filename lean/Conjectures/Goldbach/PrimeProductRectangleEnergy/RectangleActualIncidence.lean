import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleActualSelection

namespace RectangleActualIncidence
open Finset
open RectangleActualRows (keys residue weight)
open RectangleActualSelection (rwTier)
open RectangleFrozenAssembly (ints)
open RectangleFrozenTransport (intProd)
open RectangleExactResidue (tier dilate)
open scoped Classical

structure Geometry (K M : ℕ) (A B : Finset ℕ) : Prop where
  hK : 32 ≤ K
  hM : 1 ≤ M
  hsmall : M^3 ≤ K
  hA : A.card ≤ M
  hB : B.card ≤ M
  pA : ∀ a∈A,a.Prime ∧ K < a ∧ a ≤ 4*K
  pB : ∀ b∈B,b.Prime ∧ K < b ∧ b ≤ 4*K
  wA : ∀ x∈ints A,∀ y∈ints A,y-x < (K:ℤ)
  wB : ∀ x∈ints B,∀ y∈ints B,y-x < (K:ℤ)
  disj : Disjoint A B

theorem Geometry.swap {K M A B} (g : Geometry K M A B) : Geometry K M B A :=
  ⟨g.hK,g.hM,g.hsmall,g.hB,g.hA,g.pB,g.pA,g.wB,g.wA,g.disj.symm⟩

def rows (A B : Finset ℕ) (T : ℕ) (G : Finset (ℕ×ℤ)) (a : ℕ) :=
  G.filter (fun z => 0 < rwTier A B T a z)

theorem row_mem_tier {A B : Finset ℕ} {T : ℕ} {G : Finset (ℕ×ℤ)} {a : ℕ} {z : ℕ×ℤ}
    (hz : z∈rows A B T G a) : residue a z∈tier (intProd A B) (a:ℤ) T := by
  have hh := (Finset.mem_filter.mp hz).2
  by_contra hn
  simp [rwTier,hn] at hh

theorem tier_card_le {M : ℕ} {A B : Finset ℕ} (ha : A.card ≤ M) (hb : B.card ≤ M) (a : ℤ) (T : ℕ) :
    (tier (intProd A B) a T).card ≤ M^2 := by
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_image_le.trans
  exact (RectangleRowRectangle.card_intProd_le A B).trans
    (by simpa [pow_two] using Nat.mul_le_mul ha hb)

theorem pivot {K M : ℕ} {A B : Finset ℕ} (g : Geometry K M A B)
    (T k : ℕ) (G : Finset (ℕ×ℤ)) (hG : G⊆keys A B)
    (hk : ∀ z∈G,k ≤ weight A z) (a : ℕ) (ha : a∈A) :
    (k:ℝ)*((rows A B T G a).card:ℝ) ≤
      3*(M:ℝ)^2*((tier (intProd A B) a T).card:ℝ)^((2:ℝ)/3)
      +(M:ℝ)^2+(M:ℝ)*(tier (intProd A B) a T).card := by
  letI : Fact a.Prime := ⟨(g.pA a ha).1⟩
  let R := rows A B T G a
  let f (z : ℕ×ℤ) := ((z.1:ℤ),z.2)
  let RI := R.image f
  let S := tier (intProd A B) (a:ℤ) T
  let J := S.image (fun r : ℤ => -(r:ZMod a))
  have hRI : RI.card=R.card := by
    apply Finset.card_image_of_injective
    intro z w he
    have h1 := congrArg (fun x : ℤ×ℤ => x.1) he
    have h2 := congrArg (fun x : ℤ×ℤ => x.2) he
    change (z.1:ℤ)=(w.1:ℤ) at h1
    exact Prod.ext (by exact_mod_cast h1) h2
  have hR : R⊆keys A B := (Finset.filter_subset _ _).trans hG
  have hJ : J.card ≤ S.card := Finset.card_image_le
  have haK := (g.pA a ha).2.1
  have hcap : M^3*J.card ≤ a^3 := by
    calc
      _ ≤ M^3*M^2 := Nat.mul_le_mul_left _ (hJ.trans (tier_card_le g.hA g.hB _ _))
      _ = M^5 := by ring
      _ ≤ M^9 := pow_le_pow_right₀ g.hM (by decide)
      _ = (M^3)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (g.hsmall.trans haK.le) 3
  have hPts : ∀ z∈RI,z.1∈ints B := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image_of_mem _ (Finset.mem_product.mp (hR hz)).1
  have h0 : ∀ z∈ints B,(z:ZMod a)≠0 := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (show z∈B.image (fun b : ℕ => (b:ℤ)) from hz)
    have hne : b≠a := by
      intro e
      exact Finset.disjoint_left.mp g.disj ha (e ▸ hb)
    simpa only [Int.cast_natCast] using
      RectangleActualResidues.distinct_prime_cast (g.pA _ ha).1 (g.pB _ hb).1 hne
  have hw : ∀ z∈RI,k ≤ (RectangleResidueIncidence.witnesses (ints A) z.2).card := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact hk z (Finset.mem_filter.mp hz).1
  have hActive : RectangleResidueIncidence.active a RI J=RI := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    have hm : residue a z∈S := row_mem_tier hz
    have he : -((residue a z:ℤ):ZMod a)=((f z).1:ZMod a)*((f z).2:ZMod a) := by
      change -((residue a z:ℤ):ZMod a)=((f z).1:ZMod a)*((f z).2:ZMod a)
      simp [residue,dilate,f,ZMod.intCast_mod]
    exact Finset.mem_image.mpr ⟨residue a z,hm,he⟩
  have hit := RectangleExactIncidence.per_pivot RI (ints A) (ints B) J k
    ((RectangleFrozenAssembly.ints_card A).le.trans g.hA)
    ((RectangleFrozenAssembly.ints_card B).le.trans g.hB) hcap hPts h0
    (RectangleActualResidues.injective_on_ints _ g.wA haK)
    (RectangleActualResidues.injective_on_ints _ g.wB haK) hw
  rw [hActive,hRI] at hit
  have hJr : (J.card:ℝ) ≤ S.card := by exact_mod_cast hJ
  refine hit.trans ?_
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ (J.card:ℝ)) hJr (by norm_num : 0 ≤ (2:ℝ)/3)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpow (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left hJr (by positivity))

end RectangleActualIncidence
