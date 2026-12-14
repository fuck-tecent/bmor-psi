import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlModular

namespace RectangleControlUnion
open Finset


theorem cubic_add {I : Type*} (S : Finset I) (f g h : I → ℝ) {H a b : ℝ}
    (hf : ∀ i∈S, 0 ≤ f i) (hg : ∀ i∈S, 0 ≤ g i) (hh : ∀ i∈S, 0 ≤ h i)
    (hle : ∀ i∈S, h i ≤ f i+g i)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (∑ i∈S,(f i)^3) ≤ H*a^3) (h2 : (∑ i∈S,(g i)^3) ≤ H*b^3) :
    (∑ i∈S,(h i)^3) ≤ H*(a+b)^3 := by
  have hp := Real.Lp_add_le_of_nonneg (s:=S) (f:=f) (g:=g)
    (p:=(3:ℝ)) (by norm_num) hf hg
  simp only [Real.rpow_ofNat] at hp
  have ra : (H*a^3)^((1:ℝ)/3)=H^((1:ℝ)/3)*a := by
    rw [Real.mul_rpow hH (pow_nonneg ha _),←Real.rpow_natCast_mul ha]
    norm_num [Real.rpow_one]
  have rb : (H*b^3)^((1:ℝ)/3)=H^((1:ℝ)/3)*b := by
    rw [Real.mul_rpow hH (pow_nonneg hb _),←Real.rpow_natCast_mul hb]
    norm_num [Real.rpow_one]
  have f3 : 0 ≤ ∑ i∈S,(f i)^3 := Finset.sum_nonneg (fun i hi => pow_nonneg (hf i hi) _)
  have g3 : 0 ≤ ∑ i∈S,(g i)^3 := Finset.sum_nonneg (fun i hi => pow_nonneg (hg i hi) _)
  have h3 : 0 ≤ ∑ i∈S,(h i)^3 := Finset.sum_nonneg (fun i hi => pow_nonneg (hh i hi) _)
  have hfg : (∑ i∈S,(h i)^3) ≤ ∑ i∈S,(f i+g i)^3 :=
    Finset.sum_le_sum (fun i hi => pow_le_pow_left₀ (hh i hi) (hle i hi) 3)
  have hs : (∑ i∈S,(h i)^3)^((1:ℝ)/3) ≤ H^((1:ℝ)/3)*(a+b) := by
    calc
      _ ≤ (∑ i∈S,(f i+g i)^3)^((1:ℝ)/3) := Real.rpow_le_rpow h3 hfg (by norm_num)
      _ ≤ (∑ i∈S,(f i)^3)^((1:ℝ)/3)+(∑ i∈S,(g i)^3)^((1:ℝ)/3) := hp
      _ ≤ (H*a^3)^((1:ℝ)/3)+(H*b^3)^((1:ℝ)/3) := add_le_add
        (Real.rpow_le_rpow f3 h1 (by norm_num)) (Real.rpow_le_rpow g3 h2 (by norm_num))
      _ = _ := by rw [ra,rb,mul_add]
  have he := pow_le_pow_left₀ (Real.rpow_nonneg h3 _) hs 3
  rw [←Real.rpow_mul_natCast h3,mul_pow,←Real.rpow_mul_natCast hH] at he
  norm_num [Real.rpow_one] at he
  exact he

theorem nz_union (p : ℕ) [Fact p.Prime] (A B : Finset ℤ) :
    RectangleControlModular.nzImage p (A∪B) =
      RectangleControlModular.nzImage p A ∪ RectangleControlModular.nzImage p B := by
  rw [RectangleControlModular.nzImage,RectangleControlModular.nzSource,
    Finset.filter_union,Finset.image_union]
  rfl

theorem weight_union (p : ℕ) [Fact p.Prime] (A B : Finset ℤ)
    (Y : Finset (ZMod p)) (c : ZMod p) :
    RectangleControlModular.prodWeight p (RectangleControlModular.nzImage p (A∪B)) Y c ≤
      RectangleControlModular.prodWeight p (RectangleControlModular.nzImage p A) Y c+
      RectangleControlModular.prodWeight p (RectangleControlModular.nzImage p B) Y c := by
  have h : RectangleControlModular.prodPairs p (RectangleControlModular.nzImage p (A∪B)) Y c =
      RectangleControlModular.prodPairs p (RectangleControlModular.nzImage p A) Y c ∪
      RectangleControlModular.prodPairs p (RectangleControlModular.nzImage p B) Y c := by
    rw [nz_union]
    ext z
    simp [RectangleControlModular.prodPairs,or_and_right]
  unfold RectangleControlModular.prodWeight
  rw [h]
  exact Finset.card_union_le _ _

theorem combine_test (p : ℕ) [Fact p.Prime] (A B : Finset ℤ)
    (Y : Finset (ZMod p)) (H : ℝ) (hH : 0 ≤ H) (hAB : Disjoint A B)
    (hA : (RectangleControlModular.moment p (RectangleControlModular.nzImage p A) Y:ℝ)
      ≤ H*(A.card:ℝ)^3)
    (hB : (RectangleControlModular.moment p (RectangleControlModular.nzImage p B) Y:ℝ)
      ≤ H*(B.card:ℝ)^3) :
    (RectangleControlModular.moment p (RectangleControlModular.nzImage p (A∪B)) Y:ℝ)
      ≤ H*((A∪B).card:ℝ)^3 := by
  rw [Finset.card_union_of_disjoint hAB,Nat.cast_add]
  let U := RectangleControlModular.nzImage p
  have hw : ∀ c : ZMod p,
      (RectangleControlModular.prodWeight p (U (A∪B)) Y c:ℝ) ≤
        (RectangleControlModular.prodWeight p (U A) Y c:ℝ)+
        (RectangleControlModular.prodWeight p (U B) Y c:ℝ) := by
    intro c
    exact_mod_cast weight_union p A B Y c
  have h :=
    cubic_add (univ : Finset (ZMod p))
      (fun c => (RectangleControlModular.prodWeight p (U A) Y c:ℝ))
      (fun c => (RectangleControlModular.prodWeight p (U B) Y c:ℝ))
      (fun c => (RectangleControlModular.prodWeight p (U (A∪B)) Y c:ℝ))
      (by intros; positivity) (by intros; positivity) (by intros; positivity) (fun c _ => hw c)
      hH (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by simpa [RectangleControlModular.moment] using hA)
      (by simpa [RectangleControlModular.moment] using hB)
  simpa [RectangleControlModular.moment] using h

end RectangleControlUnion
