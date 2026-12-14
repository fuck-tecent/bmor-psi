import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleTripleWedge

open Finset
namespace RectangleTriplePatterns

abbrev Triple := (ℤ × ℤ) × ℤ
abbrev Code := ℤ × ((ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))

def code (z : Triple × Triple) : Code :=
  (z.1.1.1-z.2.1.1, (z.1.1.1,z.2.1.1),(z.1.1.2,z.2.1.2),(z.1.2,z.2.2))


theorem transposed_budget (B H : Finset ℤ) (F : Finset (Triple × Triple))
    (hm : ∀ z∈F,z.1∈(B ×ˢ B) ×ˢ B ∧ z.2∈(B ×ˢ B) ×ˢ B)
    (he : ∀ z∈F,z.1.1.1-z.2.1.1 ∈ H ∧
      z.1.1.2-z.2.1.2=z.1.1.1-z.2.1.1 ∧ z.1.2-z.2.2=z.1.1.1-z.2.1.1) :
    F.card ≤ ∑ d∈H,(RectangleGapGraph.df B d).card^3 := by
  let R (d : ℤ) := (((RectangleGapGraph.df B d) ×ˢ ((RectangleGapGraph.df B d) ×ˢ
    (RectangleGapGraph.df B d)))).image (fun z => (d,z))
  have hmap : ∀ z∈F,code z∈H.biUnion R := by
    intro z hz
    obtain ⟨hd,h2,h3⟩ := he z hz
    obtain ⟨h1,h2'⟩ := hm z hz
    obtain ⟨hx,hc⟩ := Finset.mem_product.mp h1
    obtain ⟨hy,hd'⟩ := Finset.mem_product.mp h2'
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hx
    obtain ⟨ha',hb'⟩ := Finset.mem_product.mp hy
    apply Finset.mem_biUnion.mpr
    refine ⟨_,hd,Finset.mem_image.mpr ⟨(code z).2,?_,rfl⟩⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,ha'⟩,rfl⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,hb'⟩,h2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hd'⟩,h3⟩⟩⟩
  have hi : Set.InjOn code (↑F : Set (Triple × Triple)) := by
    rintro ⟨⟨⟨x,y⟩,c⟩,⟨⟨u,v⟩,d⟩⟩ hx ⟨⟨⟨xx,yy⟩,cc⟩,⟨⟨uu,vv⟩,dd⟩⟩ hxx hh
    simp only [code,Prod.mk.injEq] at hh
    obtain ⟨_,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩ := hh
    rfl
  calc
    _ ≤ (H.biUnion R).card := Finset.card_le_card_of_injOn code hmap hi
    _ ≤ ∑ d∈H,(R d).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      refine Finset.card_image_le.trans_eq ?_
      simp only [Finset.card_product,pow_succ,pow_zero,one_mul]
      ring

theorem residue_card {s : ℕ} [Fact s.Prime] (A B : Finset ℤ) (r : ZMod s)
    (hn : ∀ a∈A, (a:ZMod s) ≠ 0)
    (hi : Set.InjOn (fun b : ℤ => (b:ZMod s)) (↑B : Set ℤ)) :
    (((A ×ˢ B).image (fun z : ℤ × ℤ => z.1*z.2)).filter (fun y : ℤ => (↑y:ZMod s)=r)).card≤A.card := by
  let F := (A ×ˢ B).filter (fun z => ((z.1:ZMod s)*(z.2:ZMod s))=r)
  let f (z : ℤ×ℤ) := z.1*z.2
  have hF : ((A ×ˢ B).image f).filter (fun y : ℤ => (↑y:ZMod s)=r) ⊆ F.image f := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h₁
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
      ⟨hz,by simpa only [f,Int.cast_mul] using h₂⟩,rfl⟩
  have hm : F.card≤A.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro z hz
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    · intro z hz z' hz' h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
      obtain ⟨h1',h2'⟩ := Finset.mem_filter.mp hz'
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp h1
      have hb' := (Finset.mem_product.mp h1').2
      have he := h2.trans h2'.symm
      change ((z.1:ZMod s)*(z.2:ZMod s))=(z'.1:ZMod s)*(z'.2:ZMod s) at he
      rw [←h] at he
      exact Prod.ext h (hi hb hb' (mul_left_cancel₀ (hn _ ha) he))
  exact ((Finset.card_le_card hF).trans Finset.card_image_le).trans hm


theorem exact_star_branches {M W R S L N m k : ℝ}
    (hM : 0 < M) (hS : 0 < S) (hL : 0 < L)
    (hW : 0 ≤ W) (hR : 0 ≤ R) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hbal : L^7*N^3*k^3*W*R=M^3*S^3)
    (h : N^3*m^6≤M^10*W*R*L^3 ∨ N^6*m^6*k^3*L^4≤M^13*S^3) :
    N^30*k^9*m^42≤M^79*W^4*R^4*S^9 := by
  have hL₀ : N^3*m^6≤M^10*W*R*L^3 := by
    rcases h with h₁|h₂
    · exact h₁
    · apply le_of_mul_le_mul_right _ (by positivity : 0 < M^3*S^3)
      calc
        _ = (N^6*m^6*k^3*L^4)*(L^3*W*R) := by rw [←hbal]; ring
        _ ≤ (M^13*S^3)*(L^3*W*R) := mul_le_mul_of_nonneg_right h₂ (by positivity)
        _ = _ := by ring
  have hH₀ : N^6*m^6*k^3*L^4≤M^13*S^3 := by
    calc
      _ = (N^3*m^6)*(N^3*k^3*L^4) := by ring
      _ ≤ (M^10*W*R*L^3)*(N^3*k^3*L^4) := mul_le_mul_of_nonneg_right hL₀ (by positivity)
      _ = M^10*(L^7*N^3*k^3*W*R) := by ring
      _ = _ := by rw [hbal]; ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < L^12)
  calc
    _ = (N^3*m^6)^4*(N^6*m^6*k^3*L^4)^3 := by ring
    _ ≤ (M^10*W*R*L^3)^4*(M^13*S^3)^3 := by gcongr
    _ = _ := by ring

theorem falling_three (n : ℝ) (hn : 4 ≤ n) :
    n^3 ≤ 4*n*(n-1)*(n-2) := by
  have h1 : n/2 ≤ n-1 := by linarith
  have h2 : n/2 ≤ n-2 := by linarith
  have hn₀ : 0 ≤ n := by linarith
  have hn₁ : 0 ≤ n-1 := by linarith
  have hq : (n/2)*(n/2) ≤ (n-1)*(n-2) := by gcongr
  have h := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4*n by positivity)
  nlinarith only [h]


theorem sum_cubes_dominate {I : Type*} (S : Finset I) (q : I → ℝ)
    (hq : ∀ i∈S,0 ≤ q i) :
    (∑ i∈S,q i)^3 ≤ (S.card:ℝ)^2*∑ i∈S,(q i)^3 := by
  let t := ∑ i∈S,q i
  let D := ∑ i∈S,(q i)^2
  let C := ∑ i∈S,(q i)^3
  have ht : 0 ≤ t := Finset.sum_nonneg hq
  by_cases h0 : t=0
  · change t^3 ≤ (S.card:ℝ)^2*C
    rw [h0]
    have hc : 0 ≤ C := Finset.sum_nonneg (fun i hi => pow_nonneg (hq i hi) _)
    simpa using (mul_nonneg (sq_nonneg ((S.card:ℝ))) hc)
  · have h₁ : t^2 ≤ (S.card:ℝ)*D := by
      simpa only [t,D,one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
        using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) q
    have h₂ : D^2 ≤ t*C := by
      have he :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (q i)) (fun i => q i*Real.sqrt (q i))
      have H1 : (∑ i∈S, Real.sqrt (q i) * (q i * Real.sqrt (q i))) = D := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←mul_assoc,mul_comm (Real.sqrt (q i)) (q i),mul_assoc,←pow_two,
          Real.sq_sqrt (hq i hi),pow_two]
      have H2 : (∑ i∈S,(Real.sqrt (q i))^2) = t :=
        Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hq i hi))
      have H3 : (∑ i∈S,(q i*Real.sqrt (q i))^2) = C := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_pow,Real.sq_sqrt (hq i hi)]
        ring
      rwa [H1,H2,H3] at he
    have h4 : t^3*t ≤ (S.card:ℝ)^2*C*t := by
      calc
        _ = (t^2)^2 := by ring
        _ ≤ ((S.card:ℝ)*D)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
        _ = (S.card:ℝ)^2*D^2 := by ring
        _ ≤ (S.card:ℝ)^2*(t*C) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 (lt_of_le_of_ne ht (Ne.symm h0))

end RectangleTriplePatterns
