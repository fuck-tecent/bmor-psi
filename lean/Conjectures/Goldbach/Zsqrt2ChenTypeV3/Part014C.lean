import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part014B
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part001

section
namespace RootTwoDot.HinzBilinearIdeal
open HinzBilinearAux GoldenMultiplicativeSieve GoldenGauss
open GoldenModulus (GMod)
open scoped Classical BigOperators

structure Family (ι : Type*) [Fintype ι] where
  D : ι→GI
  hd : ∀ i, D i ≠ 0
  hdis : ∀ i j, i≠j → ¬Associated (D i) (D j)
  Q : ℚ
  hQ : 1≤Q
  hN : ∀ i, |((QuadraticAlgebra.norm (D i):ℤ):ℚ)| ≤ Q
  J : ∀ i, Finset (MulChar (GMod (D i)) ℂ)
  hJ : ∀ i, ∀ χ∈J i, PrimitiveOnCongruenceKernels χ

structure Support (r s : ℝ) where
  I : Ideal GI
  hI : I ≠ ⊥
  S : Finset GI
  hmem : ∀ a∈S, a∈I
  X : ℝ
  Y : ℝ
  hx : 0<X
  hy : 0<Y
  inside : ∀ a∈S, 0<emb r a ∧ 0<emb s a ∧ emb r a≤X ∧ emb s a≤Y

variable {ι : Type*} [Fintype ι] (F : Family ι)

abbrev Index := (i : ι) × ↥(F.J i)
noncomputable def absNorm (i : ι) : ℝ := (QuadraticAlgebra.norm (F.D i)).natAbs
noncomputable def phi (i : ι) : ℝ := Nat.card (GMod (F.D i))ˣ
noncomputable def weight (p : Index F) : ℝ := absNorm F p.1 / phi F p.1
noncomputable def char (p : Index F) (a : GI) : ℂ := p.2.1 (reduce (F.D p.1) a)
noncomputable def sieveK {r s : ℝ} (A : Support r s) : ℝ :=
  16*((F.Q:ℝ)^2)+7000*(max 1 ⌈10*A.X*A.Y/Nat.card (GI ⧸ A.I)⌉₊ : ℕ)

theorem weight_nonneg (p : Index F) : 0≤weight F p := by
  unfold weight absNorm phi; positivity

theorem ideal_linear {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    (A : Support r s) (c : GI→ℂ) :
    (∑ p : Index F, weight F p*‖∑ a∈A.S, c a * char F p a‖^2) ≤
      sieveK F A * (∑ a∈A.S, ‖c a‖^2) := by
  have H := golden_large_sieve_box_ideal F.D F.hd F.hdis F.Q F.hQ F.hN F.J F.hJ
    htr hnm hr A.hx A.hy A.I A.hI A.S A.hmem (fun a ha => by
      obtain ⟨h1,h2,h3,h4⟩ := A.inside a ha
      change |emb r a|≤A.X ∧ |emb s a|≤A.Y
      rw [abs_of_pos h1,abs_of_pos h2]; exact ⟨h3,h4⟩) c
  rw [Fintype.sum_sigma]
  apply (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_coe_sort (F.J i) (fun χ =>
    (absNorm F i/phi F i)*‖∑ n∈A.S, c n*χ (reduce (F.D i) n)‖^2)

noncomputable def result {r s : ℝ} (A B : Support r s) (c d : GI→ℂ) (N : ℕ) : ℝ :=
  (2+Real.log N)^2 * (Real.sqrt (sieveK F A*(∑ a∈A.S, ‖c a‖^2)) *
    Real.sqrt (sieveK F B*(∑ b∈B.S, ‖d b‖^2)))

noncomputable def hypSum {r s : ℝ} (A B : Support r s) (c d : GI→ℂ) (p : Index F)
    (z : ℝ×ℝ) : ℂ := boxSum A.S B.S r s (fun a b=>c a*d b*char F p (a*b)) z




theorem golden_ideal_bilinear {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    (A B : Support r s) (c d : GI→ℂ) (N : ℕ) [NeZero N]
    (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ))
    (z t : Index F → ℝ) :
    (∑ p : Index F, weight F p * ‖hypSum F A B c d p (z p,t p)‖) ≤ result F A B c d N := by
  have hrg : r*r=1+2*r := by linear_combination r*htr-hnm
  have hsg : s*s=1+2*s := by linear_combination s*htr-hnm
  exact golden_bilinear_from_linear (N:=N) r s (A.X*B.X) (A.Y*B.Y)
    (mul_pos A.hx B.hx) (mul_pos A.hy B.hy) htr hnm A.S B.S (fun a ha b hb => by
      obtain ⟨a1,a2,a3,a4⟩ := A.inside a ha
      obtain ⟨b1,b2,b3,b4⟩ := B.inside b hb
      rw [emb_mul r hrg,emb_mul s hsg]
      exact ⟨a1,b1,a2,b2,mul_le_mul a3 b3 b1.le A.hx.le,mul_le_mul a4 b4 b2.le A.hy.le⟩)
    hN Finset.univ (weight F) (fun p _=>weight_nonneg F p) z t c d (char F)
    (fun p _ a _ b _=>by simp only [char,map_mul]) (sieveK F A) (sieveK F B)
    (ideal_linear F htr hnm hr A) (ideal_linear F htr hnm hr B)

theorem golden_ideal_bilinear_max {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    (A B : Support r s) (c d : GI→ℂ) (N : ℕ) [NeZero N]
    (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ)) :
    (∑ p : Index F, weight F p * (⨆ z : ℝ×ℝ, ‖hypSum F A B c d p z‖)) ≤ result F A B c d N := by
  exact HinzBilinearAux.weighted_box_max (Finset.univ : Finset (Index F)) (weight F)
    A.S B.S r s (fun (p : Index F) (a b : GI) => c a * d b * char F p (a*b))
    (M := result F A B c d N)
    (fun z t => golden_ideal_bilinear F htr hnm hr A B c d N hN z t)

end RootTwoDot.HinzBilinearIdeal

namespace RootTwoDot.HinzBilinearIdeal
open HinzBilinearAux
open scoped Classical BigOperators
variable {ι : Type*} [Fintype ι] (F : Family ι)



theorem dyadic_ideal_bilinear_max {r s : ℝ} (htr : r+s=2) (hnm : r*s= -1) (hr : 1<r)
    (A B : Support r s) (c d : GI→ℂ) (N : ℕ) [NeZero N]
    (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ))
    (P : ℝ) (hP : 0<P) (hband : ∀ i, P≤absNorm F i) :
    (∑ p : Index F, (phi F p.1)⁻¹ * (⨆ z : ℝ×ℝ, ‖hypSum F A B c d p z‖)) ≤
      result F A B c d N / P := by
  apply (le_div_iff₀ hP).mpr
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum ?_).trans (golden_ideal_bilinear_max F htr hnm hr A B c d N hN)
  intro p _
  let v := ⨆ z : ℝ×ℝ, ‖hypSum F A B c d p z‖
  have hf : (Set.range fun z : ℝ×ℝ => ‖hypSum F A B c d p z‖).Finite :=
    finite_boxSum_norm _ _ _ _ _
  have hm : v ∈ Set.range (fun z : ℝ×ℝ => ‖hypSum F A B c d p z‖) :=
    (Set.range_nonempty _).csSup_mem hf
  obtain ⟨z,hz⟩ := hm
  have hv : 0≤v := hz ▸ norm_nonneg _
  have hphi : 0≤phi F p.1 := by unfold phi; positivity
  change ((phi F p.1)⁻¹*v)*P ≤ (absNorm F p.1/phi F p.1)*v
  calc
    _ = (P/phi F p.1)*v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hband p.1) hphi) hv

end RootTwoDot.HinzBilinearIdeal

end
