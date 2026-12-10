import Conjectures.Goldbach.SummandConductorCubicDiagonal.PartB

section BundleSourceCubicTypeIIBlocks
namespace CubicDiagonal
open Finset ArithmeticFunction CubicDiagonalReduction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def actualAlpha (U : ℕ) (a : ℕ) : ℂ := alphaTail U (μ : ArithmeticFunction ℝ) a
def actualBeta (V : ℕ) (b : ℕ) : ℂ := betaTail V vonMangoldt b

private theorem natAtom_zero_of_not_tail (P : Finset ℕ) (X N U V : ℕ) (f g : ArithmeticFunction ℝ) (a b : ℕ)
    (h : ¬(U<a ∧ a≤2*X ∧ V<b ∧ b≤2*X)) :
    natIIAtom P X N U V f g (a,b) = 0 := by
  by_cases hG : a*b≤N ∧ N-a*b∈P ∧ X<a*b ∧ a*b≤2*X
  · simp only [natIIAtom, Prod.fst, Prod.snd, if_pos hG]
    obtain ⟨_,_,hq,hq'⟩ := hG
    have hpos : 0<a*b := Nat.zero_lt_of_lt hq
    have ha1 : 1≤a := Nat.pos_of_ne_zero (fun h' => by simp [h'] at hpos)
    have hb1 : 1≤b := Nat.pos_of_ne_zero (fun h' => by simp [h'] at hpos)
    have ha2 : a≤2*X := (by simpa using Nat.mul_le_mul_left a hb1 : a≤a*b).trans hq'
    have hb2 : b≤2*X := (by simpa using Nat.mul_le_mul_right b ha1 : b≤a*b).trans hq'
    by_cases hA : U<a
    · have hB : ¬V<b := fun he => h ⟨hA,ha2,he,hb2⟩
      have hz : betaTail V g b = 0 := by unfold betaTail; rw [afTail_apply,if_neg hB]
      rw [hz,mul_zero,zero_div,Complex.ofReal_zero,zero_mul]
    · have hz : alphaTail U f a = 0 :=
        tail_convolution_zeta_vanishes U a (Nat.le_of_not_gt hA) f
      rw [hz,zero_mul,zero_div,Complex.ofReal_zero,zero_mul]
  · simp only [natIIAtom,Prod.fst,Prod.snd,if_neg hG]

theorem natIIBlock_eq (P : Finset ℕ) (X N U V A B : ℕ) (hP : ∀ p∈P, 0<p) :
    (∑ x ∈ (Ioc A (2*A)) ×ˢ (Ioc B (2*B)),
      natIIAtom P X N U V (μ : ArithmeticFunction ℝ) vonMangoldt x) =
      typeIINatBlock P X A B N (actualAlpha U) (actualBeta V) chosenCubic := by
  classical
  rw [sum_product, sum_comm]
  unfold typeIINatBlock
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  by_cases hp : N-a*b∈P
  · have hPN : a*b≤N := by have := hP _ hp; omega
    by_cases hq : X<a*b ∧ a*b≤2*X
    · have hGate : a*b≤N ∧ N-a*b∈P ∧ X<a*b ∧ a*b≤2*X := ⟨hPN,hp,hq⟩
      simp only [natIIAtom,if_pos hGate,if_pos hp,if_pos hq,actualAlpha,actualBeta,chosenN,
        Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv,div_eq_mul_inv]
      ring
    · have hgate : ¬(a*b≤N ∧ N-a*b∈P ∧ X<a*b ∧ a*b≤2*X) := fun h => hq h.2.2
      simp [natIIAtom,hgate,hp,hq]
  · have hgate : ¬(a*b≤N ∧ N-a*b∈P ∧ X<a*b ∧ a*b≤2*X) := fun h => hp h.2.1
    simp [natIIAtom,hgate,hp]

theorem afRow_bilinear_blocks (P : Finset ℕ) (X N U V : ℕ) (hU : 1≤U) (hV : 1≤V)
    (hP : ∀ p∈P, 0<p ∧ p≤N) :
    afRow P X N chosenN (bilinearTail U V (μ : ArithmeticFunction ℝ) vonMangoldt) =
      ∑ i∈range ((2*X).log2+1), ∑ j∈range ((2*X).log2+1),
        typeIINatBlock P X (2^i) (2^j) N (actualAlpha U) (actualBeta V) chosenCubic := by
  classical
  rw [afRow_bilinear_tail _ _ _ _ _ _ _ (fun p hp => (hP p hp).2)]
  refine (sum_factor_blocks _ (2*X) _ ?_).trans ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    exact ⟨hU.trans_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2,
      hV.trans_lt (mem_Ioc.mp h2).1,(mem_Ioc.mp h2).2⟩
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← natIIBlock_eq P X N U V (2^i) (2^j) (fun p hp => (hP p hp).1)]
    apply sum_subset
    · intro x hx
      exact mem_product.mpr (mem_filter.mp hx).2
    · intro x hx hnot
      apply natAtom_zero_of_not_tail
      intro h
      exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨h.1,h.2.1⟩,
        mem_Ioc.mpr ⟨h.2.2.1,h.2.2.2⟩⟩,mem_product.mp hx⟩)

theorem typeII_block_empty (P : Finset ℕ) (X N U V A B : ℕ)
    (h : ¬(U<2*A ∧ V<2*B ∧ A*B≤2*X)) :
    typeIINatBlock P X A B N (actualAlpha U) (actualBeta V) chosenCubic = 0 := by
  unfold typeIINatBlock
  apply sum_eq_zero
  intro b hb
  by_cases hbV : V<b
  · have hV : V<2*B := hbV.trans_le (mem_Ioc.mp hb).2
    suffices hi : (∑ a ∈ Ioc A (2*A), if N-a*b∈P then
        if X<a*b ∧ a*b≤2*X then
          actualAlpha U a * chosenCubic (N-a*b) ((a*b:ℕ):ZMod (N-a*b)) *
            (((Real.log ((a*b:ℕ):ℝ))⁻¹:ℝ):ℂ) else 0 else 0) = 0 by rw [hi,mul_zero]
    apply sum_eq_zero
    intro a ha
    by_cases haU : U<a
    · have hU : U<2*A := haU.trans_le (mem_Ioc.mp ha).2
      have hab : A*B≤a*b := Nat.mul_le_mul (mem_Ioc.mp ha).1.le (mem_Ioc.mp hb).1.le
      have hn : ¬(X<a*b ∧ a*b≤2*X) := fun hx => h ⟨hU,hV,hab.trans hx.2⟩
      simp [hn]
    · have hz := tail_convolution_zeta_vanishes U a (Nat.le_of_not_gt haU) (μ : ArithmeticFunction ℝ)
      simp [actualAlpha,alphaTail,hz]
  · have hz : actualBeta V b = 0 := by
      unfold actualBeta betaTail
      rw [afTail_apply,if_neg hbV,Complex.ofReal_zero]
    rw [hz,zero_mul]

theorem global_typeII_from_blocks (P : Finset ℕ) (X U V : ℕ) (hU : 1≤U) (hV : 1≤V)
    (hP : ∀ p∈P,0<p ∧ p≤2*X) (K : ℝ) (hK : 0≤K)
    (hblock : ∀ A B : ℕ, U<2*A → V<2*B → A*B≤2*X →
      typeIIBlockEnergy P X A B (fun a => actualAlpha U a.toNat)
        (fun b => actualBeta V b.toNat) chosenCubic ≤ K) :
    cubicEnergy X (fun N => afRow P X N chosenN (bilinearTail U V (μ : ArithmeticFunction ℝ) vonMangoldt)) ≤
      (((2*X).log2 + 1 : ℕ):ℝ)^4*K := by
  let I := Icc (2*X) (4*X)
  let J := range ((2*X).log2+1)
  let F (N : ℕ) (ij : ℕ×ℕ) :=
    typeIINatBlock P X (2^ij.1) (2^ij.2) N (actualAlpha U) (actualBeta V) chosenCubic
  have he (N : ℕ) (hN : N∈I) :
      afRow P X N chosenN (bilinearTail U V (μ : ArithmeticFunction ℝ) vonMangoldt) =
        ∑ ij∈J×ˢ J, F N ij := by
    rw [afRow_bilinear_blocks P X N U V hU hV
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.trans (mem_Icc.mp hN).1⟩),sum_product]
  have hbounded : ∀ ij∈J×ˢ J, (∑ N∈I, ‖F N ij‖^2) ≤ K := by
    intro ij _
    by_cases hh : U<2*2^ij.1 ∧ V<2*2^ij.2 ∧ (2^ij.1)*(2^ij.2)≤2*X
    · exact (typeIIBlockEnergy_eq_nat P X (2^ij.1) (2^ij.2) (actualAlpha U) (actualBeta V)
        chosenCubic (fun p hp => (hP p hp).1)).symm.le.trans (hblock _ _ hh.1 hh.2.1 hh.2.2)
    · have hz (N : ℕ) : F N ij = 0 := typeII_block_empty P X N U V _ _ hh
      simpa [hz] using hK
  unfold cubicEnergy
  change (∑ N∈I, ‖afRow P X N chosenN (bilinearTail U V (μ : ArithmeticFunction ℝ) vonMangoldt)‖^2)≤_
  have hsum : (∑ N∈I, ‖afRow P X N chosenN (bilinearTail U V (μ : ArithmeticFunction ℝ) vonMangoldt)‖^2) =
      ∑ N∈I, ‖∑ ij∈J×ˢ J, F N ij‖^2 := by
    exact sum_congr rfl fun N hN => by rw [he N hN]
  rw [hsum]
  simpa only [card_product,J,card_range,Nat.cast_mul] using
    ((combine_block_energy I (J×ˢ J) F K hbounded).trans_eq (by
      simp only [card_product,J,card_range,Nat.cast_mul]; ring))

end
end CubicDiagonal

end BundleSourceCubicTypeIIBlocks

section BundleSourceCubicSmallLoss
namespace CubicDiagonal
open ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable section

theorem dyadic_log_four_small (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X →
      (((2*X).log2+1:ℕ):ℝ)^4≤C*(X:ℝ)^ε := by
  let t : ℝ := ε/4
  have ht : 0<t := by dsimp [t]; positivity
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (2:ℝ)^t/(t*Real.log 2)+1
  have hA : 0<A := by dsimp [A]; positivity
  refine ⟨A^4,pow_pos hA _,?_⟩
  intro X hX
  have hXr : (1:ℝ)≤X := by exact_mod_cast hX
  have hX0 : (0:ℝ)≤X := by positivity
  have hlog := Real.log2_le_logb (2*X)
  have hl : ((2*X).log2:ℝ) ≤ ((2:ℝ)^t/(t*Real.log 2)) * (X:ℝ)^t := by
    calc
      _ ≤ Real.logb 2 (↑(2*X:ℕ):ℝ) := hlog
      _ ≤ ((↑(2*X:ℕ):ℝ)^t/t)/(Real.log 2) :=
        div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div (2*X) ht) hlog2.le
      _ = _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hX0]
        ring
  have hB : (((2*X).log2+1:ℕ):ℝ) ≤ A * (X:ℝ)^t := by
    rw [Nat.cast_add,Nat.cast_one]
    unfold A
    rw [add_mul,one_mul]
    exact add_le_add hl (Real.one_le_rpow hXr ht.le)
  calc
    _ ≤ (A*(X:ℝ)^t)^4 := pow_le_pow_left₀ (by positivity) hB _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hX0]
      dsimp [t]
      congr 2
      ring

theorem typeII_coefficients_small (ε : ℝ) (hε : 0<ε) :
    ∃ K : ℝ, 0<K ∧ ∀ X U V a b : ℕ, 1≤X → 0<a → a≤4*X → b≤4*X →
      |(((μ : ArithmeticFunction ℝ)-afCut U μ)*(ζ : ArithmeticFunction ℝ)) a|≤K*(X:ℝ)^ε ∧
      |(vonMangoldt-afCut V vonMangoldt) b|≤K*(X:ℝ)^ε := by
  obtain ⟨C,hC,hD⟩ := CubicDivisorSmall.divisor_count_le_rpow hε
  let K : ℝ := (C+ε⁻¹)*(4:ℝ)^ε
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro X U V a b hX ha ha2 hb2
  have h2X : 1≤4*X := by omega
  have hXR : (0:ℝ)≤X := by positivity
  have hc : ((4*X:ℕ):ℝ)^ε = (4:ℝ)^ε*(X:ℝ)^ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) hXR]
  constructor
  · change |(((μ : ArithmeticFunction ℝ) - afCut U μ) * (ζ : ArithmeticFunction ℝ)) a| ≤ _
    refine (typeII_alpha_abs U a).trans ((hD a ha).trans ?_)
    have hca : (a:ℝ)^ε≤((4*X:ℕ):ℝ)^ε :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha2) hε.le
    rw [hc] at hca
    calc
      _ ≤ C*((4:ℝ)^ε*(X:ℝ)^ε) := mul_le_mul_of_nonneg_left hca hC.le
      _ ≤ _ := by
        unfold K
        rw [add_mul,add_mul,mul_assoc C]
        exact le_add_of_nonneg_right (by positivity)
  · change |(vonMangoldt-afCut V vonMangoldt) b| ≤ _
    refine (typeII_beta_abs V b (4*X) hb2 h2X).trans ?_
    have hl := Real.log_natCast_le_rpow_div (4*X) hε
    rw [hc] at hl
    refine hl.trans ?_
    unfold K
    rw [div_eq_mul_inv,add_mul,add_mul]
    calc
      _ = (ε⁻¹*(4:ℝ)^ε)*(X:ℝ)^ε := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end
end CubicDiagonal

end BundleSourceCubicSmallLoss

section BundleSourceTypeIIFinal
open scoped BigOperators

namespace CubicDiagonalReduction

noncomputable section

private theorem scaled_tail (x A B δ M σ τ ζ K : ℝ) (hx : 1≤x)
    (hA : x^σ≤2*A) (hB : x^σ≤2*B) (hδ : δ≤x^(-ζ)) (hM : M≤K*x^τ)
    (hK : 0≤K) (hσ : ζ≤σ) (hgap : τ+ζ≤σ) :
    A⁻¹+δ+M/B ≤ (3+2*K)*x^(-ζ) := by
  have hxp : 0<x := lt_of_lt_of_le zero_lt_one hx
  have hpow := Real.rpow_pos_of_pos hxp σ
  have hA' : 0<A := by linarith [hpow.trans_le hA]
  have hB' : 0<B := by linarith [hpow.trans_le hB]
  have hiA : A⁻¹≤2*x^(-σ) := by
    calc
      _ = 2*(2*A)⁻¹ := by field_simp
      _ ≤ 2*(x^σ)⁻¹ := mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity : 0<2*A) hpow).mpr hA) (by norm_num)
      _ = _ := by rw [Real.rpow_neg hxp.le]
  have hiB : B⁻¹≤2*x^(-σ) := by
    calc
      _ = 2*(2*B)⁻¹ := by field_simp
      _ ≤ 2*(x^σ)⁻¹ := mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (by positivity : 0<2*B) hpow).mpr hB) (by norm_num)
      _ = _ := by rw [Real.rpow_neg hxp.le]
  have hx1 : x^(-σ)≤x^(-ζ) := Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg hσ)
  have hx2 : x^(τ-σ)≤x^(-ζ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hMi : M/B≤(2*K)*x^(-ζ) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (K*x^τ)*B⁻¹ := mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr hB'.le)
      _ ≤ (K*x^τ)*(2*x^(-σ)) := mul_le_mul_of_nonneg_left hiB (by positivity)
      _ = (2*K)*x^(τ-σ) := by rw [sub_eq_add_neg,Real.rpow_add hxp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx2 (by positivity)
  have hAi := hiA.trans (mul_le_mul_of_nonneg_left hx1 (by norm_num : 0≤(2:ℝ)))
  calc
    _ ≤ 2*x^(-ζ) + x^(-ζ) + (2*K)*x^(-ζ) := add_le_add (add_le_add hAi hδ) hMi
    _ = _ := by ring

private theorem typeII_dyadic_saving_parametric (k : ℕ) (ε σ ζ : ℝ)
    (hk : 0<k) (hε : 0<ε) (hscale : 3≤σ*(k:ℝ))
    (hσ : ζ≤σ) (hgap : ε+2*(k:ℝ)*ζ+ζ≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X A B : ℕ) (α β : ℤ→ℂ)
      (χ : (p:ℕ)→DirichletCharacter ℂ p) (W : ℝ),
      P⊆Finset.Ioc X (2*X) → (∀ p∈P,p.Prime) → (∀ p∈P,χ p≠1) →
      Real.exp 1≤(X:ℝ) → 0<A → 0<B → (A:ℝ)*(B:ℝ)≤2*(X:ℝ) →
      (X:ℝ)^σ≤2*(A:ℝ) → (X:ℝ)^σ≤2*(B:ℝ) → 0<W →
      (∀ a∈dyadic A,‖α a‖≤W) → (∑ b∈dyadic B,‖β b‖^2)≤(B:ℝ)*W^2 →
      typeIIBlockEnergy P X A B α β χ ≤ C*W^4*(X:ℝ)^(3-ζ) := by
  let τ : ℝ := ε+2*(k:ℝ)*ζ
  obtain ⟨C₀,hC₀,hmark⟩ := typeII_analytic_exceptions k hk ε hε
  let K : ℝ := C₀*4^k*(8:ℝ)^ε
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨64*(3+2*K),by positivity,?_⟩
  intro P X A B α β χ W hP hPr hn hX hA hB hAB hAσ hBσ hW hα hβ
  obtain ⟨R,hR,hRupper⟩ := CubicExceptional.nearby_dyadic (2*A) (by omega)
  let x : ℝ := X
  let L : ℝ := (2:ℝ)^R
  let δ : ℝ := x^(-ζ)
  let M : ℝ := K*x^τ
  have hx1 : 1≤x := (show (1:ℝ)≤Real.exp 1 by simp).trans hX
  have hx0 : 0<x := lt_of_lt_of_le zero_lt_one hx1
  have hAr : 0<(A:ℝ) := by exact_mod_cast hA
  have hBr : (1:ℝ)≤B := by exact_mod_cast hB
  have hAupper : (A:ℝ)≤2*x := (le_mul_of_one_le_right hAr.le hBr).trans hAB
  have hLlo : 2*(A:ℝ)≤L := by dsimp [L]; exact_mod_cast hR.le
  have hLhi : L≤4*(A:ℝ) := by
    have h : (2:ℝ)^R ≤ 2*(2*(A:ℝ)) := by exact_mod_cast hRupper
    dsimp [L]
    linarith
  have hLhi' : L≤8*x := hLhi.trans (by linarith)
  have hδ : 0<δ := Real.rpow_pos_of_pos hx0 _
  have hM : 0≤M := by dsimp [M]; positivity
  have hLpowR : x^3≤L^k := by
    have hlow : x^σ≤L := (show x^σ≤2*(A:ℝ) from hAσ).trans hLlo
    calc
      _ = x^(3:ℝ) := by rw [← Real.rpow_natCast x 3]; norm_num
      _ ≤ x^(σ*(k:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 hscale
      _ = (x^σ)^k := Real.rpow_mul_natCast hx0.le σ k
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hlow k
  have hLpow : X^3≤(2^R)^k := by dsimp [x,L] at hLpowR; exact_mod_cast hLpowR
  have hiδ : δ⁻¹=x^ζ := by dsimp [δ]; rw [Real.rpow_neg hx0.le,inv_inv]
  have hcount (r:ℤ) (hr:r∈P.map natToSigned) (d:ℤ) (_:d∈shifts A) (_:d≠0) :
      ((CubicExceptional.exceptional P R χ (typeIISequence A α χ r d)
        ((A:ℝ)*W^2*δ)).card:ℝ)≤M := by
    have he := hmark P X A R χ α r d W δ hP hPr hn hA hLpow hW hδ hα
    have hratio : L/(A:ℝ)≤4 := (div_le_iff₀ hAr).mpr hLhi
    refine he.trans ?_
    calc
      _ ≤ C₀*4^k*(8*x)^ε*(δ⁻¹)^(2*k) := by
        have hpow := pow_le_pow_left₀ (by positivity : 0≤L/(A:ℝ)) hratio k
        have hrpow := Real.rpow_le_rpow (by positivity : 0≤L) hLhi' hε.le
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₀.le) hrpow
            (by positivity) (by positivity)) (by positivity)
      _ = M := by
        rw [hiδ, Real.mul_rpow (by norm_num : (0:ℝ)≤8) hx0.le,
          ← Real.rpow_mul_natCast hx0.le]
        dsimp [M,K,τ]
        push_cast
        rw [Real.rpow_add hx0, mul_comm (2*(k:ℝ)) ζ]
        ring
  have hE := typeIIBlockEnergy_bound P X A B R α β χ W δ M 2 hP hA hB hX hR
    hW.le hδ.le hM (by norm_num) hAB hα hβ hcount
  have ht := scaled_tail x A B δ M σ τ ζ K hx1 hAσ hBσ le_rfl le_rfl hK.le hσ hgap
  refine hE.trans ?_
  calc
    _ ≤ (4*W^2)^2*2^2*x^3*((3+2*K)*x^(-ζ)) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = (64*(3+2*K))*W^4*(x^3*x^(-ζ)) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx0]
      rfl

/-- Unconditional Type-II bound for every nonempty dyadic block. The explicit
coefficient bound and scale factors include the first post-floor block. -/
theorem typeII_dyadic_saving :
    ∃ C : ℝ, 0<C ∧ ∀ (P : Finset ℕ) (X A B : ℕ) (α β : ℤ→ℂ)
      (χ : (p:ℕ)→DirichletCharacter ℂ p) (W : ℝ),
      P⊆Finset.Ioc X (2*X) → (∀ p∈P,p.Prime) → (∀ p∈P,χ p≠1) →
      Real.exp 1≤(X:ℝ) → 0<A → 0<B → (A:ℝ)*(B:ℝ)≤2*(X:ℝ) →
      (X:ℝ)^((1:ℝ)/100)≤2*(A:ℝ) →
      (X:ℝ)^((1:ℝ)/100)≤2*(B:ℝ) → 0<W →
      (∀ a∈dyadic A,‖α a‖≤W) → (∑ b∈dyadic B,‖β b‖^2)≤(B:ℝ)*W^2 →
      typeIIBlockEnergy P X A B α β χ ≤ C*W^4*(X:ℝ)^(3-(1:ℝ)/1000000) :=
  typeII_dyadic_saving_parametric 500 (1/1000) (1/100) (1/1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end CubicDiagonalReduction


end BundleSourceTypeIIFinal

section BundleSourceCubicTypeIIGlobal
namespace CubicDiagonal
open CubicDiagonalReduction ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius
noncomputable section

def cubicCutoff (X : ℕ) : ℕ := ⌊(X:ℝ)^((1:ℝ)/100)⌋₊

theorem actual_typeII_global :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℕ, 1≤X → Real.exp 1≤X →
      cubicEnergy X (fun N => afRow (primeWindow X) X N chosenN
        (bilinearTail (cubicCutoff X) (cubicCutoff X) (μ : ArithmeticFunction ℝ) vonMangoldt)) ≤
          C*(X:ℝ)^(3-(1:ℝ)/2000000) := by
  let θ : ℝ := 1/16000000
  let τ : ℝ := 1/4000000
  obtain ⟨C,hC,hblock⟩ := typeII_dyadic_saving
  obtain ⟨D,hD,hcoeff⟩ := typeII_coefficients_small θ (by norm_num [θ])
  obtain ⟨E,hE,hlog⟩ := dyadic_log_four_small τ (by norm_num [τ])
  refine ⟨E*C*D^4,by positivity,?_⟩
  intro X hX hExp
  let U := cubicCutoff X
  let P := primeWindow X
  let W : ℝ := D*(X:ℝ)^θ
  let K : ℝ := C*W^4*(X:ℝ)^(3-(1:ℝ)/1000000)
  have hx : (1:ℝ)≤X := by exact_mod_cast hX
  have hx0 : (0:ℝ)<X := zero_lt_one.trans_le hx
  have hU : 1≤U := by
    unfold U cubicCutoff
    exact Nat.le_floor (by simpa using Real.one_le_rpow hx (by norm_num : (0:ℝ)≤(1:ℝ)/100))
  have hUtop : (X:ℝ)^((1:ℝ)/100)<(U:ℝ)+1 := by
    exact Nat.lt_floor_add_one _
  have hW : 0<W := by dsimp [W]; positivity
  have hp_window (p : ℕ) (hp : p∈P) : 0<p ∧ p≤2*X :=
    ⟨(mem_filter.mp hp).2.1.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have hh : cubicEnergy X (fun N => afRow P X N chosenN
        (bilinearTail U U (μ : ArithmeticFunction ℝ) vonMangoldt)) ≤
      (((2*X).log2 + 1 : ℕ):ℝ)^4*K := by
    apply global_typeII_from_blocks P X U U hU hU hp_window K (by dsimp [K]; positivity)
    intro A B hUA hUB hAB
    have hA : 0<A := by omega
    have hB : 0<B := by omega
    have hAx : A≤2*X := (by simpa using Nat.mul_le_mul_left A hB : A≤A*B).trans hAB
    have hBx : B≤2*X := (by simpa using Nat.mul_le_mul_right B hA : B≤A*B).trans hAB
    have hAa : (X:ℝ)^((1:ℝ)/100)≤2*(A:ℝ) := hUtop.le.trans (by exact_mod_cast hUA)
    have hBb : (X:ℝ)^((1:ℝ)/100)≤2*(B:ℝ) := hUtop.le.trans (by exact_mod_cast hUB)
    apply hblock P X A B (fun a => actualAlpha U a.toNat) (fun b => actualBeta U b.toNat) chosenCubic W
      (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2.1)
      (fun p hp => (chosenCubic_spec (mem_filter.mp hp).2).1)
      hExp hA hB (by exact_mod_cast hAB) hAa hBb hW
    · intro a ha
      have ha' := mem_Icc.mp ha
      have han : 0<a.toNat := by omega
      have haX : a.toNat≤4*X := by omega
      change ‖actualAlpha U a.toNat‖ ≤ W
      simpa only [actualAlpha,alphaTail,Complex.norm_real,Real.norm_eq_abs] using
        (hcoeff X U U a.toNat 0 hX han haX (by omega)).1
    · calc
        _ ≤ ∑ _b∈dyadic B, W^2 := by
          apply sum_le_sum
          intro b hb
          have hbn : b.toNat≤4*X := by have := mem_Icc.mp hb; omega
          have hbnd : ‖actualBeta U b.toNat‖ ≤ W := by
            simpa only [actualBeta,betaTail,Complex.norm_real,Real.norm_eq_abs] using
              (hcoeff X U U 1 b.toNat hX (by decide) (by omega) hbn).2
          exact pow_le_pow_left₀ (norm_nonneg _) hbnd _
        _ = _ := by rw [sum_const,nsmul_eq_mul,typeII_dyadic_card]
  calc
    _ ≤ _ := hh
    _ ≤ (E*(X:ℝ)^τ)*K := mul_le_mul_of_nonneg_right (hlog X hX) (by dsimp [K]; positivity)
    _ = _ := by
      have hWp : W^4 = D^4*(X:ℝ)^(θ*(4:ℝ)) := by
        unfold W
        rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
        norm_num
      unfold K
      rw [hWp]
      calc
        _ = (E*C*D^4)*(((X:ℝ)^τ*(X:ℝ)^(θ*(4:ℝ)))*(X:ℝ)^(3-(1:ℝ)/1000000)) := by ring
        _ = _ := by
          rw [←Real.rpow_add hx0, ←Real.rpow_add hx0]
          congr 2
          norm_num [θ,τ]

end
end CubicDiagonal

end BundleSourceCubicTypeIIGlobal

section BundleSourceCubicProved
namespace CubicDiagonal

theorem cubic_diagonal_verified : RegistryStatement := by
  let η : ℝ := 1/2000000
  obtain ⟨C,hC,Y,hY,hfirst⟩ := actual_typeI_parts
  obtain ⟨D,hD,hsecond⟩ := actual_typeII_global
  apply registry_of_three_energies hundredthCut η (by norm_num [η]) (by norm_num [η])
  · intro X hX
    unfold hundredthCut
    have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
    have hs : (1:ℝ)/100 ≤ 1 := by norm_num
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hs
  · refine ⟨C,hC,Y,?_⟩
    intro X hXY
    have hXr : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
    refine (hfirst X hXY).1.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXr (by norm_num [η])) hC.le
  · refine ⟨C,hC,Y,?_⟩
    intro X hXY
    have hXr : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
    refine (hfirst X hXY).2.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXr (by norm_num [η])) hC.le
  · refine ⟨D,hD,max 1 ⌈Real.exp 1⌉₊,?_⟩
    intro X hX
    have h1 : 1≤X := (le_max_left _ _).trans hX
    have hp : Real.exp 1≤(X:ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast ((le_max_right 1 ⌈Real.exp 1⌉₊).trans hX))
    simpa only [typeTwoEnergy,bilinearTail,cubicCutoff,hundredthCut,η] using hsecond X h1 hp

end CubicDiagonal

end BundleSourceCubicProved
