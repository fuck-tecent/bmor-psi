import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RobertFourthIntegral

namespace RivatSargos2001
open Finset MeasureTheory
noncomputable section

private def fPower (d : ℕ) (p : ℕ × ℕ) := p.1^d+p.2^d

private theorem same_bin_close {a b u : ℕ} (hu : 0 < u) (h : a/u=b/u) :
    |(a:ℤ)-b| ≤ (u:ℤ) := by
  have ha := Nat.mod_add_div a u
  have hb := Nat.mod_add_div b u
  rw [h] at ha
  have h1 := Nat.mod_lt a hu
  have h2 := Nat.mod_lt b hu
  apply abs_le.mpr
  constructor <;> omega

private theorem fpower_cast (d : ℕ) (p : ℕ × ℕ) : (fPower d p:ℤ) = pairPower d p := by
  simp [fPower,pairPower]

private theorem fpower_range {N : ℕ} (hN : 0 < N) (p : ℕ × ℕ) (hp : p ∈ pairBox N) :
    fPower 2 p/N < 33*N+1 ∧ fPower 4 p/N^3 < 33*N+1 := by
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have h1 := (mem_Ioc.mp ha).2
  have h2 := (mem_Ioc.mp hb).2
  constructor
  · apply (Nat.div_lt_iff_lt_mul hN).mpr
    have hh := add_le_add (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_left h2 2)
    dsimp only [fPower]
    nlinarith only [hh,hN,sq_nonneg N]
  · apply (Nat.div_lt_iff_lt_mul (pow_pos hN 3)).mpr
    have hh := add_le_add (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_left h2 4)
    dsimp only [fPower]
    nlinarith only [hh,pow_pos hN 3,pow_nonneg (Nat.zero_le N) 4]

private theorem fpower_count {N : ℕ} (hN : 0 < N) (p : ℕ × ℕ) :
    ((pairBox N).filter (fun q => (fPower 2 q/N,fPower 4 q/N^3)=(fPower 2 p/N,fPower 4 p/N^3))) ⊆
      rsFourthPartners N p := by
  intro q hq
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  have h2 := same_bin_close hN (congrArg Prod.fst he.symm)
  have h4 := same_bin_close (pow_pos hN 3) (congrArg Prod.snd he.symm)
  change |(fPower 2 p:ℤ)-fPower 2 q| ≤ _ at h2
  change |(fPower 4 p:ℤ)-fPower 4 q| ≤ _ at h4
  simp only [fpower_cast,Nat.cast_pow] at h2 h4
  exact mem_filter.mpr ⟨hq,h2,h4⟩

private theorem fp_add (x y : ℝ) : typeIPhase (x+y)=typeIPhase x*typeIPhase y := by
  unfold typeIPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem fpower_identity (N : ℕ) (t x y : ℝ) :
    ‖∑ n ∈ Ioc N (2*N), typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*(t+y))‖^4 =
    ‖∑ p ∈ pairBox N, typeIPhase ((fPower 4 p:ℝ)*t)*
      typeIPhase ((fPower 2 p:ℝ)*x+(fPower 4 p:ℝ)*y)‖^2 := by
  let U (n : ℕ) := typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*(t+y))
  have hp : (∑ n ∈ Ioc N (2*N), U n)^2 = ∑ p ∈ pairBox N, typeIPhase ((fPower 4 p:ℝ)*t)*
      typeIPhase ((fPower 2 p:ℝ)*x+(fPower 4 p:ℝ)*y) := by
    rw [sq,sum_mul_sum]
    simp only [pairBox,sum_product]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    dsimp [U,fPower]; rw [← fp_add,← fp_add]; congr 1; push_cast; ring
  rw [← hp,norm_pow]
  change ‖∑ n ∈ Ioc N (2*N), U n‖^4 = _
  ring

/-- A translated quartic window with natural frequency resolutions.
    The bound retains the actual integration area D times L. -/
theorem rs_fourth_rectangle {N : ℕ} (hN : 0 < N) {D L : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hDN : 1 ≤ D*N) (hLN : 1 ≤ L*(N:ℝ)^3) (t : ℝ) :
    (∫ x : ℝ in 0..D, ∫ y : ℝ in 0..L,
      ‖∑ n ∈ Ioc N (2*N), typeIPhase ((n:ℝ)^2*x+(n:ℝ)^4*(t+y))‖^4) ≤
      9*D*L*(2*(1+Real.log (33*(N:ℝ)+1)))^2*(1300*(N:ℝ)^2*(1+Real.log ((N:ℝ)+1))) := by
  let z (p : ℕ × ℕ) := typeIPhase ((fPower 4 p:ℝ)*t)
  have hz (p : ℕ × ℕ) (_ : p ∈ pairBox N) : ‖z p‖ ≤ 1 := by
    dsimp [z,typeIPhase]; exact (Complex.norm_exp_ofReal_mul_I _).le
  have hh := rs_two_frequency_bound (pairBox N) (fPower 2) (fPower 4) z hz hD hL hN
    (pow_pos hN 3) hDN (by simpa only [Nat.cast_pow] using hLN) (fpower_range hN)
  have hnear : (∑ p ∈ pairBox N, (#((pairBox N).filter (fun q =>
      (fPower 2 q/N,fPower 4 q/N^3)=(fPower 2 p/N,fPower 4 p/N^3))):ℝ)) ≤
      ∑ p ∈ pairBox N, (#(rsFourthPartners N p):ℝ) := by
    exact sum_le_sum fun p _ => by exact_mod_cast card_le_card (fpower_count hN p)
  simp_rw [fpower_identity]
  push_cast at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hnear.trans (rs_fourth_near_count hN)) (by positivity))

end
end RivatSargos2001

