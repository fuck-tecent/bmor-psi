import Conjectures.Goldbach.OaildGoldRough.FI.LongMomentPiece
import Conjectures.Goldbach.OaildGoldRough.FI.LongExpand
import Conjectures.Goldbach.OaildGoldRough.FI.LongWeil
import Conjectures.Goldbach.OaildGoldRough.FI.LongGcd

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/LongMoment.lean, Apache-2.0. -/

/-! The long-range square. The row representation and diagonal count are
from logtrusoul's Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0).
For nonzero frequency we complete in the second variable with its congruence
retained, then average the resulting gcd over the remaining parameters. -/

noncomputable section
namespace FIGold
open Finset Goldbach.Dyadic2k.HighModulus
open scoped ComplexConjugate
namespace LongSquared

private def weilFactor (H N R : ℕ) : ℝ :=
  9 * (r3Tau (H^10) : ℝ) * (1 + Real.log ↑(H^10 : ℕ)) * (4 * R * Real.sqrt N)

private theorem complete {H N R e c ρ d d' : ℕ}
    (hH : 16 ≤ H) (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (he : 0 < e) (hd : d ∈ Icc R (2*R)) (hd' : d' ∈ Icc R (2*R))
    (hed : d.Coprime e) (hed' : d'.Coprime e)
    (hc : c ∈ r5PhysU false N R e) (hρ : ρ.Coprime (c * d.lcm d')) (A : ℤ) :
    ‖∑ n ∈ (Ioc 0 (3*N)).filter (fun n => n ≡ c [MOD e] ∧ n.Coprime (c * d.lcm d')),
        dispersionInversePhase (c * d.lcm d') A (n*ρ)‖ ≤
      weilFactor H N R * Real.sqrt (Nat.gcd A.natAbs (c * d.lcm d')) := by
  obtain ⟨hc',hec⟩ := mem_filter.mp hc
  have hc₁ : c ∈ Icc N (4*N) := by simpa [r5WSize] using hc'
  obtain ⟨hc₂,hc₃⟩ := mem_Icc.mp hc₁
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  obtain ⟨hd₃,hd₄⟩ := mem_Icc.mp hd'
  have h₁ := hR.trans_le hd₁
  have h₂ := hR.trans_le hd₃
  have hmin := hc₂.trans (Nat.le_mul_of_pos_right c (Nat.lcm_pos h₁ h₂))
  have hmax : c * d.lcm d' ≤ 16*N*R^2 := by
    have hu := (Nat.lcm_le_mul h₁ h₂).trans (Nat.mul_le_mul hd₂ hd₄)
    exact (Nat.mul_le_mul hc₃ hu).trans_eq (by ring)
  have hcop : e.Coprime (c * d.lcm d') :=
    hec.mul_right (Nat.Coprime.of_dvd_right (Nat.lcm_dvd (dvd_mul_right d d')
      (dvd_mul_left d' d)) (hed.symm.mul_right hed'.symm))
  have hs : Real.sqrt ↑(c * d.lcm d' : ℕ) ≤ 4 * R * Real.sqrt N := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine (Nat.cast_le (α := ℝ) |>.mpr hmax).trans_eq ?_
    push_cast
    ring
  refine (long_weil (c := c) (hN.trans_le hmin) hmin (hmax.trans (pow_bound hH hNH hRH))
    hρ he hcop A).trans ?_
  unfold weilFactor
  have hl := Real.log_natCast_nonneg (H^10)
  gcongr

private theorem row_bound {H N R e F B : ℕ} (hH : 16 ≤ H)
    (hN : 0 < N) (hNH : N ≤ H) (hR : 0 < R) (hRH : R ≤ H) (he : 0 < e)
    (W : ℤ) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.2 ∈ Icc R (2*R) ∧ r.2.Coprime e)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    {r : DispersionModulusRow} (hr : r ∈ r3PhysicalModulusRows (Icc 1 F) P)
    {h : ℤ × ℤ} (hh : h ∈ r3SignedFrequencies B ×ˢ r3SignedFrequencies B) :
    ‖r3SecondExponentialRowTerm 1 W (r3Congruent e (r5PhysU false N R e) (r5MS N)) ξ
      (fun _ => 1) r h‖ ≤
      weilFactor H N R * ∑ c ∈ (r5PhysU false N R e).filter
        (fun c => (r.r₁ * r.r₁').Coprime (c * r.r₂.lcm r.r₂')),
        Real.sqrt ((Nat.gcd
          (W * r.f * dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2).natAbs
          (c * r.r₂.lcm r.r₂')) : ℝ) := by
  obtain ⟨_,ha,hb⟩ := mem_r3PhysicalModulusRows.mp hr
  obtain ⟨h₁,h₂⟩ := mem_product.mp hh
  obtain ⟨hd,hed⟩ := hp _ ha
  obtain ⟨hd',hed'⟩ := hp _ hb
  have hr₁ := hR.trans_le (mem_Icc.mp hd).1
  have hr₂ := hR.trans_le (mem_Icc.mp hd').1
  have hcoef : ‖ξ h.1 (r.r₁, r.r₂) * conj (ξ h.2 (r.r₁', r.r₂'))‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hξ _ h₁ _ ha)).trans (hξ _ h₂ _ hb)
  rw [long_row hN W ξ r h hr₁ hr₂, norm_mul, mul_sum]
  refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun c hc => ?_
  obtain ⟨hc',hρ⟩ := mem_filter.mp hc
  exact complete hH hN hNH hR hRH he hd hd' hed hed' hc' hρ _

private theorem scale {H N R F B : ℕ} (hH : 16 ≤ H) :
    weilFactor H N R * (256 * (N : ℝ) * F * B ^ 2 * R ^ 2 * R ^ 2 *
      (r3Tau (H^10) : ℝ) ^ 5) ≤ rawFactor H * ((F:ℝ)*B^2*R^5*N*Real.sqrt N) := by
  have hl := log_nonneg hH
  have hlog : 1 + Real.log ↑(H^10 : ℕ) ≤ 10 * (1+Real.log H) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    linarith
  unfold weilFactor rawFactor
  calc
    _ ≤ 9 * (r3Tau (H^10) : ℝ) * (10 * (1+Real.log H)) * (4 * R * Real.sqrt N) *
        (256 * (N : ℝ) * F * B ^ 2 * R ^ 2 * R ^ 2 * (r3Tau (H^10) : ℝ) ^ 5) := by
      gcongr
    _ = 92160 * (r3Tau (H^10):ℝ)^6 * (1 + Real.log H) *
        ((F:ℝ)*B^2*R^5*N*Real.sqrt N) := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem piece {H L N R e F B : ℕ} (hH : 16 ≤ H)
    (hL : 0 < L) (hLH : L ≤ H) (hN : 0 < N) (hNH : N ≤ H)
    (hR : 0 < R) (hRH : R ≤ H) (he : 0 < e) (heN : e ≤ N)
    (hF : F ≤ H) (hB : B ≤ H) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) ∧
      r.2.Coprime L ∧ r.2.Coprime e)
    (hx : ∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
      (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ (fun _ => 1) ≤
    rawFactor H * ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N) := by
  have hP (r) (hr : r ∈ P) : r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) :=
    ⟨(hp r hr).1,(hp r hr).2.1⟩
  have hr (r) (hr : r ∈ P) : 0 < r.2 ∧ Nat.Coprime 1 r.2 :=
    ⟨hR.trans_le (mem_Icc.mp (hP r hr).2).1,Nat.coprime_one_left _⟩
  have hLe (r) (hr : r ∈ P) : (L*e).Coprime r.2 :=
    (hp _ hr).2.2.1.symm.mul_left (hp _ hr).2.2.2.symm
  have hDX : 2*R ≤ H^10 := by
    calc
      _ ≤ H*H := Nat.mul_le_mul (by omega) hRH
      _ = H^2 := (sq H).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hX : 8*L*e*F*B*R*R ≤ H^10 := by
    have heH := heN.trans hNH
    calc
      _ ≤ H*H*H*H*H*H*H := by gcongr; omega
      _ = H^7 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hg := long_gcd (B := B) hN hR hR hL he (Icc 1 F) P (Subset.refl _) hP hx hLe hDX hX
  let V := r3Congruent e (r5PhysU false N R e) (r5MS N)
  let W := (L:ℤ)*e
  have hsplit : (r3SecondExponentialSquare B 1 W (Icc 1 F) V P ξ (fun _ => 1) : ℂ) =
      r3Diag B W (Icc 1 F) V P ξ (fun _ => 1) +
      ∑ r ∈ r3PhysicalModulusRows (Icc 1 F) P,
        ∑ h ∈ (r3SignedFrequencies B ×ˢ r3SignedFrequencies B).filter
          (fun h => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 ≠ 0),
          r3SecondExponentialRowTerm 1 W V ξ (fun _ => 1) r h := by
    rw [r3_second_exponential_square_eq_rows B 1 W _ _ _ ξ _ (fun _ _ => Nat.coprime_one_right _)
      hr hx, r3Diag, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    exact (sum_filter_add_sum_filter_not _
      (fun h : ℤ × ℤ => dispersionSignedFrequency r.r₁ r.r₁' r.r₂ r.r₂' h.1 h.2 = 0)
      (r3SecondExponentialRowTerm 1 W V ξ (fun _ => 1) r)).symm
  have hw : 0 ≤ weilFactor H N R := by
    have := Real.log_natCast_nonneg (H^10)
    unfold weilFactor
    positivity
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit, mul_add]
  refine (norm_add_le _ _).trans (add_le_add (diag hH hR hRH he heN hB W P hP ξ hξ) ?_)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hg hw).trans (scale hH))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r hr' => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
  exact row_bound hH hN hNH hR hRH he W P
    (fun r hr => ⟨(hp r hr).2.1, (hp r hr).2.2.2⟩) ξ hξ hr' (mem_filter.mp hh).1

end LongSquared

/-- Long-range moment with the congruence between the two variables kept
throughout. The first cost counts zero signed frequencies, and the second
comes from completion followed by the gcd average. -/
theorem long_moment {H L N R e F B : ℕ} (hH : 16 ≤ H)
    (hL : 0 < L) (hLH : L ≤ H) (hN : 0 < N) (hNH : N ≤ H)
    (hR : 0 < R) (hRH : R ≤ H) (he : 0 < e) (heN : e ≤ N)
    (hF : F ≤ H) (hB : B ≤ H) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) ∧
      r.1.Coprime r.2 ∧ r.2.Coprime L ∧ r.2.Coprime e)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    r3SecondExponentialSquare B 1 ((L:ℤ)*e) (Icc 1 F)
      (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ
      (fun v => r5Weight N v.2) ≤ longCost H N R e F B := by
  refine LongSquared.combine hH hR hRH _ P
    (fun r hr => ⟨(hp r hr).1, (hp r hr).2.1, (hp r hr).2.2.1⟩) ξ ?_
  intro Q hQ hx
  apply LongSquared.piece hH hL hLH hN hNH hR hRH he heN hF hB Q _ hx ξ
  · exact fun h hh r hr => hξ h hh r (hQ hr)
  · intro r hr
    obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hp r (hQ hr)
    exact ⟨h₁,h₂,h₃,h₄⟩

end FIGold
