import Conjectures.Goldbach.OaildGoldRough.FI.LongMomentBase

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/LongMomentPiece.lean, Apache-2.0. -/

/-! The diagonal and the cost of splitting the moduli into classes with cross
coprimality. We use the diagonal count and partition from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 013–015 (Apache-2.0). -/

noncomputable section
namespace FIGold.LongSquared
open Finset Goldbach.Dyadic2k.HighModulus

def rawFactor (H : ℕ) : ℝ :=
  100000 * (r3Tau (H^10):ℝ)^6 * (1 + Real.log H)

theorem log_nonneg {H : ℕ} (hH : 16 ≤ H) : 0 ≤ Real.log H :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))

theorem pow_bound {H N R : ℕ} (hH : 16 ≤ H) (hNH : N ≤ H) (hRH : R ≤ H) :
    16*N*R^2 ≤ H^10 := by
  calc
    _ ≤ H*H*H^2 := Nat.mul_le_mul (Nat.mul_le_mul hH hNH) (Nat.pow_le_pow_left hRH 2)
    _ = H^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem tau_mono {X Y : ℕ} (h : X ≤ Y) : r3Tau X ≤ r3Tau Y := by
  refine Finset.sup_le fun n hn => ?_
  exact r3Tau_bound (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans h)

private theorem tau_one {H : ℕ} (hH : 16 ≤ H) : 1 ≤ (r3Tau (H^10) : ℝ) := by
  have h : 1 ≤ r3Tau (H^10) := by
    simpa using r3Tau_bound (n := 1) one_pos (Nat.one_le_pow 10 H (by omega))
  exact_mod_cast h

private theorem pair_count {N e : ℕ} (he : 0 < e) (heN : e ≤ N) :
    (((4*N+1)*(3*N/e+1) : ℕ) : ℝ) ≤ 20 * (N:ℝ)^2 / e := by
  have hu : (3*N/e+1)*e ≤ 4*N := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (3*N) e
    omega
  have h : (4*N+1)*(3*N/e+1)*e ≤ 20*N^2 := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul (show 4*N+1 ≤ 5*N by omega) hu).trans_eq (by ring)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < e)).mpr
  exact_mod_cast h

theorem diag {H N R e F B : ℕ} (hH : 16 ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (he : 0 < e) (heN : e ≤ N) (hB : B ≤ H) (W : ℤ) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R))
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1) :
    ‖r3Diag B W (Icc 1 F) (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ
      (fun _ => 1)‖ ≤ rawFactor H * ((F:ℝ)*B*R^2*N^2/e) := by
  have hv : ∀ v ∈ r3Congruent e (r5PhysU false N R e) (r5MS N),
      v.1 ≤ 4*N ∧ v.2 ≤ 3*N ∧ v.2 ≡ v.1 [MOD e] := by
    intro v hv
    obtain ⟨hv',hcon⟩ := mem_filter.mp hv
    obtain ⟨hu,ht⟩ := mem_product.mp hv'
    exact ⟨by simpa [r5WSize] using (mem_Icc.mp (mem_filter.mp hu).1).2,
      (mem_Ioc.mp ht).2, hcon⟩
  have hτ : (r3Tau (B * (2 * R) * (2 * R)) : ℝ)^2 ≤ (r3Tau (H^10) : ℝ)^6 := by
    have h : B * (2 * R) * (2 * R) ≤ H^10 := by
      refine le_trans ?_ (pow_bound hH hB hRH)
      calc
        _ = 4*B*R^2 := by ring
        _ ≤ 16*B*R^2 := by gcongr; decide
    refine le_trans ?_ (pow_le_pow_right₀ (tau_one hH) (by decide : 2 ≤ 6))
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast tau_mono h) _
  refine (r3_diag hR hR B W (Icc 1 F) _ P (Subset.refl _) hp hv ξ (fun _ => 1)
    hξ (W := 1) zero_le_one (by simp)).trans ?_
  have hl : 1 ≤ 1 + Real.log H := le_add_of_nonneg_right (log_nonneg hH)
  calc
    _ ≤ 8 * (F : ℝ) * B * R * R * (r3Tau (H^10) : ℝ)^6 *
        (20 * (N:ℝ)^2 / e) * 1 := by
      have hc := pair_count he heN
      gcongr
    _ = 160 * (r3Tau (H^10) : ℝ)^6 * 1 * ((F:ℝ)*B*R^2*N^2/e) := by ring
    _ ≤ _ := by unfold rawFactor; gcongr; norm_num

private theorem class_bound {H c J : ℕ} (hH : 16 ≤ H) (hc : c ≤ H^10)
    (hJ : J ≤ r3Tau (H^10) * (Nat.log 2 c + 1)) :
    (J:ℝ) ≤ 20 * (r3Tau (H^10):ℝ) * (1 + Real.log H) := by
  have hpow : (2:ℝ) ^ Nat.log 2 c ≤ (H:ℝ)^10 := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.log_mono_right hc)).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : H ≠ 0)))
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  have htwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htwo' := mul_le_mul_of_nonneg_left htwo
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 c))
  calc
    _ ≤ (r3Tau (H^10):ℝ) * (↑(Nat.log 2 c) + 1) := by exact_mod_cast hJ
    _ ≤ (r3Tau (H^10):ℝ) * (20 * (1 + Real.log H)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

private theorem class_cost {H J : ℕ} (hH : 16 ≤ H)
    (hJ : (J:ℝ) ≤ 20 * (r3Tau (H^10):ℝ) * (1 + Real.log H)) :
    (J:ℝ)^2 * rawFactor H ≤ longFactor H := by
  have hl := log_nonneg hH
  unfold rawFactor longFactor
  calc
    _ ≤ (20 * (r3Tau (H^10):ℝ) * (1 + Real.log H))^2 *
        (100000 * (r3Tau (H^10):ℝ)^6 * (1+Real.log H)) := by gcongr
    _ = 40000000 * (r3Tau (H^10):ℝ)^8 * (1+Real.log H)^3 := by ring
    _ ≤ _ := by gcongr; norm_num

/-- A bound on each class suffices for a bound with the full cost. -/
theorem combine {H N R e F B : ℕ} (hH : 16 ≤ H) (hR : 0 < R) (hRH : R ≤ H)
    (W : ℤ) (P : Finset (ℕ × ℕ))
    (hp : ∀ r ∈ P, r.1 ∈ Icc R (2*R) ∧ r.2 ∈ Icc R (2*R) ∧ r.1.Coprime r.2)
    (ξ : ℤ → ℕ × ℕ → ℂ)
    (hbound : ∀ Q ⊆ P, (∀ r ∈ Q, ∀ r' ∈ Q, (r.1*r'.1).Coprime (r.2*r'.2)) →
      r3SecondExponentialSquare B 1 W (Icc 1 F)
        (r3Congruent e (r5PhysU false N R e) (r5MS N)) Q ξ (fun _ => 1) ≤
      rawFactor H * ((F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N)) :
    r3SecondExponentialSquare B 1 W (Icc 1 F)
      (r3Congruent e (r5PhysU false N R e) (r5MS N)) P ξ
      (fun v => r5Weight N v.2) ≤ longCost H N R e F B := by
  have hX : 2 * R * (2 * R) ≤ H^10 := by
    refine le_trans ?_ (pow_bound hH (by omega : 1 ≤ H) hRH)
    calc
      _ = 4*R^2 := by ring
      _ ≤ 16*1*R^2 := by gcongr; decide
  have hcard : P.card ≤ H^10 :=
    (r3_card_P hR hR (P := P) (fun r hr => ⟨(hp r hr).1,(hp r hr).2.1⟩)).trans hX
  have hp' : ∀ p ∈ P, 0 < p.1*p.2 ∧ p.1*p.2 ≤ H^10 ∧ p.1.Coprime p.2 := by
    intro r hr
    obtain ⟨hu,hv,hcop⟩ := hp r hr
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
    exact ⟨Nat.mul_pos (hR.trans_le hu₁) (hR.trans_le hv₁),
      (Nat.mul_le_mul hu₂ hv₂).trans hX,hcop⟩
  let V := r3Congruent e (r5PhysU false N R e) (r5MS N)
  obtain ⟨J,hJ,C,hC,_,hx,hs⟩ := r3_square_partition hp' B 1 W (Icc 1 F) V ξ
    (fun _ => 1) (fun _ _ => zero_le_one)
  have hsub (i : Fin J) : C i ⊆ P := by
    intro p h
    rw [← hC]
    exact mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  let z : ℝ := (F:ℝ)*B*R^2*N^2/e + (F:ℝ)*B^2*R^5*N*Real.sqrt N
  calc
    _ ≤ r3SecondExponentialSquare B 1 W (Icc 1 F) V P ξ (fun _ => 1) := by
      unfold r3SecondExponentialSquare
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_right (r5DispersionTest_mem_unit _).2 (sq_nonneg _)
    _ ≤ _ := hs
    _ ≤ (J:ℝ) * ∑ _i : Fin J, rawFactor H * z := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun i _ => hbound (C i) (hsub i) (hx i)) (by positivity)
    _ = ((J:ℝ)^2 * rawFactor H) * z := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (class_cost hH (class_bound hH hcard hJ)) (by unfold z; positivity)

end FIGold.LongSquared
