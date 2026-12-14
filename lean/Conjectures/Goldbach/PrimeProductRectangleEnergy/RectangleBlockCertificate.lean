import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleFrozenAssembly
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleProjectiveBlock
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleExactLayer

namespace RectangleBlockCertificate

def RowBounds (C : ℝ) (d : ℕ) : Prop :=
  ∀ (K M j k : ℕ) (A B : Finset ℕ),
    32 ≤ K → 1 ≤ M → M^3 ≤ K →
    j ≤ Nat.log 2 (M^2) → k ≤ Nat.log 2 (M^2) →
    A.card ≤ M → B.card ≤ M →
    (∀ p∈A,p.Prime ∧ K < p ∧ p ≤ 2*K) →
    (∀ q∈B,q.Prime ∧ 3*K < q ∧ q ≤ 4*K) →
    RectangleControlBlocks.Profile K M j (RectangleProjectiveBlock.ints A) →
    RectangleControlBlocks.Profile K M k (RectangleProjectiveBlock.ints B) →
    let E := ((RectangleProjectiveSplit.solutions A B).card:ℝ)
    let L := ((Nat.log 2 (M+K)+1:ℕ):ℝ)
    let U := (M:ℝ)^2*max (M:ℝ) ((2:ℝ)^j)
    let W := (M:ℝ)^2*max (M:ℝ) ((2:ℝ)^k)
    E^12 ≤ (C*L^d)*(M:ℝ)^46*U^2*W^4 ∧ E^12 ≤ (C*L^d)*(M:ℝ)^46*W^2*U^4

theorem of_rows {C : ℝ} {d : ℕ} (hC : 0 ≤ C) (rows : RowBounds C d) :
    RectangleFrozenAssembly.BlockCertificate
      (C^2*((6000017:ℝ)^3)^6) (2*d+108) := by
  intro K M j k A B hK hM hMK hj hk ha hb hA hB hPA hPB
  let E := ((RectangleProjectiveSplit.solutions A B).card:ℝ)
  let L := ((Nat.log 2 (M+K)+1:ℕ):ℝ)
  let U := (M:ℝ)^2*max (M:ℝ) ((2:ℝ)^j)
  let W := (M:ℝ)^2*max (M:ℝ) ((2:ℝ)^k)
  let c : ℝ := (6000017:ℝ)^3
  have hM' : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hU : 0 < U := mul_pos (pow_pos hM' _) (hM'.trans_le (le_max_left _ _))
  have hW : 0 < W := mul_pos (pow_pos hM' _) (hM'.trans_le (le_max_left _ _))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hL : 0 ≤ L := by positivity
  obtain ⟨h1,h2⟩ := rows K M j k A B hK hM hMK hj hk ha hb hA hB hPA hPB
  have h3 : E^3*(U*W) ≤ (c*L^18)*(M:ℝ)^23 :=
    RectangleProjectiveBlock.block_projective A B hK hM hMK hj hk hA hB ha hb hPA hPB
  have hc' : 0 ≤ C*L^d := mul_nonneg hC (pow_nonneg hL _)
  have hc'' : 0 ≤ c*L^18 := mul_nonneg hc (pow_nonneg hL _)
  have hh := RectangleExactLayer.row_to_endpoint (show 0 ≤ E by positivity)
    hU hW hM'.le hc' hc' hc'' h1 h2 h3
  calc
    E^42 ≤ _ := hh
    _ = (C^2*c^6)*L^(2*d+108)*(M:ℝ)^230 := by
      rw [pow_add,pow_mul,mul_pow,← pow_mul]
      ring


theorem frozen_of_rows {C : ℝ} {d : ℕ} (hC : 0 < C) (rows : RowBounds C d) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (K M : ℕ) (A B : Finset ℕ),
      32 ≤ K → M^25 ≤ K^3 → K^3 < (M+1)^25 →
      A.card = M → B.card = M →
      (∀ p ∈ A, p.Prime ∧ K < p ∧ p ≤ 2*K) →
      (∀ q ∈ B, q.Prime ∧ 3*K < q ∧ q ≤ 4*K) →
      let T := (A.product B).image (fun u => 2*(u.1*u.2))
      let U := T.product T
      (((U.product U).filter (fun u =>
        u.1.1 + u.1.2 = u.2.1 + u.2.2)).card : ℝ)^2 ≤ C*(K : ℝ)^ε*(M : ℝ)^11) := by
  exact RectangleFrozenAssembly.assuming_block_certificates _ _ (by positivity) (of_rows hC.le rows)

end RectangleBlockCertificate
