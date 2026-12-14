import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuSpotAux
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuQIntegral

/- SPDX-License-Identifier: Apache-2.0
We use the dyadic major arc estimate of Goldbach-Proofs contributors,
ChowlaTypicalLiouvilleCancellation, with the pool labels chosen at scale H. -/
namespace CU.MA
open Filter Finset
open scoped Classical

theorem spot {ε A0 D : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hA : 1 ≤ A0) (hD : 1 ≤ D) {k : ℕ} (hk : 1 ≤ k) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ H : ℕ in Filter.atTop,
      let L := Real.log (H:ℝ)
      ∀ (q Q : ℕ) [NeZero q] [NeZero Q], Q ∣ q*H → (q:ℝ) ≤ L^A0 →
      ∀ (P : GoldbachQuasiRh.PrimePoolData k),
        (∀ i, P.V i = ∑ p ∈ P.pool i, (1:ℝ)/p) → (1/8:ℝ) ≤ P.V ⟨0,hk⟩ →
        (∃ j₀, P.pool ⟨0,hk⟩ = ChowlaPoolTypeI.poolH ε H j₀) →
        (∀ i, ∀ p ∈ P.pool i, p.Coprime (q*H) ∧
          Real.exp (L^(ε/8)) < (p:ℝ) ∧ p ≤ H) →
        ∃ Bad : Finset (DirichletCharacter ℂ Q), Bad.card ≤ q ∧
          ∀ (j a : ℤ) (ω t : ℝ) (χ : DirichletCharacter ℂ Q),
          |ω| ≤ 2*L^A0 → |t| ≤ (H:ℝ)^2 → (χ ∉ Bad ∨ L^E ≤ |t|) →
          ‖ChowlaMajor.Anorm P (∏ i : Fin k, P.V i) j q a ω Q χ t‖^2 ≤ L^(-D) := by
  obtain ⟨E, hE, hprime⟩ :=
    prime_integral hε hε' hA (show 1 ≤ D + 3*A0 + 3 by linarith)
  refine ⟨E, hE, ?_⟩
  have hlog : ∀ᶠ H : ℕ in atTop, (10:ℝ)^8 ≤ Real.log (H:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hprime, hlog, eventually_ge_atTop 1] with H hI hL hH
  have : NeZero H := ⟨by omega⟩
  intro L q Q _ _ hQ hq P hV hV0 hpool hcop
  obtain ⟨Bad, hcard, hbad⟩ :=
    Spot.bad hQ (dvd_mul_right q H) (ChowlaMajor.changeLevel_mul_injective hQ)
  refine ⟨Bad, hcard, ?_⟩
  intro j a ω t χ hω ht hχ
  have hcut := Spot.cover (s := P.pool ⟨0,hk⟩) (fun p hp => (P.prime_mem _ p hp).pos)
  have hsize := Spot.size (H := H) (s := P.pool ⟨0,hk⟩) hH (by linarith only [hL])
    (fun p hp => (hcop _ p hp).2.2)
  refine (ChowlaMajor.Anorm_sq_dyadic_q2l_bound hk P hV hV0 hQ (dvd_mul_right q H)
    (fun i p hp => (hcop i p hp).1) hcut (Spot.disj _) j a ω χ t).trans ?_
  refine Spot.pay hA hL hq hsize hω _ ?_
  intro ψ b hb
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
  have hlow : Real.exp (L^(ε/8)) ≤ 2 * ((2 ^ Nat.log 2 p : ℕ) : ℝ) := by
    refine (hcop _ p hp).2.1.le.trans ?_
    exact_mod_cast (Spot.upper p).le
  have hhigh := (Nat.pow_log_le_self 2 (P.prime_mem _ p hp).ne_zero).trans (hcop _ p hp).2.2
  obtain ⟨j₀, hj₀⟩ := hpool
  rw [hj₀]
  exact hI q j₀ _ hq hlow hhigh _ t ω hω ht
    (hχ.imp_left fun hnot hmain => hnot ((hbad χ).mpr ⟨ψ, hmain⟩))

end CU.MA
