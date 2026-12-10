import Conjectures.Erdos.P160
import Mathlib.NumberTheory.Chebyshev

open Filter Finset
open scoped Topology

/- Use the stronger integer Roth bound of the verified P160 development, together with
   the elementary Chebyshev lower bound on the number of primes. -/

theorem Conjectures.Goldbach.Green2005RothTheoremInThePrimes : (letI := Classical.propDecidable;
    ∀ δ : ℝ, 0 < δ →
      ∃ N0 : ℕ, 3 ≤ N0 ∧
        ∀ N : ℕ, N0 ≤ N →
          ∀ A : Finset ℕ, A ⊆ (Finset.Icc 1 N).filter Nat.Prime →
            δ * (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) ≤ (A.card : ℝ) →
              ∃ p1 ∈ A, ∃ p2 ∈ A, ∃ p3 ∈ A, p1 < p2 ∧ p2 < p3 ∧ p1 + p3 = 2 * p2) := by
  classical
  intro δ hδ
  let c := OMA.Fin160.kmC
  let z := fun N : ℕ => (Real.log (N:ℝ))^((1:ℝ)/9)
  have hz : Tendsto z atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/9)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (9:ℝ) c OMA.Fin160.kmC_pos).comp hz
  have hd : 0 < δ * Real.log 2 / 6 := by positivity
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (hh.eventually_lt_const hd)
  refine ⟨max 4 N₀, by omega, ?_⟩
  intro N hN A hA hmass
  have h4 : 4 ≤ N := by omega
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have he := h₀ N (by omega)
  change (z N)^(9:ℝ) * Real.exp (-c * z N) < _ at he
  have hpow : (z N)^(9:ℝ) = Real.log (N:ℝ) := by
    dsimp [z]; rw [← Real.rpow_mul hL.le]; norm_num
  rw [hpow] at he
  letI : DecidablePred Nat.Prime := fun a => Classical.propDecidable (Nat.Prime a)
  have hcard : ((Icc 1 N).filter Nat.Prime).card = N.primeCounting := by
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [mem_filter,mem_Icc,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨by omega,h⟩
    · rintro ⟨hp,h⟩; exact ⟨⟨h.one_le,by omega⟩,h⟩
  have hdens : δ * (N.primeCounting:ℝ) ≤ A.card := by
    rw [← hcard]
    exact hmass
  by_contra hno
  have hf : ThreeAPFree (A:Set ℕ) := by
    intro a ha b hb d hd heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hno ⟨a,ha,b,hb,d,hd,hab,by omega,by omega⟩
    · exact hno ⟨d,hd,b,hb,a,ha,by omega,hba,by omega⟩
  have hAsub : A ⊆ Icc 1 N := hA.trans (filter_subset _ _)
  have hu : (A.card:ℝ) ≤ 6*N*Real.exp (-c*z N) :=
    (show (A.card:ℝ) ≤ (addRothNumber (Icc 1 N):ℝ) by exact_mod_cast hf.le_addRothNumber hAsub).trans (OMA.Fin160.roth_le N (by omega))
  have hl := Chebyshev.pi_ge_of_four_le h4
  have hmain := (mul_le_mul_of_nonneg_left hl hδ.le).trans (hdens.trans hu)
  rw [← mul_div_assoc,div_le_iff₀ hL] at hmain
  have hbad : δ*Real.log 2 ≤ 6*(Real.log (N:ℝ)*Real.exp (-c*z N)) := by
    apply (le_of_mul_le_mul_left · hNpos)
    linarith only [hmain]
  linarith only [he,hbad]
