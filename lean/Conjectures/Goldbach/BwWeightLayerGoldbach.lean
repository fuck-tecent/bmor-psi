import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare
import Conjectures.Goldbach.BwBinaryMod3Equidist

/- Binary weight layers, after Yanqi Chen, Theorems 1 and 3.
   Use a uniform tail estimate for large prime factors based on the count of
   frequently occurring primes. For the finite product retain the conditional
   distribution modulo three. On the positive binary layer this distribution
   becomes uniform by Fourier inversion.

   Uses littlett0704's BwBinaryMod3Equidist (f7a15f464) and
   whymustihaveaname's BwSphereMeanSquare (96fb21993). The argument for
   moments below adapts the latter's fourth moment proof to all orders.
-/

namespace Lin
open Finset
open scoped Topology
noncomputable section
def Sph : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let C2 : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
    let sing : ℕ → ℝ := fun m =>
      2 * C2 * ∏ l ∈ m.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
    ∀ b : ℕ, 2 ≤ b → ∀ C : ℝ, (b : ℝ) ^ 2 ≤ C → ∃ C₁ c X₀ : ℝ, 0 < C₁ ∧ 0 < c ∧ 16 ≤ X₀ ∧
      ∀ (X H : ℝ) (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ),
        X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
        H / C ≤ (b : ℝ) ^ h → (b : ℝ) ^ h ≤ X →
        k ≤ h → 1 ≤ min k (h - k) →
        (∀ j ∈ Finset.Icc 1 h, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ b - 1) →
        (∀ A ∈ (Finset.Icc 1 h).powersetCard k,
          let M : ℤ := M₀ + ∑ j ∈ A, u j * (b : ℤ) ^ j
          X ≤ (M : ℝ) ∧ (M : ℝ) ≤ C * X ∧ Even M) →
        let R_H : ℕ → ℕ := fun m =>
          ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter
            (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 = m ∧
              |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card
        let J_H : ℕ → ℝ := fun m =>
          MeasureTheory.integral
            (MeasureTheory.volume.restrict {t : ℝ | 2 ≤ t ∧ t ≤ (m : ℝ) - 2 ∧ |2 * t - (m : ℝ)| ≤ H})
            (fun t => 1 / (Real.log t * Real.log ((m : ℝ) - t)))
        let G_H : ℕ → ℝ := fun m => (R_H m : ℝ) / J_H m
        let Δ : ℝ := Real.log (H / Real.sqrt X) / Real.log X
        let ω : ℝ := if Δ = 0 then 0 else Δ / Real.log (2 / Δ)
        (((Nat.choose h k : ℝ)⁻¹) * ∑ A ∈ (Finset.Icc 1 h).powersetCard k,
          let m : ℕ := (M₀ + ∑ j ∈ A, u j * (b : ℤ) ^ j).natAbs
          (G_H m - sing m) ^ 2) ≤ C₁ * Real.exp (-c * (min k (h - k) : ℝ) * ω)
def Wgt : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let C2 : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
    let sing : ℕ → ℝ := fun m =>
      2 * C2 * ∏ l ∈ m.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
    let R_H : ℝ → ℕ → ℕ := fun H m =>
      ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 = m ∧
          |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card
    let J_H : ℝ → ℕ → ℝ := fun H m =>
      MeasureTheory.integral
        (MeasureTheory.volume.restrict {t : ℝ | 2 ≤ t ∧ t ≤ (m : ℝ) - 2 ∧ |2 * t - (m : ℝ)| ≤ H})
        (fun t => 1 / (Real.log t * Real.log ((m : ℝ) - t)))
    let G_H : ℝ → ℕ → ℝ := fun H m => (R_H H m : ℝ) / J_H H m
    (∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ h k : ℕ, k ≤ h → s₀ ≤ min k (h - k) →
      let s : ℕ := min k (h - k)
      let X : ℝ := (2 : ℝ) ^ (h + 1)
      let A_hk : Finset ℕ := ((Finset.Icc 1 h).powersetCard k).image (fun A => 2 ^ (h + 1) + ∑ j ∈ A, 2 ^ j)
      ∀ H : ℝ, (H = 2 * X ∨ H = X ^ ((1 / 2 : ℝ) + (Real.log (2 + (s : ℝ))) ^ 2 / (s : ℝ))) →
        (((A_hk.filter (fun m => ε * sing m < |G_H H m - sing m|)).card : ℝ) / (A_hk.card : ℝ) ≤ ε) ∧
        (|((A_hk.card : ℝ)⁻¹) * ∑ m ∈ A_hk, G_H H m - 2| ≤ ε) ∧
        (|((A_hk.card : ℝ)⁻¹) * ∑ m ∈ A_hk, (G_H H m) ^ 2 -
          4 * ∏' l : ℕ, (if Nat.Prime l ∧ 2 < l then 1 + 1 / ((l : ℝ) - 1) ^ 3 else 1)| ≤ ε)) ∧
    (∀ C : ℝ, 4 ≤ C → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T₀ X₀ : ℝ, 0 < T₀ ∧ 16 ≤ X₀ ∧
      ∀ (X H : ℝ) (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ),
        X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
        H / C ≤ (2 : ℝ) ^ h → (2 : ℝ) ^ h ≤ X →
        k ≤ h → 1 ≤ min k (h - k) →
        (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
        (∀ A ∈ (Finset.Icc 1 h).powersetCard k,
          let M : ℤ := M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
          X ≤ (M : ℝ) ∧ (M : ℝ) ≤ C * X ∧ Even M) →
        let Δ : ℝ := Real.log (H / Real.sqrt X) / Real.log X
        let ω : ℝ := if Δ = 0 then 0 else Δ / Real.log (2 / Δ)
        T₀ ≤ (min k (h - k) : ℝ) * ω →
        let S : Finset (Finset ℕ) := (Finset.Icc 1 h).powersetCard k
        let M_of : Finset ℕ → ℤ := fun A => M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
        let τ : ℝ := ((S.filter (fun A => (3 : ℤ) ∣ M_of A)).card : ℝ) / (Nat.choose h k : ℝ)
        |((Nat.choose h k : ℝ)⁻¹) * ∑ A ∈ S, (G_H H (M_of A).natAbs) ^ m -
          ((1 - τ) + (2 : ℝ) ^ m * τ) * (2 * C2) ^ m *
            ∏' l : ℕ, (if Nat.Prime l ∧ 3 < l then 1 - 1 / (l : ℝ) + (1 / (l : ℝ)) * (1 + 1 / ((l : ℝ) - 2)) ^ m else 1)| ≤ ε)
def Bin : Prop := by
  classical
  exact let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (d : ℕ) (a : ℤ),
    k ≤ h → 1 ≤ min k (h - k) →
    (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
    Odd d →
    (3 < d ∨ (d = 3 ∧ ((∀ j ∈ Finset.Icc 1 h, u j = 1) ∨ (∀ j ∈ Finset.Icc 1 h, u j = -1)))) →
    Nat.Coprime a.natAbs d →
    ‖((Nat.choose h k : ℂ)⁻¹) * ∑ A ∈ (Finset.Icc 1 h).powersetCard k,
      e ((a : ℝ) * ((M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j : ℤ) : ℝ) / (d : ℝ))‖ ≤
      C * Real.exp (-c * (min k (h - k) : ℝ) / Real.log (2 * (d : ℝ)))) ∧
  (∀ d : ℕ, 1 ≤ d → Nat.Coprime d 6 → ∃ C_d c_d : ℝ, 0 < C_d ∧ 0 < c_d ∧
    ∀ (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ) (v w : ℤ), k ≤ h → 1 ≤ min k (h - k) →
      (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
      let S := (Finset.Icc 1 h).powersetCard k
      let M : Finset ℕ → ℤ := fun A => M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
      |((S.filter (fun A => (d : ℤ) ∣ (M A - v) ∧ (3 : ℤ) ∣ (M A - w))).card : ℝ) /
          (Nat.choose h k : ℝ) -
        (((S.filter (fun A => (3 : ℤ) ∣ (M A - w))).card : ℝ) / (Nat.choose h k : ℝ)) / (d : ℝ)| ≤
        C_d * Real.exp (-c_d * (min k (h - k) : ℝ)))
def GRH : Prop := (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
def ec (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
def Orth : Prop := ∀ (d : ℕ), 0 < d → ∀ (x : ℤ),
    (∑ j ∈ range d, ec ((j:ℝ) * (x:ℝ) / d)) = if (d:ℤ) ∣ x then (d:ℂ) else 0
end
end Lin

namespace Lin
open Finset

def shift (N : ℕ) (A : Finset ℕ) : ℤ := (N:ℤ) + ∑ j ∈ A, (-1:ℤ) * (2:ℤ)^j

noncomputable def count (H : ℝ) (m : ℕ) :=
  ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter
    (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 = m ∧
      |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card

end Lin

namespace Lin

open MeasureTheory

noncomputable def J (H : ℝ) (m : ℕ) : ℝ :=
  MeasureTheory.integral
    (MeasureTheory.volume.restrict {t : ℝ | 2 ≤ t ∧ t ≤ (m : ℝ) - 2 ∧ |2 * t - (m : ℝ)| ≤ H})
    (fun t => 1 / (Real.log t * Real.log ((m : ℝ) - t)))

end Lin

namespace Lin
open Finset

private theorem tau_orth (ho : Orth) (n : ℤ) :
    1 + ec (1*(n:ℝ)/3) + ec (2*(n:ℝ)/3) = if (3:ℤ) ∣ n then (3:ℂ) else 0 := by
  have h := ho 3 (by decide) n
  have he : ec 0 = 1 := by simp [ec]
  simpa [sum_range_succ,he] using h

theorem tau (hb : Bin) (ho : Orth) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ N h k : ℕ, k ≤ h → 1 ≤ min k (h-k) → T ≤ (min k (h-k):ℝ) →
      let S := (Icc 1 h).powersetCard k
      let z := ((S.filter (fun A => (3:ℤ) ∣ shift N A)).card:ℝ) / (Nat.choose h k:ℝ)
      |3*z-1| ≤ δ := by
  obtain ⟨C,c,hC,hc,H⟩ := hb.1
  have h6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  let T := -Real.log (δ/2/C)*Real.log 6/c
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N h k hk hs hT S z
  have hr : C * Real.exp (-c * (min k (h-k):ℝ) / Real.log 6) ≤ δ/2 := by
    rw [mul_comm,←le_div_iff₀ hC,←Real.le_log_iff_exp_le (by positivity),div_le_iff₀ h6]
    have hp := (div_le_iff₀ hc).mp ((le_max_right _ T).trans hT)
    linarith only [hp]
  let U (a : ℝ) := ∑ A ∈ S, ec (a*(shift N A:ℝ)/3)
  let D : ℂ := Nat.choose h k
  have h1 : ‖D⁻¹ * U 1‖ ≤ δ/2 := by
    refine le_trans ?_ hr
    have h := H h k N (fun _ => -1) 3 1 hk hs (fun _ _ => Or.inr rfl)
      (by decide) (Or.inr ⟨rfl,Or.inr (fun _ _ => rfl)⟩) (by decide)
    norm_num only [Int.cast_one,Nat.cast_ofNat,show (2:ℝ)*3=6 by norm_num] at h
    exact h
  have h2 : ‖D⁻¹ * U 2‖ ≤ δ/2 := by
    refine le_trans ?_ hr
    have h := H h k N (fun _ => -1) 3 2 hk hs (fun _ _ => Or.inr rfl)
      (by decide) (Or.inr ⟨rfl,Or.inr (fun _ _ => rfl)⟩) (by decide)
    norm_num only [Int.cast_ofNat,Nat.cast_ofNat,show (2:ℝ)*3=6 by norm_num] at h
    exact h
  have hcard : S.card = Nat.choose h k := by
    simp [S,card_powersetCard,Nat.card_Icc]
  let W := S.filter (fun A => (3:ℤ) ∣ shift N A)
  have heq : D + U 1 + U 2 = (W.card:ℂ)*3 := by
    have ht := sum_congr (s₁:=S) rfl (fun A _ => tau_orth ho (shift N A))
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hcard,mul_one,
      ←sum_filter,sum_const,nsmul_eq_mul] at ht
    exact ht
  have hD : D ≠ 0 := by unfold D; exact_mod_cast (Nat.choose_pos hk).ne'
  have hz : ((3*z-1:ℝ):ℂ) = D⁻¹ * U 1 + D⁻¹ * U 2 := by
    change ((3*((W.card:ℝ)/(Nat.choose h k:ℝ))-1:ℝ):ℂ) = _
    push_cast
    change 3*((W.card:ℂ)/D)-1 = _
    field_simp
    linear_combination -heq
  rw [← Real.norm_eq_abs,←Complex.norm_real,hz]
  exact (norm_add_le ..).trans (by linarith only [h1,h2])

end Lin

namespace Lin

open Finset

def freq (S : Finset ℕ) (F : ℕ → Finset ℕ) (p : ℕ) :=
  (S.filter fun j => p ∈ F j).card

def hot (S : Finset ℕ) (F : ℕ → Finset ℕ) (N k : ℕ) :=
  (S.biUnion F).filter fun p => N < freq S F p * k

private theorem tail_freq (S : Finset ℕ) (F : ℕ → Finset ℕ) (P : ℕ) :
    (∑ x ∈ S, ∑ p ∈ (F x).filter (P < ·), 1/(p:ℝ)) =
      ∑ p ∈ (S.biUnion F).filter (P < ·), (freq S F p:ℝ)/p := by
  let T := (S.biUnion F).filter (P < ·)
  calc
    _ = ∑ x ∈ S, ∑ p ∈ T, if p ∈ F x then 1/(p:ℝ) else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      have hset : (F x).filter (P < ·) = T.filter (fun p => p ∈ F x) := by
        ext p
        simp only [T, mem_filter, mem_biUnion]
        exact ⟨fun h => ⟨⟨⟨x,hx,h.1⟩, h.2⟩, h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
      rw [hset]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
      rfl

private theorem cube_block (A n : ℕ) (S : Finset ℕ) (F : ℕ → Finset ℕ)
    (hs : S.card ≤ n)
    (hhot : ∀ k : ℕ, 1 ≤ k → (hot S F (12*n) k).card ≤ A*k^2)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ (S.biUnion F).filter (fun p => k^3 < p ∧ p ≤ (2*k)^3),
      (freq S F p:ℝ)/p) ≤ (n:ℝ)*(A+96)/k := by
  let T := (S.biUnion F).filter (fun p => k^3 < p ∧ p ≤ (2*k)^3)
  let L := fun p => 12*n < freq S F p * k
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have hden (p) (hp : p ∈ T) : (k:ℝ)^3 ≤ (p:ℝ) := by
    exact_mod_cast (mem_filter.mp hp).2.1.le
  have hhot' : (T.filter L).card ≤ A*k^2 := by
    refine (card_le_card ?_).trans (hhot k hk)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hcold : (T.filter fun p => ¬ L p).card ≤ (2*k)^3 := by
    have h : T ⊆ Icc 1 ((2*k)^3) := by
      intro p hp
      obtain ⟨_,hh,hh'⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨by omega,hh'⟩
    exact (card_filter_le ..).trans ((card_le_card h).trans (by simp))
  have h1 : (∑ p ∈ T.filter L, (freq S F p:ℝ)/p) ≤ (n:ℝ)*A/k := by
    calc
      _ ≤ ∑ _p ∈ T.filter L, (n:ℝ)/k^3 := by
        apply sum_le_sum
        intro p hp
        have hf : freq S F p ≤ n := (card_filter_le ..).trans hs
        exact div_le_div₀ (by positivity) (by exact_mod_cast hf) (by positivity)
          (hden p (mem_filter.mp hp).1)
      _ ≤ ((A:ℝ)*k^2) * ((n:ℝ)/k^3) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhot') (by positivity)
      _ = _ := by field_simp
  have h2 : (∑ p ∈ T.filter (fun p => ¬ L p), (freq S F p:ℝ)/p) ≤ (n:ℝ)*96/k := by
    calc
      _ ≤ ∑ _p ∈ T.filter (fun p => ¬ L p), (12*(n:ℝ)/k)/k^3 := by
        apply sum_le_sum
        intro p hp
        have hf : freq S F p * k ≤ 12*n := le_of_not_gt (mem_filter.mp hp).2
        have hf' : (freq S F p:ℝ) ≤ 12*(n:ℝ)/k := by
          rw [le_div_iff₀ hk']
          exact_mod_cast hf
        exact div_le_div₀ (by positivity) hf' (by positivity) (hden p (mem_filter.mp hp).1)
      _ ≤ (2*(k:ℝ))^3 * ((12*(n:ℝ)/k)/k^3) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcold) (by positivity)
      _ = _ := by field_simp; ring
  rw [← sum_filter_add_sum_filter_not T L]
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

private theorem cube_tail (A n : ℕ) (S : Finset ℕ) (F : ℕ → Finset ℕ)
    (hs : S.card ≤ n)
    (hhot : ∀ k : ℕ, 1 ≤ k → (hot S F (12*n) k).card ≤ A*k^2)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑ p ∈ (S.biUnion F).filter (k^3 < ·), (freq S F p:ℝ)/p) ≤
      2*(n:ℝ)*(A+96)/k := by
  let U := S.biUnion F
  have aux (r : ℕ) : ∀ i : ℕ, 1 ≤ i → U.sup id ≤ i+r →
      (∑ p ∈ U.filter (i^3 < ·), (freq S F p:ℝ)/p) ≤ 2*(n:ℝ)*(A+96)/i := by
    induction r with
    | zero =>
      intro i hi h
      have he : U.filter (i^3 < ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        have hp' : p ≤ U.sup id := le_sup (f := id) (mem_filter.mp hp).1
        have hpow : i ≤ i^3 := Nat.le_self_pow (by decide) _
        have := (mem_filter.mp hp).2
        omega
      rw [he, sum_empty]
      positivity
    | succ r ih =>
      intro i hi h
      have hpow : i^3 ≤ (2*i)^3 := Nat.pow_le_pow_left (by omega) 3
      have h1 : (U.filter (i^3 < ·)).filter (fun p => p ≤ (2*i)^3) =
          U.filter (fun p => i^3 < p ∧ p ≤ (2*i)^3) := by
        ext p
        simp only [mem_filter, and_assoc]
      have h2 : (U.filter (i^3 < ·)).filter (fun p => ¬ p ≤ (2*i)^3) =
          U.filter ((2*i)^3 < ·) := by
        ext p
        simp only [mem_filter, not_le]
        exact ⟨fun hp => ⟨hp.1.1, hp.2⟩,
          fun hp => ⟨⟨hp.1,hpow.trans_lt hp.2⟩,hp.2⟩⟩
      rw [← sum_filter_add_sum_filter_not _ (fun p => p ≤ (2*i)^3), h1, h2]
      refine (add_le_add (cube_block A n S F hs hhot i hi)
        (ih (2*i) (by omega) (by omega))).trans ?_
      push_cast
      exact le_of_eq (by ring)
  exact aux (U.sup id) k hk (by omega)

theorem hot_tail (A : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ) (n : ℕ), 0 < n → S.card ≤ n →
      (∀ k : ℕ, 1 ≤ k → (hot S F (12*n) k).card ≤ A*k^2) →
      (∑ x ∈ S, ∑ p ∈ (F x).filter (P < ·), 1/(p:ℝ)) ≤ n*ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*((A:ℝ)+96)/ε)
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hk'' : 1 ≤ k := by exact_mod_cast (show (0:ℝ) < k from hk')
  refine ⟨k^3, ?_⟩
  intro S F n _ hs hhot
  rw [tail_freq]
  apply (cube_tail A n S F hs hhot k hk'').trans
  rw [div_le_iff₀ hk']
  linarith only [mul_le_mul_of_nonneg_left ((div_lt_iff₀ he).mp hk).le
    (Nat.cast_nonneg (α := ℝ) n)]

end Lin

namespace Wt
open Sphere Finset Lin

-- Vary one digit as in whymustihaveaname's BwSphereMeanSquare.Moment (96fb21993).
def fac (z : ℤ) := z.natAbs.primeFactors.filter fun p => 2 < p
noncomputable def remMass (L : ℕ) (z : ℤ) :=
  ∑ p ∈ (z.natAbs.primeFactors.filter (fun p => 2 < p)).filter (L < ·), 1/(p:ℝ)

private theorem fac_card {z : ℤ} {h : ℕ} (hz : 0 < z)
    (hu : z.natAbs ≤ 2^(8*h)) : (fac z).card ≤ 8*h := by
  have h0 : 0 < z.natAbs := by omega
  apply (card_filter_le ..).trans
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have h : (2:ℕ)^z.natAbs.primeFactors.card ≤ ∏ p ∈ z.natAbs.primeFactors, p := by
    simpa using prod_le_prod (s := z.natAbs.primeFactors) (f := fun _ => (2:ℕ)) (g := id)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  exact h.trans ((Nat.le_of_dvd h0 (Nat.prod_primeFactors_dvd _)).trans hu)

def remZ (d : ℤ) (u : ℕ → ℤ) (A : Finset ℕ) := d + ∑ j ∈ A, u j * (2:ℤ)^j

private theorem rem_small {ε : ℝ} (he : 0 < ε) {P L : ℕ}
    (htail : ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ) (n : ℕ), 0 < n → S.card ≤ n →
      (∀ k : ℕ, 1 ≤ k → (hot S F (12*n) k).card ≤ 14*k^2) →
      (∑ x ∈ S, ∑ p ∈ (F x).filter (P < ·), 1/(p:ℝ)) ≤ n*(ε/2))
    (hL : P ≤ L) (h k : ℕ) (hk : 1 ≤ k) (hh : 2*k ≤ h)
    (d : ℤ) (u : ℕ → ℤ) (hu : digits 2 h u)
    (hv : ∀ A ∈ (Icc 1 h).powersetCard k, 0 < remZ d u A ∧
      (remZ d u A).natAbs ≤ 2^(8*h)) :
    (∑ A ∈ (Icc 1 h).powersetCard k, remMass L (remZ d u A)) ≤
      (Nat.choose h k:ℝ)*ε := by
  cases k with
  | zero => omega
  | succ k =>
    have hcard : ((Icc 1 h).powersetCard (k+1)).card = h.choose (k+1) := by simp
    rw [← hcard]
    refine draw_le (Icc 1 h) k (fun A => remMass L (remZ d u A)) ε ?_
    intro A ha
    obtain ⟨hs,heq⟩ := mem_powersetCard.mp ha
    let T := Icc 1 h \ A
    let z := remZ d u A
    let F := fun j : ℕ => fac (z + u j*2^j)
    have ht : T.card = h-k := by
      unfold T
      rw [card_sdiff_of_subset hs, heq]
      simp
    have hlow : (h:ℝ) ≤ 2*T.card := by exact_mod_cast (show h ≤ 2*T.card by omega)
    have heq' (j) (hj : j ∈ T) : remZ d u (insert j A) = z + u j*2^j := by
      unfold z remZ
      rw [sum_insert (mem_sdiff.mp hj).2]
      ring
    have hsize (j) (hj : j ∈ T) : (F j).card ≤ 8*h := by
      obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
      have hv' := hv (insert j A)
        (mem_powersetCard.mpr ⟨insert_subset hj1 hs,by rw [card_insert_of_notMem hj2,heq]⟩)
      rw [heq' j hj] at hv'
      exact fac_card hv'.1 hv'.2
    have hhot' (r : ℕ) (hr : 1 ≤ r) : (hot T F (12*h) r).card ≤ 14*r^2 := by
      exact SpShift.hotBound (b := 2) (n := h) le_rfl (by omega) T sdiff_subset z u
        (fun j hj => hu j (mem_sdiff.mp hj).1) F (fun _ => rfl) 8 hsize r hr
    have h := htail T F h (by omega) (by omega) hhot'
    refine le_trans ?_ (h.trans ?_)
    · apply sum_le_sum
      intro j hj
      rw [heq' j hj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1, hL.trans_lt (mem_filter.mp hp).2⟩
      · exact fun _ _ _ => by positivity
    · linarith only [mul_le_mul_of_nonneg_right hlow he.le]

theorem rem_mean {ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ L ≥ P, ∀ (N : ℤ) (u : ℕ → ℤ) (h k : ℕ), digits 2 h u → k ≤ h → 1 ≤ min k (h-k) →
      (∀ A ∈ (Icc 1 h).powersetCard k, 0 < remZ N u A ∧ (remZ N u A).natAbs ≤ 2^(8*h)) →
      (∑ A ∈ (Icc 1 h).powersetCard k, remMass L (remZ N u A)) ≤ (Nat.choose h k:ℝ)*ε := by
  obtain ⟨P,htail⟩ := hot_tail 14 (show 0 < ε/2 by positivity)
  refine ⟨P, ?_⟩
  intro L hL N u h k hN hk hr hv
  have hv' (A) (ha : A ∈ (Icc 1 h).powersetCard k) :
      0 < remZ N u A ∧ (remZ N u A).natAbs ≤ 2^(8*h) :=
    ⟨(hv A ha).1, (hv A ha).2⟩
  by_cases hh : 2*k ≤ h
  · exact rem_small he htail hL h k (by omega) hh N u hN hv'
  let T := Icc 1 h
  let d := remZ N u T
  have hT : T.card = h := by simp [T]
  have heq (A : Finset ℕ) (ha : A ⊆ T) :
      remZ d (fun i => -u i) A = remZ N u (T \ A) := by
    unfold d remZ
    rw [sum_sdiff_eq_sub ha]
    simp only [neg_mul,sum_neg_distrib]
    ring
  have hv'' (A) (ha : A ∈ (Icc 1 h).powersetCard (h-k)) :
      0 < remZ d (fun i => -u i) A ∧ (remZ d (fun i => -u i) A).natAbs ≤ 2^(8*h) := by
    rw [heq _ (mem_powersetCard.mp ha).1]
    apply hv'
    have hm : T \ A ∈ T.powersetCard (T.card-(h-k)) := comp_mem ha
    rwa [hT,Nat.sub_sub_self hk] at hm
  have hbound := rem_small he htail hL h (h-k) (by omega) (by omega) d (fun i => -u i) (by intro i hi; simpa using hN i hi) hv''
  have hsum := sum_compl T k (by omega) (fun A => remMass L (remZ d (fun i => -u i) A))
  rw [hT] at hsum
  rw [← hsum, Nat.choose_symm hk] at hbound
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hbound
  intro A ha
  rw [heq _ sdiff_subset, Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1]

theorem cap {C X H : ℝ} {h : ℕ} (v : Scale 2 C X H) (hl : H/C ≤ (2:ℝ)^h)
    (hu : (2:ℝ)^h ≤ X) {z : ℤ} (hz : Valid C X z) :
    0 < z ∧ z.natAbs ≤ 2^(8*h) := by
  have h₁ := (hz.nat v.xp).2.1
  have h0 := hz.pos v.xp
  refine ⟨h0,?_⟩
  have hlog := (v.bound (by simpa using hl) (by simpa using hu)).1
  norm_num at hlog
  have hX : X ≤ (2:ℝ)^(4*h) := by
    rw [← Real.log_le_log_iff v.xp (by positivity),Real.log_pow]
    push_cast
    linarith
  have ht : (z.natAbs:ℝ) ≤ (2:ℝ)^(8*h) := calc
    _ ≤ C*X := h₁
    _ ≤ (2:ℝ)^(4*h) * (2:ℝ)^(4*h) := mul_le_mul (v.cx.trans hX) hX v.xp.le (by positivity)
    _ = _ := by rw [←pow_add,show 4*h+4*h = 8*h by omega]
  exact_mod_cast ht
end Wt

namespace Wt

open Sphere Finset

private theorem scale_small {s : ℝ} (hs : 2048 ≤ s) :
    Real.log (2+s)^2 ≤ s/2 := by
  have hs0 : 0 ≤ s := by linarith
  have ha : 0 ≤ Real.log (2+s) := Real.log_nonneg (by linarith)
  have hu := Real.log_le_rpow_div (show 0 ≤ 2+s by positivity) (show (0:ℝ)<1/4 by norm_num)
  have hp : ((2+s)^(1/4:ℝ))^2 = Real.sqrt (2+s) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 2+s)]
    norm_num
  have hs' : Real.sqrt (2+s) ≤ s/32 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right hs hs0]⟩
  calc
    _ ≤ ((2+s)^(1/4:ℝ)/(1/4))^2 := pow_le_pow_left₀ ha hu _
    _ ≤ _ := by
      rw [div_pow, hp, div_le_iff₀ (by norm_num : (0:ℝ)<(1/4)^2)]
      linarith only [hs']

private theorem scale_om {T s X H : ℝ} (hs : 2048 ≤ s)
    (hl : max T 2 ≤ Real.log (2+s))
    (hd : Real.log (2+s)^2 ≤ s * (Real.log (H / Real.sqrt X) / Real.log X))
    (hu : Real.log (H / Real.sqrt X) / Real.log X ≤ 1) :
    T ≤ s * Sphere.om X H := by
  let d := Real.log (H / Real.sqrt X) / Real.log X
  change Real.log (2+s)^2 ≤ s*d at hd
  change d ≤ 1 at hu
  obtain ⟨ht,hl'⟩ := max_le_iff.mp hl
  have hd' : 4 ≤ s*d := by nlinarith
  have hs' : 0 < s := by linarith
  have hd0 : 0 < d := pos_of_mul_pos_right (by linarith : 0 < s*d) hs'.le
  have hlog : 0 < Real.log (2/d) := Real.log_pos ((lt_div_iff₀ hd0).mpr (by linarith))
  have hlog' : Real.log (2/d) ≤ Real.log (2+s) :=
    Real.log_le_log (by positivity) ((div_le_iff₀ hd0).mpr (by linarith))
  change T ≤ s * (if d = 0 then 0 else d / Real.log (2/d))
  rw [ite_eq_right hd0.ne', ← mul_div_assoc, le_div_iff₀ hlog]
  exact (mul_le_mul ht hlog' hlog.le (by linarith)).trans ((sq _).symm.le.trans hd)

theorem uniform_scale (T Y : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ h k : ℕ, k ≤ h → n ≤ min k (h-k) →
      let s := min k (h-k)
      let X := (2:ℝ)^(h+1)
      ∀ H : ℝ, (H = 2*X ∨ H = X ^ ((1/2:ℝ) + (Real.log (2 + (s : ℝ))) ^ 2 / (s : ℝ))) →
        Y ≤ X ∧ Real.sqrt X ≤ H ∧ H ≤ 4*X ∧ H/4 ≤ (2:ℝ)^h ∧ (2:ℝ)^h ≤ X ∧
        T ≤ (s:ℝ)*Sphere.om X H := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 2048 (max Y (Real.exp (max T 2))))
  obtain ⟨hn1,hn'⟩ := max_lt_iff.mp hn
  obtain ⟨hY,hT⟩ := max_lt_iff.mp hn'
  have hn'' : 2048 ≤ n := by exact_mod_cast hn1.le
  refine ⟨n, by omega, ?_⟩
  intro h k hk hnk s X H hH
  have hs : (2048:ℝ) ≤ s := by exact_mod_cast (hn''.trans hnk)
  have hs' : 0 < (s:ℝ) := by linarith
  have hx : (n:ℝ) ≤ X := by
    unfold X
    exact_mod_cast (show n ≤ (2:ℕ)^(h+1) from
      (show n ≤ h+1 by omega).trans Nat.lt_two_pow_self.le)
  have hx' : 4 ≤ X := by linarith only [hn1,hx]
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hlx : 0 < Real.log X := Real.log_pos (by linarith)
  have hx2 : X = (2:ℝ)^h*2 := by unfold X; rw [pow_succ]
  have hl : max T 2 ≤ Real.log (2+(s:ℝ)) := by
    have hn' : (n:ℝ) ≤ s := by exact_mod_cast hnk
    have := Real.log_le_log (Real.exp_pos _) (show Real.exp (max T 2) ≤ 2+(s:ℝ) by linarith)
    rwa [Real.log_exp] at this
  have hsmall := scale_small hs
  refine ⟨hY.le.trans hx, ?_⟩
  rcases hH with rfl | rfl
  · have hr : Real.sqrt X ≤ X := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, scale_om hs hl ?_ ?_⟩
    · have hd : 1/2 ≤ Real.log (2*X / Real.sqrt X) / Real.log X := by
        rw [le_div_iff₀ hlx, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by norm_num) hx0.ne', Real.log_sqrt hx0.le]
        linarith [Real.log_two_gt_d9]
      exact hsmall.trans (by linarith only [mul_le_mul_of_nonneg_left hd hs'.le])
    · rw [div_le_iff₀ hlx, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) hx0.ne', Real.log_sqrt hx0.le]
      have h4 := Real.log_le_log (by norm_num) hx'
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h4
      linarith
  · let d := Real.log (2+(s:ℝ))^2/(s:ℝ)
    have hd : 0 ≤ d := div_nonneg (sq_nonneg _) hs'.le
    have hdu : d ≤ 1/2 := (div_le_iff₀ hs').mpr (by linarith)
    have h1 : Real.sqrt X ≤ X^(1/2+d) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : X^(1/2+d) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (show 1/2+d ≤ 1 by linarith)).trans_eq
        (Real.rpow_one X)
    have he : Real.log (X^(1/2+d) / Real.sqrt X) / Real.log X = d := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hx0,
        Real.log_sqrt hx0.le, div_eq_iff hlx.ne']
      ring
    change Real.sqrt X ≤ X^(1/2+d) ∧ X^(1/2+d) ≤ 4*X ∧ X^(1/2+d)/4 ≤ (2:ℝ)^h ∧
      (2:ℝ)^h ≤ X ∧ T ≤ (s:ℝ)*Sphere.om X (X^(1/2+d))
    refine ⟨h1, by linarith, by linarith, by linarith, scale_om hs hl ?_ ?_⟩
    · rw [he]
      unfold d
      rw [mul_div_cancel₀ _ hs'.ne']
    · rw [he]
      linarith

private theorem sum_range_lt (h : ℕ) : (∑ j ∈ range h, (2:ℕ)^j) < 2^h := by
  induction h with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

theorem valid (h k : ℕ) (A : Finset ℕ) (ha : A ∈ layer h k) :
    Valid 4 ((2:ℝ)^(h+1)) (target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A) := by
  have hsub := (mem_powersetCard.mp ha).1
  have hn : A ⊆ range (h+1) := fun _ hj =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hsub hj)).2)
  have hu : (∑ j ∈ A, (2:ℝ)^j) ≤ 2^(h+1) := by
    exact_mod_cast ((sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => Nat.zero_le _)).trans
      (sum_range_lt (h+1)).le)
  unfold Valid target
  simp only [one_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_sum]
  refine ⟨le_add_of_nonneg_right (by positivity), by linarith [show (0:ℝ) ≤ 2^(h+1) by positivity], ?_⟩
  refine (even_two.pow_of_ne_zero (Nat.succ_ne_zero _)).add (Finset.even_sum _ ?_)
  intro j hj
  exact even_two.pow_of_ne_zero (by have := (mem_Icc.mp (hsub hj)).1; omega)

theorem inj (h k : ℕ) :
    Set.InjOn (fun A : Finset ℕ => 2 ^ (h+1) + ∑ j ∈ A, (2:ℕ)^j) (layer h k) := by
  intro A _ B _ he
  simpa using congrArg (fun n : ℕ => n.bitIndices.toFinset) (Nat.add_left_cancel he)

end Wt

namespace Wt
open Sphere Finset Filter
open scoped Topology

def PP (L : ℕ) := (range (L+1)).filter (fun p => p.Prime ∧ 3 < p)

noncomputable def EU (m p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 3 < p then
    1 - 1/(p:ℝ) + (1/(p:ℝ))*(1+1/((p:ℝ)-2))^m
  else 1

noncomputable def B (m : ℕ) := (2*C2)^m * ∏' p, EU m p

private theorem pow_cost {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (m : ℕ) :
    (1+x)^m - 1 ≤ (2:ℝ)^m*x := by
  induction m with
  | zero => simpa using hx
  | succ m hm =>
    rw [pow_succ,pow_succ]
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x) (by linarith : 1+x ≤ 2) m
    linarith only [hm,mul_le_mul_of_nonneg_right he hx]

private theorem eu_cost (m p : ℕ) :
    0 ≤ EU m p - 1 ∧ EU m p - 1 ≤ ((2:ℝ)^m*2) * (1/(p:ℝ)^2) := by
  by_cases hp : Nat.Prime p ∧ 3 < p
  · have h4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from hp.2)
    have h0 : 0 < (p:ℝ) := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    have hq : 0 ≤ 1/((p:ℝ)-2) := by positivity
    have hr : 1/((p:ℝ)-2) ≤ 1 := (div_le_one h2).mpr (by linarith)
    rw [EU,ite_eq_left hp,show 1-1/(p:ℝ)+1/p*(1+1/((p:ℝ)-2))^m-1 =
      1/p*((1+1/((p:ℝ)-2))^m-1) by ring]
    refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by linarith))),?_⟩
    have hw : 1/(p:ℝ)*(1/((p:ℝ)-2)) ≤ 2*(1/(p:ℝ)^2) := by
      field_simp
      linarith
    refine (mul_le_mul_of_nonneg_left (pow_cost hq hr m) (by positivity : 0 ≤ 1/(p:ℝ))).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ 2^m by positivity)]
  · rw [EU,ite_eq_right hp,sub_self]
    exact ⟨le_rfl,by positivity⟩

private theorem eu_prod (m : ℕ) : HasProd (EU m) (∏' p, EU m p) := by
  have hs : Summable (fun p => EU m p - 1) :=
    Summable.of_nonneg_of_le (fun p => (eu_cost m p).1) (fun p => (eu_cost m p).2)
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left ((2:ℝ)^m*2))
  have hp : Multipliable (EU m) := by
    simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable hs
  exact hp.hasProd

theorem euler_limit (m : ℕ) :
    Tendsto (fun L => (2*C2)^m * ∏ p ∈ PP L,
      (1 - 1/(p:ℝ) + (1/(p:ℝ))*(1+1/((p:ℝ)-2))^m)) atTop (𝓝 (B m)) := by
  have he := ((eu_prod m).tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)).const_mul ((2*C2)^m)
  refine he.congr fun L => ?_
  rw [PP,prod_filter]
  rfl

private theorem twin_prod : HasProd twin C2 := by
  rw [C2_eq_exp_tsum]
  exact hasProd_twin

theorem euler_one : ((1-(1:ℝ)/3)+2^1*(1/3))*B 1 = 2 := by
  have he : HasProd (fun _ : ℕ => (1:ℝ)) (C2 * (∏' p, EU 1 p) * (4/3)) := by
    refine ((twin_prod.mul (eu_prod 1)).mul (hasProd_ite_eq 3 (4/3:ℝ))).congr_fun ?_
    intro p
    by_cases h3 : p = 3
    · norm_num [h3,EU,twin,Nat.prime_three]
    by_cases hp : Nat.Prime p ∧ 3 < p
    · have hp' : Nat.Prime p ∧ 2 < p := ⟨hp.1, by omega⟩
      have h0 : (3:ℝ) < p := by exact_mod_cast hp.2
      have hn : (p:ℝ) ≠ 0 := by linarith
      have h1 : (p:ℝ)-1 ≠ 0 := by linarith
      have h2 : (p:ℝ)-2 ≠ 0 := by linarith
      simp only [EU,twin,ite_eq_left hp,ite_eq_left hp',ite_eq_right h3,mul_one,pow_one]
      field_simp
      ring
    have hp' : ¬ (Nat.Prime p ∧ 2 < p) := fun h => hp ⟨h.1,by omega⟩
    simp [EU,twin,hp,hp',h3]
  have h := he.unique hasProd_one
  unfold B
  linarith only [h]

theorem euler_two : ((1-(1:ℝ)/3)+2^2*(1/3))*B 2 =
    4 * ∏' p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 + 1/((p:ℝ)-1)^3 else 1) := by
  have he : HasProd
      (fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 + 1/((p:ℝ)-1)^3 else 1)
      (C2 * C2 * (∏' p, EU 2 p) * 2) := by
    refine (((twin_prod.mul twin_prod).mul (eu_prod 2)).mul (hasProd_ite_eq 3 (2:ℝ))).congr_fun ?_
    intro p
    by_cases h3 : p = 3
    · norm_num [h3,EU,twin,Nat.prime_three]
    by_cases hp : Nat.Prime p ∧ 3 < p
    · have hp' : Nat.Prime p ∧ 2 < p := ⟨hp.1, by omega⟩
      have h0 : (3:ℝ) < p := by exact_mod_cast hp.2
      have hn : (p:ℝ) ≠ 0 := by linarith
      have h1 : (p:ℝ)-1 ≠ 0 := by linarith
      have h2 : (p:ℝ)-2 ≠ 0 := by linarith
      simp only [EU,twin,ite_eq_left hp,ite_eq_left hp',ite_eq_right h3,mul_one]
      field_simp
      ring
    have hp' : ¬ (Nat.Prime p ∧ 2 < p) := fun h => hp ⟨h.1,by omega⟩
    simp [EU,twin,hp,hp',h3]
  rw [he.tprod_eq,B]
  ring

end Wt

namespace Wt
open Sphere Finset Real

-- The argument of Conjectures.Goldbach.BwSphereMeanSquare.Moment,
-- with the positive integer exponent left as a parameter in SpShift.moments.
private lemma wtMomentSmall (a : ℕ) (ha : 1 ≤ a) (b : ℕ) (hb : 2 ≤ b) (C : ℝ) (hc : (b:ℝ)^2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X H : ℝ, Scale b C X H → ∀ h k : ℕ,
      H/C ≤ (b:ℝ)^h → (b:ℝ)^h ≤ X → 1 ≤ k → 2*k ≤ h →
      ∀ m : ℤ, ∀ u : ℕ → ℤ, digits b h u → (∀ A ∈ layer h k, Valid C X (target b m u A)) →
      ∑ A ∈ layer h k, D (target b m u A).natAbs ^ a ≤ ((layer h k).card:ℝ)*K := by
  have hb' : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hcl : 1 ≤ C := by nlinarith
  have hbl := log_pos (show 1 < (b:ℝ) by linarith)
  obtain ⟨K,hK,hm⟩ := SpShift.moments.1 b hb (1/2) a C (1/(4*log b))
    (by norm_num) (by norm_num) (by exact_mod_cast (show 0 < a from ha)) hcl (by positivity)
  refine ⟨K,hK,?_⟩
  intro X H v h k hl hu hk hh m u hd hv
  cases k with
  | zero => omega
  | succ k =>
    refine draw_le (spots h) k (fun A => D (target b m u A).natAbs ^ a) K ?_
    intro A ha
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ha
    let T := spots h \ A
    let z := target b m u A
    have ht : T.card = h-k := by rw [show T = spots h \ A by rfl,card_sdiff_of_subset hs,he,spots_card]
    have ht0 : 0 < (T.card:ℝ) := by exact_mod_cast (show 0 < T.card by omega)
    have hh' : 1/2*(h:ℝ) ≤ T.card := by
      have hq : (h:ℝ) ≤ 2*T.card := by exact_mod_cast (show h ≤ 2*T.card by omega)
      linarith
    have heq (j) (hj : j ∈ T) : target b m u (insert j A) = z + u j * (b:ℤ)^j := by
      unfold z target
      rw [sum_insert (mem_sdiff.mp hj).2]
      ring
    have hjv (j) (hj : j ∈ T) : Valid C X (z + u j * (b:ℤ)^j) := by
      obtain ⟨hj1,hj2⟩ := mem_sdiff.mp hj
      rw [← heq j hj]
      exact hv _ (mem_powersetCard.mpr ⟨insert_subset hj1 hs,by rw [card_insert_of_notMem hj2,he]⟩)
    obtain ⟨hlo,hhi,_⟩ := v.bound hl hu
    have hv0 : 1/(4*log b)*log X ≤ h := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hv1 : (h:ℝ) ≤ C*log X := hhi.trans (mul_le_mul_of_nonneg_right v.c4 v.lp.le)
    have hhx := hm h X T z u (by omega) (by linarith [v.hx]) hv0 hv1 sdiff_subset hh'
      (fun j hj => hd j (mem_sdiff.mp hj).1) (by
        intro j hj
        have ht' := hjv j hj
        have : |((z + u j * (b:ℤ)^j : ℤ):ℝ)| ≤ C*X :=
          (abs_of_pos (v.xp.trans_le ht'.1)).le.trans ht'.2.1
        push_cast at this
        exact this)
    apply le_trans _ ((inv_mul_le_iff₀ ht0).mp hhx)
    apply le_of_eq
    refine sum_congr rfl fun j hj => ?_
    have hn := (hjv j hj).pos v.xp
    dsimp only
    rw [heq j hj,ite_eq_right hn.ne',Real.rpow_natCast]
    rfl

private theorem wtMomentAny (a : ℕ) (ha : 1 ≤ a) (b : ℕ) (hb : 2 ≤ b) (C : ℝ) (hc : (b:ℝ)^2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X H : ℝ, Scale b C X H → ∀ h k : ℕ,
      H/C ≤ (b:ℝ)^h → (b:ℝ)^h ≤ X → 1 ≤ radius h k →
      ∀ m : ℤ, ∀ u : ℕ → ℤ, digits b h u → (∀ A ∈ layer h k, Valid C X (target b m u A)) →
      ∑ A ∈ layer h k, D (target b m u A).natAbs ^ a ≤ ((layer h k).card:ℝ)*K := by
  obtain ⟨K,hK,h⟩ := wtMomentSmall a ha b hb C hc
  refine ⟨K,hK,?_⟩
  intro X H v n k hl hu hk m u hd hv
  unfold radius at hk
  by_cases hh : 2*k ≤ n
  · exact h X H v n k hl hu (by omega) hh m u hd hv
  let T := spots n
  let m' := target b m u T
  let u' := fun j => -u j
  have hn : k ≤ T.card := by rw [spots_card]; omega
  have heq (A : F) (ha : A ⊆ T) : target b m' u' A = target b m u (T \ A) := by
    unfold m' u' target
    rw [sum_sdiff_eq_sub ha]
    simp only [neg_mul,sum_neg_distrib]
    ring
  have hv' (A) (ha : A ∈ layer n (n-k)) : Valid C X (target b m' u' A) := by
    rw [heq _ (mem_powersetCard.mp ha).1]
    exact hv _ (by simpa only [spots_card,Nat.sub_sub_self (show k ≤ n by omega)] using comp_mem ha)
  have he := h X H v n (n-k) hl hu (by omega) (by omega) m' u'
    (by intro j hj; simpa [u'] using hd j hj) hv'
  have he' := sum_compl T k hn (fun A => D (target b m' u' A).natAbs ^ a)
  rw [show T.card = n from spots_card n] at he'
  rw [← he'] at he
  rw [layer_card,Nat.choose_symm (show k ≤ n by omega)] at he
  rw [layer_card]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro A ha
  rw [heq _ sdiff_subset,Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp ha).1]
theorem moment (a : ℕ) (ha : 1 ≤ a) (C : ℝ) (hc : 4 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ X H : ℝ, Scale 2 C X H → ∀ h k : ℕ,
      H/C ≤ (2:ℝ)^h → (2:ℝ)^h ≤ X → 1 ≤ radius h k →
      ∀ m : ℤ, ∀ u : ℕ → ℤ, digits 2 h u → (∀ A ∈ layer h k, Valid C X (target 2 m u A)) →
      ∑ A ∈ layer h k, D (target 2 m u A).natAbs ^ a ≤ ((layer h k).card:ℝ)*K := by
  simpa using wtMomentAny a ha 2 (by norm_num) C (by norm_num; exact hc)

end Wt

namespace Wt
open Sphere Finset

noncomputable def DC (m : ℕ) (P : Finset ℕ) (z : ℤ) :=
  (if (3:ℤ) ∣ z then (2:ℝ)^m else 1) * ∏ p ∈ P,
    (1 + (if (p:ℤ) ∣ z then (1+1/((p:ℝ)-2))^m-1 else 0))

noncomputable def MC (m : ℕ) (P : Finset ℕ) :=
  ∏ p ∈ P, (1 - 1/(p:ℝ) + (1/(p:ℝ))*(1+1/((p:ℝ)-2))^m)

noncomputable def tau (h k : ℕ) (z : ℤ) (u : ℕ → ℤ) :=
  (((layer h k).filter (fun A => (3:ℤ) ∣ target 2 z u A)).card:ℝ) / (Nat.choose h k:ℝ)

private noncomputable def w3 (m : ℕ) (x : ℤ) := if (3:ℤ) ∣ x then (2:ℝ)^m else 1

private noncomputable def joint (d : ℕ) (w x : ℤ) :=
  (if (d:ℤ) ∣ x ∧ (3:ℤ) ∣ x - w then (1:ℝ) else 0) -
    (if (3:ℤ) ∣ x - w then (1:ℝ) else 0) / d

private theorem joint_split (d m : ℕ) (x : ℤ) :
    (if (d:ℤ) ∣ x then w3 m x else 0) =
      w3 m x / d + (2:ℝ)^m * joint d 0 x + joint d 1 x + joint d 2 x := by
  have h : (3:ℤ) ∣ x ∨ (3:ℤ) ∣ x-1 ∨ (3:ℤ) ∣ x-2 := by omega
  rcases h with h|h|h
  · have h1 : ¬ (3:ℤ) ∣ x-1 := by omega
    have h2 : ¬ (3:ℤ) ∣ x-2 := by omega
    by_cases hd : (d:ℤ) ∣ x <;> simp [w3,joint,h,h1,h2,hd] <;> ring
  · have h0 : ¬ (3:ℤ) ∣ x := by omega
    have h2 : ¬ (3:ℤ) ∣ x-2 := by omega
    by_cases hd : (d:ℤ) ∣ x <;> simp [w3,joint,h,h0,h2,hd]
  · have h0 : ¬ (3:ℤ) ∣ x := by omega
    have h1 : ¬ (3:ℤ) ∣ x-1 := by omega
    by_cases hd : (d:ℤ) ∣ x <;> simp [w3,joint,h,h0,h1,hd]

private theorem w3_avg (m h k : ℕ) (z : ℤ) (u : ℕ → ℤ) (hk : k ≤ h) :
    (Nat.choose h k:ℝ)⁻¹ * (∑ A ∈ layer h k, w3 m (target 2 z u A)) =
      (1-tau h k z u) + 2^m*tau h k z u := by
  have hw (x : ℤ) : w3 m x = 1 + (if (3:ℤ) ∣ x then (2:ℝ)^m-1 else 0) := by
    unfold w3
    split <;> ring
  simp_rw [hw]
  rw [sum_add_distrib,sum_const,←sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul,layer_card,tau]
  have hh : (0:ℝ) < Nat.choose h k := by exact_mod_cast Nat.choose_pos hk
  field_simp
  ring

private theorem weighted_dvd (hb : Lin.Bin) (m d : ℕ) (hd : 1 ≤ d) (h6 : Nat.Coprime d 6)
    {δ : ℝ} (he : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), k ≤ h → 1 ≤ min k (h-k) →
      (∀ j ∈ Icc 1 h, u j = 1 ∨ u j = -1) → T ≤ (min k (h-k):ℝ) →
      let r := tau h k z u
      |(Nat.choose h k:ℝ)⁻¹ *
        (∑ A ∈ layer h k, if (d:ℤ) ∣ target 2 z u A then w3 m (target 2 z u A) else 0)
        - ((1-r)+2^m*r)/d| ≤ δ := by
  obtain ⟨C,c,hC,hc,H⟩ := hb.2 d hd h6
  let ε := δ / ((2:ℝ)^m + 2)
  have hε : 0 < ε := by unfold ε; positivity
  let T := -Real.log (ε/C)/c
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro h k z u hk hs hu hT r
  have hr : C*Real.exp (-c*(min k (h-k):ℝ)) ≤ ε := by
    rw [mul_comm,←le_div_iff₀ hC,←Real.le_log_iff_exp_le (by positivity)]
    have hp := (div_le_iff₀ hc).mp ((le_max_right _ T).trans hT)
    linarith only [hp]
  let M := target 2 z u
  let D := (Nat.choose h k:ℝ)
  let E (w : ℤ) := D⁻¹ * ∑ A ∈ layer h k, joint d w (M A)
  have hE (w : ℤ) : |E w| ≤ ε := by
    have hi := (H h k z u 0 w hk hs hu).trans hr
    simp only [sub_zero] at hi
    unfold E joint
    rw [sum_sub_distrib,←sum_div,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,
      nsmul_eq_mul,mul_one,mul_one]
    rw [mul_sub,←div_eq_inv_mul,←div_eq_inv_mul,div_right_comm]
    exact hi
  have hw : D⁻¹ * (∑ A ∈ layer h k, w3 m (M A)) = (1-r)+2^m*r := w3_avg m h k z u hk
  have heq : D⁻¹ * (∑ A ∈ layer h k, if (d:ℤ) ∣ M A then w3 m (M A) else 0)
      - ((1-r)+2^m*r)/d = 2^m*E 0 + E 1 + E 2 := by
    simp_rw [joint_split d m]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←sum_div,←mul_sum,←hw]
    unfold E
    ring
  change |D⁻¹ * (∑ A ∈ layer h k, if (d:ℤ) ∣ M A then w3 m (M A) else 0)
      - ((1-r)+2^m*r)/d| ≤ δ
  rw [heq]
  calc
    _ ≤ |(2:ℝ)^m * E 0 + E 1| + |E 2| := abs_add_le _ _
    _ ≤ (|(2:ℝ)^m * E 0| + |E 1|) + |E 2| := add_le_add_left (abs_add_le _ _) _
    _ ≤ ((2:ℝ)^m * ε + ε) + ε := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hE 0) (by positivity)) (hE 1)) (hE 2)
    _ = ((2:ℝ)^m + 2)*ε := by ring
    _ = δ := mul_div_cancel₀ _ (by positivity)

private def wmod (Q : Finset ℕ) := ∏ p ∈ Q, p
private noncomputable def coeff (m : ℕ) (Q : Finset ℕ) :=
  ∏ p ∈ Q, ((1+1/((p:ℝ)-2))^m-1)

private theorem wmod_dvd (Q : Finset ℕ) (hq : ∀ p ∈ Q, Nat.Prime p) (z : ℤ) :
    (∀ p ∈ Q, (p:ℤ) ∣ z) ↔ (wmod Q:ℤ) ∣ z := by
  rw [wmod,Nat.cast_prod]
  constructor
  · intro h
    refine prod_dvd_of_coprime ?_ h
    intro p hp q hq' hne
    exact ((Nat.coprime_primes (hq p hp) (hq q hq')).mpr hne).isCoprime
  · exact fun h p hp => (dvd_prod_of_mem (fun r : ℕ => (r:ℤ)) hp).trans h

private theorem DC_expand (m : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (z : ℤ) :
    DC m P z = ∑ Q ∈ P.powerset, coeff m Q * (if (wmod Q:ℤ) ∣ z then w3 m z else 0) := by
  rw [DC,prod_one_add,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  simp only [prod_ite_zero,wmod_dvd Q (fun p h => hp p (mem_powerset.mp hQ h)) z,coeff,w3]
  split_ifs <;> ring

private theorem MC_expand (m : ℕ) (P : Finset ℕ) :
    MC m P = ∑ Q ∈ P.powerset, coeff m Q * (1/(wmod Q:ℝ)) := by
  have hi (p : ℕ) : 1-1/(p:ℝ)+1/(p:ℝ)*(1+1/((p:ℝ)-2))^m =
      1 + (1/(p:ℝ))*((1+1/((p:ℝ)-2))^m-1) := by ring
  unfold MC
  simp_rw [hi]
  rw [prod_one_add]
  refine sum_congr rfl fun Q _ => ?_
  rw [prod_mul_distrib,prod_div_distrib,prod_const_one,wmod,Nat.cast_prod,mul_comm]
  rfl

theorem finite (hb : Lin.Bin) (m : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p) {δ : ℝ} (he : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), k ≤ h → 1 ≤ min k (h-k) →
      (∀ j ∈ Icc 1 h, u j = 1 ∨ u j = -1) → T ≤ (min k (h-k):ℝ) →
      let r := tau h k z u
      |(Nat.choose h k:ℝ)⁻¹ * (∑ A ∈ layer h k, DC m P (target 2 z u A)) -
        ((1-r)+2^m*r)*MC m P| ≤ δ := by
  have hpos : (0:ℝ) < P.powerset.card := by rw [card_powerset]; positivity
  let ε := δ / (P.powerset.card:ℝ)
  have hε : 0 < ε := div_pos he hpos
  have ht (Q : Finset ℕ) (hQ : Q ∈ P.powerset) :
      ∃ t : ℝ, 0 < t ∧ ∀ (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), k ≤ h → 1 ≤ min k (h-k) →
        (∀ j ∈ Icc 1 h, u j = 1 ∨ u j = -1) → t ≤ (min k (h-k):ℝ) →
        let r := tau h k z u
        |(Nat.choose h k:ℝ)⁻¹ *
          (∑ A ∈ layer h k, if (wmod Q:ℤ) ∣ target 2 z u A then w3 m (target 2 z u A) else 0)
          - ((1-r)+2^m*r)/(wmod Q:ℝ)| ≤ ε / (1+|coeff m Q|) := by
    have hsub := mem_powerset.mp hQ
    have h6 : Nat.Coprime (wmod Q) 6 := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p h
      obtain ⟨hpp,hgt⟩ := hp p (hsub h)
      change Nat.Coprime p (2*3)
      rw [Nat.coprime_mul_iff_right,Nat.coprime_primes hpp Nat.prime_two,
        Nat.coprime_primes hpp Nat.prime_three]
      omega
    have hd0 : 0 < wmod Q := prod_pos fun p h => (hp p (hsub h)).1.pos
    exact weighted_dvd hb m _ hd0 h6 (by positivity)
  choose! t ht0 ht' using ht
  let T := 1 + ∑ Q ∈ P.powerset, t Q
  have hs : 0 ≤ ∑ Q ∈ P.powerset, t Q := sum_nonneg fun Q hQ => (ht0 Q hQ).le
  refine ⟨T,by unfold T; positivity,?_⟩
  intro h k z u hk hr hu hT r
  simp_rw [DC_expand m P (fun p h => (hp p h).1)]
  rw [sum_comm,mul_sum,MC_expand,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _Q ∈ P.powerset, ε := by
      apply sum_le_sum
      intro Q hQ
      have hle : t Q ≤ T :=
        (single_le_sum (fun i hi => (ht0 i hi).le) hQ).trans (le_add_of_nonneg_left zero_le_one)
      have hd := ht' Q hQ h k z u hk hr hu (hle.trans hT)
      rw [←mul_sum,mul_left_comm _ (coeff m Q),mul_left_comm _ (coeff m Q) (1/_),
        ←mul_sub,abs_mul,mul_one_div]
      refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
      exact (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
    _ = δ := by rw [sum_const,nsmul_eq_mul]; exact mul_div_cancel₀ _ hpos.ne'

end Wt

namespace Wt
open Sphere Finset

def PL (L : ℕ) := (range (L+1)).filter (fun p => p.Prime ∧ 3 < p)
noncomputable def cutS (L : ℕ) (z : ℤ) := 2*C2*DC 1 (PL L) z

theorem cut_pow (m L : ℕ) (z : ℤ) :
    (cutS L z)^m = (2*C2)^m * DC m (PL L) z := by
  rw [cutS,mul_pow]
  congr 1
  rw [DC,DC,mul_pow,←prod_pow]
  apply congrArg₂ (· * ·)
  · split <;> simp
  · apply prod_congr rfl
    intro p _
    by_cases hd : (p:ℤ) ∣ z
    · simp only [ite_eq_left hd,pow_one,add_sub_cancel]
    · simp [hd]

private noncomputable def rawFactor (p : ℕ) := ((p:ℝ)-1)/((p:ℝ)-2)
private noncomputable def backFactor (p : ℕ) := ((p:ℝ)-2)/((p:ℝ)-1)

private theorem dc_one_eq {L : ℕ} (hl : 3 ≤ L) {z : ℤ} (hz : 0 < z) :
    DC 1 (PL L) z = ∏ p ∈ (z.natAbs.primeFactors.filter (fun p => 2 < p)).filter
      (fun p => ¬ L < p), rawFactor p := by
  have hf : insert 3 (PL L) = (range (L+1)).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp only [PL,mem_insert,mem_filter,mem_range]
    constructor
    · rintro (rfl | ⟨hp,hq,hr⟩)
      · exact ⟨by omega, Nat.prime_three, by decide⟩
      · exact ⟨hp,hq,by omega⟩
    · rintro ⟨hp,hq,hr⟩
      by_cases he : p=3
      · exact Or.inl he
      · exact Or.inr ⟨hp,hq,by omega⟩
  have hset : (insert 3 (PL L)).filter (fun p : ℕ => (p:ℤ) ∣ z) =
      (z.natAbs.primeFactors.filter (fun p => 2 < p)).filter (fun p => ¬ L < p) := by
    have hn : z.natAbs ≠ 0 := by omega
    ext p
    simp only [hf,mem_filter,mem_range,Int.natCast_dvd,Nat.mem_primeFactors_of_ne_zero hn,
      Nat.lt_succ_iff,not_lt]
    tauto
  have ht : 3 ∉ PL L := by simp [PL]
  rw [DC,← hset,prod_filter,prod_insert ht]
  apply congrArg₂ (· * ·)
  · by_cases hd : (3:ℤ) ∣ z <;> norm_num [rawFactor,hd]
  · refine prod_congr rfl fun p hp => ?_
    by_cases hd : (p:ℤ) ∣ z
    · have h3 : 3 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.2
      have hn : (p:ℝ)-2 ≠ 0 := by linarith
      rw [ite_eq_left hd,ite_eq_left hd,rawFactor,pow_one]
      field_simp
      ring
    · simp [hd]

private theorem backFactor_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p) :
    0 ≤ (∏ p ∈ S, backFactor p) ∧ (∏ p ∈ S, backFactor p) ≤ 1 ∧
      1 - (∏ p ∈ S, backFactor p) ≤ 3 * ∑ p ∈ S, 1/(p:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have h2 : 2 < (p:ℝ) := by exact_mod_cast hS p (mem_insert_self ..)
    have hp0 : 0 < (p:ℝ) := by linarith
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hl : 0 ≤ backFactor p := div_nonneg (by linarith) hp1.le
    have hu : backFactor p ≤ 1 := (div_le_one hp1).mpr (by linarith)
    have he : 1 - backFactor p ≤ 3 * (1/(p:ℝ)) := by
      unfold backFactor
      field_simp
      linarith
    obtain ⟨hs,ht,hb⟩ := ih (fun q hq => hS q (mem_insert_of_mem hq))
    rw [prod_insert hp,sum_insert hp]
    refine ⟨mul_nonneg hl hs,(mul_le_of_le_one_left hs hu).trans ht,?_⟩
    linarith only [he,hb,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht)]

theorem cut_est {L : ℕ} (hl : 3 ≤ L) {z : ℤ} (hz : 0 < z) :
    0 ≤ cutS L z ∧ cutS L z ≤ S z.natAbs ∧
      |S z.natAbs - cutS L z|^2 ≤ 3*(S z.natAbs)^2*remMass L z := by
  let F := z.natAbs.primeFactors.filter (fun p => 2 < p)
  let U := F.filter (L < ·)
  have hU (p : ℕ) (h : p ∈ U) : 2 < p := (mem_filter.mp (mem_filter.mp h).1).2
  have hcancel : (∏ p ∈ U, rawFactor p) * (∏ p ∈ U, backFactor p) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p h => ?_
    have h2 : 2 < (p:ℝ) := by exact_mod_cast hU p h
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hn : (p:ℝ)-2 ≠ 0 := by linarith
    unfold rawFactor backFactor
    field_simp
  have he : cutS L z = S z.natAbs * ∏ p ∈ U, backFactor p := by
    rw [cutS,dc_one_eq hl hz]
    change 2*C2*(∏ p ∈ F.filter (fun p => ¬ L < p), rawFactor p) =
      2*C2*(∏ p ∈ F, rawFactor p) * (∏ p ∈ U, backFactor p)
    rw [← prod_filter_not_mul_prod_filter F (L < ·) rawFactor,
      mul_assoc (2*C2),mul_assoc _ (∏ p ∈ U, rawFactor p),hcancel,mul_one]
  have hs := Sphere.S0 z.natAbs
  obtain ⟨h0,h1,h2⟩ := backFactor_prod U hU
  have hh : (1-(∏ p ∈ U, backFactor p))^2 ≤ 3 * remMass L z := by
    refine le_trans ?_ h2
    nlinarith only [h0,h1]
  rw [he]
  refine ⟨mul_nonneg hs h0, mul_le_of_le_one_right hs h1, ?_⟩
  rw [sq_abs,← mul_one_sub,mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hs 2)).trans_eq (by ring)

end Wt

namespace Wt
open Finset

private lemma price {x y A : ℝ} (ha : 1 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : x ≤ A) (hv : y ≤ A) (m : ℕ) :
    |x^m - y^m| ≤ ((m:ℝ)+1)*A^m*|x-y| := by
  have hA : 0 ≤ A := zero_le_one.trans ha
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,show x^m*x-y^m*y=(x^m-y^m)*x+y^m*(x-y) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg (pow_nonneg hy m)]
    have h := mul_le_mul ih hu hx (by positivity)
    have h' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy hv m) (abs_nonneg (x-y))
    refine (add_le_add h h').trans ?_
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_right ha
      (show 0 ≤ A^m*|x-y| by positivity)]

theorem pow_err {x s y A d r : ℝ} (ha : 2 ≤ A) (hd : 1 ≤ d)
    (hx : 0 ≤ x) (hu : x ≤ A*d) (hs : 0 ≤ s) (hs' : s ≤ 2*d)
    (hy : 0 ≤ y) (hv : y ≤ s) (hr : 0 ≤ r) (he : |s-y|^2 ≤ 3*s^2*r) (m : ℕ) :
    |x^m - y^m| ≤ (((m:ℝ)+1)*A^m) * d^(m+1) * (|x-s| + 2*Real.sqrt (3*r)) := by
  have hd' : 0 ≤ d := by linarith
  have ha' : 0 ≤ A := by linarith
  have hut : s ≤ A*d := hs'.trans (mul_le_mul_of_nonneg_right ha hd')
  have hsy : |s-y| ≤ 2*d*Real.sqrt (3*r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine he.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs' 2) hr]
  refine (price (one_le_mul_of_one_le_of_one_le (by linarith) hd) hx hy hu
    (hv.trans hut) m).trans ?_
  have hxy : |x-y| ≤ d*(|x-s|+2*Real.sqrt (3*r)) := by
    nlinarith only [abs_sub_le x s y,hsy,le_mul_of_one_le_left (abs_nonneg (x-s)) hd]
  refine (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ ((m:ℝ)+1)*(A*d)^m)).trans_eq ?_
  rw [mul_pow,pow_succ]
  ring

set_option maxHeartbeats 600000 in
theorem moment_err {α : Type} (S : Finset α) (f g d r z : α → ℝ) (m : ℕ)
    {A δ t K : ℝ} (ha : 2 ≤ A) (hd : 0 < δ) (hs : 0 < S.card)
    (hK : 0 < K) (_ht : 0 < t)
    (ht' : (((m:ℝ)+1)*A^m)^2 * K * (26*t) ≤ δ^2)
    (hv : ∀ a ∈ S, 1 ≤ d a ∧ 0 ≤ f a ∧ f a ≤ A*d a ∧ 0 ≤ z a ∧ z a ≤ 2*d a ∧
      0 ≤ g a ∧ g a ≤ z a ∧ 0 ≤ r a ∧ |z a-g a|^2 ≤ 3*(z a)^2*r a)
    (hD : ∑ a ∈ S, (d a)^(2*(m+1)) ≤ (S.card:ℝ)*K)
    (hr : ∑ a ∈ S, r a ≤ (S.card:ℝ)*t)
    (hg : ∑ a ∈ S, (f a-z a)^2 ≤ (S.card:ℝ)*t) :
    |(S.card:ℝ)⁻¹ * (∑ a ∈ S, (f a)^m) - (S.card:ℝ)⁻¹ * (∑ a ∈ S, (g a)^m)| ≤ δ := by
  let c := ((m:ℝ)+1)*A^m
  have hac : 0 ≤ A := by linarith
  have hc : 0 ≤ c := by unfold c; positivity
  let y (a : α) := |f a-z a|+2*Real.sqrt (3*r a)
  let u (a : α) := c * (d a)^(m+1)
  have h₁ : ∑ a ∈ S, (u a)^2 ≤ c^2 * ((S.card:ℝ)*K) := by
    simp only [u,mul_pow,←pow_mul,←mul_sum]
    rw [Nat.mul_comm (m+1)]
    exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
  have h₂ : ∑ a ∈ S, (y a)^2 ≤ (S.card:ℝ)*(26*t) := by
    refine le_trans (b:=∑ a ∈ S, (2*(f a-z a)^2+24*r a)) ?_ ?_
    · refine sum_le_sum fun a h => ?_
      have h0 := (hv a h).2.2.2.2.2.2.2.1
      unfold y
      nlinarith only [Real.sq_sqrt (show 0 ≤ 3*r a by positivity),sq_abs (f a-z a),
        sq_nonneg (|f a-z a|-2*Real.sqrt (3*r a))]
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    linarith only [hg,hr]
  have hp : 0 < (S.card:ℝ) := by positivity
  rw [← mul_sub, ← sum_sub_distrib,abs_mul,abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hx (a) (h : a ∈ S) : |(f a)^m-(g a)^m| ≤ u a*y a := by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := hv a h
    exact pow_err ha h1 h2 h3 h4 h5 h6 h7 h8 h9 m
  refine (sum_le_sum hx).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq S u y).trans ?_
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  change c^2*K*(26*t) ≤ δ^2 at ht'
  nlinarith only [mul_le_mul_of_nonneg_left ht' (sq_nonneg (S.card:ℝ))]
end Wt

namespace Wt
open Sphere Finset
noncomputable def Gc (H : ℝ) (n : ℕ) := (Lin.count H n:ℝ) / Lin.J H n
def General (B : ℕ → ℝ) : Prop :=
  ∀ C : ℝ, 4 ≤ C → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T Y : ℝ, 0 < T ∧ 16 ≤ Y ∧
    ∀ (X H : ℝ) (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), Y ≤ X → Real.sqrt X ≤ H → H ≤ C*X →
    H/C ≤ (2:ℝ)^h → (2:ℝ)^h ≤ X → k ≤ h → 1 ≤ min k (h-k) →
    (∀ j ∈ spots h, u j = 1 ∨ u j = -1) →
    (∀ A ∈ layer h k, Valid C X (target 2 z u A)) →
    T ≤ (min k (h-k):ℝ)*om X H →
    let r := tau h k z u
    |(Nat.choose h k:ℝ)⁻¹ * (∑ A ∈ layer h k, (Gc H (target 2 z u A).natAbs)^m) -
      ((1-r)+2^m*r)*B m| ≤ ε
def Exceptional : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T Y : ℝ, 0 < T ∧ 16 ≤ Y ∧
    ∀ (X H : ℝ) (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), Y ≤ X → Real.sqrt X ≤ H → H ≤ 4*X →
    H/4 ≤ (2:ℝ)^h → (2:ℝ)^h ≤ X → k ≤ h → 1 ≤ min k (h-k) →
    (∀ j ∈ spots h, u j = 1 ∨ u j = -1) →
    (∀ A ∈ layer h k, Valid 4 X (target 2 z u A)) →
    T ≤ (min k (h-k):ℝ)*om X H →
    (((layer h k).filter (fun A => ε*S (target 2 z u A).natAbs <
      |Gc H (target 2 z u A).natAbs-S (target 2 z u A).natAbs|)).card:ℝ) / (Nat.choose h k:ℝ) ≤ ε
def First : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ h k : ℕ, k ≤ h → s₀ ≤ min k (h - k) →
      let s : ℕ := min k (h - k)
      let X : ℝ := (2 : ℝ) ^ (h + 1)
      let A_hk : Finset ℕ := ((Finset.Icc 1 h).powersetCard k).image (fun A => 2 ^ (h + 1) + ∑ j ∈ A, 2 ^ j)
      ∀ H : ℝ, (H = 2 * X ∨ H = X ^ ((1 / 2 : ℝ) + (Real.log (2 + (s : ℝ))) ^ 2 / (s : ℝ))) →
        (((A_hk.filter (fun m => ε * S m < |Gc H m - S m|)).card : ℝ) / (A_hk.card : ℝ) ≤ ε) ∧
        (|((A_hk.card : ℝ)⁻¹) * ∑ m ∈ A_hk, Gc H m - 2| ≤ ε) ∧
        (|((A_hk.card : ℝ)⁻¹) * ∑ m ∈ A_hk, (Gc H m) ^ 2 -
          4 * ∏' l : ℕ, (if Nat.Prime l ∧ 2 < l then 1 + 1 / ((l : ℝ) - 1) ^ 3 else 1)| ≤ ε))
end Wt

namespace Wt
open Sphere Finset

theorem approxim (hsp : Lin.Sph) (hr : Lin.GRH) {C : ℝ} (hc : 4 ≤ C) {δ : ℝ} (hd : 0 < δ) :
    ∃ T Y : ℝ, 0 < T ∧ 16 ≤ Y ∧
    ∀ (X H : ℝ) (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), Y ≤ X → Real.sqrt X ≤ H → H ≤ C*X →
      H/C ≤ (2:ℝ)^h → (2:ℝ)^h ≤ X → k ≤ h → 1 ≤ min k (h-k) →
      (∀ j ∈ spots h, u j = 1 ∨ u j = -1) →
      (∀ A ∈ layer h k, Valid C X (target 2 z u A)) →
      T ≤ (min k (h-k):ℝ)*om X H →
      (∑ A ∈ layer h k, (Gc H (target 2 z u A).natAbs - S (target 2 z u A).natAbs)^2) ≤
        ((layer h k).card:ℝ)*δ := by
  obtain ⟨K,c,Y,hK,hc',hY,hm⟩ := hsp hr 2 (by norm_num) C (by norm_num; exact hc)
  refine ⟨max 1 (-Real.log (δ/K)/c),Y,zero_lt_one.trans_le (le_max_left _ _),hY,?_⟩
  intro X H h k z u hX hH hHX hlo hhi hk hr' hu hv hT
  have hsmall : K * Real.exp (-c * (min k (h-k):ℝ) * om X H) ≤ δ := by
    apply (le_div_iff₀' hK).mp
    rw [← Real.le_log_iff_exp_le (div_pos hd hK)]
    have hh := (div_le_iff₀ hc').mp ((le_max_right _ _).trans hT)
    linarith only [hh]
  have hdig : ∀ j ∈ spots h, 1 ≤ (u j).natAbs ∧ (u j).natAbs ≤ 2-1 := by
    intro j hj
    rcases hu j hj with h|h <;> norm_num [h]
  rw [layer_card]
  apply (inv_mul_le_iff₀ (by exact_mod_cast Nat.choose_pos hk : 0 < (h.choose k:ℝ))).mp
  exact (hm X H h k z u hX hH hHX (by simpa using hlo) (by simpa using hhi) hk hr' hdig hv).trans
    hsmall

theorem exceptional (hsp : Lin.Sph) (hr : Lin.GRH) : Exceptional := by
  intro ε he
  have hp : 0 < ε * (2*C2) := mul_pos he (mul_pos (by norm_num) C2_pos)
  obtain ⟨T,Y,ht,hy,hm⟩ := approxim hsp hr (C:=4) le_rfl (δ:=ε*(ε*(2*C2))^2) (by positivity)
  refine ⟨T,Y,ht,hy,?_⟩
  intro X H h k z u hX hH hHX hlo hhi hk hr' hu hv hT
  let d (A : Finset ℕ) := Gc H (target 2 z u A).natAbs - S (target 2 z u A).natAbs
  let Z := (layer h k).filter (fun A => ε*S (target 2 z u A).natAbs < |d A|)
  have hZ : (Z.card:ℝ)*(ε*(2*C2))^2 ≤ ∑ A ∈ layer h k, d A^2 := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show Z ⊆ layer h k from filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun A hA => ?_
    have hh : 2*C2 ≤ S (target 2 z u A).natAbs := by
      rw [S_eq_two_C2_singular]
      exact le_mul_of_one_le_right (mul_nonneg (by norm_num) C2_pos.le) (D1 _)
    have hn := (mul_le_mul_of_nonneg_left hh he.le).trans (mem_filter.mp hA).2.le
    exact (pow_le_pow_left₀ hp.le hn 2).trans_eq (sq_abs _)
  have hall := hZ.trans (hm X H h k z u hX hH hHX hlo hhi hk hr' hu hv hT)
  rw [layer_card] at hall
  apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hk : 0 < (h.choose k:ℝ))).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  exact hall.trans_eq (by ring)

theorem gc_eq {C X H : ℝ} (v : Scale 2 C X H) {z : ℤ} (g : Valid C X z) :
    Gc H z.natAbs = G z.natAbs H := by
  have hj (m : ℕ) : Lin.J H m = J m H := by
    have he : {t : ℝ | 2 ≤ t ∧ t ≤ (m:ℝ)-2 ∧ |2*t-(m:ℝ)| ≤ H} = domain m H :=
      Set.ext fun _ => mem_domain.symm
    unfold Lin.J
    rw [he]
    rfl
  unfold Gc G
  rw [hj]
  exact congrArg (fun x => x / J z.natAbs H) (count_eq v (g.good v.xp))

end Wt

namespace Wt
open Sphere Finset Filter

set_option maxHeartbeats 650000 in
theorem cut_mean (hb : Lin.Bin) (m : ℕ) {ε : ℝ} (he : 0 < ε) (P : ℕ) :
    ∃ L : ℕ, P ≤ L ∧ 3 ≤ L ∧ ∃ T : ℝ, 0 < T ∧
    ∀ (h k : ℕ) (z : ℤ) (u : ℕ → ℤ), k ≤ h → 1 ≤ min k (h-k) →
      (∀ j ∈ Icc 1 h, u j = 1 ∨ u j = -1) → T ≤ (min k (h-k):ℝ) →
      let r := tau h k z u
      |(Nat.choose h k:ℝ)⁻¹ * (∑ A ∈ layer h k, (cutS L (target 2 z u A))^m) -
        ((1-r)+2^m*r)*B m| ≤ ε := by
  let a := (2:ℝ)^m
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨L,hL,hEL⟩ := ((eventually_ge_atTop (max P 3)).and
    (Metric.tendsto_nhds.mp (euler_limit m) (ε/2/(1+a)) (by positivity))).exists
  rw [Real.dist_eq] at hEL
  change |(2*C2)^m * MC m (PL L) - B m| < ε/2/(1+a) at hEL
  have hp (p : ℕ) (h : p ∈ PL L) : p.Prime ∧ 3 < p := (mem_filter.mp h).2
  have hc : 0 < (2*C2)^m := pow_pos (mul_pos (by norm_num) C2_pos) _
  obtain ⟨T,hT,hh⟩ := finite hb m (PL L) hp (show 0 < ε/2/(2*C2)^m by positivity)
  refine ⟨L,(le_max_left _ _).trans hL,(le_max_right _ _).trans hL,T,hT,?_⟩
  intro h k z u hk hs hu ht r
  have h0 : 0 ≤ r := by unfold r tau; positivity
  have h1 : r ≤ 1 := by
    have hch : 0 < (Nat.choose h k:ℝ) := by exact_mod_cast Nat.choose_pos hk
    apply (div_le_one hch).mpr
    rw [← layer_card h k]
    exact Nat.cast_le.mpr (card_filter_le ..)
  let d := (1-r)+a*r
  have d0 : 0 ≤ d := add_nonneg (by linarith) (mul_nonneg ha.le h0)
  have d1 : d ≤ 1+a := by dsimp [d]; nlinarith
  let U := (Nat.choose h k:ℝ)⁻¹ * ∑ A ∈ layer h k, DC m (PL L) (target 2 z u A)
  have hu' : |U-d*MC m (PL L)| ≤ ε/2/(2*C2)^m := hh h k z u hk hs hu ht
  have he1 : |(2*C2)^m*U - d*((2*C2)^m*MC m (PL L))| ≤ ε/2 := by
    rw [mul_left_comm d,←mul_sub,abs_mul,abs_of_pos hc,mul_comm]
    exact (le_div_iff₀ hc).mp hu'
  have he2 : |d*((2*C2)^m*MC m (PL L))-d*B m| ≤ ε/2 := by
    rw [←mul_sub,abs_mul,abs_of_nonneg d0]
    exact (mul_le_mul_of_nonneg_right d1 (abs_nonneg _)).trans (by
      rw [mul_comm];exact (le_div_iff₀ (by positivity : 0 < 1+a)).mp hEL.le)
  simp only [cut_pow,← mul_sum]
  rw [mul_left_comm _ ((2*C2)^m)]
  change |(2*C2)^m*U - d*B m| ≤ ε
  exact (abs_sub_le _ _ _).trans ((add_le_add he1 he2).trans (by linarith))

end Wt

namespace Wt
open Finset Sphere
set_option maxHeartbeats 1000000 in
theorem general (hb : Lin.Bin) (hs : Lin.Sph) (hr : Lin.GRH) : General B := by
  intro C hc m ε he
  let δ := ε/2
  have hd : 0 < δ := by unfold δ; positivity
  let R := 300000*C
  have ha : 2 ≤ R := by unfold R; linarith
  have ha' : 0 < R := by linarith
  obtain ⟨K,hK,hM⟩ := Wt.moment (2*(m+1)) (by omega) C hc
  let t := δ^2 / ((((m:ℝ)+1)*R^m)^2 * K * 26)
  have ht : 0 < t := by unfold t; positivity
  have ht' : (((m:ℝ)+1)*R^m)^2 * K * (26*t) ≤ δ^2 := by
    apply le_of_eq
    unfold t
    field_simp
  obtain ⟨P,hP⟩ := rem_mean ht
  obtain ⟨L,hL,hl3,T,hT,hFin⟩ := cut_mean hb m hd P
  obtain ⟨Z,hZ,hpt⟩ := Sphere.point
  obtain ⟨T₀,Y,ht₀,_,hA⟩ := approxim hs hr hc ht
  refine ⟨max T₀ (2*T),max Y (max Z (C^4)),ht₀.trans_le (le_max_left _ _),
    (show (16:ℝ) ≤ Z from by linarith).trans
      ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro X H h k z u hx hH hHX hl hu hk hrad hdig hv hω r
  obtain ⟨hy,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hz,hc4⟩ := max_le_iff.mp hx'
  have v : Scale 2 C X H :=
    ⟨le_rfl,by norm_num; exact hc,hZ.trans hz,hc4,hH,hHX⟩
  have hd' : digits 2 h u := by
    intro i hi
    rcases hdig i hi with hi|hi <;> norm_num [hi]
  let s := (min k (h-k):ℝ)
  have hs' : 0 ≤ s := le_min (by positivity) (sub_nonneg.mpr (Nat.cast_le.mpr hk))
  have hst : T ≤ s := by
    have h1 : 2*T ≤ s*om X H := (le_max_right _ _).trans hω
    linarith only [h1,mul_le_mul_of_nonneg_left v.om_bounds.2 hs']
  have hf := hFin h k z u hk hrad hdig hst
  have hm := hM X H v h k hl hu hrad z u hd' hv
  have hm' := hA X H h k z u hy hH hHX hl hu hk hrad hdig hv ((le_max_left _ _).trans hω)
  have hp := hP L hL z u h k hd' hk hrad (fun A hA => cap v hl hu (hv A hA))
  let a (A) := target 2 z u A
  let f (A) := Gc H (a A).natAbs
  let g (A) := cutS L (a A)
  let d (A) := D (a A).natAbs
  let y (A) := S (a A).natAbs
  let w (A) := remMass L (a A)
  have hall (A) (hA : A ∈ layer h k) :
      1 ≤ d A ∧ 0 ≤ f A ∧ f A ≤ R*d A ∧ 0 ≤ y A ∧ y A ≤ 2*d A ∧
      0 ≤ g A ∧ g A ≤ y A ∧ 0 ≤ w A ∧ |y A-g A|^2 ≤ 3*(y A)^2*w A := by
    have hh : Valid C X (a A) := hv A hA
    have hc' := cut_est hl3 (hh.pos v.xp)
    have hgood := hh.good v.xp
    unfold f
    rw [gc_eq v hh]
    exact ⟨D1 _,G0 v hgood,hpt 2 C X H v hz _ hgood,S0 _,SD _,hc'.1,hc'.2.1,
      by unfold w remMass; positivity,hc'.2.2⟩
  have hcore := moment_err (layer h k) f g d w y m ha hd
    (by rw [layer_card];exact Nat.choose_pos hk) hK ht ht' hall hm
    (by rw [layer_card];exact hp) hm'
  rw [layer_card] at hcore
  refine (abs_sub_le _ ((Nat.choose h k:ℝ)⁻¹ * (∑ A ∈ layer h k, (g A)^m)) _).trans ?_
  exact (add_le_add hcore hf).trans (by unfold δ; linarith)
end Wt

namespace Wt

open Sphere Finset

theorem plus_tau (hb : Lin.Bin) (ho : Lin.Orth) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ h k : ℕ, k ≤ h → 1 ≤ min k (h-k) → T ≤ (min k (h-k):ℝ) →
      |3*tau h k ((2:ℤ)^(h+1)) (fun _ => 1)-1| ≤ δ := by
  obtain ⟨T,hT,ht⟩ := Lin.tau hb ho hd
  refine ⟨T,hT,?_⟩
  intro h k hk hs hsT
  have he : (layer h k).filter (fun A => (3:ℤ) ∣ target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A) =
      (layer h k).filter (fun A => (3:ℤ) ∣ Lin.shift (2*2^(h+1)) A) := by
    apply filter_congr
    intro A _
    have hsum : target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A + Lin.shift (2*2^(h+1)) A =
        3*(2:ℤ)^(h+1) := by
      simp only [target, Lin.shift, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, one_mul,
        neg_one_mul, sum_neg_distrib]
      ring
    omega
  rw [tau,he]
  exact ht (2*2^(h+1)) h k hk hs hsT

private def plusN (h : ℕ) (A : Finset ℕ) := 2 ^ (h+1) + ∑ j ∈ A, (2:ℕ)^j

private theorem plus_cast (h : ℕ) (A : Finset ℕ) :
    (target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A).natAbs = plusN h A := by
  have he : target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A = (plusN h A : ℤ) := by
    simp [target,plusN]
  rw [he, Int.natAbs_natCast]

private theorem plus_avg (h k : ℕ) (f : ℕ → ℝ) :
    (((layer h k).image (plusN h)).card : ℝ)⁻¹ * (∑ m ∈ (layer h k).image (plusN h), f m) =
      (Nat.choose h k:ℝ)⁻¹ * ∑ A ∈ layer h k, f (target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A).natAbs := by
  have hi : Set.InjOn (plusN h) (layer h k) := inj h k
  rw [card_image_of_injOn hi, sum_image hi, layer_card]
  simp_rw [plus_cast]

private theorem plus_bad (h k : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((((layer h k).image (plusN h)).filter f).card : ℝ) /
      (((layer h k).image (plusN h)).card : ℝ) =
    (((layer h k).filter (fun A => f (target 2 ((2:ℤ)^(h+1)) (fun _ => 1) A).natAbs)).card:ℝ) /
      (Nat.choose h k:ℝ) := by
  have hi : Set.InjOn (plusN h) (layer h k) := inj h k
  rw [card_image_of_injOn hi, layer_card, filter_image]
  have hi' : Set.InjOn (plusN h) ((layer h k).filter (fun x => f (plusN h x))) :=
    fun _ hx _ hy => hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [card_image_of_injOn hi']
  simp_rw [plus_cast]

private theorem plus_moment (hb : Lin.Bin) (ho : Lin.Orth) (hg : General B)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ h k : ℕ, k ≤ h → n ≤ min k (h-k) →
      let s := min k (h-k)
      let X := (2:ℝ)^(h+1)
      let D := (layer h k).image (plusN h)
      ∀ H : ℝ, (H = 2*X ∨ H = X ^ ((1/2:ℝ) + Real.log (2 + (s:ℝ))^2 / (s:ℝ))) →
      |(D.card:ℝ)⁻¹ * (∑ x ∈ D, (Gc H x)^m) - ((1-1/3)+2^m*(1/3))*B m| ≤ ε := by
  let q := (((2:ℝ)^m - 1) * B m) / 3
  let δ := (ε/2) / (|q| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Z,_,ht⟩ := plus_tau hb ho hd
  obtain ⟨n,hn⟩ := exists_nat_gt Z
  obtain ⟨T,Y,_,_,hmean⟩ := hg 4 le_rfl m (ε/2) (by positivity)
  obtain ⟨n',hn',hscale⟩ := uniform_scale T Y
  refine ⟨max n n', hn'.trans (le_max_right ..), ?_⟩
  intro h k hk hmin s X D H hH
  obtain ⟨hs,hs'⟩ := max_le_iff.mp hmin
  have h1 := hn'.trans hs'
  have ht' := ht h k hk h1 (by
    rw [← Nat.cast_sub hk, ← Nat.cast_min]
    exact hn.le.trans (Nat.cast_le.mpr hs))
  obtain ⟨hx,hH₁,hH₂,hH₃,hX,hT⟩ := hscale h k hk hs' H hH
  let r := tau h k ((2:ℤ)^(h+1)) (fun _ => 1)
  have hm := hmean X H h k ((2:ℤ)^(h+1)) (fun _ => 1) hx hH₁ hH₂ hH₃ hX hk h1
    (fun _ _ => Or.inl rfl) (valid h k) (by rw [← Nat.cast_sub hk, ← Nat.cast_min]; exact hT)
  have hr : |((1-r)+2^m*r)*B m - ((1-1/3)+2^m*(1/3))*B m| ≤ ε/2 := by
    rw [show ((1-r)+2^m*r)*B m - ((1-1/3)+2^m*(1/3))*B m = (3*r-1)*q by unfold q; ring,
      abs_mul]
    have hq : δ * (|q|+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans (by linarith only [hq,hd])
  let M := (D.card:ℝ)⁻¹ * ∑ x ∈ D, (Gc H x)^m
  have hM : |M - ((1-r)+2^m*r)*B m| ≤ ε/2 := by
    rw [show M = _ from plus_avg h k (fun x => (Gc H x)^m)]
    exact hm
  apply (abs_sub_le M (((1-r)+2^m*r)*B m) _).trans
  linarith only [hM, hr]

theorem first (hb : Lin.Bin) (ho : Lin.Orth) (hg : General B) (he : Exceptional) : First := by
  intro ε hε
  obtain ⟨T,Y,_,_,hexc⟩ := he ε hε
  obtain ⟨n, hn, hscale⟩ := uniform_scale T Y
  obtain ⟨n₁,_,hm₁⟩ := plus_moment hb ho hg 1 hε
  obtain ⟨n₂,_,hm₂⟩ := plus_moment hb ho hg 2 hε
  refine ⟨max n (max n₁ n₂), hn.trans (le_max_left ..), ?_⟩
  intro h k hk hmin s X D H hH
  obtain ⟨hs,hs'⟩ := max_le_iff.mp hmin
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hx,hH₁,hH₂,hH₃,hX,hT⟩ := hscale h k hk hs H hH
    refine (plus_bad h k (fun m => ε * S m < |Gc H m - S m|)).le.trans ?_
    exact hexc X H h k ((2:ℤ)^(h+1)) (fun _ => 1) hx hH₁ hH₂ hH₃ hX hk (hn.trans hs)
      (fun _ _ => Or.inl rfl) (valid h k) (by rw [← Nat.cast_sub hk, ← Nat.cast_min]; exact hT)
  · have hm := hm₁ h k hk hs₁ H hH
    rw [euler_one] at hm
    simp only [pow_one] at hm
    exact hm
  · have hm := hm₂ h k hk hs₂ H hH
    rw [euler_two] at hm
    exact hm

end Wt

namespace Wt
set_option maxHeartbeats 1000000 in
theorem all (hb : Lin.Bin) (ho : Lin.Orth) (hs : Lin.Sph) : Lin.Wgt := by
  unfold Lin.Wgt
  intro hr c s f j g
  have hg := general hb hs hr
  refine ⟨first hb ho hg (exceptional hs hr),?_⟩
  intro C hc m ε he
  obtain ⟨T,Y,hT,hY,h⟩ := hg C hc m ε he
  refine ⟨T,Y,hT,hY,?_⟩
  intro X H n k z u hy hh hu hlo hup hk hrad hd hv Δ ω ht S M r
  have h' := h X H n k z u hy hh hu hlo hup hk hrad hd hv ht
  rw [mul_assoc ((1-r)+2^m*r)]
  exact h'
end Wt


theorem Conjectures.Goldbach.BwWeightLayerGoldbach : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let C2 : ℝ := ∏' l : ℕ, if Nat.Prime l ∧ 2 < l then 1 - 1 / ((l : ℝ) - 1) ^ 2 else 1
    let sing : ℕ → ℝ := fun m =>
      2 * C2 * ∏ l ∈ m.primeFactors.filter (fun l => 2 < l), ((l : ℝ) - 1) / ((l : ℝ) - 2)
    let R_H : ℝ → ℕ → ℕ := fun H m =>
      ((Finset.Icc 2 m ×ˢ Finset.Icc 2 m).filter
        (fun pq => Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ pq.1 + pq.2 = m ∧
          |(pq.1 : ℝ) - (pq.2 : ℝ)| ≤ H)).card
    let J_H : ℝ → ℕ → ℝ := fun H m =>
      MeasureTheory.integral
        (MeasureTheory.volume.restrict {t : ℝ | 2 ≤ t ∧ t ≤ (m : ℝ) - 2 ∧ |2 * t - (m : ℝ)| ≤ H})
        (fun t => 1 / (Real.log t * Real.log ((m : ℝ) - t)))
    let G_H : ℝ → ℕ → ℝ := fun H m => (R_H H m : ℝ) / J_H H m
    (∀ ε : ℝ, 0 < ε → ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ h k : ℕ, k ≤ h → s₀ ≤ min k (h - k) →
      let s : ℕ := min k (h - k)
      let X : ℝ := (2 : ℝ) ^ (h + 1)
      let A_hk : Finset ℕ := ((Finset.Icc 1 h).powersetCard k).image (fun A => 2 ^ (h + 1) + ∑ j ∈ A, 2 ^ j)
      ∀ H : ℝ, (H = 2 * X ∨ H = X ^ ((1 / 2 : ℝ) + (Real.log (2 + (s : ℝ))) ^ 2 / (s : ℝ))) →
        (((A_hk.filter (fun m => ε * sing m < |G_H H m - sing m|)).card : ℝ) / (A_hk.card : ℝ) ≤ ε) ∧
        (|((A_hk.card : ℝ)⁻¹) * ∑ m ∈ A_hk, G_H H m - 2| ≤ ε) ∧
        (|((A_hk.card : ℝ)⁻¹) * ∑ m ∈ A_hk, (G_H H m) ^ 2 -
          4 * ∏' l : ℕ, (if Nat.Prime l ∧ 2 < l then 1 + 1 / ((l : ℝ) - 1) ^ 3 else 1)| ≤ ε)) ∧
    (∀ C : ℝ, 4 ≤ C → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T₀ X₀ : ℝ, 0 < T₀ ∧ 16 ≤ X₀ ∧
      ∀ (X H : ℝ) (h k : ℕ) (M₀ : ℤ) (u : ℕ → ℤ),
        X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
        H / C ≤ (2 : ℝ) ^ h → (2 : ℝ) ^ h ≤ X →
        k ≤ h → 1 ≤ min k (h - k) →
        (∀ j ∈ Finset.Icc 1 h, u j = 1 ∨ u j = -1) →
        (∀ A ∈ (Finset.Icc 1 h).powersetCard k,
          let M : ℤ := M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
          X ≤ (M : ℝ) ∧ (M : ℝ) ≤ C * X ∧ Even M) →
        let Δ : ℝ := Real.log (H / Real.sqrt X) / Real.log X
        let ω : ℝ := if Δ = 0 then 0 else Δ / Real.log (2 / Δ)
        T₀ ≤ (min k (h - k) : ℝ) * ω →
        let S : Finset (Finset ℕ) := (Finset.Icc 1 h).powersetCard k
        let M_of : Finset ℕ → ℤ := fun A => M₀ + ∑ j ∈ A, u j * (2 : ℤ) ^ j
        let τ : ℝ := ((S.filter (fun A => (3 : ℤ) ∣ M_of A)).card : ℝ) / (Nat.choose h k : ℝ)
        |((Nat.choose h k : ℝ)⁻¹) * ∑ A ∈ S, (G_H H (M_of A).natAbs) ^ m -
          ((1 - τ) + (2 : ℝ) ^ m * τ) * (2 * C2) ^ m *
            ∏' l : ℕ, (if Nat.Prime l ∧ 3 < l then 1 - 1 / (l : ℝ) + (1 / (l : ℝ)) * (1 + 1 / ((l : ℝ) - 2)) ^ m else 1)| ≤ ε)) := by
  exact Wt.all Conjectures.Goldbach.BwBinaryMod3Equidist BW.fiber_orth
    Conjectures.Goldbach.BwSphereMeanSquare
