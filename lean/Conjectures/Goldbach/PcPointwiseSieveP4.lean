import Mathlib
import Conjectures.Goldbach.PcPointwiseSieveP4.Bounds
import Conjectures.Goldbach.PcFixedShiftApDistribution

namespace Pc4
open Finset Filter Real

def APStmt : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    ∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ C_b c_b : ℝ, ∃ h₀ : ℕ, 0 < C_b ∧ 0 < c_b ∧ 2 ≤ h₀ ∧
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (u₀ : ℕ) (a : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          I_lo j₀ ≤ u₀ → u₀ ≤ I_hi j₀ → Nat.Coprime u₀ b →
          let box_u := Fintype.piFinset (fun j : Fin h =>
            if j = j₀ then {u₀} else Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let X : ℕ := b ^ h
          let D_u : ℕ := box_u.card
          ∑ d ∈ (Finset.Icc 1 (Nat.floor ((X : ℝ) ^ ((33 / 125 : ℝ))))).filter
              (fun d => Nat.Coprime d (a.natAbs * b)),
            |∑ x ∈ box_u.filter (fun x => (d : ℤ) ∣ ((val x : ℤ) - a)), P (val x) -
              ((b : ℝ) / (Nat.totient b : ℝ)) * ((D_u : ℝ) / (Nat.totient d : ℝ))| ≤
            C_b * (D_u : ℝ) * Real.exp (-c_b * Real.sqrt (Real.log (X : ℝ)))

def ToProve : Prop := by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    let S_sing : ℤ → ℝ := fun N =>
      if N = 0 then 0
      else ∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1)
    ∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ c_b C_b : ℝ, ∃ h₀ : ℕ, 0 < c_b ∧ 0 < C_b ∧ 2 ≤ h₀ ∧
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          (eps = -1 ∨ eps = 1) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
          let X : ℕ := b ^ h
          let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
          let m₀ : ℕ := (Finset.Icc (I_lo j₀) (I_hi j₀)).card
          let good_u := (Finset.Icc (I_lo j₀) (I_hi j₀)).filter
            (fun u => Nat.Coprime u b ∧ Int.gcd ((N + eps * (u : ℤ))) (b : ℤ) = 1)
          let ρ : ℝ := (good_u.card : ℝ) / (m₀ : ℝ)
          N ≠ 0 → Even N → 0 < ρ →
          let box := Fintype.piFinset (fun j : Fin h => Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let D : ℕ := box.card
          let L : ℝ := Real.log (X : ℝ)
          let p4_set := box.filter (fun x =>
            Nat.Prime (val x) ∧
            let yZ : ℤ := N + eps * (val x : ℤ)
            1 < yZ ∧ Squarefree yZ.natAbs ∧
            (∀ p ∈ yZ.natAbs.primeFactors, (X : ℝ) ^ ((33 / 625 : ℝ)) ≤ (p : ℝ)) ∧
            yZ.natAbs.factorization.sum (fun _ k => k) ≤ 4)
          let R_pair := (box.filter (fun x =>
            Nat.Prime (val x) ∧
            let yZ : ℤ := N + eps * (val x : ℤ)
            2 ≤ yZ ∧ Nat.Prime yZ.natAbs)).card
          let C_sf : ℝ := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) *
            ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ N then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1)
          let B_G2 : ℝ := ((D : ℝ)⁻¹) * ∑ x ∈ box,
            let yZ : ℤ := N + eps * (val x : ℤ)
            if 0 < yZ ∧ Nat.Coprime yZ.natAbs b ∧ Squarefree yZ.natAbs then P (val x) else 0
          (c_b * S_sing N * (D : ℝ) / L ^ 2 ≤ (p4_set.card : ℝ)) ∧
          ((R_pair : ℝ) ≤ C_b * S_sing N * (D : ℝ) / L ^ 2) ∧
          (|B_G2 - C_sf| ≤ C_b * Real.exp (-c_b * Real.sqrt L))

private theorem ap_sfC (N : ℤ) (b : ℕ) :
    sfC (N.natAbs*b) = ∏' p : ℕ,
      (if Nat.Prime p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ N then
        1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1) := by
  unfold sfC
  apply tprod_congr
  intro p
  by_cases hp : Nat.Prime p
  · have hd : p ∣ N.natAbs ↔ (p:ℤ) ∣ N := by
      rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs]
    simp only [hp,true_and,hp.dvd_mul,hd,not_or,and_comm]
  · simp [hp]

set_option maxHeartbeats 1000000 in
theorem solve (hAP : APStmt)
    (hm : ∀ (b : ℕ) (A c : ℝ), 100 ≤ b → 0 < A → 0 < c → MainResult b A c) :
    ToProve := by
  classical
  intro grh P S_sing b dstep K hbase
  have hb : 100 ≤ b := by omega
  obtain ⟨A,c,H,hA,hc,hH,hap⟩ := hAP grh b dstep K hbase
  have hcvt := ap_conv hbase hH hA hc hap
  obtain ⟨cb,Cb,hcb,hCb,hev⟩ := hm b A c hb hA hc
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hev
  refine ⟨cb,Cb,max H X₀,hcb,hCb,le_trans hH (le_max_left _ _),?_⟩
  intro h σ ℓ r eps hh hpos hs hr hl he j₀ dig lo hi T X N m₀ good ρ hn hne hρ box val D L F R Csf G
  have hh' : H ≤ h := (le_max_left _ _).trans hh
  have hx : X₀ ≤ X := calc
    X₀ ≤ h := (le_max_right _ _).trans hh
    _ ≤ 2^h := h.lt_two_pow_self.le
    _ ≤ b^h := Nat.pow_le_pow_left (by omega) h
  obtain ⟨hu,hρl,hρu,hD₁,hD₂,I,a,ha,herr,hsf,hp,hq⟩ :=
    hcvt h σ ℓ r eps hh' hpos hs hr hl he hn hne hρ
  have ht := hX₀ X hx N.natAbs D F.card R ρ
    (∑ x ∈ box, if 0 < N + eps * (val x:ℤ) ∧ (N + eps * (val x:ℤ)).natAbs.Coprime b ∧
      Squarefree (N + eps * (val x:ℤ)).natAbs then P (val x) else 0)
    (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)) hne.natAbs
    hu hρl hρu hD₁ hD₂ I a ha herr hsf hp hq
  have hsing : S_sing N = sing N.natAbs := by
    unfold S_sing
    rw [ite_eq_right hn]
    rfl
  rw [hsing]
  rw [ap_sfC] at ht
  exact ht

end Pc4

theorem Conjectures.Goldbach.PcPointwiseSieveP4 : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    let P : ℕ → ℝ := fun x => if Nat.Prime x then Real.log (x : ℝ) else 0
    let S_sing : ℤ → ℝ := fun N =>
      if N = 0 then 0
      else ∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1)
    ∀ (b dstep K : ℕ), (100 ≤ b ∧ dstep = 1 ∧ K = 1) ∨
      (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1) ∨
      (4001 ≤ b ∧ Odd b ∧ dstep = 2 ∧ 2 ≤ K ∧ K ≤ b / 50) →
      ∃ c_b C_b : ℝ, ∃ h₀ : ℕ, 0 < c_b ∧ 0 < C_b ∧ 2 ≤ h₀ ∧
        ∀ (h : ℕ) (σ : Fin h → ℤ) (ℓ r : Fin h → ℕ) (eps : ℤ),
          (hh : h₀ ≤ h) → (hpos : 0 < h) → (∀ j : Fin h, σ j = 1 ∨ σ j = -1) →
          (∀ j : Fin h, r j ≤ K) →
          (∀ j : Fin h, (dstep = 1 ∧ K = 1 → ℓ j ≤ 1) ∧
            (101 ≤ b ∧ Odd b ∧ dstep = 2 ∧ K = 1 → ℓ j = 0) ∧
            (4001 ≤ b ∧ dstep = 2 ∧ 2 ≤ K → ℓ j + K ≤ b / 50)) →
          (eps = -1 ∨ eps = 1) →
          let j₀ : Fin h := ⟨0, hpos⟩
          let a_dig : Fin h → ℤ := fun j => (b : ℤ) - 1 + σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ)
          let I_lo : Fin h → ℕ := fun j => Int.toNat (max 0 (a_dig j - (b : ℤ) + 1))
          let I_hi : Fin h → ℕ := fun j => Int.toNat (min ((b : ℤ) - 1) (a_dig j))
          let T : ℤ := ∑ j : Fin h, σ j * ((dstep * (ℓ j + r j) : ℕ) : ℤ) * (b : ℤ) ^ (j : ℕ)
          let X : ℕ := b ^ h
          let N : ℤ := if eps = -1 then (X : ℤ) - 1 + T else -T
          let m₀ : ℕ := (Finset.Icc (I_lo j₀) (I_hi j₀)).card
          let good_u := (Finset.Icc (I_lo j₀) (I_hi j₀)).filter
            (fun u => Nat.Coprime u b ∧ Int.gcd ((N + eps * (u : ℤ))) (b : ℤ) = 1)
          let ρ : ℝ := (good_u.card : ℝ) / (m₀ : ℝ)
          N ≠ 0 → Even N → 0 < ρ →
          let box := Fintype.piFinset (fun j : Fin h => Finset.Icc (I_lo j) (I_hi j))
          let val : (Fin h → ℕ) → ℕ := fun x => ∑ j : Fin h, x j * b ^ (j : ℕ)
          let D : ℕ := box.card
          let L : ℝ := Real.log (X : ℝ)
          let p4_set := box.filter (fun x =>
            Nat.Prime (val x) ∧
            let yZ : ℤ := N + eps * (val x : ℤ)
            1 < yZ ∧ Squarefree yZ.natAbs ∧
            (∀ p ∈ yZ.natAbs.primeFactors, (X : ℝ) ^ ((33 / 625 : ℝ)) ≤ (p : ℝ)) ∧
            yZ.natAbs.factorization.sum (fun _ k => k) ≤ 4)
          let R_pair := (box.filter (fun x =>
            Nat.Prime (val x) ∧
            let yZ : ℤ := N + eps * (val x : ℤ)
            2 ≤ yZ ∧ Nat.Prime yZ.natAbs)).card
          let C_sf : ℝ := ρ * ((b : ℝ) / (Nat.totient b : ℝ)) *
            ∏' p : ℕ, (if Nat.Prime p ∧ ¬ p ∣ b ∧ ¬ (p : ℤ) ∣ N then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1)
          let B_G2 : ℝ := ((D : ℝ)⁻¹) * ∑ x ∈ box,
            let yZ : ℤ := N + eps * (val x : ℤ)
            if 0 < yZ ∧ Nat.Coprime yZ.natAbs b ∧ Squarefree yZ.natAbs then P (val x) else 0
          (c_b * S_sing N * (D : ℝ) / L ^ 2 ≤ (p4_set.card : ℝ)) ∧
          ((R_pair : ℝ) ≤ C_b * S_sing N * (D : ℝ) / L ^ 2) ∧
          (|B_G2 - C_sf| ≤ C_b * Real.exp (-c_b * Real.sqrt L))) := by
  exact Pc4.solve Conjectures.Goldbach.PcFixedShiftApDistribution (Pc4.main_result Pc4.screen)
