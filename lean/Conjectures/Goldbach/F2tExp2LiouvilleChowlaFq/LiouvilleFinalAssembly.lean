import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleDegreeAssembly
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFrozenClosure
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFinalInputs
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFinalScale
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleActualEvenRow
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleActualRow

namespace LiouvilleFinalAssembly
open Polynomial Finset Filter LiouvilleTail LiouvilleSquare LiouvilleAffine LiouvilleCorrelation
open LiouvilleTupleBudget LiouvilleFinalInputs LiouvilleFrobeniusMatrix LiouvillePaddedDensity LiouvilleStrongSplits
open Char2Chowla.Part27a1 Char2Chowla.Part27b2C Char2Chowla.Part29b Char2Chowla.Part29c1 Char2Chowla.Part29d Char2Chowla.Part30a
open scoped Classical Topology

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

private theorem cutoff_data {L N m n : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L) (hN : L ≤ N)
    (P : Exp2LargeMParams K (pad h hL hN) m) (hq : qK K ≤ m) (hn : 2 ≤ n) (hnm : n ≤ 2*m+1) :
    2*L*Nat.clog (qK K) n + L + 1 ≤ min P.j₁ P.j₂ ∧
    (1:ℝ)/(qK K:ℝ)^(P.j₂+1) ≤ 1/(m:ℝ)^(2*(2*L+2)) := by
  have hm : 3 ≤ m := by have := P.hm49; omega
  have h1 : 7*L+1 ≤ vdcExpThreshold (2*N) 3 := by
    unfold vdcExpThreshold
    have : 3*(2*N)+1 < 2^(3*(2*N)+1) := Nat.lt_two_pow_self
    omega
  have h2 : 7*L+1 ≤ vdcExpThreshold (4*N) 4 := by
    unfold vdcExpThreshold
    have : 3*(4*N)+1 < 2^(3*(4*N)+1) := Nat.lt_two_pow_self
    omega
  have hq1 : 1 < qK K := two_le_qK (K:=K)
  refine ⟨le_min (LiouvilleLargeParams.cutoff_fits hq1 hm hq hn hnm h1 P.hqj1)
    (LiouvilleLargeParams.cutoff_fits hq1 hm hq hn hnm h2 P.hqj2),?_⟩
  have hj := P.hqj2
  rw [zpow_neg,zpow_neg,zpow_natCast,zpow_natCast] at hj
  rw [one_div,one_div]
  have hqr : (1:ℝ) ≤ qK K := by exact_mod_cast (by omega : 1 ≤ qK K)
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hqr (Nat.le_succ _))).trans (hj.trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hmr (by omega : 2*(2*L+2) ≤ vdcExpThreshold (4*N) 4))))

private def constR (L : ℕ) : ℝ := vdcPowConst (2*L) L L
private def constG (L : ℕ) : ℝ := vdcPowConst (4*L) L (2*L)
private theorem posR (L : ℕ) : 0 ≤ constR L := by unfold constR vdcPowConst vdcTailConst vdcWalshConst; positivity
private theorem posG (L : ℕ) : 0 ≤ constG L := by unfold constG vdcPowConst vdcTailConst vdcWalshConst; positivity

/-- Even large degrees with every input closed except the genuine two-column bound. -/
private theorem even {L N m : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hinj : Function.Injective h)
    (hN : L ≤ N) (p : Exp2LargeMParams K (pad h hL hN) m) (hq : qK K ≤ m)
    (hh : ∀ i, (h i).natDegree < (2*m)) (hg : GramBounds h hL)
    (hsplit : ∀ D : K[X], D.Monic → D.natDegree ≤ 2*L*Nat.clog (qK K) (2*m)+L+1 → GoodSplits h p D) :
    |weightedSum h (fun _ : Fin (2*m) → K => 1) lambda|/(qK K:ℝ)^(2*m) ≤
      (badDensityConstK_30 K N * Real.log (m:ℝ)/(m:ℝ))^2 + LiouvilleDegreeAssembly.cost (qK K) L (constR L) (constG L)/((2*m):ℝ)^2 := by
  classical
  have hm := p.hm49
  have hH : 2*p.κ₀+2+shiftMaxDegK h ≤ m := (Nat.add_le_add_left (padded_shift h hL hN) _).trans p.hmH
  have hK := p.hK1_le
  have hκ := p.hκ1
  obtain ⟨hcut,hgap⟩ := cutoff_data hL hN p hq (by omega : 2 ≤ (2*m)) (by omega : (2*m) ≤ 2*m+1)
  let B := cutoff (qK K) (2*m)
  have hbudget : L*B+1 ≤ 2*L*Nat.clog (qK K) (2*m)+L+1 := by dsimp [B,cutoff]; nlinarith
  have hB : B ≤ p.j₁ := by
    have h1 := hbudget.trans (hcut.trans (min_le_left ..))
    have h2 := Nat.mul_le_mul_right B hL
    omega
  apply LiouvilleDegreeAssembly.even h hL hN p hh (constR L) (constG L) (posR L) (posG L) hgap
  · intro d hd x hx
    obtain ⟨hD,hdeg,hds⟩ := modulus_data hd
    have sg := hsplit (modulus d) hD (hdeg.trans hbudget)
    obtain ⟨c,k,M,hF,hk1,hk,S,S₀,hR,_,_,_,hb⟩ := sg.evenRow x hx
    have Z := LiouvilleActualRow.even hinj c M (modulus d) S₀.R S hR (fun i => (hds i).1)
      (fun i => (hds i).2.2.1) hk1 (by omega) (fun i => by have := (hds i).2.1; change (d i).natDegree ≤ B at this; omega) S₀.hsqfR
    rw [hF]
    exact ((div_le_iff₀ (pow_pos (qK_cast_pos (K:=K)) m)).mp (Z.trans hb)).trans_eq (mul_comm ..)
  · intro d hd F G hf hg'
    obtain ⟨hD,hdeg,_⟩ := modulus_data hd
    have sg := hsplit (modulus d) hD (hdeg.trans hbudget)
    have hshort := hdeg.trans (hbudget.trans hcut)
    intro hx
    obtain ⟨S,S₀,hR,hB,hQ,hD,hb⟩ := sg.evenPair F G hf hg' hx
    apply (hg.even hN p d hd F G hf hg' hx hshort S S₀ hR hB hQ hD).trans
    rw [show 2*(2*L+2)=4*L+4 by omega]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- Odd large degrees with every input closed except the genuine two-column bound. -/
private theorem odd {L N m : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hinj : Function.Injective h)
    (hN : L ≤ N) (p : Exp2LargeMParams K (pad h hL hN) m) (hq : qK K ≤ m)
    (hh : ∀ i, (h i).natDegree < (2*m+1)) (hg : GramBounds h hL)
    (hsplit : ∀ D : K[X], D.Monic → D.natDegree ≤ 2*L*Nat.clog (qK K) (2*m+1)+L+1 → GoodSplits h p D) :
    |weightedSum h (fun _ : Fin (2*m+1) → K => 1) lambda|/(qK K:ℝ)^(2*m+1) ≤
      (badDensityConstK_30 K N * Real.log (m:ℝ)/(m:ℝ))^2 + LiouvilleDegreeAssembly.cost (qK K) L (constR L) (constG L)/((2*m+1):ℝ)^2 := by
  classical
  have hm := p.hm49
  have hH : 2*p.κ₀+2+shiftMaxDegK h ≤ m := (Nat.add_le_add_left (padded_shift h hL hN) _).trans p.hmH
  have hK := p.hK1_le
  have hκ := p.hκ1
  obtain ⟨hcut,hgap⟩ := cutoff_data hL hN p hq (by omega : 2 ≤ (2*m+1)) (by omega : (2*m+1) ≤ 2*m+1)
  let B := cutoff (qK K) (2*m+1)
  have hbudget : L*B+1 ≤ 2*L*Nat.clog (qK K) (2*m+1)+L+1 := by dsimp [B,cutoff]; nlinarith
  have hB : B ≤ p.j₁ := by
    have h1 := hbudget.trans (hcut.trans (min_le_left ..))
    have h2 := Nat.mul_le_mul_right B hL
    omega
  apply LiouvilleDegreeAssembly.odd h hL hN p hh (constR L) (constG L) (posR L) (posG L) hgap
  · intro d hd x hx
    obtain ⟨hD,hdeg,hds⟩ := modulus_data hd
    have sg := hsplit (modulus d) hD (hdeg.trans hbudget)
    obtain ⟨S,S₀,hR,_,_,_,hb⟩ := sg.oddRow x hx
    have Z := LiouvilleActualRow.odd hinj x (modulus d) S₀.R S hR (fun i => (hds i).1)
      (fun i => (hds i).2.2.1) (by omega) (fun i => by have := (hds i).2.1; change (d i).natDegree ≤ B at this; omega) S₀.hsqfR
    exact Z.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (mul_comm ..))
  · intro d hd F G hf hg'
    obtain ⟨hD,hdeg,_⟩ := modulus_data hd
    have sg := hsplit (modulus d) hD (hdeg.trans hbudget)
    have hshort := hdeg.trans (hbudget.trans hcut)
    intro hlc hx
    have hF : F.1 ≠ 0 := fun hz => hf (Or.inl (Or.inl hz))
    let c : Kˣ := Units.mk0 F.1.leadingCoeff (leadingCoeff_ne_zero.mpr hF)
    have hcf : F.1.leadingCoeff=(c:K) := rfl
    have hcg : G.1.leadingCoeff=(c:K) := hlc.symm.trans hcf
    obtain ⟨S,S₀,hR,hB,hQ,hD,hb⟩ := sg.oddPair c F G hcf hcg hf hg' hx
    apply (hg.odd hN p d hd c F G hcf hcg hf hg' hx hshort S S₀ hR hB hQ hD).trans
    rw [show 2*(2*L+2)=4*L+4 by omega]
    exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- A genuine normalized mixed Gram bound on each of the two Frobenius boxes now implies
all degrees and the exact log-squared fixed-shift bound over any finite field of characteristic two. -/
theorem fixed {L : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hinj : Function.Injective h) (H : GramBounds h hL) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2 ≤ n →
      |weightedSum h (fun _ : Fin n → K => 1) lambda|/(Fintype.card K:ℝ)^n ≤ C*Real.log (n:ℝ)^2/(n:ℝ)^2 := by
  classical
  obtain ⟨N,hN,hP⟩ := eventually_good_splits hL h (fun _ hLe => pad h hL hLe)
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hP
  let a := badDensityConstK_30 K N
  let b := LiouvilleDegreeAssembly.cost (qK K) L (constR L) (constG L)
  have ha : 0 ≤ a := (badDensityConstK_30_pos (K:=K) N).le
  have hb : 0 ≤ b := by dsimp [b,LiouvilleDegreeAssembly.cost]; have := posR L; have := posG L; positivity
  apply LiouvilleFrozenClosure.from_eventually h ((3*a)^2+b/Real.log 2^2) (by positivity)
  let hmax := univ.sup (fun i => (h i).natDegree)
  filter_upwards [eventually_ge_atTop (2*(m₀+qK K+hmax+3))] with n hn
  let m := n/2
  have hn2 : 2 ≤ n := by omega
  have hm : m₀ ≤ m := by dsimp [m]; omega
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hq : qK K ≤ m := by dsimp [m]; omega
  have hnm : n ≤ 2*m+1 := by dsimp [m]; omega
  have hh (i : Fin L) : (h i).natDegree < n := by
    have h' : (h i).natDegree ≤ hmax := Finset.le_sup (f:=fun i => (h i).natDegree) (mem_univ i)
    omega
  obtain ⟨p,hbox⟩ := hm₀ m hm
  have Hn : |weightedSum h (fun _ : Fin n → K => 1) lambda|/(qK K:ℝ)^n ≤
      (a*Real.log (m:ℝ)/(m:ℝ))^2+b/(n:ℝ)^2 := by
    rcases (show n=2*m ∨ n=2*m+1 by dsimp [m]; omega) with hEven | hOdd
    · have J := even h hL hinj hN p hq (hEven ▸ hh) H (hEven ▸ hbox n hn2 hnm)
      rw [hEven]
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using J
    · have J := odd h hL hinj hN p hq (hOdd ▸ hh) H (hOdd ▸ hbox n hn2 hnm)
      rw [hOdd]
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using J
  exact Hn.trans (LiouvilleFinalScale.bound hm2 (by dsimp [m]; omega) (by omega) ha hb)

end LiouvilleFinalAssembly
