import Mathlib
import Conjectures.Goldbach.ChowlaHadicMomentTransfer
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Lem51
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.WalkS
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Transfer.CountS
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs

/-!
# Regular-shift base-point transfer auxiliary module (`TransferAuxR`)

First half of the regular-shift (`0 < |N| ≤ x^θ`, `θ < 1/2`, exclusion-modulus mark sets
`markSetR`) base-point transfer engine for `KcShiftReg.minTransferR`:
- parameter bundle `PrmR`, hypothesis bundle `HypR`, and mirror definitions;
- walk expansion (`G1` to `G9`): lattice basis of a fibre, box translation, phase shifts,
  relative-coordinate edge weights, `C_set_props` (using `¬ (p ∣ N.natAbs)` built directly into
  `markSetR`, with no upper bound `|N| < exp(lam 1)`), walk bijection via `loop_bound`,
  `TR_eq`, `cnt_eq_inter`, `M_R_eq`, `Region_measurable`, `avgM_eq`, `error_decomp`;
- path and modulus counting (`C2` to `C4`): `card_nextSt_le`, `Sg_le_walk`, `GamNZ_subset`,
  `card_GamNZ_le`.
-/

namespace KcShiftReg.TransferR

open scoped BigOperators
open Classical
open ChowlaMT (distInt r_rel Pset Sg repIdx apOf bpOf boxSet toNat2 bigBox cellBox
  mixedCells mixed1D testAgree depPts natRec_path G1_merge G4_real distInt_add_int
  G4_distInt_shift G6_squarefree_prod_distinct_primes G6_mem_Pset dvd_iff_line
  G7_toNat2_natCast G9b_le G9b_lt G9b_distInt_measurable G9b_r_rel_measurable
  G9b_boxSet_measurable G9b_sumfilter iter_integral_indicator)
open KcShiftSharp.MTS (loop_bound tStep path_card coset_of_det tau inWin floor_window)

/-- Free parameters for the regular-shift transfer engine. -/
structure PrmR where
  θ₂ : ℝ
  ι : ℝ
  ϱ : ℝ
  δ : ℝ
  A₀ : ℝ
  k : ℕ
  η : ℝ → ℝ
  ψ : ℝ → ℝ
  x : ℝ
  N : ℤ
  lam : ℕ → ℝ
  M : ℕ
  N₀ : ℕ
  Y : ℕ
  D : ℕ
  h : ℕ → ℂ

noncomputable section

variable (P : PrmR)

/-! ## Mirror definitions -/

def Lg : ℝ := Real.log P.x
def JJ : ℕ := KcShiftTII.Jpar P.x P.ι
def RR : ℕ := KcShiftTII.Rpar P.x P.ϱ
def P_i (i : Fin P.k) : Finset ℕ := KcShiftReg.markSetR P.x P.N P.k P.lam i
def Vp : ℝ := KcShiftReg.VmassR P.x P.N P.k P.lam

abbrev isProdCard (m c : ℕ) : Prop := KcShiftReg.isProdCardR P.x P.N P.k P.lam m c
def A_Y : Finset ℕ := KcShiftReg.AYR P.x P.N P.k P.lam P.Y
def H_min (t : ℤ) (a b : ℕ) : ℂ := KcShiftTII.Hmin P.x P.N P.ψ P.A₀ P.Y t a b
def H_min_rel (u : ℤ) (a b : ℕ) : ℂ := KcShiftTII.HminRel P.x P.ψ P.A₀ P.Y u a b
def κ_J : ℝ := KcShiftReg.kappaJR P.x P.N P.k P.lam (JJ P)
def B_D : Finset (ℕ × ℕ) := KcShiftTII.boxD P.D P.Y P.M P.N₀
abbrev inFiber (α : ℕ) (v : ℕ × ℕ) : Prop := KcShiftTII.inFiber P.N α v

def S_fiber (α : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  KcShiftReg.stateSetR P.x P.N P.k P.lam (JJ P) P.D P.Y P.M P.N₀ α

def r_fib (α : ℕ) (v : ℕ × ℕ) : ℝ := KcShiftTII.rFib P.N α v
abbrev isProdOn (U : Finset (Fin P.k)) (n : ℕ) : Prop := KcShiftReg.isProdOnR P.x P.N P.k P.lam U n
abbrev goodState (c : ℕ) (r : ℝ) : Prop := KcShiftReg.goodStateR P.x P.N P.k P.lam P.D P.Y c r

def K_T (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  KcShiftReg.KTR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y u u'

def K_A (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  KcShiftReg.KASR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y α u u'

def A_pow (α m : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  KcShiftReg.ApowSR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) P.D P.Y P.M P.N₀ α m u u'

def T_R : ℂ :=
  KcShiftReg.TRSR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) (RR P) P.D P.Y P.M P.N₀

def W_bound : ℤ := KcShiftTII.Wpar (RR P) P.D P.Y
def C_set : Finset ℕ := (Finset.Icc 1 (8 * P.D * P.Y)).filter (isProdCard P (JJ P + 1))

def M_R (s t₀ r : ℝ) : ℂ :=
  KcShiftReg.MRSR P.x P.N P.k P.lam P.η P.ψ P.A₀ P.h (JJ P) (RR P) P.D P.Y P.M P.N₀ (W_bound P)
    s t₀ r

def avgM : ℂ :=
  ((6 / Real.pi ^ 2 : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 16))
      (fun s : ℝ =>
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2))
          (fun t₀ : ℝ =>
            MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
              (fun r : ℝ => M_R P s t₀ r)))

def Areal : ℝ := (P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ)
def bden : ℝ := ((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ)

def primW : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(W_bound P)) (W_bound P)) ×ˢ (Finset.Icc (-(W_bound P)) (W_bound P))).filter
    (fun w => Int.gcd w.1 w.2 = 1)

def WC : Finset ((ℤ × ℤ) × ℕ) := primW P ×ˢ C_set P

abbrev validLoop (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  KcShiftReg.validLoopR P.x P.N P.k P.lam (RR P) P.D P.Y γ

def Gam : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => WC P)).filter (validLoop P)

abbrev stepCond (u u' : (ℤ × ℤ) × ℕ) : Prop :=
  (u.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧ (u'.2 / Nat.gcd u.2 u'.2) ∈ A_Y P ∧
    P.D ≤ Nat.gcd u.2 u'.2 ∧ Nat.gcd u.2 u'.2 < 2 * P.D ∧
    (Nat.gcd u.2 u'.2 : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)

def relEdge (u u' : (ℤ × ℤ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
  (((1 : ℝ) / (((JJ P + 1 : ℝ) ^ P.k) * Vp P) * ((P.D : ℝ) / (d : ℝ)) *
    P.η ((a : ℝ) / (P.Y : ℝ)) * P.η ((b : ℝ) / (P.Y : ℝ))) : ℂ) * P.h a * star (P.h b) *
    H_min_rel P ((-detw) / (d : ℤ)) a b

def wt (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℂ :=
  (κ_J P : ℂ) * ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ)

def Region (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Set (ℝ × ℝ × ℝ) :=
  {q | ∀ j, q ∈ boxSet a (bden P) (γ j).1 ∧ goodState P (γ j).2 (r_rel (γ j).1 q.2.2)}

def Base : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range P.N.natAbs ×ˢ B_D P).filter (fun t => inFiber P t.1 t.2)

def zOf (t : ℕ × ℕ × ℕ) : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / P.N
def x0Of (t : ℕ × ℕ × ℕ) : ℕ := (((zOf P t : ℤ) : ZMod t.2.1)⁻¹).val
def kOf (t : ℕ × ℕ × ℕ) : ℤ := (zOf P t * (x0Of P t : ℤ) - 1) / (t.2.1 : ℤ)

def vtx (t : ℕ × ℕ × ℕ) (w : ℤ × ℤ) : ℤ × ℤ :=
  (w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ),
   w.1 * (t.2.2 : ℤ) + w.2 * ((t.1 : ℤ) * (x0Of P t : ℤ) + P.N * kOf P t))

def phi (t : ℕ × ℕ × ℕ) : ℝ × ℝ × ℝ :=
  ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ), r_fib P t.1 t.2)

def Xg (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Base P).filter (fun t => ∀ p ∈ Pset γ,
    (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ))

def cnt (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : ℕ :=
  ((Xg P γ).filter (fun t => phi P t ∈ Region P a γ)).card

def FW (t : ℕ × ℕ × ℕ) : Finset (Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P t.1)).filter
    (fun γ' => (γ' 0).1 = t.2 ∧ (γ' (Fin.last (2 * RR P))).1 = t.2)

def walkWt (t : ℕ × ℕ × ℕ) (γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ) : ℂ :=
  ∏ j : Fin (2 * RR P), K_A P t.1 (γ' j.castSucc) (γ' j.succ)

def liftWalk (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ :=
  fun j => (toNat2 (vtx P t (γ j).1), (γ j).2)

abbrev condT (t : ℕ × ℕ × ℕ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  phi P t ∈ Region P (P.N : ℝ) γ ∧ ∀ j, ((γ j).2 : ℤ) ∣ (vtx P t (γ j).1).1

def goodSet (w : ℤ × ℤ) (c : ℕ) : Set ℝ :=
  {r | 1 / 16 ≤ (w.1 : ℝ) + r * (w.2 : ℝ) → goodState P c (r_rel w r)}

def Ymax : ℝ := Real.exp (2 * (P.k : ℝ) * (Lg P) ^ P.θ₂)

def TB1 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) +
    2 ^ P.k * (8 * (P.D : ℝ) * (P.Y : ℝ)) ^ 2 * (Ymax P + 1) ^ 3

def TB2 : ℝ :=
  8 * (P.D : ℝ) * (P.Y : ℝ) * (P.Y : ℝ) + 8 * (P.D : ℝ) * (P.Y : ℝ) * (Ymax P + 1) ^ 2

def XB : ℝ :=
  (2 * (RR P : ℝ) + 1) *
    (10000 * ((W_bound P : ℝ) + 1) + 2 * (1 + TB1 P * (2 * (512 * TB2 P + 4))))

def NminB : ℝ := 32 * (W_bound P : ℝ) + 32

def WtB : ℝ :=
  ((Nat.factorial (JJ P + 1) : ℕ) : ℝ) ^ P.k * (30 : ℝ) ^ (P.k * (JJ P + 1)) *
    ((30 : ℝ) ^ P.k) ^ (2 * RR P)

def sig : ℝ := (1 + P.ϱ + P.θ₂) / 2
def Lam : ℝ := Real.exp ((Lg P) ^ (sig P))

end

/-- Hypotheses for the regular-shift transfer engine (no `|N| < exp(lam 1)` requirement). -/
structure HypR (P : PrmR) : Prop where
  hθ0 : 0 < P.θ₂
  hθ1 : P.θ₂ < 1 / 2
  hι : 0 < P.ι
  hϱι : P.θ₂ + P.ι < P.ϱ
  hϱ1 : P.ϱ < 1 - P.θ₂
  hδ0 : 0 < P.δ
  hδ1 : P.δ ≤ 1 / 2
  hA₀ : 0 < P.A₀
  hk : 1 ≤ P.k
  hη : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1
  hψ : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1
  hψ5 : ∀ u, 5 ≤ |u| → P.ψ u = 0
  hh : ∀ a, ‖P.h a‖ ≤ 1
  hx : 3 ≤ P.x
  hN0 : P.N ≠ 0
  hNx : (P.N.natAbs : ℝ) ≤ P.x
  hlam1 : 4 * Real.log (Real.log P.x) ≤ P.lam 1
  hlamk : P.lam P.k ≤ Real.log P.x ^ P.θ₂
  hlam7 : ∀ i : ℕ, 1 ≤ i → i < P.k → 7 * P.lam i ≤ P.lam (i + 1)
  hM : P.x ^ P.δ ≤ (P.M : ℝ)
  hN : P.x ^ P.δ ≤ (P.N₀ : ℝ)
  hNMN : (P.N.natAbs : ℝ) ≤ (P.M : ℝ) * (P.N₀ : ℝ)
  hY1 : 1 ≤ P.Y
  hAY : (A_Y P).Nonempty
  hD1 : 1 ≤ P.D
  hDhi : P.D ≤ (4 * P.Y) ^ (2 * JJ P)

variable (P : PrmR)

theorem hyp_family (hP : HypR P) : KcShiftTII.Family P.x P.k P.lam 4 P.θ₂ :=
  ⟨hP.hlam1, hP.hlamk, hP.hlam7⟩

theorem Lg_pos (hP : HypR P) : (1 : ℝ) < Lg P := by
  have hHreal : (3 : ℝ) ≤ P.x := hP.hx
  unfold Lg
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-! ## G1. Walk expansion of `T_R` -/

theorem G1_S_fiber_snd {α : ℕ} {p : (ℕ × ℕ) × ℕ} (hp : p ∈ S_fiber P α) {v : ℕ × ℕ}
    (hv : p.1 = v) :
    p.2 ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c) := by
  unfold S_fiber KcShiftReg.stateSetR at hp
  obtain ⟨v', -, hp'⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp'
  subst hv
  exact hc

theorem G1_S_fiber_mem {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) {c : ℕ}
    (hc : c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c)) :
    (v, c) ∈ S_fiber P α := by
  unfold S_fiber KcShiftReg.stateSetR
  exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩

theorem G1_inner {α : ℕ} {v : ℕ × ℕ} (hv : v ∈ (B_D P).filter (inFiber P α)) :
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        A_pow P α (2 * RR P) (v, c) (v, c') = ∑ γ' ∈ FW P (α, v), walkWt P (α, v) γ' := by
  calc _ = ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) c),
        ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α)).filter
          (fun γ => γ 0 = (v, c) ∧ γ (Fin.last (2 * RR P)) = (v, c')),
          ∏ j : Fin (2 * RR P), K_A P α (γ j.castSucc) (γ j.succ) := by
        refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun c' hc' => ?_
        unfold A_pow KcShiftReg.ApowSR
        exact natRec_path (S_fiber P α) (K_A P α) (2 * RR P)
          (G1_S_fiber_mem P hv hc) (G1_S_fiber_mem P hv hc')
    _ = _ := by
        rw [G1_merge (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => S_fiber P α))
          (fun γ => γ 0) (fun γ => γ (Fin.last (2 * RR P))) v _
          (fun γ hγ => ⟨fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h,
            fun h => G1_S_fiber_snd P (Fintype.mem_piFinset.mp hγ _) h⟩)]
        rfl

theorem TR_walks : T_R P = ∑ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWt P t γ' := by
  calc T_R P = ∑ α ∈ Finset.range P.N.natAbs, ∑ v ∈ (B_D P).filter (inFiber P α),
        (κ_J P : ℂ) * ∑ γ' ∈ FW P (α, v), walkWt P (α, v) γ' := by
        unfold T_R KcShiftReg.TRSR
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun v hv => ?_
        exact congrArg ((κ_J P : ℂ) * ·) (G1_inner P hv)
    _ = _ := by
        rw [Base, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_filter]

/-! ## G2. The lattice basis of a fiber -/

theorem G2_x_pos (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 1 ≤ t.2.1 := by
  obtain ⟨hmem, -⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, hB⟩ := Finset.mem_product.mp hmem
  obtain ⟨hx, -⟩ := Finset.mem_product.mp hB
  have hx1 := (Finset.mem_Icc.mp hx).1
  have hH : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (0 : ℝ) < P.x ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hM' : 1 ≤ P.M := by exact_mod_cast hM
  have hD := hP.hD1
  have hY := hP.hY1
  have : 1 ≤ P.D * P.Y * P.M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem zOf_spec (_hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + P.N * zOf P t ∧
      Int.gcd (t.2.1 : ℤ) (zOf P t) = 1 := by
  obtain ⟨-, hfib⟩ := Finset.mem_filter.mp ht
  refine ⟨?_, hfib.2⟩
  have h := Int.mul_ediv_cancel' hfib.1
  unfold zOf
  linarith

theorem x0Of_spec (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    x0Of P t < t.2.1 ∧ (t.2.1 : ℤ) ∣ zOf P t * (x0Of P t : ℤ) - 1 := by
  have hx := G2_x_pos P hP ht
  obtain ⟨-, hg⟩ := zOf_spec P hP ht
  set x := t.2.1 with hxdef
  have : NeZero x := ⟨by omega⟩
  have hab := Int.gcd_eq_gcd_ab (x : ℤ) (zOf P t)
  rw [hg] at hab
  have hunit : (zOf P t : ZMod x) * ((Int.gcdB (x : ℤ) (zOf P t) : ℤ) : ZMod x) = 1 := by
    have := congrArg (fun n : ℤ => (n : ZMod x)) hab
    simp only [Nat.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, zero_add, Int.cast_one] at this
    exact this.symm
  have hU : IsUnit (zOf P t : ZMod x) := IsUnit.of_mul_eq_one _ hunit
  have hinv := ZMod.mul_inv_of_unit _ hU
  refine ⟨ZMod.val_lt _, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold x0Of
  rw [← hxdef]
  push_cast
  rw [ZMod.natCast_zmod_val, hinv, sub_self]

theorem kOf_spec (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    zOf P t * (x0Of P t : ℤ) - kOf P t * (t.2.1 : ℤ) = 1 := by
  have h := Int.mul_ediv_cancel' (x0Of_spec P hP ht).2
  unfold kOf
  linarith

theorem vtx_one_zero (t : ℕ × ℕ × ℕ) : vtx P t (1, 0) = ((t.2.1 : ℤ), (t.2.2 : ℤ)) := by
  simp [vtx]

theorem vtx_fiber_z (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (vtx P t w).2 - (t.1 : ℤ) * (vtx P t w).1 = P.N * (w.1 * zOf P t + w.2 * kOf P t) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  ring

theorem G2_inv1 (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.1 = -kOf P t * (vtx P t w).1 + (x0Of P t : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.1) * hk

theorem G2_inv2 (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    w.2 = zOf P t * (vtx P t w).1 - (t.2.1 : ℤ) * (w.1 * zOf P t + w.2 * kOf P t) := by
  have hk := kOf_spec P hP ht
  simp only [vtx]
  linear_combination (-w.2) * hk

theorem vtx_gcd (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    Int.gcd (vtx P t w).1 (w.1 * zOf P t + w.2 * kOf P t) = Int.gcd w.1 w.2 := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    · have hd := dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (-kOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (x0Of P t : ℤ))
      rwa [← G2_inv1 P hP ht w] at hd
    · have hd := dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (zOf P t))
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right (vtx P t w).1
        (w.1 * zOf P t + w.2 * kOf P t)) (t.2.1 : ℤ))
      rwa [← G2_inv2 P hP ht w] at hd
  · apply Int.dvd_gcd
    · simp only [vtx]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
    · exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)

theorem vtx_det (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) :
    (vtx P t w).1 * (vtx P t w').2 - (vtx P t w).2 * (vtx P t w').1 =
      -P.N * (w.1 * w'.2 - w.2 * w'.1) := by
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  simp only [vtx]
  rw [hy]
  linear_combination (-P.N * (w.1 * w'.2 - w.2 * w'.1)) * hk

theorem vtx_inFiber (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    inFiber P t.1 (toNat2 (vtx P t w)) := by
  have hH0 : P.N ≠ 0 := hP.hN0
  have hz := vtx_fiber_z P hP ht w
  have e1 : (((vtx P t w).1.toNat : ℕ) : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1
  have e2 : (((vtx P t w).2.toNat : ℕ) : ℤ) = (vtx P t w).2 := Int.toNat_of_nonneg h2
  simp only [inFiber, KcShiftTII.inFiber, toNat2]
  rw [e1, e2, hz, Int.mul_ediv_cancel_left _ hH0, vtx_gcd P hP ht w]
  exact ⟨dvd_mul_right _ _, hw⟩

theorem vtx_injective (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Function.Injective (vtx P t) := by
  intro w w' h
  have hH0 : P.N ≠ 0 := hP.hN0
  have hz := vtx_fiber_z P hP ht w
  have hz' := vtx_fiber_z P hP ht w'
  rw [h] at hz
  have hZ : w.1 * zOf P t + w.2 * kOf P t = w'.1 * zOf P t + w'.2 * kOf P t :=
    mul_left_cancel₀ hH0 (hz.symm.trans hz')
  have a1 := G2_inv1 P hP ht w
  have a1' := G2_inv1 P hP ht w'
  have a2 := G2_inv2 P hP ht w
  have a2' := G2_inv2 P hP ht w'
  rw [h, hZ] at a1 a2
  exact Prod.ext (a1.trans a1'.symm) (a2.trans a2'.symm)

theorem vtx_surj (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {v : ℕ × ℕ}
    (hv : inFiber P t.1 v) :
    ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧ vtx P t w = ((v.1 : ℤ), (v.2 : ℤ)) := by
  obtain ⟨hdv, hg⟩ := hv
  obtain ⟨hy, -⟩ := zOf_spec P hP ht
  have hk := kOf_spec P hP ht
  set zv : ℤ := ((v.2 : ℤ) - (t.1 : ℤ) * (v.1 : ℤ)) / P.N with hzv
  have hzv' : (v.2 : ℤ) = (t.1 : ℤ) * (v.1 : ℤ) + P.N * zv := by
    have := Int.mul_ediv_cancel' hdv
    rw [← hzv] at this
    linarith
  set w : ℤ × ℤ := (-kOf P t * (v.1 : ℤ) + (x0Of P t : ℤ) * zv,
    zOf P t * (v.1 : ℤ) - (t.2.1 : ℤ) * zv) with hw
  have hv1 : (vtx P t w).1 = (v.1 : ℤ) := by
    simp only [vtx, hw]
    linear_combination (v.1 : ℤ) * hk
  have hZ : w.1 * zOf P t + w.2 * kOf P t = zv := by
    simp only [hw]
    linear_combination zv * hk
  have hv2 : (vtx P t w).2 = (v.2 : ℤ) := by
    have := vtx_fiber_z P hP ht w
    rw [hZ, hv1] at this
    linarith
  refine ⟨w, ?_, Prod.ext hv1 hv2⟩
  rw [← vtx_gcd P hP ht w, hv1, hZ]
  exact hg

/-! ## G3. Box translation and size of relative vectors -/

theorem r_fib_eq (t : ℕ × ℕ × ℕ) : r_fib P t.1 t.2 = (x0Of P t : ℝ) / (t.2.1 : ℝ) := by
  rfl

theorem G3_pos (hP : HypR P) : 0 < P.M ∧ 0 < P.N₀ ∧ 0 < P.D ∧ 0 < P.Y := by
  have hH : (3 : ℝ) ≤ P.x := hP.hx
  have h1 : (0 : ℝ) < P.x ^ P.δ := Real.rpow_pos_of_pos (by linarith) _
  have hM : (0 : ℝ) < (P.M : ℝ) := h1.trans_le hP.hM
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := h1.trans_le hP.hN
  exact ⟨by exact_mod_cast hM, by exact_mod_cast hN, hP.hD1, hP.hY1⟩

theorem G3_base_mem {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    t.1 < P.N.natAbs ∧ (P.D * P.Y * P.M ≤ t.2.1 ∧ t.2.1 ≤ 16 * P.D * P.Y * P.M) ∧
      (P.N₀ ≤ t.2.2 ∧ t.2.2 ≤ 2 * P.N₀) := by
  obtain ⟨h1, -⟩ := Finset.mem_filter.mp ht
  simp only [Finset.mem_product, Finset.mem_range, B_D, KcShiftTII.boxD, Finset.mem_Icc] at h1
  exact h1

theorem G3_box_iff_real (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.N : ℝ) (bden P) w ↔
      (Areal P ≤ ((vtx P t w).1 : ℝ) ∧ ((vtx P t w).1 : ℝ) ≤ 16 * Areal P ∧
        (P.N₀ : ℝ) ≤ ((vtx P t w).2 : ℝ) ∧ ((vtx P t w).2 : ℝ) ≤ 2 * (P.N₀ : ℝ)) := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, -⟩, -⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := by
    have : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
    linarith
  have hdet := vtx_det P hP ht w (1, 0)
  rw [vtx_one_zero] at hdet
  have hdetZ : (vtx P t w).1 * (t.2.2 : ℤ) - (vtx P t w).2 * (t.2.1 : ℤ) = P.N * w.2 := by
    linear_combination hdet
  have hR : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) =
      (P.N : ℝ) * (w.2 : ℝ) := by
    exact_mod_cast hdetZ
  have hx'R : ((vtx P t w).1 : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    simp only [vtx]; push_cast; ring
  have hphi : phi P t = ((t.2.1 : ℝ) / Areal P, (t.2.2 : ℝ) / (P.N₀ : ℝ),
      (x0Of P t : ℝ) / (t.2.1 : ℝ)) := by
    simp only [phi, r_fib_eq]
  have e1 : (w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ) =
      ((vtx P t w).1 : ℝ) / (t.2.1 : ℝ) := by
    rw [hx'R]; field_simp
  have key1 : (t.2.1 : ℝ) / Areal P * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) =
      ((vtx P t w).1 : ℝ) / Areal P := by
    rw [e1]; field_simp
  have key2 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * ((w.1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * (w.2 : ℝ)) -
      (P.N : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P)) *
        (w.2 : ℝ) = ((vtx P t w).2 : ℝ) / (P.N₀ : ℝ) := by
    rw [hAeq, e1]
    have e2 : Areal P * (P.N₀ : ℝ) * ((t.2.1 : ℝ) / Areal P) = (P.N₀ : ℝ) * (t.2.1 : ℝ) := by
      field_simp
    rw [e2]
    have e3 : (t.2.2 : ℝ) / (P.N₀ : ℝ) * (((vtx P t w).1 : ℝ) / (t.2.1 : ℝ)) -
        (P.N : ℝ) / ((P.N₀ : ℝ) * (t.2.1 : ℝ)) * (w.2 : ℝ) =
        (((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w.2 : ℝ)) /
          ((P.N₀ : ℝ) * (t.2.1 : ℝ)) := by
      ring
    rw [e3]
    have e4 : ((vtx P t w).1 : ℝ) * (t.2.2 : ℝ) - (P.N : ℝ) * (w.2 : ℝ) =
        ((vtx P t w).2 : ℝ) * (t.2.1 : ℝ) := by linarith
    rw [e4, mul_div_mul_right _ _ hx.ne']
  rw [hphi]
  simp only [boxSet, bden, Set.mem_ofPred_eq]
  rw [key1, key2, le_div_iff₀ hA, div_le_iff₀ hA, le_div_iff₀ hN, div_le_iff₀ hN, one_mul,
    one_mul]

theorem G3_box_iff_int (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    phi P t ∈ boxSet (P.N : ℝ) (bden P) w ↔
      (((P.D * P.Y * P.M : ℕ) : ℤ) ≤ (vtx P t w).1 ∧
        (vtx P t w).1 ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℤ) ∧
        ((P.N₀ : ℕ) : ℤ) ≤ (vtx P t w).2 ∧ (vtx P t w).2 ≤ ((2 * P.N₀ : ℕ) : ℤ)) := by
  rw [G3_box_iff_real P hP ht w]
  have hAeq : Areal P = (((P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by unfold Areal; push_cast; ring
  have h16 : 16 * Areal P = (((16 * P.D * P.Y * P.M : ℕ) : ℤ) : ℝ) := by
    unfold Areal; push_cast; ring
  have h2 : 2 * (P.N₀ : ℝ) = (((2 * P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hN : (P.N₀ : ℝ) = (((P.N₀ : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h16, hAeq, h2, hN]
  simp only [Int.cast_le]

theorem phi_mem_bigBox (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : phi P t ∈ bigBox := by
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  obtain ⟨-, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := G3_base_mem P ht
  have hAeq : ((P.D * P.Y * P.M : ℕ) : ℝ) = Areal P := by unfold Areal; push_cast; ring
  have h16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * Areal P := by unfold Areal; push_cast; ring
  have hA : 0 < Areal P := by
    rw [← hAeq]; exact_mod_cast Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  have hN : (0 : ℝ) < (P.N₀ : ℝ) := by exact_mod_cast hNp
  have hx1R : Areal P ≤ (t.2.1 : ℝ) := by rw [← hAeq]; exact_mod_cast hx1
  have hx2R : (t.2.1 : ℝ) ≤ 16 * Areal P := by rw [← h16]; exact_mod_cast hx2
  have hy1R : (P.N₀ : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hy1
  have hy2R : (t.2.2 : ℝ) ≤ 2 * (P.N₀ : ℝ) := by exact_mod_cast hy2
  have hx : (0 : ℝ) < (t.2.1 : ℝ) := hA.trans_le hx1R
  have hx0 : (x0Of P t : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast (x0Of_spec P hP ht).1
  simp only [bigBox, phi, r_fib_eq, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith
  · rw [le_div_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN]; linarith
  · positivity
  · rw [div_le_iff₀ hx]; linarith

theorem vtx_mem_BD_iff (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w : ℤ × ℤ) :
    (0 ≤ (vtx P t w).1 ∧ 0 ≤ (vtx P t w).2 ∧ toNat2 (vtx P t w) ∈ B_D P) ↔
      phi P t ∈ boxSet (P.N : ℝ) (bden P) w := by
  rw [G3_box_iff_int P hP ht w]
  have e16 : 16 * P.D * P.Y * P.M = 16 * (P.D * P.Y * P.M) := by ring
  simp only [toNat2, B_D, KcShiftTII.boxD, Finset.mem_product, Finset.mem_Icc, e16]
  generalize P.D * P.Y * P.M = a
  generalize (vtx P t w).1 = X
  generalize (vtx P t w).2 = Yv
  omega

theorem vtx_pos_of_boxSet (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : phi P t ∈ boxSet (P.N : ℝ) (bden P) w) :
    0 < (vtx P t w).1 ∧ 0 < (vtx P t w).2 := by
  rw [G3_box_iff_int P hP ht w] at hw
  obtain ⟨hMp, hNp, hDp, hYp⟩ := G3_pos P hP
  have ha : 0 < P.D * P.Y * P.M := Nat.mul_pos (Nat.mul_pos hDp hYp) hMp
  obtain ⟨h1, -, h3, -⟩ := hw
  generalize P.D * P.Y * P.M = a at ha h1
  constructor <;> omega

/-! ## G4. Integer shifts: `r_fib` versus `r_rel`, invariance of `goodState` -/

theorem G4_x_pos (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) : 0 < t.2.1 :=
  lt_of_le_of_lt (Nat.zero_le _) (x0Of_spec P hP ht).1

theorem r_fib_vtx (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) {w : ℤ × ℤ}
    (hw : Int.gcd w.1 w.2 = 1) (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2) :
    ∃ m : ℤ, r_fib P t.1 (toNat2 (vtx P t w)) = r_rel w (r_fib P t.1 t.2) + m := by
  have hx : 0 < t.2.1 := G4_x_pos P hP ht
  have hk := kOf_spec P hP ht
  have hz := vtx_fiber_z P hP ht w
  have hg : (1 : ℤ) = w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2 := by
    have := Int.gcd_eq_gcd_ab w.1 w.2
    rw [hw] at this
    exact_mod_cast this
  have hX : ((vtx P t w).1.toNat : ℤ) = (vtx P t w).1 := Int.toNat_of_nonneg h1.le
  have hXpos : 0 < (vtx P t w).1.toNat := by omega
  have : NeZero (vtx P t w).1.toNat := ⟨hXpos.ne'⟩
  have hvx : (vtx P t w).1 = w.1 * (t.2.1 : ℤ) + w.2 * (x0Of P t : ℤ) := rfl
  have hiden : (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
      (w.1 * zOf P t + w.2 * kOf P t) - 1 =
      (Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t) * ((vtx P t w).1.toNat : ℤ) := by
    rw [hX, hvx]
    linear_combination (w.1 * Int.gcdA w.1 w.2 + w.2 * Int.gcdB w.1 w.2) * hk - hg
  have hHne : P.N ≠ 0 := hP.hN0
  have hinv : (((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat))⁻¹ =
      ((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ) : ℤ) :
        ZMod (vtx P t w).1.toNat) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h3 : (((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) *
        (w.1 * zOf P t + w.2 * kOf P t) : ℤ) : ZMod (vtx P t w).1.toNat) =
        ((1 : ℤ) : ZMod (vtx P t w).1.toNat) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact ⟨-(Int.gcdA w.1 w.2 * kOf P t - Int.gcdB w.1 w.2 * zOf P t),
        by linear_combination -hiden⟩
    rw [Int.cast_mul, Int.cast_one] at h3
    rw [mul_comm]
    exact h3
  have hv := ZMod.val_intCast (n := (vtx P t w).1.toNat)
    (Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ))
  have hL : r_fib P t.1 (toNat2 (vtx P t w)) =
      ((((w.1 * zOf P t + w.2 * kOf P t : ℤ) : ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) /
        ((vtx P t w).1.toNat : ℝ) := by
    show ((((((vtx P t w).2.toNat : ℤ) - (t.1 : ℤ) * ((vtx P t w).1.toNat : ℤ)) / P.N :
        ZMod (vtx P t w).1.toNat)⁻¹).val : ℝ) / ((vtx P t w).1.toNat : ℝ) = _
    rw [Int.toNat_of_nonneg h2, hX, hz, Int.mul_ediv_cancel_left _ hHne]
  refine ⟨-((Int.gcdA w.1 w.2 * (x0Of P t : ℤ) - Int.gcdB w.1 w.2 * (t.2.1 : ℤ)) /
    ((vtx P t w).1.toNat : ℤ)), ?_⟩
  rw [hL, hinv, ← Int.cast_natCast, hv, Int.emod_def, r_fib_eq]
  have hXr : (((vtx P t w).1.toNat : ℕ) : ℝ) = (w.1 : ℝ) * (t.2.1 : ℝ) + (w.2 : ℝ) * (x0Of P t : ℝ) := by
    rw [← Int.cast_natCast, hX, hvx]; push_cast; ring
  unfold r_rel
  push_cast
  exact G4_real _ _ _ _ _ _ _ _ (by exact_mod_cast hx.ne') (by exact_mod_cast hXpos.ne') hXr

theorem distInt_eq (y : ℝ) : KcShiftTII.distInt y = distInt y := rfl

theorem goodState_add_int (c : ℕ) (r : ℝ) (m : ℤ) :
    goodState P c (r + m) ↔ goodState P c r := by
  have h1 : ∀ l b : ℕ, KcShiftTII.distInt ((l : ℝ) * (b : ℝ) * (r + m)) =
      KcShiftTII.distInt ((l : ℝ) * (b : ℝ) * r) :=
    fun l b => G4_distInt_shift _ ((l : ℤ) * (b : ℤ)) (by push_cast; ring) r m
  have h3 : ∀ (a a' : ℤ) (b : ℕ),
      KcShiftTII.distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * (r + m)) =
        KcShiftTII.distInt (((a : ℝ) - (a' : ℝ)) * (b : ℝ) * r) :=
    fun a a' b => G4_distInt_shift _ ((a - a') * (b : ℤ)) (by push_cast; ring) r m
  simp only [goodState, KcShiftReg.goodStateR, h1, h3]

/-! ## G5. Edge weights in relative coordinates -/

theorem G4_H_min_mul (hH : P.N ≠ 0) (u : ℤ) (a b : ℕ) :
    H_min P (P.N * u) a b = H_min_rel P u a b := by
  have hHr : (P.N : ℝ) ≠ 0 := by exact_mod_cast hH
  have harg : (((P.N * u : ℤ) : ℝ) / ((P.N : ℝ) * (P.Y : ℝ))) = (u : ℝ) / (P.Y : ℝ) := by
    rw [Int.cast_mul, mul_div_mul_left _ _ hHr]
  unfold H_min H_min_rel KcShiftTII.Hmin KcShiftTII.HminRel
  rw [ite_eq_left (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hH, harg]

theorem K_T_vtx (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (h1 : 0 ≤ (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 ≤ (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) (hc : Nat.Coprime c P.N.natAbs) :
    K_T P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if stepCond P (w, c) (w', c') then relEdge P (w, c) (w', c') else 0 := by
  have hdet := vtx_det P hP ht w w'
  have hd : Nat.Coprime (Nat.gcd c c') P.N.natAbs :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left c c') hc
  have hdz : IsCoprime ((Nat.gcd c c' : ℕ) : ℤ) P.N := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact hd
  have hiff : ((Nat.gcd c c' : ℕ) : ℤ) ∣ -P.N * (w.1 * w'.2 - w.2 * w'.1) ↔
      ((Nat.gcd c c' : ℕ) : ℤ) ∣ (w.1 * w'.2 - w.2 * w'.1) := by
    constructor
    · intro h
      rw [neg_mul, dvd_neg] at h
      exact hdz.dvd_of_dvd_mul_left h
    · intro h
      exact Dvd.dvd.mul_left h _
  have hHne : P.N ≠ 0 := hP.hN0
  unfold K_T KcShiftReg.KTR
  simp only [toNat2, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2, Int.toNat_of_nonneg h1',
    Int.toNat_of_nonneg h2', hdet]
  split_ifs with hA hB hB
  · obtain ⟨q, hq⟩ := hiff.mp hA.2.2.2.2
    have hdpos : 0 < Nat.gcd c c' := lt_of_lt_of_le hP.hD1 hA.2.2.1
    have hd0 : ((Nat.gcd c c' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have e1 : -P.N * (w.1 * w'.2 - w.2 * w'.1) / ((Nat.gcd c c' : ℕ) : ℤ) = P.N * (-q) := by
      rw [hq, show -P.N * (((Nat.gcd c c' : ℕ) : ℤ) * q) =
        (P.N * (-q)) * ((Nat.gcd c c' : ℕ) : ℤ) by ring, Int.mul_ediv_cancel _ hd0]
    have e2 : (-(w.1 * w'.2 - w.2 * w'.1)) / ((Nat.gcd c c' : ℕ) : ℤ) = -q := by
      rw [hq, show -(((Nat.gcd c c' : ℕ) : ℤ) * q) = (-q) * ((Nat.gcd c c' : ℕ) : ℤ) by ring,
        Int.mul_ediv_cancel _ hd0]
    dsimp only [relEdge]
    rw [e1, e2]
    exact congrArg _ (G4_H_min_mul P hHne (-q) _ _)
  · exact absurd ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hiff.mp hA.2.2.2.2⟩ hB
  · exact absurd ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hiff.mpr hB.2.2.2.2⟩ hA
  · rfl

theorem K_A_vtx (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) (w w' : ℤ × ℤ) (c c' : ℕ)
    (hw : Int.gcd w.1 w.2 = 1) (hw' : Int.gcd w'.1 w'.2 = 1)
    (h1 : 0 < (vtx P t w).1) (h2 : 0 ≤ (vtx P t w).2)
    (h1' : 0 < (vtx P t w').1) (h2' : 0 ≤ (vtx P t w').2) :
    K_A P t.1 (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') =
      if goodState P c (r_rel w (r_fib P t.1 t.2)) ∧ goodState P c' (r_rel w' (r_fib P t.1 t.2))
      then K_T P (toNat2 (vtx P t w), c) (toNat2 (vtx P t w'), c') else 0 := by
  obtain ⟨m, hm⟩ := r_fib_vtx P hP ht hw h1 h2
  obtain ⟨m', hm'⟩ := r_fib_vtx P hP ht hw' h1' h2'
  have e : (goodState P c (r_fib P t.1 (toNat2 (vtx P t w))) ∧
      goodState P c' (r_fib P t.1 (toNat2 (vtx P t w')))) ↔
      (goodState P c (r_rel w (r_fib P t.1 t.2)) ∧
        goodState P c' (r_rel w' (r_fib P t.1 t.2))) := by
    rw [hm, hm', goodState_add_int, goodState_add_int]
  unfold K_A KcShiftReg.KASR
  exact if_congr e rfl rfl

/-! ## G6. Mark properties and `C_set_props` (exclusion modulus built into `markSetR`) -/

theorem mem_P_i {i : Fin P.k} {p : ℕ} :
    p ∈ P_i P i ↔ (1 ≤ p ∧ p ≤ Nat.floor (5 * P.x) + P.N.natAbs) ∧ p.Prime ∧
      Real.exp (P.lam ((i : ℕ) + 1)) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (2 * P.lam ((i : ℕ) + 1)) ∧ ¬ (p ∣ P.N.natAbs) := by
  unfold P_i KcShiftReg.markSetR
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem G6_mark_disjoint (hP : HypR P) {i₁ i₂ : Fin P.k} (hne : i₁ ≠ i₂) {p : ℕ}
    (h1 : p ∈ P_i P i₁) (h2 : p ∈ P_i P i₂) : False :=
  Finset.disjoint_left.mp
    (KcShiftReg.markSetR_disjoint (hyp_family P hP) (by norm_num) (Lg_pos P hP) hne) h1 h2

theorem C_set_props (hP : HypR P) {c : ℕ} (hc : c ∈ C_set P) :
    1 ≤ c ∧ c ≤ 8 * P.D * P.Y ∧ Squarefree c ∧ Nat.Coprime c P.N.natAbs := by
  obtain ⟨hIcc, S, hS, hc_eq⟩ := Finset.mem_filter.mp hc
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨h1, h2, ?_⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin P.k)) : Set (Fin P.k)) S := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact G6_mark_disjoint P hP hne
      ((Finset.mem_powersetCard.mp (hS j₁)).1 hp1)
      ((Finset.mem_powersetCard.mp (hS j₂)).1 hp2)
  have hc_U : c = ∏ p ∈ Finset.univ.biUnion S, p := by
    rw [hc_eq, Finset.prod_biUnion hdisj]
  have hU : ∀ p ∈ Finset.univ.biUnion S, p.Prime ∧ ¬ p ∣ P.N.natAbs := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, -, hpS⟩
    have hm := (mem_P_i P).mp ((Finset.mem_powersetCard.mp (hS j)).1 hpS)
    exact ⟨hm.2.1, hm.2.2.2.2⟩
  obtain ⟨hsq, -⟩ := G6_squarefree_prod_distinct_primes (Finset.univ.biUnion S) id
    (fun p hp => (hU p hp).1) (fun _ _ _ _ h => h)
  refine ⟨?_, ?_⟩
  · rw [hc_U]; simpa using hsq
  · rw [hc_U]
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hU p hp).1.coprime_iff_not_dvd.mpr (hU p hp).2

/-! ## G7. The walk bijection at a fixed base triple -/

theorem G7_mem_S_fiber_iff {α : ℕ} {x : (ℕ × ℕ) × ℕ} :
    x ∈ S_fiber P α ↔ (x.1 ∈ B_D P ∧ inFiber P α x.1) ∧ x.2 ∈ x.1.1.divisors ∧
      x.2 ≤ 8 * P.D * P.Y ∧ isProdCard P (JJ P + 1) x.2 := by
  obtain ⟨v, c⟩ := x
  simp only [S_fiber, KcShiftReg.stateSetR, B_D, inFiber, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨v', ⟨hv', hf⟩, c', ⟨hc', hle, hpc⟩, rfl, rfl⟩
    exact ⟨⟨hv', hf⟩, hc', hle, hpc⟩
  · rintro ⟨⟨hv, hf⟩, hc, hle, hpc⟩
    exact ⟨v, ⟨hv, hf⟩, c, ⟨hc, hle, hpc⟩, rfl, rfl⟩

theorem G7_mem_Gam_iff {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} :
    γ ∈ Gam P ↔ (∀ j, γ j ∈ WC P) ∧ validLoop P γ := by
  unfold Gam
  rw [Finset.mem_filter, Fintype.mem_piFinset]

theorem G7_mem_WC_iff {u : (ℤ × ℤ) × ℕ} :
    u ∈ WC P ↔ ((-(W_bound P) ≤ u.1.1 ∧ u.1.1 ≤ W_bound P) ∧
      (-(W_bound P) ≤ u.1.2 ∧ u.1.2 ≤ W_bound P) ∧ Int.gcd u.1.1 u.1.2 = 1) ∧
      ((1 ≤ u.2 ∧ u.2 ≤ 8 * P.D * P.Y) ∧ isProdCard P (JJ P + 1) u.2) := by
  unfold WC primW C_set
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
  tauto

theorem G7_zero_eq : (0 : Fin (2 * RR P + 1)) = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by simp)

theorem G7_RR_pos : 0 < RR P := by
  unfold RR
  exact Nat.two_pow_pos _

theorem liftWalk_mem_FW (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condT P t γ) :
    liftWalk P t γ ∈ FW P t := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, hdvd⟩ := hc
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_, ?_⟩
  · have hbox := (hreg j).1
    obtain ⟨⟨-, -, hgcd⟩, ⟨⟨-, hle⟩, hpc⟩⟩ := (G7_mem_WC_iff P).mp (hpi j)
    obtain ⟨h1, h2, hB⟩ := (vtx_mem_BD_iff P hP ht (γ j).1).mpr hbox
    have hpos := vtx_pos_of_boxSet P hP ht hbox
    have hfib := vtx_inFiber P hP ht hgcd h1 h2
    refine (G7_mem_S_fiber_iff P).mpr ⟨⟨hB, hfib⟩, ?_, hle, hpc⟩
    show (γ j).2 ∈ (vtx P t (γ j).1).1.toNat.divisors
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    have h3 : (((vtx P t (γ j).1).1.toNat : ℕ) : ℤ) = (vtx P t (γ j).1).1 := Int.toNat_of_nonneg h1
    have h4 := hdvd j
    rw [← h3] at h4
    exact Int.natCast_dvd_natCast.mp h4
  · show toNat2 (vtx P t (γ 0).1) = t.2
    rw [G7_zero_eq P, hvl.1, vtx_one_zero, G7_toNat2_natCast]
  · show toNat2 (vtx P t (γ (Fin.last (2 * RR P))).1) = t.2
    have h := hvl.2.1
    rw [show (Fin.last (2 * RR P)) = ⟨2 * RR P, Nat.lt_succ_self _⟩ from rfl, h, vtx_one_zero,
      G7_toNat2_natCast]

theorem walkWt_liftWalk (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) (hc : condT P t γ) :
    walkWt P t (liftWalk P t γ) = ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) := by
  obtain ⟨hpi, hvl⟩ := (G7_mem_Gam_iff P).mp hγ
  obtain ⟨hreg, -⟩ := hc
  have key : ∀ i, Int.gcd (γ i).1.1 (γ i).1.2 = 1 ∧ 0 < (vtx P t (γ i).1).1 ∧
      0 < (vtx P t (γ i).1).2 ∧ goodState P (γ i).2 (r_rel (γ i).1 (r_fib P t.1 t.2)) ∧
      Nat.Coprime (γ i).2 P.N.natAbs := by
    intro i
    obtain ⟨⟨-, -, hgcd⟩, hC⟩ := (G7_mem_WC_iff P).mp (hpi i)
    have hCs : (γ i).2 ∈ C_set P := by
      unfold C_set
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hC.1, hC.2⟩
    have hpos := vtx_pos_of_boxSet P hP ht (hreg i).1
    exact ⟨hgcd, hpos.1, hpos.2, (hreg i).2, (C_set_props P hP hCs).2.2.2⟩
  unfold walkWt
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨hw, h1, h2, hg, hcop⟩ := key j.castSucc
  obtain ⟨hw', h1', h2', hg', -⟩ := key j.succ
  have hstep : stepCond P ((γ j.castSucc).1, (γ j.castSucc).2) ((γ j.succ).1, (γ j.succ).2) :=
    hvl.2.2.1 j
  show K_A P t.1 (toNat2 (vtx P t (γ j.castSucc).1), (γ j.castSucc).2)
      (toNat2 (vtx P t (γ j.succ).1), (γ j.succ).2) = _
  rw [K_A_vtx P hP ht _ _ _ _ hw hw' h1 h2.le h1' h2'.le, ite_eq_left ⟨hg, hg'⟩,
    K_T_vtx P hP ht _ _ _ _ h1.le h2.le h1'.le h2'.le hcop, ite_eq_left hstep]

theorem liftWalk_injOn (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    Set.InjOn (liftWalk P t) {γ | condT P t γ} := by
  intro γ₁ h₁ γ₂ h₂ heq
  funext j
  have hj := congrFun heq j
  simp only [liftWalk, toNat2, Prod.mk.injEq] at hj
  obtain ⟨⟨hx, hy⟩, hc⟩ := hj
  have p1 := vtx_pos_of_boxSet P hP ht (h₁.1 j).1
  have p2 := vtx_pos_of_boxSet P hP ht (h₂.1 j).1
  have hvv : vtx P t (γ₁ j).1 = vtx P t (γ₂ j).1 := by
    have e1 := Int.toNat_of_nonneg p1.1.le
    have e2 := Int.toNat_of_nonneg p1.2.le
    have e3 := Int.toNat_of_nonneg p2.1.le
    have e4 := Int.toNat_of_nonneg p2.2.le
    refine Prod.ext ?_ ?_
    · rw [← e1, ← e3, hx]
    · rw [← e2, ← e4, hy]
  exact Prod.ext (vtx_injective P hP ht hvv) hc

theorem relEdge_ne_zero_t (hP : HypR P) {u u' : (ℤ × ℤ) × ℕ} (hst : stepCond P u u')
    (h : relEdge P u u' ≠ 0) :
    -(5 * (P.Y : ℤ)) ≤ tStep u u' ∧ tStep u u' ≤ 5 * (P.Y : ℤ) := by
  unfold relEdge at h
  have h1 := right_ne_zero_of_mul h
  unfold H_min_rel KcShiftTII.HminRel at h1
  have h2 := left_ne_zero_of_mul h1
  have hψ : P.ψ ((((-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) : ℤ) : ℝ) /
      (P.Y : ℝ)) ≠ 0 := by
    intro h0
    apply h2
    simp only [h0, Complex.ofReal_zero]
  have hneg : (-(u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) / (Nat.gcd u.2 u'.2 : ℤ) = -tStep u u' :=
    Int.neg_ediv_of_dvd hst.2.2.2.2
  rw [hneg] at hψ
  have hY : (0 : ℝ) < (P.Y : ℝ) := by exact_mod_cast hP.hY1
  have hlt : |(((-tStep u u' : ℤ)) : ℝ) / (P.Y : ℝ)| < 5 := by
    by_contra hc
    exact hψ (hP.hψ5 _ (not_lt.mp hc))
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY, abs_lt] at hlt
  push_cast at hlt
  obtain ⟨hl1, hl2⟩ := hlt
  constructor
  · have : (-(5 * (P.Y : ℝ))) ≤ (tStep u u' : ℝ) := by linarith
    exact_mod_cast this
  · have : (tStep u u' : ℝ) ≤ 5 * (P.Y : ℝ) := by linarith
    exact_mod_cast this

theorem exists_of_walkWt_ne_zero (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ' : Fin (2 * RR P + 1) → (ℕ × ℕ) × ℕ} (hγ' : γ' ∈ FW P t) (hne : walkWt P t γ' ≠ 0) :
    ∃ γ ∈ Gam P, condT P t γ ∧ liftWalk P t γ = γ' := by
  obtain ⟨hpi, h0, hlast⟩ := Finset.mem_filter.mp hγ'
  rw [Fintype.mem_piFinset] at hpi
  have hS := fun j => (G7_mem_S_fiber_iff P).mp (hpi j)
  have hex : ∀ j, ∃ w : ℤ × ℤ, Int.gcd w.1 w.2 = 1 ∧
      vtx P t w = (((γ' j).1.1 : ℤ), ((γ' j).1.2 : ℤ)) :=
    fun j => vtx_surj P hP ht (hS j).1.2
  choose w hw using hex
  have hne0 : ∀ j, (γ' j).1.1 ≠ 0 := fun j => (Nat.mem_divisors.mp (hS j).2.1).2
  have hcdvd : ∀ j, (γ' j).2 ∣ (γ' j).1.1 := fun j => (Nat.mem_divisors.mp (hS j).2.1).1
  have hv1 : ∀ j, (vtx P t (w j)).1 = ((γ' j).1.1 : ℤ) := fun j => by rw [(hw j).2]
  have hv2 : ∀ j, (vtx P t (w j)).2 = ((γ' j).1.2 : ℤ) := fun j => by rw [(hw j).2]
  have hvtx1 : ∀ j, 0 < (vtx P t (w j)).1 := fun j => by
    rw [hv1 j]; exact_mod_cast Nat.pos_of_ne_zero (hne0 j)
  have hvtx2 : ∀ j, 0 ≤ (vtx P t (w j)).2 := fun j => by
    rw [hv2 j]; exact Int.natCast_nonneg _
  have htoNat : ∀ j, toNat2 (vtx P t (w j)) = (γ' j).1 := fun j => by
    rw [(hw j).2, G7_toNat2_natCast]
  have hbox : ∀ j, phi P t ∈ boxSet (P.N : ℝ) (bden P) (w j) :=
    fun j => (vtx_mem_BD_iff P hP ht (w j)).mp
      ⟨(hvtx1 j).le, hvtx2 j, by rw [htoNat j]; exact (hS j).1.1⟩
  have hC : ∀ j, (γ' j).2 ∈ C_set P := fun j => by
    unfold C_set
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, (hS j).2.2.1⟩, (hS j).2.2.2⟩
    exact Nat.pos_of_mem_divisors (hS j).2.1
  have hcop : ∀ j, Nat.Coprime (γ' j).2 P.N.natAbs := fun j => (C_set_props P hP (hC j)).2.2.2
  have hγ'eq : ∀ j, γ' j = (toNat2 (vtx P t (w j)), (γ' j).2) := fun j => by
    rw [htoNat j]
  have hedge : ∀ j : Fin (2 * RR P),
      goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
      goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2)) ∧
      stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ∧
      relEdge P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2) ≠ 0 := by
    intro j
    have h : K_A P t.1 (γ' j.castSucc) (γ' j.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
    rw [hγ'eq j.castSucc, hγ'eq j.succ,
      K_A_vtx P hP ht _ _ _ _ (hw _).1 (hw _).1 (hvtx1 _) (hvtx2 _) (hvtx1 _) (hvtx2 _)] at h
    by_cases hg : goodState P (γ' j.castSucc).2 (r_rel (w j.castSucc) (r_fib P t.1 t.2)) ∧
        goodState P (γ' j.succ).2 (r_rel (w j.succ) (r_fib P t.1 t.2))
    · rw [ite_eq_left hg, K_T_vtx P hP ht _ _ _ _ (hvtx1 _).le (hvtx2 _) (hvtx1 _).le (hvtx2 _)
        (hcop _)] at h
      by_cases hs : stepCond P (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      · rw [ite_eq_left hs] at h
        exact ⟨hg.1, hg.2, hs, h⟩
      · rw [ite_eq_right hs] at h
        exact absurd rfl h
    · rw [ite_eq_right hg] at h
      exact absurd rfl h
  have hgood : ∀ i, goodState P (γ' i).2 (r_rel (w i) (r_fib P t.1 t.2)) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact (hedge j).1
    · have hR := G7_RR_pos P
      have hj : (⟨2 * RR P - 1, by omega⟩ : Fin (2 * RR P)).succ = Fin.last (2 * RR P) :=
        Fin.ext (by simp; omega)
      have := (hedge ⟨2 * RR P - 1, by omega⟩).2.1
      rwa [hj] at this
  have hw0 : ∀ i, (γ' i).1 = t.2 → w i = (1, 0) := by
    intro i hi
    apply vtx_injective P hP ht
    rw [vtx_one_zero, (hw i).2, hi]
  have hwb : ∀ j, |(w j).1| ≤ W_bound P ∧ |(w j).2| ≤ W_bound P := by
    have hx := G4_x_pos P hP ht
    have hxR : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hx
    obtain ⟨-, ⟨hx1, hx2⟩, -⟩ := G3_base_mem P ht
    have hr0 : 0 ≤ (x0Of P t : ℝ) / (t.2.1 : ℝ) := by positivity
    have hr1 : (x0Of P t : ℝ) / (t.2.1 : ℝ) < 1 := by
      rw [div_lt_one hxR]; exact_mod_cast (x0Of_spec P hP ht).1
    have hτ : ∀ i, 1 / 16 ≤ ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) ∧
        ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) ≤ 16 := by
      intro i
      have hX := (hS i).1.1
      simp only [B_D, KcShiftTII.boxD, Finset.mem_product, Finset.mem_Icc] at hX
      obtain ⟨⟨hX1, hX2⟩, -⟩ := hX
      have hXR : ((w i).1 : ℝ) * (t.2.1 : ℝ) + ((w i).2 : ℝ) * (x0Of P t : ℝ) =
          ((γ' i).1.1 : ℝ) := by
        have := hv1 i
        simp only [vtx] at this
        exact_mod_cast this
      have e : ((w i).1 : ℝ) + (x0Of P t : ℝ) / (t.2.1 : ℝ) * ((w i).2 : ℝ) =
          ((γ' i).1.1 : ℝ) / (t.2.1 : ℝ) := by
        rw [← hXR]; field_simp
      have a1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ ((γ' i).1.1 : ℝ) := by exact_mod_cast hX1
      have a2 : ((γ' i).1.1 : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by exact_mod_cast hX2
      have b1 : ((P.D * P.Y * P.M : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hx1
      have b2 : (t.2.1 : ℝ) ≤ ((16 * P.D * P.Y * P.M : ℕ) : ℝ) := by exact_mod_cast hx2
      have e16 : ((16 * P.D * P.Y * P.M : ℕ) : ℝ) = 16 * ((P.D * P.Y * P.M : ℕ) : ℝ) := by
        push_cast; ring
      rw [e16] at a2 b2
      rw [e]
      constructor
      · rw [le_div_iff₀ hxR]; linarith
      · rw [div_le_iff₀ hxR]; linarith
    have hdet : ∀ j : Fin (2 * RR P), |(w j.castSucc).1 * (w j.succ).2 -
        (w j.castSucc).2 * (w j.succ).1| < 10 * ((P.D * P.Y : ℕ) : ℤ) := by
      intro j
      obtain ⟨-, -, hs, hre⟩ := hedge j
      obtain ⟨ht1, ht2⟩ := relEdge_ne_zero_t P hP hs hre
      have hd2 := hs.2.2.2.1
      have hdet' := Int.mul_ediv_cancel' hs.2.2.2.2
      set d := Nat.gcd (γ' j.castSucc).2 (γ' j.succ).2
      set tt := tStep (w j.castSucc, (γ' j.castSucc).2) (w j.succ, (γ' j.succ).2)
      have htt : |tt| ≤ 5 * (P.Y : ℤ) := abs_le.mpr ⟨ht1, ht2⟩
      have hdl : (d : ℤ) + 1 ≤ 2 * (P.D : ℤ) := by exact_mod_cast hd2
      have hY1 : (1 : ℤ) ≤ (P.Y : ℤ) := by exact_mod_cast hP.hY1
      have e : (w j.castSucc).1 * (w j.succ).2 - (w j.castSucc).2 * (w j.succ).1 = (d : ℤ) * tt :=
        hdet'.symm
      rw [e, abs_mul, Nat.abs_cast]
      push_cast
      have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
      nlinarith [abs_nonneg tt]
    have hDY : 1 ≤ P.D * P.Y := Nat.mul_pos hP.hD1 hP.hY1
    have h0' : w ⟨0, by omega⟩ = (1, 0) := hw0 _ (by rw [← G7_zero_eq P]; exact h0)
    have hL' : w ⟨2 * RR P, by omega⟩ = (1, 0) := hw0 _ hlast
    intro j
    have hb := loop_bound (P.D * P.Y) (RR P) _ hDY (G7_RR_pos P) hr0 hr1 w h0' hL' hτ hdet j
    have eW : W_bound P = 2 ^ 18 * (RR P : ℤ) * ((P.D * P.Y : ℕ) : ℤ) := by
      unfold W_bound KcShiftTII.Wpar; push_cast; ring
    rw [eW]
    exact hb
  refine ⟨fun j => (w j, (γ' j).2), ?_, ⟨fun j => ⟨hbox j, hgood j⟩, fun j => ?_⟩, ?_⟩
  · refine (G7_mem_Gam_iff P).mpr ⟨fun j => ?_, ?_, ?_, fun j => (hedge j).2.2.1, ?_⟩
    · obtain ⟨hb1, hb2⟩ := hwb j
      obtain ⟨hC1, hC2⟩ := Finset.mem_filter.mp (hC j)
      refine (G7_mem_WC_iff P).mpr ⟨⟨abs_le.mp hb1, abs_le.mp hb2, (hw j).1⟩,
        Finset.mem_Icc.mp hC1, hC2⟩
    · show w ⟨0, Nat.succ_pos _⟩ = (1, 0)
      apply hw0
      rw [← G7_zero_eq P]
      exact h0
    · show w ⟨2 * RR P, Nat.lt_succ_self _⟩ = (1, 0)
      exact hw0 _ hlast
    · intro p hp j₁ j₂ hd1 hd2
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hi
      have hx1 : (p : ℤ) ∣ (vtx P t (w j₁)).1 := by
        rw [hv1 j₁]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd1 (hcdvd j₁))
      have hx2 : (p : ℤ) ∣ (vtx P t (w j₂)).1 := by
        rw [hv1 j₂]; exact Int.natCast_dvd_natCast.mpr (dvd_trans hd2 (hcdvd j₂))
      have hdet := vtx_det P hP ht (w j₁) (w j₂)
      have hmul : (p : ℤ) ∣ -P.N * ((w j₁).1 * (w j₂).2 - (w j₁).2 * (w j₂).1) := by
        rw [← hdet]
        exact dvd_sub (dvd_mul_of_dvd_left hx1 _) (dvd_mul_of_dvd_right hx2 _)
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
      rcases hpZ.dvd_or_dvd hmul with h | h
      · exfalso
        rw [dvd_neg] at h
        have hpH : p ∣ P.N.natAbs := Int.natCast_dvd.mp h
        have hcp : Nat.Coprime p P.N.natAbs := Nat.Coprime.coprime_dvd_left hd1 (hcop j₁)
        exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcp hpH)
      · exact h
  · show ((γ' j).2 : ℤ) ∣ (vtx P t (w j)).1
    rw [hv1 j]
    exact Int.natCast_dvd_natCast.mpr (hcdvd j)
  · funext j
    show (toNat2 (vtx P t (w j)), (γ' j).2) = γ' j
    rw [htoNat j]

/-! ## G8. `T_R` as a sum over relative loops -/

theorem walk_sum_eq (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P) :
    ∑ γ' ∈ FW P t, walkWt P t γ' =
      ∑ γ ∈ Gam P, if condT P t γ then
        ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) else 0 := by
  have hcond : ∀ γ ∈ Gam P,
      (if condT P t γ then ∏ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) else 0) ≠ 0 →
        condT P t γ := by
    intro γ _ hne
    by_contra hc
    exact hne (ite_eq_right hc)
  symm
  refine Finset.sum_bij_ne_zero (fun γ _ _ => liftWalk P t γ) ?_ ?_ ?_ ?_
  · intro γ hγ hne
    exact liftWalk_mem_FW P hP ht hγ (hcond γ hγ hne)
  · intro γ₁ h₁ h₁' γ₂ h₂ h₂' heq
    exact liftWalk_injOn P hP ht (hcond γ₁ h₁ h₁') (hcond γ₂ h₂ h₂') heq
  · intro γ' hγ' hne
    obtain ⟨γ, hγ, hc, rfl⟩ := exists_of_walkWt_ne_zero P hP ht hγ' hne
    refine ⟨γ, hγ, ?_, rfl⟩
    rw [ite_eq_left hc, ← walkWt_liftWalk P hP ht hγ hc]
    exact hne
  · intro γ hγ hne
    have hc := hcond γ hγ hne
    rw [ite_eq_left hc, walkWt_liftWalk P hP ht hγ hc]

theorem condT_iff (hP : HypR P) {t : ℕ × ℕ × ℕ} (ht : t ∈ Base P)
    {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    condT P t γ ↔ (t ∈ Xg P γ ∧ phi P t ∈ Region P (P.N : ℝ) γ) := by
  obtain ⟨hpi, hv⟩ := Finset.mem_filter.mp hγ
  have hWC : ∀ j, γ j ∈ WC P := fun j => Fintype.mem_piFinset.mp hpi j
  have hprim : ∀ j, Int.gcd (γ j).1.1 (γ j).1.2 = 1 := fun j =>
    (Finset.mem_filter.mp (Finset.mem_product.mp (hWC j)).1).2
  have hsq : ∀ j, Squarefree (γ j).2 := fun j =>
    (C_set_props P hP (Finset.mem_product.mp (hWC j)).2).2.2.1
  have hline := dvd_iff_line γ hprim hsq hv.2.2.2 (t.2.1 : ℤ) (x0Of P t : ℤ)
  have hXg : t ∈ Xg P γ ↔ ∀ p ∈ Pset γ,
      (p : ℤ) ∣ apOf γ p * (t.2.1 : ℤ) + bpOf γ p * (x0Of P t : ℤ) := by
    unfold Xg
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
  have hvtx : ∀ j, (vtx P t (γ j).1).1 = (γ j).1.1 * (t.2.1 : ℤ) + (γ j).1.2 * (x0Of P t : ℤ) :=
    fun j => rfl
  constructor
  · rintro ⟨hR, hd⟩
    refine ⟨hXg.mpr (hline.mp fun j => ?_), hR⟩
    rw [← hvtx j]
    exact hd j
  · rintro ⟨hX, hR⟩
    refine ⟨hR, fun j => ?_⟩
    rw [hvtx j]
    exact hline.mpr (hXg.mp hX) j

theorem TR_eq (hP : HypR P) : T_R P = ∑ γ ∈ Gam P, wt P γ * ((cnt P (P.N : ℝ) γ : ℕ) : ℂ) := by
  rw [TR_walks P]
  have step1 : ∀ t ∈ Base P, (κ_J P : ℂ) * ∑ γ' ∈ FW P t, walkWt P t γ' =
      ∑ γ ∈ Gam P, if t ∈ (Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ) then wt P γ else 0 := by
    intro t ht
    rw [walk_sum_eq P hP ht, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun γ hγ => ?_)
    have hiff : condT P t γ ↔ t ∈ (Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ) := by
      rw [condT_iff P hP ht hγ, Finset.mem_filter]
    by_cases h : condT P t γ
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h')), mul_zero]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  have hsub : (Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ) ⊆ Base P := fun t ht =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  rfl

theorem cnt_eq_inter (hP : HypR P) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    cnt P (P.N : ℝ) γ = ((Xg P γ).filter (fun t => phi P t ∈ Region P (P.N : ℝ) γ ∩ bigBox)).card := by
  unfold cnt
  congr 1
  refine Finset.filter_congr (fun t ht => ?_)
  have hB : t ∈ Base P := (Finset.mem_filter.mp ht).1
  exact ⟨fun h => ⟨h, phi_mem_bigBox P hP hB⟩, fun h => h.1⟩

/-! ## G9. `avgM` as a sum of volumes -/

theorem M_R_eq (s t r : ℝ) :
    M_R P s t r = ∑ γ ∈ Gam P, if (s, t, r) ∈ Region P (P.N : ℝ) γ then
      (ChowlaMT.rho γ : ℂ) * wt P γ else 0 := by
  rw [← Finset.sum_filter]
  unfold M_R KcShiftReg.MRSR
  apply Finset.sum_congr
  · ext γ
    have hrel : ∀ (sc : (ℤ × ℤ) × ℕ),
        sc ∈ KcShiftReg.relStatesSR P.x P.N P.k P.lam (JJ P) P.D P.Y P.M P.N₀ (W_bound P) s t r ↔
          ((sc.1.1 ∈ Finset.Icc (-W_bound P) (W_bound P) ∧
            sc.1.2 ∈ Finset.Icc (-W_bound P) (W_bound P)) ∧
            Int.gcd sc.1.1 sc.1.2 = 1 ∧
            1 ≤ s * ((sc.1.1 : ℝ) + r * (sc.1.2 : ℝ)) ∧
            s * ((sc.1.1 : ℝ) + r * (sc.1.2 : ℝ)) ≤ 16 ∧
            1 ≤ t * ((sc.1.1 : ℝ) + r * (sc.1.2 : ℝ)) -
              ((P.N : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (sc.1.2 : ℝ) ∧
            t * ((sc.1.1 : ℝ) + r * (sc.1.2 : ℝ)) -
              ((P.N : ℝ) / (((P.D * P.Y * P.M : ℕ) : ℝ) * (P.N₀ : ℝ) * s)) * (sc.1.2 : ℝ) ≤ 2) ∧
          (sc.2 ∈ Finset.Icc 1 (8 * P.D * P.Y) ∧ isProdCard P (JJ P + 1) sc.2) ∧
          goodState P sc.2 (r_rel sc.1 r) := by
      intro sc
      unfold KcShiftReg.relStatesSR
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_product,
        Finset.mem_filter]
      exact and_assoc
    simp only [Finset.mem_filter, Fintype.mem_piFinset, hrel, Gam, WC, primW, C_set,
      Finset.mem_product, Region, boxSet, bden, Set.mem_ofPred_eq, goodState, isProdCard,
      validLoop, forall_and]
    tauto
  · intro γ _
    simp only [ChowlaMT.rho, wt, Pset, relEdge, κ_J, KcShiftReg.kappaJR, H_min_rel, Vp]
    push_cast
    ring

theorem G9b_goodState_measurable (c : ℕ) : Measurable (fun r : ℝ => goodState P c r) := by
  have hd := G9b_distInt_measurable
  unfold goodState KcShiftReg.goodStateR
  refine Measurable.and ?_ ?_
  · refine Measurable.forall fun b => Measurable.imp measurable_const ?_
    refine Measurable.forall fun l => Measurable.imp measurable_const ?_
    exact G9b_lt measurable_const (hd.comp (measurable_const.mul measurable_id'))
  · refine Measurable.forall fun I => ?_
    refine Measurable.forall fun hI => ?_
    dsimp only
    refine G9b_le ?_ measurable_const
    refine G9b_sumfilter _ _ _ (fun Tf => ?_)
    refine Measurable.exists fun d₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun d₂ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₁ => Measurable.and measurable_const ?_
    refine Measurable.exists fun Z₂ => Measurable.and measurable_const ?_
    refine Measurable.and measurable_const ?_
    exact G9b_lt (hd.comp (measurable_const.mul measurable_id')) measurable_const

theorem Region_measurable (a : ℝ) (γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :
    MeasurableSet (Region P a γ) := by
  unfold Region
  refine measurableSet_setOfPred.mpr (Measurable.forall fun j => Measurable.and ?_ ?_)
  · exact measurable_mem.mpr (G9b_boxSet_measurable _ _ _)
  · exact (G9b_goodState_measurable P _).comp
      ((G9b_r_rel_measurable _).comp (measurable_snd.snd))

theorem avgM_eq :
    avgM P = ∑ γ ∈ Gam P, wt P γ *
      (((6 / Real.pi ^ 2 * ChowlaMT.rho γ *
        (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal : ℝ)) : ℂ) := by
  have h := iter_integral_indicator (Gam P) (Region P (P.N : ℝ))
    (fun γ _ => Region_measurable P _ γ) (fun γ => (ChowlaMT.rho γ : ℂ) * wt P γ)
  unfold avgM
  simp only [M_R_eq P]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  push_cast
  ring

theorem error_decomp (hP : HypR P) :
    ‖T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) - avgM P‖ ≤
      ∑ γ ∈ Gam P, ‖wt P γ‖ * |((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal| := by
  have hZ : (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) =
      ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) := by
    unfold Areal
    push_cast
    ring
  rw [TR_eq P hP, avgM_eq P, hZ, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  have e : wt P γ * ((cnt P (P.N : ℝ) γ : ℕ) : ℂ) / ((Areal P * (P.N₀ : ℝ) : ℝ) : ℂ) -
      wt P γ * (((6 / Real.pi ^ 2 * ChowlaMT.rho γ *
        (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal : ℝ)) : ℂ) =
      wt P γ * ((((cnt P (P.N : ℝ) γ : ℕ) : ℝ) / (Areal P * (P.N₀ : ℝ)) -
        6 / Real.pi ^ 2 * ChowlaMT.rho γ *
          (MeasureTheory.volume (Region P (P.N : ℝ) γ ∩ bigBox)).toReal : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ## C2-C4. Path and modulus counting -/

noncomputable section

def nextSt (r : ℝ) (u : (ℤ × ℤ) × ℕ) : Finset ((ℤ × ℤ) × ℕ) :=
  (WC P).filter (fun u' => u ∈ WC P ∧ inWin r u.1 ∧ inWin r u'.1 ∧ stepCond P u u' ∧
    -(5 * (P.Y : ℤ)) ≤ tStep u u' ∧ tStep u u' ≤ 5 * (P.Y : ℤ))

def Gn : ℕ := 64 * (W_bound P).toNat

def GamNZ : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Gam P).filter (fun γ => wt P γ ≠ 0 ∧ (Region P (P.N : ℝ) γ ∩ bigBox).Nonempty)

def S0 : Finset ((ℤ × ℤ) × ℕ) := (WC P).filter (fun u => u.1 = (1, 0))

def PathsAt (m : ℕ) : Finset (Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ) :=
  (Fintype.piFinset (fun _ : Fin (2 * RR P + 1) => WC P)).filter
    (fun γ => γ 0 ∈ S0 P ∧ ∀ j : Fin (2 * RR P),
      γ j.succ ∈ nextSt P ((m : ℝ) / (Gn P : ℝ)) (γ j.castSucc))

def Kst : ℕ := (3 * P.Y + 1) * (3 * P.Y + 1) * (10 * P.Y + 1) * 544

end

theorem card_A_Y_le : (A_Y P).card ≤ 3 * P.Y + 1 := by
  have h : A_Y P ⊆ Finset.Icc P.Y (4 * P.Y) := by
    unfold A_Y KcShiftReg.AYR
    exact Finset.filter_subset _ _
  refine (Finset.card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem card_nextSt_le (r : ℝ) (u : (ℤ × ℤ) × ℕ) (hu : u ∈ WC P) :
    (nextSt P r u).card ≤ Kst P := by
  obtain ⟨hw, hc⟩ := Finset.mem_product.mp hu
  have hwp : Int.gcd u.1.1 u.1.2 = 1 := (Finset.mem_filter.mp hw).2
  have hc1 : 1 ≤ u.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  let f : (ℤ × ℤ) × ℕ → (ℕ × ℕ) × (ℤ × ℤ) := fun u' =>
    ((u.2 / Nat.gcd u.2 u'.2, u'.2 / Nat.gcd u.2 u'.2), (tStep u u', ⌊32 * tau r u'.1⌋))
  have hmaps : ∀ u' ∈ nextSt P r u, f u' ∈ (A_Y P ×ˢ A_Y P) ×ˢ
      (Finset.Icc (-(5 * (P.Y : ℤ))) (5 * (P.Y : ℤ)) ×ˢ Finset.Icc (1 : ℤ) 544) := by
    intro u' hu'
    obtain ⟨-, -, -, hwin', hst, ht1, ht2⟩ := Finset.mem_filter.mp hu'
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hst.1, hst.2.1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, floor_window hwin'.1 hwin'.2⟩⟩
  have hinj : Set.InjOn f (nextSt P r u : Set ((ℤ × ℤ) × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨-, -, hwin, -, hstx, -, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, -, -, -, hsty, -, -⟩ := Finset.mem_filter.mp hy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨hb, ha⟩, ht, hfl⟩ := hxy
    have hdx : Nat.gcd u.2 x.2 ∣ u.2 := Nat.gcd_dvd_left _ _
    have hdy : Nat.gcd u.2 y.2 ∣ u.2 := Nat.gcd_dvd_left _ _
    have hd : Nat.gcd u.2 x.2 = Nat.gcd u.2 y.2 := by
      rw [← Nat.div_div_self hdx (by omega), ← Nat.div_div_self hdy (by omega), hb]
    have hc : x.2 = y.2 := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right u.2 x.2),
        ← Nat.mul_div_cancel' (Nat.gcd_dvd_right u.2 y.2), ha, hd]
    have hdetx : u.1.1 * x.1.2 - u.1.2 * x.1.1 = (Nat.gcd u.2 x.2 : ℤ) * tStep u x :=
      (Int.mul_ediv_cancel' hstx.2.2.2.2).symm
    have hdety : u.1.1 * y.1.2 - u.1.2 * y.1.1 = (Nat.gcd u.2 y.2 : ℤ) * tStep u y :=
      (Int.mul_ediv_cancel' hsty.2.2.2.2).symm
    have hdet0 : u.1.1 * (x.1.2 - y.1.2) - u.1.2 * (x.1.1 - y.1.1) = 0 := by
      rw [hd] at hdetx
      rw [ht] at hdetx
      linear_combination hdetx - hdety
    obtain ⟨n, hn1, hn2⟩ := coset_of_det (v := (x.1.1 - y.1.1, x.1.2 - y.1.2)) hwp hdet0
    have htau : tau r x.1 - tau r y.1 = (n : ℝ) * tau r u.1 := by
      unfold tau
      have e1 : (x.1.1 : ℝ) - (y.1.1 : ℝ) = (n : ℝ) * (u.1.1 : ℝ) := by exact_mod_cast hn1
      have e2 : (x.1.2 : ℝ) - (y.1.2 : ℝ) = (n : ℝ) * (u.1.2 : ℝ) := by exact_mod_cast hn2
      linear_combination e1 + r * e2
    have habs := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have hn0 : n = 0 := by
      by_contra hne
      have hn1' : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have h32 : (1 : ℝ) ≤ 32 * tau r u.1 := by linarith [hwin.1]
      have : 32 * tau r x.1 - 32 * tau r y.1 = (n : ℝ) * (32 * tau r u.1) := by
        linear_combination 32 * htau
      rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 32 * tau r u.1)] at habs
      nlinarith
    subst hn0
    exact Prod.ext (Prod.ext (by linarith) (by linarith)) hc
  unfold Kst
  calc (nextSt P r u).card ≤ ((A_Y P ×ˢ A_Y P) ×ˢ
        (Finset.Icc (-(5 * (P.Y : ℤ))) (5 * (P.Y : ℤ)) ×ˢ Finset.Icc (1 : ℤ) 544)).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ = (A_Y P).card * (A_Y P).card * ((10 * P.Y + 1) * 544) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Int.card_Icc,
          Int.card_Icc]
        congr 2
        omega
    _ ≤ (3 * P.Y + 1) * (3 * P.Y + 1) * ((10 * P.Y + 1) * 544) := by
        gcongr <;> exact card_A_Y_le P
    _ = _ := by ring

theorem C_set_card_le : (C_set P).card ≤ 8 * P.D * P.Y := by
  have h : C_set P ⊆ Finset.Icc 1 (8 * P.D * P.Y) := by
    unfold C_set
    exact Finset.filter_subset _ _
  refine (Finset.card_le_card h).trans ?_
  rw [Nat.card_Icc]
  omega

theorem mem_A_Y_bounds {a : ℕ} (ha : a ∈ A_Y P) : P.Y ≤ a ∧ a ≤ 4 * P.Y := by
  unfold A_Y KcShiftReg.AYR at ha
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1

theorem Sg_dvd_walk {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (_hγ : γ ∈ Gam P) :
    ∀ m (hm : m < 2 * RR P + 1), (γ ⟨m, hm⟩).2 ∣ (γ 0).2 * ∏ j ∈ Finset.range m,
      (if h : j < 2 * RR P then
        (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2 /
          Nat.gcd (γ (⟨j, h⟩ : Fin (2 * RR P)).castSucc).2 (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2
      else 1) := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [Finset.prod_range_zero, mul_one]
    exact dvd_of_eq (congrArg (fun i => (γ i).2) (Fin.ext rfl))
  | succ m ih =>
    intro hm
    have hm' : m < 2 * RR P := by omega
    rw [Finset.prod_range_succ, dite_eq_left hm', ← mul_assoc]
    have h1 := ih (by omega)
    set j : Fin (2 * RR P) := ⟨m, hm'⟩
    have ec : γ j.castSucc = γ ⟨m, by omega⟩ := congrArg γ (Fin.ext rfl)
    have es : γ j.succ = γ ⟨m + 1, hm⟩ := congrArg γ (Fin.ext rfl)
    rw [ec, es] at *
    have hstep : (γ ⟨m + 1, hm⟩).2 ∣ (γ ⟨m, by omega⟩).2 *
        ((γ ⟨m + 1, hm⟩).2 / Nat.gcd (γ ⟨m, by omega⟩).2 (γ ⟨m + 1, hm⟩).2) := by
      conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right (γ ⟨m, by omega⟩).2
        (γ ⟨m + 1, hm⟩).2)]
      exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) dvd_rfl
    exact hstep.trans (Nat.mul_dvd_mul h1 dvd_rfl)

theorem Sg_le_walk {γ : Fin (2 * RR P + 1) → (ℤ × ℤ) × ℕ} (hγ : γ ∈ Gam P) :
    Sg γ ≤ 8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) := by
  obtain ⟨hpi, hvl⟩ := Finset.mem_filter.mp hγ
  rw [Fintype.mem_piFinset] at hpi
  obtain ⟨-, -, hst, -⟩ := hvl
  set af : ℕ → ℕ := fun j => if h : j < 2 * RR P then
        (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2 /
          Nat.gcd (γ (⟨j, h⟩ : Fin (2 * RR P)).castSucc).2 (γ (⟨j, h⟩ : Fin (2 * RR P)).succ).2
      else 1 with haf
  have hab : ∀ j ∈ Finset.range (2 * RR P), 1 ≤ af j ∧ af j ≤ 4 * P.Y := by
    intro j hj
    have hj' : j < 2 * RR P := Finset.mem_range.mp hj
    have hA := (hst ⟨j, hj'⟩).2.1
    have hb := mem_A_Y_bounds P hA
    simp only [haf, dite_eq_left hj']
    constructor
    · have hA' := hA
      unfold A_Y KcShiftReg.AYR at hA'
      have := (Finset.mem_filter.mp hA').2.1.ne_zero
      omega
    · exact hb.2
  have hc0 := (Finset.mem_product.mp (hpi 0)).2
  have hc0b : 1 ≤ (γ 0).2 ∧ (γ 0).2 ≤ 8 * P.D * P.Y :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hc0).1
  set Q := (γ 0).2 * ∏ j ∈ Finset.range (2 * RR P), af j with hQ
  have hQpos : 0 < Q := Nat.mul_pos (by omega)
    (Finset.prod_pos fun j hj => by have := (hab j hj).1; omega)
  have hdiv : ∀ i : Fin (2 * RR P + 1), (γ i).2 ∣ Q := by
    intro i
    have h1 := Sg_dvd_walk P hγ i.1 i.2
    have e : γ ⟨i.1, i.2⟩ = γ i := rfl
    rw [e] at h1
    refine h1.trans (Nat.mul_dvd_mul dvd_rfl ?_)
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.range_subset_range.mpr (by omega))
  have hSg : Sg γ ∣ Q := by
    unfold Sg
    refine Finset.prod_primes_dvd Q (fun p hp => ?_) (fun p hp => ?_)
    · exact (G6_mem_Pset hp).1.prime
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
      exact (Nat.dvd_of_mem_primeFactors hj).trans (hdiv j)
  refine (Nat.le_of_dvd hQpos hSg).trans ?_
  calc Q ≤ 8 * P.D * P.Y * ∏ _j ∈ Finset.range (2 * RR P), 4 * P.Y :=
        Nat.mul_le_mul hc0b.2 (Finset.prod_le_prod fun j hj => (hab j hj).2)
    _ = 8 * P.D * P.Y * (4 * P.Y) ^ (2 * RR P) := by
        rw [Finset.prod_const, Finset.card_range]

theorem W_bound_ge20 (hP : HypR P) : (20 : ℤ) ≤ W_bound P := by
  unfold W_bound KcShiftTII.Wpar
  have h1 : (1 : ℤ) ≤ (P.D : ℤ) := by exact_mod_cast hP.hD1
  have h2 : (1 : ℤ) ≤ (P.Y : ℤ) := by exact_mod_cast hP.hY1
  have h3 : (1 : ℤ) ≤ (RR P : ℤ) := by exact_mod_cast G7_RR_pos P
  have h4 : (1 : ℤ) ≤ (RR P : ℤ) * (P.D : ℤ) := by nlinarith
  have h5 : (1 : ℤ) ≤ (RR P : ℤ) * (P.D : ℤ) * (P.Y : ℤ) := by nlinarith
  nlinarith

theorem Gn_cast (hP : HypR P) : (Gn P : ℝ) = 64 * (W_bound P : ℝ) := by
  have h := W_bound_ge20 P hP
  have h1 : (((W_bound P).toNat : ℕ) : ℤ) = W_bound P := Int.toNat_of_nonneg (by omega)
  have h2 : (((W_bound P).toNat : ℕ) : ℝ) = (W_bound P : ℝ) := by
    rw [← h1]
    rfl
  unfold Gn
  rw [Nat.cast_mul, h2]
  norm_num

set_option maxRecDepth 20000 in
theorem GamNZ_subset (hP : HypR P) :
    GamNZ P ⊆ (Finset.range (Gn P + 1)).biUnion (PathsAt P) := by
  intro γ hγ
  have hγ' : γ ∈ Gam P ∧ wt P γ ≠ 0 ∧ (Region P (P.N : ℝ) γ ∩ bigBox).Nonempty := by
    unfold GamNZ at hγ
    exact Finset.mem_filter.mp hγ
  have hγG : γ ∈ Gam P := hγ'.1
  have hwt : wt P γ ≠ 0 := hγ'.2.1
  obtain ⟨q, hqR, hqB⟩ := hγ'.2.2
  clear hγ' hγ
  have hpi : ∀ j, γ j ∈ WC P := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hγG).1
  have hvl : validLoop P γ := (Finset.mem_filter.mp hγG).2
  have h0 := hvl.1
  have hst := hvl.2.2.1
  obtain ⟨s, t₀, r⟩ := q
  simp only [ChowlaMT.bigBox, Set.mem_prod, Set.mem_Icc] at hqB
  obtain ⟨⟨hs1, hs2⟩, -, ⟨hr0, hr1⟩⟩ := hqB
  have hW := W_bound_ge20 P hP
  have hWr : (20 : ℝ) ≤ (W_bound P : ℝ) := by exact_mod_cast hW
  have hG : (Gn P : ℝ) = 64 * (W_bound P : ℝ) := Gn_cast P hP
  have hGpos : (0 : ℝ) < (Gn P : ℝ) := by rw [hG]; linarith
  set m : ℕ := ⌊r * (Gn P : ℝ)⌋₊ with hm
  have hrG0 : 0 ≤ r * (Gn P : ℝ) := mul_nonneg hr0 hGpos.le
  have hm1 : (m : ℝ) ≤ r * (Gn P : ℝ) := Nat.floor_le hrG0
  have hm2 : r * (Gn P : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmG : m ≤ Gn P := by
    have : (m : ℝ) ≤ (Gn P : ℝ) := by nlinarith
    exact_mod_cast this
  have hwin : ∀ j, inWin ((m : ℝ) / (Gn P : ℝ)) (γ j).1 := by
    intro j
    obtain ⟨hbox, -⟩ := hqR j
    obtain ⟨hb1, hb2, -, -⟩ := hbox
    simp only at hb1 hb2
    have hw2 : |((γ j).1.2 : ℝ)| ≤ (W_bound P : ℝ) := by
      have hm := (Finset.mem_filter.mp (Finset.mem_product.mp (hpi j)).1).1
      obtain ⟨-, hb⟩ := Finset.mem_product.mp hm
      have hb' := Finset.mem_Icc.mp hb
      have : |(γ j).1.2| ≤ W_bound P := abs_le.mpr hb'
      exact_mod_cast this
    have hτ1 : 1 / 16 ≤ tau r (γ j).1 := by
      unfold tau
      by_contra hc
      push Not at hc
      nlinarith
    have hτ2 : tau r (γ j).1 ≤ 16 := by
      unfold tau
      nlinarith
    have hdiff : |tau ((m : ℝ) / (Gn P : ℝ)) (γ j).1 - tau r (γ j).1| ≤ 1 / 64 := by
      unfold tau
      have e : (((γ j).1.1 : ℝ) + (m : ℝ) / (Gn P : ℝ) * ((γ j).1.2 : ℝ)) -
          (((γ j).1.1 : ℝ) + r * ((γ j).1.2 : ℝ)) =
          ((m : ℝ) / (Gn P : ℝ) - r) * ((γ j).1.2 : ℝ) := by ring
      rw [e, abs_mul]
      have hd : |(m : ℝ) / (Gn P : ℝ) - r| ≤ 1 / (Gn P : ℝ) := by
        rw [abs_le]
        constructor
        · rw [div_sub' hGpos.ne', le_div_iff₀ hGpos]
          have : -(1 / (Gn P : ℝ)) * (Gn P : ℝ) = -1 := by field_simp
          nlinarith
        · rw [div_sub' hGpos.ne', div_le_div_iff_of_pos_right hGpos]
          nlinarith
      calc |(m : ℝ) / (Gn P : ℝ) - r| * |((γ j).1.2 : ℝ)| ≤
            1 / (Gn P : ℝ) * (W_bound P : ℝ) :=
            mul_le_mul hd hw2 (abs_nonneg _) (by positivity)
        _ = 1 / 64 := by rw [hG]; field_simp
    rw [abs_le] at hdiff
    constructor <;> linarith [hdiff.1, hdiff.2]
  have hrel : ∀ j : Fin (2 * RR P), relEdge P (γ j.castSucc) (γ j.succ) ≠ 0 := by
    have h2 := right_ne_zero_of_mul hwt
    intro j
    exact (Finset.prod_ne_zero_iff.mp h2) j (Finset.mem_univ _)
  refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hpi, ?_, fun j => ?_⟩
  · refine Finset.mem_filter.mpr ⟨hpi 0, ?_⟩
    rw [G7_zero_eq P]
    exact h0
  · have hs : stepCond P (γ j.castSucc) (γ j.succ) := hst j
    exact Finset.mem_filter.mpr ⟨hpi _, hpi _, hwin _, hwin _, hs, relEdge_ne_zero_t P hP hs (hrel j)⟩

theorem card_S0_le : (S0 P).card ≤ 8 * P.D * P.Y := by
  have h : S0 P ⊆ (C_set P).image (fun c => (((1 : ℤ), (0 : ℤ)), c)) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_image.mpr ⟨u.2, (Finset.mem_product.mp hu1).2, ?_⟩
    rw [← hu2]
  exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (C_set_card_le P))

theorem card_GamNZ_le (hP : HypR P) :
    (GamNZ P).card ≤ (Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) := by
  refine (Finset.card_le_card (GamNZ_subset P hP)).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ m ∈ Finset.range (Gn P + 1), (PathsAt P m).card ≤
        ∑ _m ∈ Finset.range (Gn P + 1), 8 * P.D * P.Y * Kst P ^ (2 * RR P) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hK : ∀ u, (nextSt P ((m : ℝ) / (Gn P : ℝ)) u).card ≤ Kst P := by
          intro u
          by_cases hu : u ∈ WC P
          · exact card_nextSt_le P _ u hu
          · have : nextSt P ((m : ℝ) / (Gn P : ℝ)) u = ∅ := by
              unfold nextSt
              exact Finset.filter_false_of_mem fun u' _ h => hu h.1
            rw [this]
            exact Nat.zero_le _
        have := path_card (WC P) (nextSt P ((m : ℝ) / (Gn P : ℝ))) (Kst P) hK (2 * RR P) (S0 P)
        refine this.trans ?_
        exact Nat.mul_le_mul_right _ (card_S0_le P)
    _ = (Gn P + 1) * (8 * P.D * P.Y * Kst P ^ (2 * RR P)) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end KcShiftReg.TransferR
