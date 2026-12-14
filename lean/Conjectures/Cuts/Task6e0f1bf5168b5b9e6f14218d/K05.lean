import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Mathlib.Data.Nat.Bitwise
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Mathlib.Analysis.Complex.Exponential
section
noncomputable section
namespace CutSound.BridgeU9
open Finset CutSound.Refined CutSound.ChainU CutSound.ChainUW
theorem adshift (f g : ℕ → ℤ) (bF bG L : ℕ) (hf : ∀ i < bF, f i = 0) (hg : ∀ i < bG, g i = 0) :
    ∑ p ∈ antidiagonal (bF + bG + L), f p.1 * g p.2 = ∑ p ∈ antidiagonal L, f (bF + p.1) * g (bG + p.2) := by
  let e : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p => (bF + p.1, bG + p.2), fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)⟩
  have hsub : (antidiagonal L).map e ⊆ antidiagonal (bF + bG + L) := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hpx]
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    show (bF + p.1) + (bG + p.2) = bF + bG + L
    omega
  have hz : ∀ x ∈ antidiagonal (bF + bG + L), x ∉ (antidiagonal L).map e → f x.1 * g x.2 = 0 := by
    intro x hx hnot
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < bF
    · rw [hf x.1 h1, zero_mul]
    · by_cases h2 : x.2 < bG
      · rw [hg x.2 h2, mul_zero]
      · exfalso
        apply hnot
        rw [Finset.mem_map]
        refine ⟨(x.1 - bF, x.2 - bG), ?_, ?_⟩
        · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
          show (x.1 - bF) + (x.2 - bG) = L
          omega
        · show (bF + (x.1 - bF), bG + (x.2 - bG)) = x
          exact Prod.ext (show bF + (x.1 - bF) = x.1 by omega) (show bG + (x.2 - bG) = x.2 by omega)
  exact (Finset.sum_subset hsub hz).symm.trans (Finset.sum_map (antidiagonal L) e (fun x => f x.1 * g x.2))
def cvc (F G : ℕ → ℕ → ℤ) (i s : ℕ) : ℤ := ∑ p ∈ antidiagonal i, cy (F p.1) (G p.2) s
theorem cy_zero_l {f g : ℕ → ℤ} (hf : ∀ d < 6, f d = 0) (s : ℕ) : cy f g s = 0 := by
  unfold cy
  exact Finset.sum_eq_zero (fun d hd => by rw [hf d (Finset.mem_range.mp hd), zero_mul])
theorem cy_zero_r {f g : ℕ → ℤ} (hg : ∀ d < 6, g d = 0) (s : ℕ) : cy f g s = 0 := by
  unfold cy
  exact Finset.sum_eq_zero (fun d _ => by rw [hg (Nat.mod (s + 6 - d) 6) (Nat.mod_lt _ (by norm_num)), mul_zero])
theorem cvc_vanish {F G : ℕ → ℕ → ℤ} {bF bG : ℕ} (hF : ∀ j < bF, ∀ d < 6, F j d = 0)
    (hG : ∀ j < bG, ∀ d < 6, G j d = 0) {i : ℕ} (hi : i < bF + bG) (s : ℕ) : cvc F G i s = 0 := by
  unfold cvc
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 < bF
  · exact cy_zero_l (hF p.1 h1) s
  · exact cy_zero_r (hG p.2 (by omega)) s
structure LinChi (X : (ℕ → ℤ) → ℤ) : Prop where
  congr : ∀ f g : ℕ → ℤ, (∀ s < 6, f s = g s) → X f = X g
  zero : ∀ f : ℕ → ℤ, (∀ s < 6, f s = 0) → X f = 0
  add : ∀ f g : ℕ → ℤ, X (fun s => f s + g s) = X f + X g
  lin : ∀ (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → ℕ → ℤ), X (fun s => ∑ p ∈ S, H p s) = ∑ p ∈ S, X (H p)
theorem lin_x0 : LinChi x0 :=
  ⟨fun f g h => by
      simp only [x0, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
        h 4 (by norm_num), h 5 (by norm_num)],
    fun f h => by
      simp only [x0, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
        h 4 (by norm_num), h 5 (by norm_num), add_zero],
    fun f g => by simp only [x0]; ring,
    fun S H => x0_lin S H⟩
theorem lin_x3 : LinChi x3 :=
  ⟨fun f g h => by
      simp only [x3, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
        h 4 (by norm_num), h 5 (by norm_num)],
    fun f h => by
      simp only [x3, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
        h 4 (by norm_num), h 5 (by norm_num), add_zero, sub_zero],
    fun f g => by simp only [x3]; ring,
    fun S H => x3_lin S H⟩
theorem lin_e1r : LinChi e1r :=
  ⟨fun f g h => by
      simp only [e1r, h 0 (by norm_num), h 1 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)],
    fun f h => by
      simp only [e1r, h 0 (by norm_num), h 1 (by norm_num), h 3 (by norm_num), h 4 (by norm_num), add_zero,
        sub_zero],
    fun f g => by simp only [e1r]; ring,
    fun S H => e1r_lin S H⟩
theorem lin_e1i : LinChi e1i :=
  ⟨fun f g h => by
      simp only [e1i, h 1 (by norm_num), h 2 (by norm_num), h 4 (by norm_num), h 5 (by norm_num)],
    fun f h => by
      simp only [e1i, h 1 (by norm_num), h 2 (by norm_num), h 4 (by norm_num), h 5 (by norm_num), add_zero,
        sub_zero],
    fun f g => by simp only [e1i]; ring,
    fun S H => e1i_lin S H⟩
theorem lin_e2r : LinChi e2r :=
  ⟨fun f g h => by
      simp only [e2r, h 0 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 5 (by norm_num)],
    fun f h => by
      simp only [e2r, h 0 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 5 (by norm_num), add_zero,
        sub_zero],
    fun f g => by simp only [e2r]; ring,
    fun S H => e2r_lin S H⟩
theorem lin_e2i : LinChi e2i :=
  ⟨fun f g h => by
      simp only [e2i, h 1 (by norm_num), h 2 (by norm_num), h 4 (by norm_num), h 5 (by norm_num)],
    fun f h => by
      simp only [e2i, h 1 (by norm_num), h 2 (by norm_num), h 4 (by norm_num), h 5 (by norm_num), add_zero,
        sub_zero],
    fun f g => by simp only [e2i]; ring,
    fun S H => e2i_lin S H⟩
theorem real_step {X : (ℕ → ℤ) → ℤ} (hl : LinChi X) (hm : ∀ f g, X (cy f g) = X f * X g)
    (F G : ℕ → ℕ → ℤ) (bF bG L : ℕ) (hF : ∀ j < bF, ∀ d < 6, F j d = 0) (hG : ∀ j < bG, ∀ d < 6, G j d = 0) :
    X (fun s => cvc F G (bF + bG + L) s) = cv (fun l => X (F (bF + l))) (fun l => X (G (bG + l))) L := by
  have e1 : X (fun s => cvc F G (bF + bG + L) s) =
      ∑ p ∈ antidiagonal (bF + bG + L), X (F p.1) * X (G p.2) := by
    unfold cvc
    refine (hl.lin (antidiagonal (bF + bG + L)) (fun p s => cy (F p.1) (G p.2) s)).trans ?_
    exact Finset.sum_congr rfl (fun p _ => hm (F p.1) (G p.2))
  rw [e1]
  exact adshift (fun i => X (F i)) (fun i => X (G i)) bF bG L (fun i hi => hl.zero _ (hF i hi))
    (fun i hi => hl.zero _ (hG i hi))
theorem eis_step {Xr Xi : (ℕ → ℤ) → ℤ} (hr : LinChi Xr) (hi : LinChi Xi)
    (hmr : ∀ f g, Xr (cy f g) = emr (Xr f) (Xi f) (Xr g) (Xi g))
    (hmi : ∀ f g, Xi (cy f g) = emi (Xr f) (Xi f) (Xr g) (Xi g))
    (F G : ℕ → ℕ → ℤ) (bF bG L : ℕ) (hF : ∀ j < bF, ∀ d < 6, F j d = 0) (hG : ∀ j < bG, ∀ d < 6, G j d = 0) :
    Xr (fun s => cvc F G (bF + bG + L) s) = emR (fun l => Xr (F (bF + l))) (fun l => Xi (F (bF + l)))
      (fun l => Xr (G (bG + l))) (fun l => Xi (G (bG + l))) L ∧
    Xi (fun s => cvc F G (bF + bG + L) s) = emI (fun l => Xr (F (bF + l))) (fun l => Xi (F (bF + l)))
      (fun l => Xr (G (bG + l))) (fun l => Xi (G (bG + l))) L := by
  have zFr : ∀ i < bF, Xr (F i) = 0 := fun i h => hr.zero _ (hF i h)
  have zFi : ∀ i < bF, Xi (F i) = 0 := fun i h => hi.zero _ (hF i h)
  have zGr : ∀ i < bG, Xr (G i) = 0 := fun i h => hr.zero _ (hG i h)
  have zGi : ∀ i < bG, Xi (G i) = 0 := fun i h => hi.zero _ (hG i h)
  constructor
  · have e1 : Xr (fun s => cvc F G (bF + bG + L) s) =
        ∑ p ∈ antidiagonal (bF + bG + L), (Xr (F p.1) * Xr (G p.2) - Xi (F p.1) * Xi (G p.2)) := by
      unfold cvc
      refine (hr.lin (antidiagonal (bF + bG + L)) (fun p s => cy (F p.1) (G p.2) s)).trans ?_
      exact Finset.sum_congr rfl (fun p _ => hmr (F p.1) (G p.2))
    rw [e1, Finset.sum_sub_distrib, adshift (fun i => Xr (F i)) (fun i => Xr (G i)) bF bG L zFr zGr,
      adshift (fun i => Xi (F i)) (fun i => Xi (G i)) bF bG L zFi zGi]
    rfl
  · have e1 : Xi (fun s => cvc F G (bF + bG + L) s) =
        ∑ p ∈ antidiagonal (bF + bG + L),
          (Xr (F p.1) * Xi (G p.2) + Xi (F p.1) * Xr (G p.2) - Xi (F p.1) * Xi (G p.2)) := by
      unfold cvc
      refine (hi.lin (antidiagonal (bF + bG + L)) (fun p s => cy (F p.1) (G p.2) s)).trans ?_
      exact Finset.sum_congr rfl (fun p _ => hmi (F p.1) (G p.2))
    rw [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      adshift (fun i => Xr (F i)) (fun i => Xi (G i)) bF bG L zFr zGi,
      adshift (fun i => Xi (F i)) (fun i => Xr (G i)) bF bG L zFi zGr,
      adshift (fun i => Xi (F i)) (fun i => Xi (G i)) bF bG L zFi zGi]
    rfl
def P0a (R B : ℕ) (i d : ℕ) : ℤ := (S1I.Pab 9 R B 0 i d : ℤ)
def Wa (R B : ℕ) (i d : ℕ) : ℤ :=
  ((S1I.Pab 9 R B 0 i d + 2 * S1I.Pab 9 R B 1 i d + 2 * (if 1 ≤ i then S1I.Pab 9 R B 2 (i - 1) d else 0) : ℕ) : ℤ)
def R1a (R B : ℕ) (i d : ℕ) : ℤ := ((S1I.Pab 9 R B 1 i d + S1I.Pab 9 R B 2 i d : ℕ) : ℤ)
def zR1a (R B : ℕ) (i d : ℕ) : ℤ :=
  ((if 1 ≤ i then S1I.Pab 9 R B 1 (i - 1) d + S1I.Pab 9 R B 2 (i - 1) d else 0 : ℕ) : ℤ)
def Ma (R M B : ℕ) (i d : ℕ) : ℤ := (S1I.Mab 9 R M B i d : ℤ)
def cc (R M B k : ℕ) (i d : ℕ) : ℤ := (PairTree.ccnt 9 (idx (B := B) R M k) d i : ℤ)
theorem cc_one (R M B : ℕ) {d : ℕ} (hd : d < 6) (i : ℕ) :
    cc R M B 1 i d = ((S1I.Pab 9 R B 0 i d + S1I.Pab 9 R B 1 i d + S1I.Pab 9 R B 2 i d : ℕ) : ℤ) := by
  unfold cc
  rw [PairTree.c9_one R M B hd i]
theorem cc_two (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    cc R M B 2 i s = cvc (P0a R B) (Wa R B) i s + cvc (R1a R B) (zR1a R B) i s :=
  PairTree.c9_two R M B hs i
theorem cc_three (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    cc R M B 3 i s = cvc (cc R M B 2) (Ma R M B) i s := PairTree.c9_tree3 R M B hs i
theorem cc_four (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    cc R M B 4 i s = cvc (cc R M B 2) (cc R M B 2) i s := PairTree.c9_tree4 R M B hs i
theorem cc_five (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    cc R M B 5 i s = cvc (cc R M B 4) (cc R M B 1) i s := PairTree.c9_tree5 R M B hs i
theorem cc_six (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    cc R M B 6 i s = cvc (cc R M B 4) (cc R M B 2) i s := PairTree.c9_tree6 R M B hs i
theorem cc_seven (R M B : ℕ) {s : ℕ} (hs : s < 6) (i : ℕ) :
    cc R M B 7 i s = cvc (cc R M B 5) (cc R M B 2) i s := PairTree.c9_tree7 R M B hs i
theorem pab_low {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) {r i : ℕ} (hr : r < 3) (hi : i < a0) (d : ℕ) :
    S1I.Pab 9 R B r i d = 0 := by
  unfold S1I.Pab
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ h
  have h1 := (hc m).1
  unfold coarse at h1
  rw [h.1] at h1
  omega
theorem mab_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) {i : ℕ} (hi : i < a0) (d : ℕ) :
    S1I.Mab 9 R M B i d = 0 := by
  unfold S1I.Mab
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ h
  have h1 := (hc m).1
  have h2 := h.1
  unfold mixIdx at h2
  split_ifs at h2 <;> omega
theorem P0a_low {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) : ∀ j < a0, ∀ d < 6, P0a R B j d = 0 := by
  intro j hj d _
  simp [P0a, pab_low hc (r := 0) (by norm_num) hj]
theorem Wa_low {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) : ∀ j < a0, ∀ d < 6, Wa R B j d = 0 := by
  intro j hj d _
  simp [Wa, pab_low hc (r := 0) (by norm_num) hj, pab_low hc (r := 1) (by norm_num) hj,
    pab_low hc (r := 2) (i := j - 1) (by norm_num) (by omega)]
theorem R1a_low {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) : ∀ j < a0, ∀ d < 6, R1a R B j d = 0 := by
  intro j hj d _
  simp [R1a, pab_low hc (r := 1) (by norm_num) hj, pab_low hc (r := 2) (by norm_num) hj]
theorem zR1a_low {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) : ∀ j < a0, ∀ d < 6, zR1a R B j d = 0 := by
  intro j hj d _
  simp [zR1a, pab_low hc (r := 1) (i := j - 1) (by norm_num) (by omega),
    pab_low hc (r := 2) (i := j - 1) (by norm_num) (by omega)]
theorem Ma_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) : ∀ j < a0, ∀ d < 6, Ma R M B j d = 0 := by
  intro j hj d _
  simp [Ma, mab_low (M := M) hc hj]
theorem cc1_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) : ∀ j < a0, ∀ d < 6, cc R M B 1 j d = 0 := by
  intro j hj d hd
  rw [cc_one R M B hd]
  simp [pab_low hc (r := 0) (by norm_num) hj, pab_low hc (r := 1) (by norm_num) hj,
    pab_low hc (r := 2) (by norm_num) hj]
theorem cc2_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ j < a0 + a0, ∀ d < 6, cc R M B 2 j d = 0 := by
  intro j hj d hd
  rw [cc_two R M B hd, cvc_vanish (P0a_low hc) (Wa_low hc) hj, cvc_vanish (R1a_low hc) (zR1a_low hc) hj, add_zero]
theorem cc3_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ j < a0 + a0 + a0, ∀ d < 6, cc R M B 3 j d = 0 := by
  intro j hj d hd
  rw [cc_three R M B hd]
  exact cvc_vanish (cc2_low (M := M) hc) (Ma_low (M := M) hc) hj d
theorem cc4_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ j < (a0 + a0) + (a0 + a0), ∀ d < 6, cc R M B 4 j d = 0 := by
  intro j hj d hd
  rw [cc_four R M B hd]
  exact cvc_vanish (cc2_low (M := M) hc) (cc2_low (M := M) hc) hj d
theorem cc5_low {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ j < (a0 + a0) + (a0 + a0) + (a0 - 1), ∀ d < 6, cc R M B 5 j d = 0 := by
  intro j hj d hd
  rw [cc_five R M B hd]
  exact cvc_vanish (cc4_low (M := M) hc)
    (fun j' (hj' : j' < a0 - 1) d' hd' => cc1_low (M := M) hc j' (by omega) d' hd') hj d
def bs (a0 : ℕ) : ℕ → ℕ
  | 1 => a0
  | 2 => a0 + a0
  | 3 => a0 + a0 + a0
  | 4 => (a0 + a0) + (a0 + a0)
  | 5 => (a0 + a0) + (a0 + a0) + (a0 - 1)
  | 6 => (a0 + a0) + (a0 + a0) + (a0 + a0)
  | 7 => (a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0)
  | _ => 0
def zin (X : (ℕ → ℤ) → ℤ) (R M B a0 : ℕ) : ZIn :=
  ⟨fun l => X (P0a R B (a0 + l)), fun l => X (Wa R B (a0 + l)), fun l => X (R1a R B (a0 + l)),
   fun l => X (cc R M B 1 (a0 + l)), fun l => X (Ma R M B (a0 + l))⟩
theorem zR1a_base {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (d : ℕ) : zR1a R B a0 d = 0 := by
  unfold zR1a
  by_cases ha : 1 ≤ a0
  · rw [ite_eq_left ha]
    simp [pab_low hc (r := 1) (i := a0 - 1) (by norm_num) (by omega),
      pab_low hc (r := 2) (i := a0 - 1) (by norm_num) (by omega)]
  · rw [ite_eq_right ha]
    try simp
theorem lsZ_r1 {X : (ℕ → ℤ) → ℤ} (hl : LinChi X) {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    lsZ (fun l => X (R1a R B (a0 + l))) = fun l => X (zR1a R B (a0 + l)) := by
  funext l
  show (if 1 ≤ l then X (R1a R B (a0 + (l - 1))) else 0) = X (zR1a R B (a0 + l))
  by_cases h : 1 ≤ l
  · rw [ite_eq_left h]
    apply hl.congr
    intro d _
    unfold R1a zR1a
    rw [ite_eq_left (show 1 ≤ a0 + l by omega), show a0 + (l - 1) = a0 + l - 1 by omega]
  · rw [ite_eq_right h, show l = 0 by omega, Nat.add_zero]
    exact (hl.zero _ (fun d _ => zR1a_base hc d)).symm
theorem lsZ_a {X : (ℕ → ℤ) → ℤ} (hl : LinChi X) {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (ha : 1 ≤ a0) :
    lsZ (fun l => X (cc R M B 1 (a0 + l))) = fun l => X (cc R M B 1 ((a0 - 1) + l)) := by
  funext l
  show (if 1 ≤ l then X (cc R M B 1 (a0 + (l - 1))) else 0) = X (cc R M B 1 ((a0 - 1) + l))
  by_cases h : 1 ≤ l
  · rw [ite_eq_left h, show a0 + (l - 1) = (a0 - 1) + l by omega]
  · rw [ite_eq_right h, show l = 0 by omega]
    exact (hl.zero _ (fun d hd => cc1_low (M := M) hc _ (by omega) d hd)).symm
theorem real_link {X : (ℕ → ℤ) → ℤ} (hl : LinChi X) (hm : ∀ f g, X (cy f g) = X f * X g)
    {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (ha : 1 ≤ a0) (L : ℕ) :
    Z2 (zin X R M B a0) L = X (fun s => cc R M B 2 (bs a0 2 + L) s) ∧
    Z3 (zin X R M B a0) L = X (fun s => cc R M B 3 (bs a0 3 + L) s) ∧
    Z4 (zin X R M B a0) L = X (fun s => cc R M B 4 (bs a0 4 + L) s) ∧
    Z5 (zin X R M B a0) L = X (fun s => cc R M B 5 (bs a0 5 + L) s) ∧
    Z6 (zin X R M B a0) L = X (fun s => cc R M B 6 (bs a0 6 + L) s) ∧
    Z7 (zin X R M B a0) L = X (fun s => cc R M B 7 (bs a0 7 + L) s) := by
  have v2 := cc2_low (M := M) hc
  have v4 := cc4_low (M := M) hc
  have v5 := cc5_low (M := M) hc
  have z2 : ∀ L, Z2 (zin X R M B a0) L = X (fun s => cc R M B 2 (a0 + a0 + L) s) := by
    intro L
    have e := real_step hl hm _ _ a0 a0 L (P0a_low hc) (Wa_low hc)
    have e' := real_step hl hm _ _ a0 a0 L (R1a_low hc) (zR1a_low hc)
    rw [hl.congr (fun s => cc R M B 2 (a0 + a0 + L) s)
      (fun s => cvc (P0a R B) (Wa R B) (a0 + a0 + L) s + cvc (R1a R B) (zR1a R B) (a0 + a0 + L) s)
      (fun s hs => cc_two R M B hs _), hl.add, e, e', ← lsZ_r1 hl hc]
    rfl
  have f2 : Z2 (zin X R M B a0) = fun l => X (cc R M B 2 (a0 + a0 + l)) := funext z2
  have z4 : ∀ L, Z4 (zin X R M B a0) L = X (fun s => cc R M B 4 ((a0 + a0) + (a0 + a0) + L) s) := by
    intro L
    have e := real_step hl hm _ _ _ _ L v2 v2
    rw [hl.congr (fun s => cc R M B 4 ((a0 + a0) + (a0 + a0) + L) s)
      (fun s => cvc (cc R M B 2) (cc R M B 2) ((a0 + a0) + (a0 + a0) + L) s)
      (fun s hs => cc_four R M B hs _), e, ← f2]
    rfl
  have f4 : Z4 (zin X R M B a0) = fun l => X (cc R M B 4 ((a0 + a0) + (a0 + a0) + l)) := funext z4
  have z5 : ∀ L, Z5 (zin X R M B a0) L =
      X (fun s => cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s) := by
    intro L
    have e := real_step hl hm _ _ _ (a0 - 1) L v4 (fun j (hj : j < a0 - 1) d hd => cc1_low (M := M) hc j (by omega) d hd)
    rw [hl.congr (fun s => cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s)
      (fun s => cvc (cc R M B 4) (cc R M B 1) ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s)
      (fun s hs => cc_five R M B hs _), e, ← f4, ← lsZ_a (M := M) hl hc ha]
    rfl
  have f5 : Z5 (zin X R M B a0) = fun l => X (cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + l)) := funext z5
  have z3 : Z3 (zin X R M B a0) L = X (fun s => cc R M B 3 (a0 + a0 + a0 + L) s) := by
    have e := real_step hl hm _ _ _ _ L v2 (Ma_low (M := M) hc)
    rw [hl.congr (fun s => cc R M B 3 (a0 + a0 + a0 + L) s)
      (fun s => cvc (cc R M B 2) (Ma R M B) (a0 + a0 + a0 + L) s)
      (fun s hs => cc_three R M B hs _), e, ← f2]
    rfl
  have z6 : Z6 (zin X R M B a0) L = X (fun s => cc R M B 6 ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s) := by
    have e := real_step hl hm _ _ _ _ L v4 v2
    rw [hl.congr (fun s => cc R M B 6 ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s)
      (fun s => cvc (cc R M B 4) (cc R M B 2) ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s)
      (fun s hs => cc_six R M B hs _), e, ← f4, ← f2]
    rfl
  have z7 : Z7 (zin X R M B a0) L =
      X (fun s => cc R M B 7 ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s) := by
    have e := real_step hl hm _ _ _ _ L v5 v2
    rw [hl.congr (fun s => cc R M B 7 ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s)
      (fun s => cvc (cc R M B 5) (cc R M B 2) ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s)
      (fun s hs => cc_seven R M B hs _), e, ← f5, ← f2]
    rfl
  exact ⟨z2 L, z3, z4 L, z5 L, z6, z7⟩
end CutSound.BridgeU9
end
end
section
noncomputable section
namespace CutSound.BridgeU9b
open Finset CutSound.Word CutSound.ChainU CutSound.ChainUW CutSound.BridgeU9
theorem cv_lsZ (a b : ℕ → ℤ) (L : ℕ) : cv a (lsZ b) L = lsZ (cv a b) L := by
  cases L with
  | zero => simp [cv, lsZ]
  | succ L' => simp [cv, lsZ, Finset.Nat.sum_antidiagonal_succ']
theorem lsZ_emR (a b : ℕ → ℤ) (L : ℕ) : emR a b (lsZ a) (lsZ b) L = lsZ (emR a b a b) L := by
  show cv a (lsZ a) L - cv b (lsZ b) L = (if 1 ≤ L then cv a a (L - 1) - cv b b (L - 1) else 0)
  rw [cv_lsZ, cv_lsZ]
  show (if 1 ≤ L then cv a a (L - 1) else 0) - (if 1 ≤ L then cv b b (L - 1) else 0) = _
  by_cases h : 1 ≤ L
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
    try simp
theorem lsZ_emI (a b : ℕ → ℤ) (L : ℕ) : emI a b (lsZ a) (lsZ b) L = lsZ (emI a b a b) L := by
  show cv a (lsZ b) L + cv b (lsZ a) L - cv b (lsZ b) L =
    (if 1 ≤ L then cv a b (L - 1) + cv b a (L - 1) - cv b b (L - 1) else 0)
  rw [cv_lsZ, cv_lsZ, cv_lsZ]
  show (if 1 ≤ L then cv a b (L - 1) else 0) + (if 1 ≤ L then cv b a (L - 1) else 0) -
    (if 1 ≤ L then cv b b (L - 1) else 0) = _
  by_cases h : 1 ≤ L
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h]
    try simp
def ein (Xr Xi : (ℕ → ℤ) → ℤ) (R M B a0 : ℕ) : EIn :=
  ⟨fun l => Xr (P0a R B (a0 + l)), fun l => Xi (P0a R B (a0 + l)), fun l => Xr (Wa R B (a0 + l)),
   fun l => Xi (Wa R B (a0 + l)), fun l => Xr (R1a R B (a0 + l)), fun l => Xi (R1a R B (a0 + l)),
   fun l => Xr (cc R M B 1 (a0 + l)), fun l => Xi (cc R M B 1 (a0 + l)), fun l => Xr (Ma R M B (a0 + l)),
   fun l => Xi (Ma R M B (a0 + l))⟩
theorem eis_link {Xr Xi : (ℕ → ℤ) → ℤ} (hr : LinChi Xr) (hi : LinChi Xi)
    (hmr : ∀ f g, Xr (cy f g) = emr (Xr f) (Xi f) (Xr g) (Xi g))
    (hmi : ∀ f g, Xi (cy f g) = emi (Xr f) (Xi f) (Xr g) (Xi g))
    {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (ha : 1 ≤ a0) :
    (E2r (ein Xr Xi R M B a0) = fun L => Xr (fun s => cc R M B 2 (bs a0 2 + L) s)) ∧
    (E2i (ein Xr Xi R M B a0) = fun L => Xi (fun s => cc R M B 2 (bs a0 2 + L) s)) ∧
    (E3r (ein Xr Xi R M B a0) = fun L => Xr (fun s => cc R M B 3 (bs a0 3 + L) s)) ∧
    (E3i (ein Xr Xi R M B a0) = fun L => Xi (fun s => cc R M B 3 (bs a0 3 + L) s)) ∧
    (E4r (ein Xr Xi R M B a0) = fun L => Xr (fun s => cc R M B 4 (bs a0 4 + L) s)) ∧
    (E4i (ein Xr Xi R M B a0) = fun L => Xi (fun s => cc R M B 4 (bs a0 4 + L) s)) ∧
    (E5r (ein Xr Xi R M B a0) = fun L => Xr (fun s => cc R M B 5 (bs a0 5 + L) s)) ∧
    (E5i (ein Xr Xi R M B a0) = fun L => Xi (fun s => cc R M B 5 (bs a0 5 + L) s)) ∧
    (E6r (ein Xr Xi R M B a0) = fun L => Xr (fun s => cc R M B 6 (bs a0 6 + L) s)) ∧
    (E6i (ein Xr Xi R M B a0) = fun L => Xi (fun s => cc R M B 6 (bs a0 6 + L) s)) ∧
    (E7r (ein Xr Xi R M B a0) = fun L => Xr (fun s => cc R M B 7 (bs a0 7 + L) s)) ∧
    (E7i (ein Xr Xi R M B a0) = fun L => Xi (fun s => cc R M B 7 (bs a0 7 + L) s)) := by
  have v2 := cc2_low (M := M) hc
  have v4 := cc4_low (M := M) hc
  have v5 := cc5_low (M := M) hc
  have v1 : ∀ j < a0 - 1, ∀ d < 6, cc R M B 1 j d = 0 := fun j hj d hd => cc1_low (M := M) hc j (by omega) d hd
  have p2 : ∀ L, Xr (fun s => cc R M B 2 (a0 + a0 + L) s) = E2r (ein Xr Xi R M B a0) L ∧
      Xi (fun s => cc R M B 2 (a0 + a0 + L) s) = E2i (ein Xr Xi R M B a0) L := by
    intro L
    have p := eis_step hr hi hmr hmi _ _ a0 a0 L (P0a_low hc) (Wa_low hc)
    have q := eis_step hr hi hmr hmi _ _ a0 a0 L (R1a_low hc) (zR1a_low hc)
    constructor
    · rw [hr.congr (fun s => cc R M B 2 (a0 + a0 + L) s)
        (fun s => cvc (P0a R B) (Wa R B) (a0 + a0 + L) s + cvc (R1a R B) (zR1a R B) (a0 + a0 + L) s)
        (fun s hs => cc_two R M B hs _), hr.add, p.1, q.1, ← lsZ_r1 hr hc, ← lsZ_r1 hi hc, lsZ_emR]
      rfl
    · rw [hi.congr (fun s => cc R M B 2 (a0 + a0 + L) s)
        (fun s => cvc (P0a R B) (Wa R B) (a0 + a0 + L) s + cvc (R1a R B) (zR1a R B) (a0 + a0 + L) s)
        (fun s hs => cc_two R M B hs _), hi.add, p.2, q.2, ← lsZ_r1 hr hc, ← lsZ_r1 hi hc, lsZ_emI]
      rfl
  have f2r : E2r (ein Xr Xi R M B a0) = fun L => Xr (cc R M B 2 (a0 + a0 + L)) :=
    funext fun L => ((p2 L).1).symm
  have f2i : E2i (ein Xr Xi R M B a0) = fun L => Xi (cc R M B 2 (a0 + a0 + L)) :=
    funext fun L => ((p2 L).2).symm
  have p4 : ∀ L, Xr (fun s => cc R M B 4 ((a0 + a0) + (a0 + a0) + L) s) = E4r (ein Xr Xi R M B a0) L ∧
      Xi (fun s => cc R M B 4 ((a0 + a0) + (a0 + a0) + L) s) = E4i (ein Xr Xi R M B a0) L := by
    intro L
    have p := eis_step hr hi hmr hmi _ _ _ _ L v2 v2
    constructor
    · rw [hr.congr (fun s => cc R M B 4 ((a0 + a0) + (a0 + a0) + L) s)
        (fun s => cvc (cc R M B 2) (cc R M B 2) ((a0 + a0) + (a0 + a0) + L) s)
        (fun s hs => cc_four R M B hs _), p.1, ← f2r, ← f2i]
      rfl
    · rw [hi.congr (fun s => cc R M B 4 ((a0 + a0) + (a0 + a0) + L) s)
        (fun s => cvc (cc R M B 2) (cc R M B 2) ((a0 + a0) + (a0 + a0) + L) s)
        (fun s hs => cc_four R M B hs _), p.2, ← f2r, ← f2i]
      rfl
  have f4r : E4r (ein Xr Xi R M B a0) = fun L => Xr (cc R M B 4 ((a0 + a0) + (a0 + a0) + L)) :=
    funext fun L => ((p4 L).1).symm
  have f4i : E4i (ein Xr Xi R M B a0) = fun L => Xi (cc R M B 4 ((a0 + a0) + (a0 + a0) + L)) :=
    funext fun L => ((p4 L).2).symm
  have p5 : ∀ L, Xr (fun s => cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s) = E5r (ein Xr Xi R M B a0) L ∧
      Xi (fun s => cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s) = E5i (ein Xr Xi R M B a0) L := by
    intro L
    have p := eis_step hr hi hmr hmi _ _ _ (a0 - 1) L v4 v1
    constructor
    · rw [hr.congr (fun s => cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s)
        (fun s => cvc (cc R M B 4) (cc R M B 1) ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s)
        (fun s hs => cc_five R M B hs _), p.1, ← f4r, ← f4i, ← lsZ_a (M := M) hr hc ha, ← lsZ_a (M := M) hi hc ha]
      rfl
    · rw [hi.congr (fun s => cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s)
        (fun s => cvc (cc R M B 4) (cc R M B 1) ((a0 + a0) + (a0 + a0) + (a0 - 1) + L) s)
        (fun s hs => cc_five R M B hs _), p.2, ← f4r, ← f4i, ← lsZ_a (M := M) hr hc ha, ← lsZ_a (M := M) hi hc ha]
      rfl
  have f5r : E5r (ein Xr Xi R M B a0) = fun L => Xr (cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L)) :=
    funext fun L => ((p5 L).1).symm
  have f5i : E5i (ein Xr Xi R M B a0) = fun L => Xi (cc R M B 5 ((a0 + a0) + (a0 + a0) + (a0 - 1) + L)) :=
    funext fun L => ((p5 L).2).symm
  have p3 : ∀ L, Xr (fun s => cc R M B 3 (a0 + a0 + a0 + L) s) = E3r (ein Xr Xi R M B a0) L ∧
      Xi (fun s => cc R M B 3 (a0 + a0 + a0 + L) s) = E3i (ein Xr Xi R M B a0) L := by
    intro L
    have p := eis_step hr hi hmr hmi _ _ _ _ L v2 (Ma_low (M := M) hc)
    constructor
    · rw [hr.congr (fun s => cc R M B 3 (a0 + a0 + a0 + L) s)
        (fun s => cvc (cc R M B 2) (Ma R M B) (a0 + a0 + a0 + L) s)
        (fun s hs => cc_three R M B hs _), p.1, ← f2r, ← f2i]
      rfl
    · rw [hi.congr (fun s => cc R M B 3 (a0 + a0 + a0 + L) s)
        (fun s => cvc (cc R M B 2) (Ma R M B) (a0 + a0 + a0 + L) s)
        (fun s hs => cc_three R M B hs _), p.2, ← f2r, ← f2i]
      rfl
  have p6 : ∀ L, Xr (fun s => cc R M B 6 ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s) = E6r (ein Xr Xi R M B a0) L ∧
      Xi (fun s => cc R M B 6 ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s) = E6i (ein Xr Xi R M B a0) L := by
    intro L
    have p := eis_step hr hi hmr hmi _ _ _ _ L v4 v2
    constructor
    · rw [hr.congr (fun s => cc R M B 6 ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s)
        (fun s => cvc (cc R M B 4) (cc R M B 2) ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s)
        (fun s hs => cc_six R M B hs _), p.1, ← f4r, ← f4i, ← f2r, ← f2i]
      rfl
    · rw [hi.congr (fun s => cc R M B 6 ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s)
        (fun s => cvc (cc R M B 4) (cc R M B 2) ((a0 + a0) + (a0 + a0) + (a0 + a0) + L) s)
        (fun s hs => cc_six R M B hs _), p.2, ← f4r, ← f4i, ← f2r, ← f2i]
      rfl
  have p7 : ∀ L, Xr (fun s => cc R M B 7 ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s) =
      E7r (ein Xr Xi R M B a0) L ∧
      Xi (fun s => cc R M B 7 ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s) =
      E7i (ein Xr Xi R M B a0) L := by
    intro L
    have p := eis_step hr hi hmr hmi _ _ _ _ L v5 v2
    constructor
    · rw [hr.congr (fun s => cc R M B 7 ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s)
        (fun s => cvc (cc R M B 5) (cc R M B 2) ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s)
        (fun s hs => cc_seven R M B hs _), p.1, ← f5r, ← f5i, ← f2r, ← f2i]
      rfl
    · rw [hi.congr (fun s => cc R M B 7 ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s)
        (fun s => cvc (cc R M B 5) (cc R M B 2) ((a0 + a0) + (a0 + a0) + (a0 - 1) + (a0 + a0) + L) s)
        (fun s hs => cc_seven R M B hs _), p.2, ← f5r, ← f5i, ← f2r, ← f2i]
      rfl
  exact ⟨f2r, f2i, funext fun L => ((p3 L).1).symm, funext fun L => ((p3 L).2).symm, f4r, f4i, f5r, f5i,
    funext fun L => ((p6 L).1).symm, funext fun L => ((p6 L).2).symm,
    funext fun L => ((p7 L).1).symm, funext fun L => ((p7 L).2).symm⟩
theorem pab_high {R B a0 n : ℕ} (hc : S1I.Cover R B a0 n) {r i : ℕ} (hr : r < 3) (hi : a0 + n ≤ i) (d : ℕ) :
    S1I.Pab 9 R B r i d = 0 := by
  unfold S1I.Pab
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ h
  have h1 := (hc m).2
  unfold Refined.coarse at h1
  rw [h.1] at h1
  omega
theorem mab_high {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) {i : ℕ} (hi : a0 + n + 1 ≤ i) (d : ℕ) :
    S1I.Mab 9 R M B i d = 0 := by
  unfold S1I.Mab
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ h
  have h1 := (hc m).2
  have h2 := h.1
  unfold Refined.mixIdx at h2
  split_ifs at h2 <;> omega
abbrev A9 (R M B a0 n : ℕ) : ChainG.GIn := S1I.arrays 9 R M B a0 n
theorem p0_pt {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ l, n ≤ l → ∀ s, (A9 R M B a0 n).p0 l s = 0 :=
  fun l hl s => pab_high hc (r := 0) (i := a0 + l) (by norm_num) (by omega) s
theorem wv_pt {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ l, n + 1 ≤ l → ∀ s, (A9 R M B a0 n).wv l s = 0 := by
  intro l hl s
  show S1I.Pab 9 R B 0 (a0 + l) s + 2 * S1I.Pab 9 R B 1 (a0 + l) s +
    2 * (if 1 ≤ l then S1I.Pab 9 R B 2 (a0 + l - 1) s else 0) = 0
  rw [pab_high hc (r := 0) (i := a0 + l) (by norm_num) (by omega), pab_high hc (r := 1) (i := a0 + l) (by norm_num)
    (by omega), pab_high hc (r := 2) (i := a0 + l - 1) (by norm_num) (by omega)]
  simp
theorem r1_pt {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ l, n ≤ l → ∀ s, (A9 R M B a0 n).r1 l s = 0 := by
  intro l hl s
  show S1I.Pab 9 R B 1 (a0 + l) s + S1I.Pab 9 R B 2 (a0 + l) s = 0
  rw [pab_high hc (r := 1) (i := a0 + l) (by norm_num) (by omega), pab_high hc (r := 2) (i := a0 + l) (by norm_num)
    (by omega)]
theorem av_pt {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ l, n ≤ l → ∀ s, (A9 R M B a0 n).av l s = 0 := by
  intro l hl s
  show S1I.Pab 9 R B 0 (a0 + l) s + S1I.Pab 9 R B 1 (a0 + l) s + S1I.Pab 9 R B 2 (a0 + l) s = 0
  rw [pab_high hc (r := 0) (i := a0 + l) (by norm_num) (by omega), pab_high hc (r := 1) (i := a0 + l) (by norm_num)
    (by omega), pab_high hc (r := 2) (i := a0 + l) (by norm_num) (by omega)]
theorem am_pt {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ l, n + 1 ≤ l → ∀ s, (A9 R M B a0 n).am l s = 0 :=
  fun l hl s => mab_high (M := M) hc (i := a0 + l) (by omega) s
theorem p0_van {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ i, n ≤ i → ChainLink.tot 6 (A9 R M B a0 n).p0 i = 0 :=
  fun i hi => Finset.sum_eq_zero (fun s _ => p0_pt (M := M) hc i hi s)
theorem wv_van {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ i, n + 1 ≤ i → ChainLink.tot 6 (A9 R M B a0 n).wv i = 0 :=
  fun i hi => Finset.sum_eq_zero (fun s _ => wv_pt (M := M) hc i hi s)
theorem r1_van {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ i, n ≤ i → ChainLink.tot 6 (A9 R M B a0 n).r1 i = 0 :=
  fun i hi => Finset.sum_eq_zero (fun s _ => r1_pt (M := M) hc i hi s)
theorem av_van {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ i, n ≤ i → ChainLink.tot 6 (A9 R M B a0 n).av i = 0 :=
  fun i hi => Finset.sum_eq_zero (fun s _ => av_pt (M := M) hc i hi s)
theorem am_van {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) :
    ∀ i, n + 1 ≤ i → ChainLink.tot 6 (A9 R M B a0 n).am i = 0 :=
  fun i hi => Finset.sum_eq_zero (fun s _ => am_pt (M := M) hc i hi s)
theorem lsT_van {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, n ≤ i → f i = 0) : ∀ i, 1 + n ≤ i → ChainT.lsT f i = 0 := by
  intro i hi
  unfold ChainT.lsT
  rw [ite_eq_left (show 1 ≤ i by omega)]
  exact hf (i - 1) (by omega)
theorem tot_x0 (a : ℕ → ℕ → ℕ) (l : ℕ) : (ChainLink.tot 6 a l : ℤ) = x0 (slots a l) := by
  rw [← S1I.chiL_one, chiL_x0]
theorem wv_eq {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (l d : ℕ) :
    (((A9 R M B a0 n).wv l d : ℕ) : ℤ) = Wa R B (a0 + l) d := by
  have e : (if 1 ≤ l then S1I.Pab 9 R B 2 (a0 + l - 1) d else 0) =
      (if 1 ≤ a0 + l then S1I.Pab 9 R B 2 (a0 + l - 1) d else 0) := by
    by_cases h : 1 ≤ l
    · rw [ite_eq_left h, ite_eq_left (show 1 ≤ a0 + l by omega)]
    · rw [ite_eq_right h]
      by_cases h' : 1 ≤ a0 + l
      · rw [ite_eq_left h', pab_low hc (r := 2) (i := a0 + l - 1) (by norm_num) (by omega)]
      · rw [ite_eq_right h']
  unfold Wa
  show ((S1I.Pab 9 R B 0 (a0 + l) d + 2 * S1I.Pab 9 R B 1 (a0 + l) d +
    2 * (if 1 ≤ l then S1I.Pab 9 R B 2 (a0 + l - 1) d else 0) : ℕ) : ℤ) = _
  rw [e]
theorem lanes_eq {X : (ℕ → ℤ) → ℤ} (hl : LinChi X) {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (l : ℕ) :
    X (slots (A9 R M B a0 n).p0 l) = (zin X R M B a0).v0 l ∧
    X (slots (A9 R M B a0 n).wv l) = (zin X R M B a0).vw l ∧
    X (slots (A9 R M B a0 n).r1 l) = (zin X R M B a0).vr l ∧
    X (slots (A9 R M B a0 n).av l) = (zin X R M B a0).va l ∧
    X (slots (A9 R M B a0 n).am l) = (zin X R M B a0).vm l := by
  refine ⟨rfl, hl.congr _ _ (fun d _ => wv_eq hc l d), rfl, hl.congr _ _ (fun d hd => ?_), rfl⟩
  exact (cc_one R M B hd (a0 + l)).symm
theorem lsT_cast {f : ℕ → ℕ} {F : ℕ → ℤ} (hF : ∀ i, (f i : ℤ) = F i) (j : ℕ) :
    (ChainT.lsT f j : ℤ) = lsZ F j := by
  unfold ChainT.lsT lsZ
  by_cases h : 1 ≤ j
  · rw [ite_eq_left h, ite_eq_left h, hF]
  · rw [ite_eq_right h, ite_eq_right h]
    try simp
theorem conv_cv {n m k : ℕ} {f g : ℕ → ℕ} {F G : ℕ → ℤ} (hf : ∀ i ≤ k, n ≤ i → f i = 0)
    (hg : ∀ j ≤ k, m ≤ j → g j = 0) (hF : ∀ i ≤ k, (f i : ℤ) = F i) (hG : ∀ j ≤ k, (g j : ℤ) = G j) :
    (conv n m f g k : ℤ) = cv F G k := by
  have e : conv n m f g k = ∑ p ∈ antidiagonal k, f p.1 * g p.2 := by
    unfold conv
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 < n <;> by_cases h2 : p.2 < m
    · rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_left h1, ite_eq_right h2, hg p.2 (by omega) (by omega), mul_zero]
    · rw [ite_eq_right h1, hf p.1 (by omega) (by omega), zero_mul, zero_mul]
    · rw [ite_eq_right h1, hf p.1 (by omega) (by omega), zero_mul, zero_mul]
  rw [e, Nat.cast_sum]
  unfold cv
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [Nat.cast_mul, hF p.1 (by omega), hG p.2 (by omega)]
theorem T_link {R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (mT : ChainT.TLen)
    (o3 : mT.m3 ≤ mT.m2) (o5 : mT.m5 ≤ mT.m4) (o6 : mT.m6 ≤ mT.m4) (o75 : mT.m7 ≤ mT.m5) :
    (∀ L, (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n)) L : ℤ) = Z2 (zin x0 R M B a0) L) ∧
    (∀ L < mT.m3, (ChainT.T3 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z3 (zin x0 R M B a0) L) ∧
    (∀ L < mT.m4, (ChainT.T4 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z4 (zin x0 R M B a0) L) ∧
    (∀ L < mT.m5, (ChainT.T5 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z5 (zin x0 R M B a0) L) ∧
    (∀ L < mT.m6, (ChainT.T6 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z6 (zin x0 R M B a0) L) ∧
    (∀ L < mT.m7, (ChainT.T7 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z7 (zin x0 R M B a0) L) := by
  have lq := fun l => lanes_eq lin_x0 (M := M) hc l
  have h0 : ∀ i, (ChainLink.tot 6 (A9 R M B a0 n).p0 i : ℤ) = (zin x0 R M B a0).v0 i :=
    fun i => (tot_x0 _ i).trans (lq i).1
  have hw : ∀ i, (ChainLink.tot 6 (A9 R M B a0 n).wv i : ℤ) = (zin x0 R M B a0).vw i :=
    fun i => (tot_x0 _ i).trans (lq i).2.1
  have hr : ∀ i, (ChainLink.tot 6 (A9 R M B a0 n).r1 i : ℤ) = (zin x0 R M B a0).vr i :=
    fun i => (tot_x0 _ i).trans (lq i).2.2.1
  have ha : ∀ i, (ChainLink.tot 6 (A9 R M B a0 n).av i : ℤ) = (zin x0 R M B a0).va i :=
    fun i => (tot_x0 _ i).trans (lq i).2.2.2.1
  have hm : ∀ i, (ChainLink.tot 6 (A9 R M B a0 n).am i : ℤ) = (zin x0 R M B a0).vm i :=
    fun i => (tot_x0 _ i).trans (lq i).2.2.2.2
  have t2 : ∀ L, (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n)) L : ℤ) = Z2 (zin x0 R M B a0) L := by
    intro L
    show ((conv n (n + 1) (ChainLink.tot 6 (A9 R M B a0 n).p0) (ChainLink.tot 6 (A9 R M B a0 n).wv) L +
      conv n (1 + n) (ChainLink.tot 6 (A9 R M B a0 n).r1) (ChainT.lsT (ChainLink.tot 6 (A9 R M B a0 n).r1)) L
        : ℕ) : ℤ) = _
    rw [Nat.cast_add,
      conv_cv (fun i _ h => p0_van (M := M) hc i h) (fun j _ h => wv_van (M := M) hc j h)
        (fun i _ => h0 i) (fun j _ => hw j),
      conv_cv (fun i _ h => r1_van (M := M) hc i h) (fun j _ h => lsT_van (r1_van (M := M) hc) j h)
        (fun i _ => hr i) (fun j _ => lsT_cast hr j)]
    rfl
  have t4 : ∀ L < mT.m4, (ChainT.T4 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z4 (zin x0 R M B a0) L := by
    intro L hL
    show (conv mT.m4 mT.m4 (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n))) (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n)))
      L : ℤ) = _
    rw [conv_cv (n := mT.m4) (m := mT.m4) (k := L) (fun i hi h => absurd h (by omega))
      (fun j hj h => absurd h (by omega)) (fun i _ => t2 i) (fun j _ => t2 j)]
    rfl
  have t5 : ∀ L < mT.m5, (ChainT.T5 (ChainLink.tin 6 (A9 R M B a0 n)) mT L : ℤ) = Z5 (zin x0 R M B a0) L := by
    intro L hL
    show (conv mT.m4 (1 + n) (ChainT.T4 (ChainLink.tin 6 (A9 R M B a0 n)) mT)
      (ChainT.lsT (ChainLink.tot 6 (A9 R M B a0 n).av)) L : ℤ) = _
    rw [conv_cv (n := mT.m4) (m := 1 + n) (k := L) (fun i hi h => absurd h (by omega))
      (fun j _ h => lsT_van (av_van (M := M) hc) j h) (fun i hi => t4 i (by omega)) (fun j _ => lsT_cast ha j)]
    rfl
  refine ⟨t2, fun L hL => ?_, t4, t5, fun L hL => ?_, fun L hL => ?_⟩
  · show (conv mT.m2 (n + 1) (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n))) (ChainLink.tot 6 (A9 R M B a0 n).am)
      L : ℤ) = _
    rw [conv_cv (n := mT.m2) (m := n + 1) (k := L) (fun i hi h => absurd h (by omega))
      (fun j _ h => am_van (M := M) hc j h) (fun i _ => t2 i) (fun j _ => hm j)]
    rfl
  · show (conv mT.m6 mT.m6 (ChainT.T4 (ChainLink.tin 6 (A9 R M B a0 n)) mT)
      (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n))) L : ℤ) = _
    rw [conv_cv (n := mT.m6) (m := mT.m6) (k := L) (fun i hi h => absurd h (by omega))
      (fun j hj h => absurd h (by omega)) (fun i hi => t4 i (by omega)) (fun j _ => t2 j)]
    rfl
  · show (conv mT.m7 mT.m7 (ChainT.T5 (ChainLink.tin 6 (A9 R M B a0 n)) mT)
      (ChainT.T2 (ChainLink.tin 6 (A9 R M B a0 n))) L : ℤ) = _
    rw [conv_cv (n := mT.m7) (m := mT.m7) (k := L) (fun i hi h => absurd h (by omega))
      (fun j hj h => absurd h (by omega)) (fun i hi => t5 i (by omega)) (fun j _ => t2 j)]
    rfl
theorem chiL_van {chi : ℕ → ℤ} {a : ℕ → ℕ → ℕ} {l : ℕ} (h : ∀ s, a l s = 0) : S1I.chiL 6 chi a l = 0 := by
  unfold S1I.chiL
  exact Finset.sum_eq_zero (fun s _ => by rw [h s]; simp)
theorem rep_of_uwords {X : (ℕ → ℤ) → ℤ} (hl : LinChi X) {chi : ℕ → ℤ}
    (hX : ∀ (a : ℕ → ℕ → ℕ) l, S1I.chiL 6 chi a l = X (slots a l))
    {w K R M B a0 n : ℕ} (hc : S1I.Cover R B a0 n) (hK : n + 1 ≤ K) {U0 Uw Ur Ua Um : ℕ}
    (hU : S1I.UWords 6 (uenc w K) chi (A9 R M B a0 n) U0 Uw Ur Ua Um) :
    Rep w K U0 (zin X R M B a0).v0 ∧ Rep w K Uw (zin X R M B a0).vw ∧ Rep w K Ur (zin X R M B a0).vr ∧
    Rep w K Ua (zin X R M B a0).va ∧ Rep w K Um (zin X R M B a0).vm := by
  have lq := fun l => lanes_eq hl (M := M) hc l
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hU.u0]
    exact rep_congr (rep_uenc (show n ≤ K by omega)
      (fun l (h1 : n ≤ l) _ => chiL_van (p0_pt (M := M) hc l h1))) (fun L _ => (hX _ L).trans (lq L).1)
  · rw [hU.uw]
    exact rep_congr (rep_uenc (show n + 1 ≤ K by omega)
      (fun l (h1 : n + 1 ≤ l) _ => chiL_van (wv_pt (M := M) hc l h1))) (fun L _ => (hX _ L).trans (lq L).2.1)
  · rw [hU.ur]
    exact rep_congr (rep_uenc (show n ≤ K by omega)
      (fun l (h1 : n ≤ l) _ => chiL_van (r1_pt (M := M) hc l h1))) (fun L _ => (hX _ L).trans (lq L).2.2.1)
  · rw [hU.ua]
    exact rep_congr (rep_uenc (show n ≤ K by omega)
      (fun l (h1 : n ≤ l) _ => chiL_van (av_pt (M := M) hc l h1))) (fun L _ => (hX _ L).trans (lq L).2.2.2.1)
  · rw [hU.um]
    exact rep_congr (rep_uenc (show n + 1 ≤ K by omega)
      (fun l (h1 : n + 1 ≤ l) _ => chiL_van (am_pt (M := M) hc l h1))) (fun L _ => (hX _ L).trans (lq L).2.2.2.2)
theorem cc_nonneg (R M B k i s : ℕ) : 0 ≤ cc R M B k i s := Int.natCast_nonneg _
theorem lane_bound (R M B k i : ℕ) :
    |x3 (fun s => cc R M B k i s)| ≤ x0 (fun s => cc R M B k i s) ∧
    |e1r (fun s => cc R M B k i s)| ≤ x0 (fun s => cc R M B k i s) ∧
    |e1i (fun s => cc R M B k i s)| ≤ x0 (fun s => cc R M B k i s) ∧
    |e2r (fun s => cc R M B k i s)| ≤ x0 (fun s => cc R M B k i s) ∧
    |e2i (fun s => cc R M B k i s)| ≤ x0 (fun s => cc R M B k i s) :=
  chi_le (fun s => cc_nonneg R M B k i s)
theorem recon_lane (beta : ℕ) (f : ℕ → ℤ) (g : ℕ → ℕ) (hg : ∀ s < 6, f s = (g s : ℤ))
    (x0n d3 a1 b1 a2 b2 : ℕ) (h0 : (x0n : ℤ) = x0 f) (h3 : (d3 : ℤ) = x3 f + beta)
    (h1r : (a1 : ℤ) = e1r f + beta) (h1i : (b1 : ℤ) = e1i f + beta)
    (h2r : (a2 : ℤ) = e2r f + beta) (h2i : (b2 : ℤ) = e2i f + beta) :
    Pilot.ChainU.recon6 beta x0n d3 a1 b1 a2 b2 = ([g 0, g 1, g 2, g 3, g 4, g 5], true) :=
  recon6_spec beta x0n d3 a1 b1 a2 b2 (x3 f) (e1r f) (e1i f) (e2r f) (e2i f) g h3 h1r h1i h2r h2i
    (fun s hs => by rw [h0, inv6_spec f hs, hg s hs])
end CutSound.BridgeU9b
end
end
section
noncomputable section
namespace CutSound.BridgeQ9
open CutSound.Refined CutSound.ChainU CutSound.ChainUW CutSound.BridgeU9 CutSound.BridgeU9b
def g9 (R M B k i s : ℕ) : ℕ := PairTree.ccnt 9 (idx (B := B) R M k) s i
def tot9 (R M B k i : ℕ) : ℕ :=
  g9 R M B k i 0 + g9 R M B k i 1 + g9 R M B k i 2 + g9 R M B k i 3 + g9 R M B k i 4 + g9 R M B k i 5
def chiN (X : (ℕ → ℤ) → ℤ) (R M B k base L : ℕ) : ℤ := X (fun s => cc R M B k (base + L) s)
theorem tot9_x0 (R M B k i : ℕ) : (tot9 R M B k i : ℤ) = x0 (fun s => cc R M B k i s) := by
  simp only [tot9, g9, x0, cc, Nat.cast_add]
theorem mod_iff_cls {n a : ℕ} (hn : n.Coprime 9) (ha : a.Coprime 9) :
    Nat.mod n 9 = Nat.mod a 9 ↔ GroupCyclic.cls 9 n = GroupCyclic.cls 9 a := by
  constructor
  · intro h
    unfold GroupCyclic.cls
    rw [h]
  · intro h
    rw [← (GroupCyclic.cls_spec PairTree.allowed9 hn).2, ← (GroupCyclic.cls_spec PairTree.allowed9 ha).2, h]
theorem cnt_g9 (R M B k : ℕ) {a : ℕ} (ha : a.Coprime 9) (i : ℕ) :
    Refined.cnt 9 (idx (B := B) R M k) a i = g9 R M B k i (GroupCyclic.cls 9 a) := by
  unfold Refined.cnt g9 PairTree.ccnt
  congr 1
  apply Finset.filter_congr
  intro t _
  rw [mod_iff_cls (Nat.Coprime.coprime_dvd_right (PairTree.allowed_dvd PairTree.allowed9)
    (PairTree.product_coprime t)) ha]
theorem cls9_lt {a : ℕ} (ha : a.Coprime 9) : GroupCyclic.cls 9 a < 6 := by
  have h := (GroupCyclic.cls_spec PairTree.allowed9 ha).1
  have e : GroupCyclic.size 9 = 6 := by decide
  rw [e] at h
  exact h
theorem biased_val {w : ℕ} {v : ℕ → ℤ} {L : ℕ} (hw : 0 < w) (h : -(2:ℤ)^(w-1) ≤ v L ∧ v L < 2^(w-1)) :
    (Signed.biased w v L : ℤ) = v L + 2^(w-1) ∧ Signed.biased w v L < 2^w := by
  have e : (Signed.biased w v L : ℤ) = v L + 2^(w-1) := by
    unfold Signed.biased
    exact Int.toNat_of_nonneg (by linarith [h.1])
  refine ⟨e, ?_⟩
  have h2 : (2:ℤ)^w = 2 * 2^(w-1) := by
    have hw' : w = (w - 1) + 1 := by omega
    calc (2:ℤ)^w = 2^((w - 1) + 1) := by rw [← hw']
      _ = 2 * 2^(w-1) := by ring
  have h3 : (Signed.biased w v L : ℤ) < (2:ℤ)^w := by
    rw [e, h2]
    linarith [h.2]
  exact_mod_cast h3
theorem dec_chi {cb w m R M B k base V : ℕ} {X : (ℕ → ℤ) → ℤ} (hw : cb + 1 ≤ w)
    (hX : ∀ f : ℕ → ℤ, (∀ s, 0 ≤ f s) → |X f| ≤ x0 f)
    (tb : ∀ L < m, tot9 R M B k (base + L) + 1 ≤ 2^cb) (hr : Rep w m V (chiN X R M B k base)) :
    Pilot.ChainU.decodeB w m V = Word.packed w m (Signed.biased w (chiN X R M B k base)) ∧
    ∀ L < m, (Signed.biased w (chiN X R M B k base) L : ℤ) = chiN X R M B k base L + 2^(w-1) ∧
      Signed.biased w (chiN X R M B k base) L < 2^w := by
  have rg : ∀ L < m, -(2:ℤ)^(w-1) ≤ chiN X R M B k base L ∧ chiN X R M B k base L < 2^(w-1) := by
    intro L hL
    have hb : |chiN X R M B k base L| ≤ (tot9 R M B k (base + L) : ℤ) :=
      le_of_le_of_eq (hX (fun s => cc R M B k (base + L) s) (fun s => cc_nonneg R M B k (base + L) s))
        (tot9_x0 R M B k (base + L)).symm
    exact dec_range hw hb (tb L hL)
  exact ⟨decodeB_eq (by omega) hr rg, fun L hL => biased_val (by omega) (rg L hL)⟩
structure OrderOK (TW cb w R M B k base m t z ar ai br bi : ℕ) : Prop where
  tw : t = Word.packed TW m (fun L => tot9 R M B k (base + L))
  tb : ∀ L < m, tot9 R M B k (base + L) + 1 ≤ 2^cb
  zw : Pilot.ChainU.decodeB w m z = Word.packed w m (Signed.biased w (chiN x3 R M B k base))
  arw : Pilot.ChainU.decodeB w m ar = Word.packed w m (Signed.biased w (chiN e1r R M B k base))
  aiw : Pilot.ChainU.decodeB w m ai = Word.packed w m (Signed.biased w (chiN e1i R M B k base))
  brw : Pilot.ChainU.decodeB w m br = Word.packed w m (Signed.biased w (chiN e2r R M B k base))
  biw : Pilot.ChainU.decodeB w m bi = Word.packed w m (Signed.biased w (chiN e2i R M B k base))
  bd : ∀ L < m, Signed.biased w (chiN x3 R M B k base) L < 2^w ∧
    Signed.biased w (chiN e1r R M B k base) L < 2^w ∧ Signed.biased w (chiN e1i R M B k base) L < 2^w ∧
    Signed.biased w (chiN e2r R M B k base) L < 2^w ∧ Signed.biased w (chiN e2i R M B k base) L < 2^w
  rc : ∀ L < m, Pilot.ChainU.recon6 (2^(w-1)) (tot9 R M B k (base + L))
      (Signed.biased w (chiN x3 R M B k base) L) (Signed.biased w (chiN e1r R M B k base) L)
      (Signed.biased w (chiN e1i R M B k base) L) (Signed.biased w (chiN e2r R M B k base) L)
      (Signed.biased w (chiN e2i R M B k base) L) =
    ([g9 R M B k (base + L) 0, g9 R M B k (base + L) 1, g9 R M B k (base + L) 2, g9 R M B k (base + L) 3,
      g9 R M B k (base + L) 4, g9 R M B k (base + L) 5], true)
theorem order_ok_le {TW cb w R M B k base m t z ar ai br bi : ℕ} {Tk : ℕ → ℕ} (hw : cb + 1 ≤ w)
    (ht : t = Word.packed TW m Tk) (hp : ∀ L < m, Tk L ≤ 2^cb - 1)
    (hT : ∀ L < m, (Tk L : ℤ) = x0 (fun s => cc R M B k (base + L) s))
    (hz : Rep w m z (chiN x3 R M B k base)) (har : Rep w m ar (chiN e1r R M B k base))
    (hai : Rep w m ai (chiN e1i R M B k base)) (hbr : Rep w m br (chiN e2r R M B k base))
    (hbi : Rep w m bi (chiN e2i R M B k base)) :
    OrderOK TW cb w R M B k base m t z ar ai br bi := by
  have eT : ∀ L < m, Tk L = tot9 R M B k (base + L) := fun L hL => by
    have h := (hT L hL).trans (tot9_x0 R M B k (base + L)).symm
    exact_mod_cast h
  have tb : ∀ L < m, tot9 R M B k (base + L) + 1 ≤ 2^cb := fun L hL => by
    have h1 := hp L hL
    have h2 : 1 ≤ 2^cb := Nat.one_le_two_pow
    have h3 := eT L hL
    omega
  obtain ⟨d3, v3⟩ := dec_chi (X := x3) hw (fun f hf => (chi_le hf).1) tb hz
  obtain ⟨d1r, v1r⟩ := dec_chi (X := e1r) hw (fun f hf => (chi_le hf).2.1) tb har
  obtain ⟨d1i, v1i⟩ := dec_chi (X := e1i) hw (fun f hf => (chi_le hf).2.2.1) tb hai
  obtain ⟨d2r, v2r⟩ := dec_chi (X := e2r) hw (fun f hf => (chi_le hf).2.2.2.1) tb hbr
  obtain ⟨d2i, v2i⟩ := dec_chi (X := e2i) hw (fun f hf => (chi_le hf).2.2.2.2) tb hbi
  have hb : ((2^(w-1) : ℕ) : ℤ) = (2:ℤ)^(w-1) := by norm_num
  refine ⟨ht.trans (Word.pack_congr TW m eT), tb, d3, d1r, d1i, d2r, d2i,
    fun L hL => ⟨(v3 L hL).2, (v1r L hL).2, (v1i L hL).2, (v2r L hL).2, (v2i L hL).2⟩, fun L hL => ?_⟩
  exact recon_lane (2^(w-1)) (fun s => cc R M B k (base + L) s) (g9 R M B k (base + L)) (fun s _ => rfl)
    (tot9 R M B k (base + L)) _ _ _ _ _ (tot9_x0 R M B k (base + L))
    (by rw [hb]; exact (v3 L hL).1) (by rw [hb]; exact (v1r L hL).1) (by rw [hb]; exact (v1i L hL).1)
    (by rw [hb]; exact (v2r L hL).1) (by rw [hb]; exact (v2i L hL).1)
theorem order_ok {TW cb w R M B k base m t z ar ai br bi : ℕ} {Tk : ℕ → ℕ} (hw : cb + 1 ≤ w)
    (ht : t = Word.packed TW m Tk) (hp : ChainT.Pair cb m Tk)
    (hT : ∀ L < m, (Tk L : ℤ) = x0 (fun s => cc R M B k (base + L) s))
    (hz : Rep w m z (chiN x3 R M B k base)) (har : Rep w m ar (chiN e1r R M B k base))
    (hai : Rep w m ai (chiN e1i R M B k base)) (hbr : Rep w m br (chiN e2r R M B k base))
    (hbi : Rep w m bi (chiN e2i R M B k base)) :
    OrderOK TW cb w R M B k base m t z ar ai br bi :=
  order_ok_le hw ht (ChainT.pair_le hp) hT hz har hai hbr hbi
def tList (TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm : ℕ) : List ℕ :=
  [(ChainT.words TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm).t2, (ChainT.words TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm).t3,
   (ChainT.words TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm).t4, (ChainT.words TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm).t5,
   (ChainT.words TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm).t6, (ChainT.words TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm).t7]
def zList (w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm : ℕ) : List ℕ :=
  [(zwords w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm).t2, (zwords w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm).t3,
   (zwords w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm).t4, (zwords w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm).t5,
   (zwords w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm).t6, (zwords w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm).t7]
def eList (w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami : ℕ) : List ℕ :=
  [(ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c2r,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c2i,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c3r,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c3i,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c4r,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c4i,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c5r,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c5i,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c6r,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c6i,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c7r,
   (ewords w m2 m3 m4 m5 m6 m7 P0r P0i Wr Wi R1r R1i Ar Ai Amr Ami).c7i]
def LanesOK (TW cb w n m2 m3 m4 m5 m6 m7 R M B a0 : ℕ) (T Z E1 E2 : List ℕ) : Prop :=
  ∃ t1 t2 t3 t4 t5 t6 t7 z1 z2 z3 z4 z5 z6 z7 a1r a1i a2r a2i a3r a3i a4r a4i a5r a5i a6r a6i a7r a7i
    b1r b1i b2r b2i b3r b3i b4r b4i b5r b5i b6r b6i b7r b7i : ℕ,
    T = [t1, t2, t3, t4, t5, t6, t7] ∧ Z = [z1, z2, z3, z4, z5, z6, z7] ∧
    E1 = [a1r, a1i, a2r, a2i, a3r, a3i, a4r, a4i, a5r, a5i, a6r, a6i, a7r, a7i] ∧
    E2 = [b1r, b1i, b2r, b2i, b3r, b3i, b4r, b4i, b5r, b5i, b6r, b6i, b7r, b7i] ∧
    OrderOK TW cb w R M B 1 a0 n t1 z1 a1r a1i b1r b1i ∧
    OrderOK TW cb w R M B 2 (bs a0 2) m2 t2 z2 a2r a2i b2r b2i ∧
    OrderOK TW cb w R M B 3 (bs a0 3) m3 t3 z3 a3r a3i b3r b3i ∧
    OrderOK TW cb w R M B 4 (bs a0 4) m4 t4 z4 a4r a4i b4r b4i ∧
    OrderOK TW cb w R M B 5 (bs a0 5) m5 t5 z5 a5r a5i b5r b5i ∧
    OrderOK TW cb w R M B 6 (bs a0 6) m6 t6 z6 a6r a6i b6r b6i ∧
    OrderOK TW cb w R M B 7 (bs a0 7) m7 t7 z7 a7r a7i b7r b7i
set_option maxHeartbeats 1000000 in
theorem lanes_core {R M B a0 n TW cb w K m2 m3 m4 m5 m6 m7 : ℕ}
    {T0 Tw Tr Ta Tm Z0 Zw Zr Za Zm aP0r aP0i aWr aWi aR1r aR1i aAr aAi aAmr aAmi : ℕ}
    {bP0r bP0i bWr bWi bR1r bR1i bAr bAi bAmr bAmi : ℕ}
    (hc : S1I.Cover R B a0 n) (ha : 1 ≤ a0)
    (hTI : S1I.TIns 6 TW (A9 R M B a0 n) T0 Tw Tr Ta Tm)
    (hZ : S1I.UWords 6 (uenc w K) t3 (A9 R M B a0 n) Z0 Zw Zr Za Zm)
    (h1r : S1I.UWords 6 (uenc w K) t1r (A9 R M B a0 n) aP0r aWr aR1r aAr aAmr)
    (h1i : S1I.UWords 6 (uenc w K) t1i (A9 R M B a0 n) aP0i aWi aR1i aAi aAmi)
    (h2r : S1I.UWords 6 (uenc w K) t2r (A9 R M B a0 n) bP0r bWr bR1r bAr bAmr)
    (h2i : S1I.UWords 6 (uenc w K) t2i (A9 R M B a0 n) bP0i bWi bR1i bAi bAmi)
    (lit : S1I.TLit TW cb ⟨m2, m3, m4, m5, m6, m7⟩) (hlt : 6 * (5 * (B + 1)) < 2^(TW - 1))
    (h54 : m5 ≤ m4) (hK2 : m2 ≤ K) (hKn : n + 1 ≤ K) (hn2 : n ≤ m2) (hw : cb + 1 ≤ w)
    (hT : S1I.tBool TW cb ⟨m2, m3, m4, m5, m6, m7⟩ T0 Tw Tr Ta Tm = true) :
    LanesOK TW cb w n m2 m3 m4 m5 m6 m7 R M B a0 (Ta :: tList TW m2 m3 m4 m5 m6 m7 T0 Tw Tr Ta Tm)
      (Za :: zList w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm)
      (aAr :: aAi :: eList w m2 m3 m4 m5 m6 m7 aP0r aP0i aWr aWi aR1r aR1i aAr aAi aAmr aAmi)
      (bAr :: bAi :: eList w m2 m3 m4 m5 m6 m7 bP0r bP0i bWr bWi bR1r bR1i bAr bAi bAmr bAmi) := by
  have tok := S1I.tok_arrays 9 R M B a0 n 6 TW cb ⟨m2, m3, m4, m5, m6, m7⟩ T0 Tw Tr Ta Tm hTI lit hlt hT
  obtain ⟨ew2, ew3, ew4, ew5, ew6, ew7, pr2, pr3, pr4, pr5, pr6, pr7⟩ :=
    ChainT.chainT_sound TW cb _ ⟨m2, m3, m4, m5, m6, m7⟩ tok
  have ia := ChainT.in_bound lit.hB lit.hTW _ tok.ba tok.ca
  obtain ⟨s0, sw, sr, sa, sm⟩ := hTI
  subst s0 sw sr sa sm
  have hUL : ULen m2 m3 m4 m5 m6 m7 := ⟨lit.o3, lit.o4, h54, lit.o6, lit.o7, lit.o75⟩
  obtain ⟨lt2, lt3, lt4, lt5, lt6, lt7⟩ :=
    T_link (M := M) hc ⟨m2, m3, m4, m5, m6, m7⟩ lit.o3 h54 lit.o6 lit.o75
  have rx0 := fun (L : ℕ) => real_link lin_x0 x0_cy (M := M) hc ha L
  have rx3 := fun (L : ℕ) => real_link lin_x3 x3_cy (M := M) hc ha L
  obtain ⟨ja2r, ja2i, ja3r, ja3i, ja4r, ja4i, ja5r, ja5i, ja6r, ja6i, ja7r, ja7i⟩ :=
    eis_link lin_e1r lin_e1i (fun f g => (e1_cy f g).1) (fun f g => (e1_cy f g).2) (M := M) hc ha
  obtain ⟨jb2r, jb2i, jb3r, jb3i, jb4r, jb4i, jb5r, jb5i, jb6r, jb6i, jb7r, jb7i⟩ :=
    eis_link lin_e2r lin_e2i (fun f g => (e2_cy f g).1) (fun f g => (e2_cy f g).2) (M := M) hc ha
  obtain ⟨rz0, rzw, rzr, rza, rzm⟩ := rep_of_uwords lin_x3 chiL_x3 hc hKn hZ
  obtain ⟨p0r, pwr, prr, par, pmr⟩ := rep_of_uwords lin_e1r (fun a l => (chiL_e1 a l).1) hc hKn h1r
  obtain ⟨p0i, pwi, pri, pai, pmi⟩ := rep_of_uwords lin_e1i (fun a l => (chiL_e1 a l).2) hc hKn h1i
  obtain ⟨q0r, qwr, qrr, qar, qmr⟩ := rep_of_uwords lin_e2r (fun a l => (chiL_e2 a l).1) hc hKn h2r
  obtain ⟨q0i, qwi, qri, qai, qmi⟩ := rep_of_uwords lin_e2i (fun a l => (chiL_e2 a l).2) hc hKn h2i
  obtain ⟨cz2, cz3, cz4, cz5, cz6, cz7⟩ :=
    chainZ_spec w m2 m3 m4 m5 m6 m7 Z0 Zw Zr Za Zm (zin x3 R M B a0) hUL
      (rep_mono hK2 rz0) (rep_mono hK2 rzw) (rep_mono hK2 rzr) (rep_mono hK2 rza) (rep_mono hK2 rzm)
  obtain ⟨ca2r, ca2i, ca3r, ca3i, ca4r, ca4i, ca5r, ca5i, ca6r, ca6i, ca7r, ca7i⟩ :=
    chainE_spec w m2 m3 m4 m5 m6 m7 aP0r aP0i aWr aWi aR1r aR1i aAr aAi aAmr aAmi (ein e1r e1i R M B a0) hUL
      (rep_mono hK2 p0r) (rep_mono hK2 p0i) (rep_mono hK2 pwr) (rep_mono hK2 pwi) (rep_mono hK2 prr)
      (rep_mono hK2 pri) (rep_mono hK2 par) (rep_mono hK2 pai) (rep_mono hK2 pmr) (rep_mono hK2 pmi)
  obtain ⟨cb2r, cb2i, cb3r, cb3i, cb4r, cb4i, cb5r, cb5i, cb6r, cb6i, cb7r, cb7i⟩ :=
    chainE_spec w m2 m3 m4 m5 m6 m7 bP0r bP0i bWr bWi bR1r bR1i bAr bAi bAmr bAmi (ein e2r e2i R M B a0) hUL
      (rep_mono hK2 q0r) (rep_mono hK2 q0i) (rep_mono hK2 qwr) (rep_mono hK2 qwi) (rep_mono hK2 qrr)
      (rep_mono hK2 qri) (rep_mono hK2 qar) (rep_mono hK2 qai) (rep_mono hK2 qmr) (rep_mono hK2 qmi)
  have hKn' : n ≤ K := by omega
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact order_ok_le (Tk := ChainLink.tot 6 (A9 R M B a0 n).av) hw rfl
      (fun L hL => ia L (show L < m2 by omega) hL)
      (fun L _ => (tot_x0 _ L).trans (lanes_eq lin_x0 (M := M) hc L).2.2.2.1)
      (rep_congr (rep_mono hKn' rza) (fun L _ => rfl)) (rep_congr (rep_mono hKn' par) (fun L _ => rfl))
      (rep_congr (rep_mono hKn' pai) (fun L _ => rfl)) (rep_congr (rep_mono hKn' qar) (fun L _ => rfl))
      (rep_congr (rep_mono hKn' qai) (fun L _ => rfl))
  · exact order_ok hw ew2 pr2 (fun L _ => (lt2 L).trans (rx0 L).1) (rep_congr cz2 (fun L _ => (rx3 L).1))
      (rep_congr ca2r (fun L _ => congrFun ja2r L)) (rep_congr ca2i (fun L _ => congrFun ja2i L))
      (rep_congr cb2r (fun L _ => congrFun jb2r L)) (rep_congr cb2i (fun L _ => congrFun jb2i L))
  · exact order_ok hw ew3 pr3 (fun L hL => (lt3 L hL).trans (rx0 L).2.1)
      (rep_congr cz3 (fun L _ => (rx3 L).2.1))
      (rep_congr ca3r (fun L _ => congrFun ja3r L)) (rep_congr ca3i (fun L _ => congrFun ja3i L))
      (rep_congr cb3r (fun L _ => congrFun jb3r L)) (rep_congr cb3i (fun L _ => congrFun jb3i L))
  · exact order_ok hw ew4 pr4 (fun L hL => (lt4 L hL).trans (rx0 L).2.2.1)
      (rep_congr cz4 (fun L _ => (rx3 L).2.2.1))
      (rep_congr ca4r (fun L _ => congrFun ja4r L)) (rep_congr ca4i (fun L _ => congrFun ja4i L))
      (rep_congr cb4r (fun L _ => congrFun jb4r L)) (rep_congr cb4i (fun L _ => congrFun jb4i L))
  · exact order_ok hw ew5 pr5 (fun L hL => (lt5 L hL).trans (rx0 L).2.2.2.1)
      (rep_congr cz5 (fun L _ => (rx3 L).2.2.2.1))
      (rep_congr ca5r (fun L _ => congrFun ja5r L)) (rep_congr ca5i (fun L _ => congrFun ja5i L))
      (rep_congr cb5r (fun L _ => congrFun jb5r L)) (rep_congr cb5i (fun L _ => congrFun jb5i L))
  · exact order_ok hw ew6 pr6 (fun L hL => (lt6 L hL).trans (rx0 L).2.2.2.2.1)
      (rep_congr cz6 (fun L _ => (rx3 L).2.2.2.2.1))
      (rep_congr ca6r (fun L _ => congrFun ja6r L)) (rep_congr ca6i (fun L _ => congrFun ja6i L))
      (rep_congr cb6r (fun L _ => congrFun jb6r L)) (rep_congr cb6i (fun L _ => congrFun jb6i L))
  · exact order_ok hw ew7 pr7 (fun L hL => (lt7 L hL).trans (rx0 L).2.2.2.2.2)
      (rep_congr cz7 (fun L _ => (rx3 L).2.2.2.2.2))
      (rep_congr ca7r (fun L _ => congrFun ja7r L)) (rep_congr ca7i (fun L _ => congrFun ja7i L))
      (rep_congr cb7r (fun L _ => congrFun jb7r L)) (rep_congr cb7i (fun L _ => congrFun jb7i L))
def CellsOK (R M D : ℕ) : Prop :=
  ∃ (node J Jt : ℕ → ℕ) (N : ℕ), BridgeCells.Nodes R N node J ∧ (∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i) ∧
    ∀ a < 9, a.Coprime 9 → ∀ i < N, Node.cellTest (Nat.totient 9) (Node.den 9 R) (3*R) (Jt i) (node i)
      (node (i+1)) (Node.box 9 R M D a (node i) (J i)).lo (Node.box 9 R M D a (node (i+1)) (J (i+1))).hi = true
theorem lowCert9 {R M D : ℕ} (hR : 0 < R) (lc : LongCert 9 D) (h : CellsOK R M D) : LowCert 9 := by
  obtain ⟨node, J, Jt, N, nd, hJt, ok⟩ := h
  exact BridgeCells.lowCert_of_cells (M := M) node J Jt (by decide) hR lc nd hJt ok
end CutSound.BridgeQ9
end
end
section
noncomputable section
namespace CutSound.PagesThr
open CutSound.BridgeQ9
def kLo (R D x J : ℕ) : ℤ :=
  840 * (Rank.numerator : ℤ) * (Node.center R Node.cap x J).lo -
    840 * (Node.fac 9 : ℤ) * ((Long.nonzeroDivs Node.cap x).card : ℤ) * (D : ℤ) * (3 * (J : ℤ) + 1)
def kHi (R D x J : ℕ) : ℤ :=
  840 * (Rank.numerator : ℤ) * (Node.center R Node.cap x J).hi +
    840 * (Node.fac 9 : ℤ) * (((Long.nonzeroDivs Node.cap x).card : ℤ) * (D : ℤ) + 13) * (3 * (J : ℤ) + 1)
theorem box_lo (R M D a x J : ℕ) :
    (Node.box 9 R M D a x J).lo = (Node.fac 9 : ℤ) * (Node.shortBox 9 R M a J).lo + kLo R D x J := by
  simp only [Node.box, kLo]
  ring
theorem box_hi (R M D a x J : ℕ) :
    (Node.box 9 R M D a x J).hi = (Node.fac 9 : ℤ) * (Node.shortBox 9 R M a J).hi + kHi R D x J := by
  simp only [Node.box, kHi]
  ring
theorem cellTest_of_thr {Phi dn R3 Jt l u f sl kl sh kh tl th : ℤ} (hQ : 0 ≤ Phi * (3360 * Jt) * f)
    (hl : u * dn * (3360 * Jt) ≤ Phi * (3360 * Jt) * f * tl + Phi * (3360 * Jt) * kl + dn * Phi * l * R3)
    (hh : Phi * (3360 * Jt) * f * th + Phi * (3360 * Jt) * kh ≤ l * dn * (3360 * Jt) + dn * Phi * l * R3)
    (hsl : tl ≤ sl) (hsh : sh ≤ th) :
    Node.cellTest Phi dn R3 Jt l u (f * sl + kl) (f * sh + kh) = true := by
  have m1 : Phi * (3360 * Jt) * f * tl ≤ Phi * (3360 * Jt) * f * sl := mul_le_mul_of_nonneg_left hsl hQ
  have m2 : Phi * (3360 * Jt) * f * sh ≤ Phi * (3360 * Jt) * f * th := mul_le_mul_of_nonneg_left hsh hQ
  simp only [Node.cellTest, decide_eq_true_eq]
  constructor
  · linarith
  · linarith
theorem shortBox_g9 (R M J : ℕ) {a : ℕ} (ha : a.Coprime 9) :
    Node.shortBox 9 R M a J =
      Split.shortF (fun k i => (g9 R M Node.cap k i (GroupCyclic.cls 9 a) : ℤ)) J := by
  rw [Split.shortBox_eq]
  congr 1
  funext k i
  rw [cnt_g9 R M Node.cap k ha i]
theorem cellsOK_of_parts {R M D N : ℕ} (node J Jt : ℕ → ℕ) (tl th : ℕ → ℤ)
    (nd : BridgeCells.Nodes R N node J) (hJt : ∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i)
    (hl : ∀ i < N, (node (i+1) : ℤ) * (Node.den 9 R : ℤ) * (3360 * (Jt i : ℤ)) ≤
      (Nat.totient 9 : ℤ) * (3360 * (Jt i : ℤ)) * (Node.fac 9 : ℤ) * tl i +
      (Nat.totient 9 : ℤ) * (3360 * (Jt i : ℤ)) * kLo R D (node i) (J i) +
      (Node.den 9 R : ℤ) * (Nat.totient 9 : ℤ) * (node i : ℤ) * (3 * (R : ℤ)))
    (hh : ∀ i < N, (Nat.totient 9 : ℤ) * (3360 * (Jt i : ℤ)) * (Node.fac 9 : ℤ) * th i +
      (Nat.totient 9 : ℤ) * (3360 * (Jt i : ℤ)) * kHi R D (node (i+1)) (J (i+1)) ≤
      (node i : ℤ) * (Node.den 9 R : ℤ) * (3360 * (Jt i : ℤ)) +
      (Node.den 9 R : ℤ) * (Nat.totient 9 : ℤ) * (node i : ℤ) * (3 * (R : ℤ)))
    (hcl : ∀ s < 6, ∀ i < N,
      tl i ≤ (Split.shortF (fun k i => (g9 R M Node.cap k i s : ℤ)) (J i)).lo ∧
      (Split.shortF (fun k i => (g9 R M Node.cap k i s : ℤ)) (J (i+1))).hi ≤ th i) :
    CellsOK R M D := by
  refine ⟨node, J, Jt, N, nd, hJt, fun a _ hc i hi => ?_⟩
  have hs := hcl (GroupCyclic.cls 9 a) (cls9_lt hc) i hi
  rw [box_lo, box_hi, shortBox_g9 R M (J i) hc, shortBox_g9 R M (J (i+1)) hc]
  exact cellTest_of_thr (by positivity) (hl i hi) (hh i hi) hs.1 hs.2
end CutSound.PagesThr
end
end
section
namespace CutSound.Edge
open Finset
def scale : ℕ := 1 <<< 160
def one : ℕ × ℕ := (scale, scale)
def unit (s : ℕ) : ℕ × ℕ := (s, s+1)
def mul (p r : ℕ × ℕ) : ℕ × ℕ := (p.1*r.1/scale, (p.2*r.2+scale-1)/scale)
def descend (s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => one
  | k+1, j =>
    if j = 0 then one else
    let p := descend s k (j/2)
    let sq := mul p p
    if Nat.mod j 2 = 0 then sq else mul sq (unit s)
def atIdx (s j : ℕ) : ℕ × ℕ := descend s 40 j
def up (v : ℕ) : ℕ := (v + scale - 1)/scale
def isExact (p : ℕ × ℕ) : Bool := up p.1 == up p.2
def edge (s j : ℕ) : ℕ := up (atIdx s j).1
def edgeOk (s j v : ℕ) : Bool := isExact (atIdx s j) && edge s j == v
theorem scale_eq : scale = 2^160 := Nat.one_shiftLeft 160
theorem scale_val : scale = 1461501637330902918203684832716283019655932542976 := by
  rw [scale_eq]; norm_num
theorem scale_pos : 0 < scale := by rw [scale_eq]; exact Nat.two_pow_pos 160
theorem scale_sq : scale * scale = 2^320 := by rw [scale_eq, ← pow_add]
def Covers (R : ℕ) (j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ (scale:ℝ) * Real.exp ((j:ℝ)/(R : ℝ)) ∧
    (scale:ℝ) * Real.exp ((j:ℝ)/(R : ℝ)) ≤ p.2
theorem one_covers (R : ℕ) : Covers R 0 one := by norm_num [Covers, one]
theorem covers_le {R : ℕ} {j : ℕ} {p : ℕ × ℕ} (h : Covers R j p) : p.1 ≤ p.2 := by
  exact_mod_cast h.1.trans h.2
theorem le_up_mul (x : ℕ) : x ≤ (x + scale - 1)/scale*scale := by rw [scale_val]; omega
theorem mul_covers {R : ℕ} {a b : ℕ} {p r : ℕ × ℕ} (hp : Covers R a p) (hr : Covers R b r) :
    Covers R (a+b) (mul p r) := by
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul p r).1:ℝ) * scale ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) scale
  have u : (p.2:ℝ)*r.2 ≤ ((mul p r).2:ℝ)*scale := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale-1)/scale)*scale := le_up_mul _
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)
theorem descend_covers {R : ℕ} {s : ℕ} (hs : Covers R 1 (unit s)) :
    ∀ (k j : ℕ), j < 2^k → Covers R j (descend s k j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hz : j = 0 := by simpa using hj
    subst hz
    exact one_covers R
  | succ k ih =>
    intro j hj
    have hdiv : Nat.mod j 2 + 2 * (j/2) = j := Nat.mod_add_div j 2
    have hrem : Nat.mod j 2 < 2 := Nat.mod_lt j (by decide)
    have hhalf : j/2 < 2^k := by
      rw [pow_succ] at hj
      omega
    simp only [descend]
    split_ifs with hz hpar
    · subst hz; exact one_covers R
    · have h := ih (j/2) hhalf
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := ih (j/2) hhalf
      have h2 := mul_covers (mul_covers h h) hs
      rwa [show j/2+j/2+1 = j by omega] at h2
theorem atIdx_covers {R : ℕ} {s j : ℕ} (hs : Covers R 1 (unit s)) (hj : j < 2^40) :
    Covers R j (atIdx s j) := descend_covers hs 40 j hj
theorem descend_fuel (s : ℕ) : ∀ (k t j : ℕ), j < 2^k → descend s (k + t) j = descend s k j := by
  intro k
  induction k with
  | zero =>
    intro t j hj
    have hz : j = 0 := by simpa using hj
    subst hz
    cases t with
    | zero => rfl
    | succ t => simp [descend]
  | succ k ih =>
    intro t j hj
    have hhalf : j/2 < 2^k := by
      rw [pow_succ] at hj
      omega
    rw [show k + 1 + t = (k + t) + 1 by omega]
    simp only [descend, ih t (j/2) hhalf]
theorem up_le (v n : ℕ) : up v ≤ n ↔ v ≤ n*scale := by
  unfold up
  rw [scale_val]
  omega
abbrev exactEdge (p : ℕ × ℕ) : Bool := isExact p
theorem boundary {R : ℕ} {j : ℕ} {p : ℕ × ℕ} (h : Covers R j p) (eq : isExact p = true) (n : ℕ) :
    up p.1 ≤ n ↔ Real.exp ((j:ℝ)/(R : ℝ)) ≤ n := by
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have e : up p.1 = up p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale := (up_le _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale)
noncomputable def logBin (R n : ℕ) : ℕ := ⌊(R : ℝ) * Real.log (n : ℝ)⌋₊
theorem logBin_bounds {R n : ℕ} (hR : 0 < R) (hn : 0 < n) :
    (logBin R n : ℝ) / R ≤ Real.log n ∧ Real.log n < ((logBin R n : ℝ) + 1) / R := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  have hz := mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : 1 ≤ (n : ℝ)))
  unfold logBin
  rw [div_le_iff₀ hr, lt_div_iff₀ hr, mul_comm (Real.log _)]
  exact ⟨Nat.floor_le hz, Nat.lt_floor_add_one _⟩
theorem index_le {R j n : ℕ} {p : ℕ × ℕ} (hR : 0 < R) (hp : Covers R j p)
    (ep : isExact p = true) (hn : 0 < n) :
    j ≤ logBin R n ↔ up p.1 ≤ n := by
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have nz := mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ hr, mul_comm (Real.log _)]
  exact Nat.le_floor_iff nz
noncomputable def ideal (R j : ℕ) : ℕ := ⌈Real.exp ((j : ℝ)/(R : ℝ))⌉₊
theorem ideal_log {R n j : ℕ} (hR : 0 < R) (hn : 0<n) : ideal R j ≤ n ↔ j ≤ logBin R n := by
  have rpos : (0 : ℝ)< (R : ℝ) := by exact_mod_cast hR
  have npos : (0 : ℝ)<n := by exact_mod_cast hn
  have pos := mul_nonneg rpos.le (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ)≤n))
  rw [ideal,Nat.ceil_le,← Real.le_log_iff_exp_le npos,div_le_iff₀ rpos,logBin,Nat.le_floor_iff pos,mul_comm]
theorem ideal_mono (R : ℕ) {j k : ℕ} (h : j≤k) : ideal R j ≤ ideal R k := by
  apply Nat.ceil_mono
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))
theorem ideal_pos (R : ℕ) (j : ℕ) : 0 < ideal R j := by
  unfold ideal
  exact Nat.ceil_pos.mpr (Real.exp_pos _)
theorem terminal {R : ℕ} {j : ℕ} {p : ℕ × ℕ} (c : Covers R j p) (ok : isExact p = true) :
    up p.1 = ideal R j := by
  have h := boundary c ok
  exact Nat.le_antisymm ((h _).2 (Nat.le_ceil _)) (Nat.ceil_le.mpr ((h _).1 le_rfl))
theorem edgeOk_sound {R : ℕ} {s j v : ℕ} (hs : Covers R 1 (unit s)) (hj : j < 2^40)
    (ok : edgeOk s j v = true) : v = ideal R j := by
  simp only [edgeOk, Bool.and_eq_true, beq_iff_eq] at ok
  have t := terminal (atIdx_covers hs hj) ok.1
  rw [← ok.2]
  exact t
theorem logBin_of_edges {R n j : ℕ} (hR : 0 < R) (hn : 0 < n) (lo : ideal R j ≤ n)
    (hi : n < ideal R (j+1)) : logBin R n = j := by
  have h1 := (ideal_log hR hn).1 lo
  have h2 : ¬ j + 1 ≤ logBin R n := fun h => Nat.not_le_of_gt hi ((ideal_log hR hn).2 h)
  omega
def ceilProd (x y : ℕ) := (x*y+(2^320-1))/2^320
theorem ceilProd_le (x y n : ℕ) : ceilProd x y ≤ n ↔ x*y ≤ n*2^320 := by
  unfold ceilProd
  norm_num1
  omega
theorem tight_product {R : ℕ} {a b : ℕ} {p r : ℕ×ℕ}
    (ha : Covers R a p) (hb : Covers R b r)
    (eqn : ceilProd p.1 r.1 = ceilProd p.2 r.2) :
    ceilProd p.1 r.1 = ideal R (a+b) := by
  have eqprod : ((scale:ℝ)*Real.exp ((a:ℝ)/(R:ℝ)))*((scale:ℝ)*Real.exp ((b:ℝ)/(R:ℝ))) =
      (2:ℝ)^320 * Real.exp (((a+b:ℕ):ℝ)/(R:ℝ)) := by
    rw [Nat.cast_add,add_div,Real.exp_add]
    have sq : (scale : ℝ)*scale=2^320 := by exact_mod_cast scale_sq
    rw [← sq]
    ring
  have hs0 : (0:ℝ) ≤ scale := Nat.cast_nonneg _
  have low := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg hs0 (Real.exp_pos _).le)
  have up := mul_le_mul ha.2 hb.2 (mul_nonneg hs0 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  rw [eqprod] at low up
  have eqbound (n : ℕ) : ceilProd p.1 r.1 ≤ n ↔ Real.exp (((a+b:ℕ):ℝ)/(R:ℝ)) ≤ n := by
    constructor
    · intro h
      have le := (ceilProd_le _ _ _).1 (eqn ▸ h)
      have z : (p.2:ℝ)*r.2 ≤ (n:ℝ)*2^320 := by exact_mod_cast le
      apply (le_of_mul_le_mul_left · (by norm_num : (0:ℝ)<2^320))
      simpa only [mul_comm (n:ℝ) ((2:ℝ)^320)] using up.trans z
    · intro h
      apply (ceilProd_le _ _ _).2
      have z := low.trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤2^320))
      exact_mod_cast (by simpa only [mul_comm ((2:ℝ)^320) (n:ℝ)] using z :
        (p.1:ℝ)*r.1 ≤ (n:ℝ)*2^320)
  exact Nat.le_antisymm ((eqbound _).2 (Nat.le_ceil _)) (Nat.ceil_le.mpr ((eqbound _).1 le_rfl))
end CutSound.Edge
end
section
noncomputable section
namespace CutSound.PagesQ9
open CutSound.BridgeQ9 CutSound.PagesThr
structure Plan where
  R : ℕ
  J0 : ℕ
  N : ℕ
  st : ℕ
  G : ℕ
def p9 : Plan := ⟨283600, 7836157, 653014, 65531, 10⟩
def gBase (P : Plan) (g : ℕ) : ℕ := if g + 1 < P.G then P.st * g else P.N + 1 - P.st
def gOf (P : Plan) (nu : ℕ) : ℕ := min (nu / P.st) (P.G - 1)
def node (P : Plan) (i : ℕ) : ℕ := Edge.ideal P.R (P.J0 + i)
def J (P : Plan) (i : ℕ) : ℕ := P.J0 + i
def Jt (P : Plan) (i : ℕ) : ℕ := 3 * (P.J0 + i + 1) + 1
def lane96 (W j : ℕ) : ℤ := (Word.laneE 96 j W : ℤ) - 2^89
def tlOf (P : Plan) (tlW : ℕ → ℕ) (i : ℕ) : ℤ := lane96 (tlW (gOf P i)) (i - gBase P (gOf P i))
def thOf (P : Plan) (thW : ℕ → ℕ) (i : ℕ) : ℤ :=
  lane96 (thW (gOf P (i + 1))) (i + 1 - gBase P (gOf P (i + 1)))
def O1 (P : Plan) : Prop := BridgeCells.Nodes P.R P.N (node P) (J P)
def O2 (P : Plan) (D : ℕ) (tlW thW : ℕ → ℕ) : Prop :=
  (∀ i < P.N, (node P (i+1) : ℤ) * (Node.den 9 P.R : ℤ) * (3360 * (Jt P i : ℤ)) ≤
      (Nat.totient 9 : ℤ) * (3360 * (Jt P i : ℤ)) * (Node.fac 9 : ℤ) * tlOf P tlW i +
      (Nat.totient 9 : ℤ) * (3360 * (Jt P i : ℤ)) * kLo P.R D (node P i) (J P i) +
      (Node.den 9 P.R : ℤ) * (Nat.totient 9 : ℤ) * (node P i : ℤ) * (3 * (P.R : ℤ))) ∧
  (∀ i < P.N, (Nat.totient 9 : ℤ) * (3360 * (Jt P i : ℤ)) * (Node.fac 9 : ℤ) * thOf P thW i +
      (Nat.totient 9 : ℤ) * (3360 * (Jt P i : ℤ)) * kHi P.R D (node P (i+1)) (J P (i+1)) ≤
      (node P i : ℤ) * (Node.den 9 P.R : ℤ) * (3360 * (Jt P i : ℤ)) +
      (Node.den 9 P.R : ℤ) * (Nat.totient 9 : ℤ) * (node P i : ℤ) * (3 * (P.R : ℤ)))
def O3 (P : Plan) (M : ℕ) (tlW thW : ℕ → ℕ) : Prop :=
  ∀ s < 6, ∀ i < P.N,
    tlOf P tlW i ≤ (Split.shortF (fun k i => (g9 P.R M Node.cap k i s : ℤ)) (J P i)).lo ∧
    (Split.shortF (fun k i => (g9 P.R M Node.cap k i s : ℤ)) (J P (i+1))).hi ≤ thOf P thW i
theorem cellsOK_plan (P : Plan) (M D : ℕ) (tlW thW : ℕ → ℕ) (h1 : O1 P) (h2 : O2 P D tlW thW)
    (h3 : O3 P M tlW thW) : CellsOK P.R M D :=
  cellsOK_of_parts (node P) (J P) (Jt P) (tlOf P tlW) (thOf P thW) h1
    (fun i _ => by unfold J Jt; omega) h2.1 h2.2 h3
end CutSound.PagesQ9
end
end
section
noncomputable section
namespace CutSound.PagesIfaceQ
open CutSound.BridgeQ9 CutSound.PagesThr CutSound.PagesQ9
def kLoQ (q R D x J : ℕ) : ℤ :=
  840 * (Rank.numerator : ℤ) * (Node.center R Node.cap x J).lo -
    840 * (Node.fac q : ℤ) * ((Long.nonzeroDivs Node.cap x).card : ℤ) * (D : ℤ) * (3 * (J : ℤ) + 1)
def kHiQ (q R D x J : ℕ) : ℤ :=
  840 * (Rank.numerator : ℤ) * (Node.center R Node.cap x J).hi +
    840 * (Node.fac q : ℤ) * (((Long.nonzeroDivs Node.cap x).card : ℤ) * (D : ℤ) + 13) * (3 * (J : ℤ) + 1)
theorem kLo_eq (R D x J : ℕ) : kLo R D x J = kLoQ 9 R D x J := rfl
theorem kHi_eq (R D x J : ℕ) : kHi R D x J = kHiQ 9 R D x J := rfl
theorem box_loQ (q R M D a x J : ℕ) :
    (Node.box q R M D a x J).lo = (Node.fac q : ℤ) * (Node.shortBox q R M a J).lo + kLoQ q R D x J := by
  simp only [Node.box, kLoQ]
  ring
theorem box_hiQ (q R M D a x J : ℕ) :
    (Node.box q R M D a x J).hi = (Node.fac q : ℤ) * (Node.shortBox q R M a J).hi + kHiQ q R D x J := by
  simp only [Node.box, kHiQ]
  ring
def CellsOKq (q R M D : ℕ) : Prop :=
  ∃ (node J Jt : ℕ → ℕ) (N : ℕ), BridgeCells.Nodes R N node J ∧ (∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i) ∧
    ∀ a < q, a.Coprime q → ∀ i < N, Node.cellTest (Nat.totient q) (Node.den q R) (3*R) (Jt i) (node i)
      (node (i+1)) (Node.box q R M D a (node i) (J i)).lo (Node.box q R M D a (node (i+1)) (J (i+1))).hi = true
theorem cellsOK_eq (R M D : ℕ) : CellsOK R M D = CellsOKq 9 R M D := rfl
theorem lowCertQ {q R M D : ℕ} (hq : q ∈ LogShort.L25) (hR : 0 < R) (lc : LongCert q D)
    (h : CellsOKq q R M D) : LowCert q := by
  obtain ⟨node, J, Jt, N, nd, hJt, ok⟩ := h
  exact BridgeCells.lowCert_of_cells (M := M) node J Jt hq hR lc nd hJt ok
theorem cellsOK_of_partsQ {q R M D N : ℕ} (node J Jt : ℕ → ℕ) (tl th : ℕ → ℤ)
    (nd : BridgeCells.Nodes R N node J) (hJt : ∀ i < N, 3 * J (i + 1) + 1 ≤ Jt i)
    (hl : ∀ i < N, (node (i+1) : ℤ) * (Node.den q R : ℤ) * (3360 * (Jt i : ℤ)) ≤
      (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * (Node.fac q : ℤ) * tl i +
      (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * kLoQ q R D (node i) (J i) +
      (Node.den q R : ℤ) * (Nat.totient q : ℤ) * (node i : ℤ) * (3 * (R : ℤ)))
    (hh : ∀ i < N, (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * (Node.fac q : ℤ) * th i +
      (Nat.totient q : ℤ) * (3360 * (Jt i : ℤ)) * kHiQ q R D (node (i+1)) (J (i+1)) ≤
      (node i : ℤ) * (Node.den q R : ℤ) * (3360 * (Jt i : ℤ)) +
      (Node.den q R : ℤ) * (Nat.totient q : ℤ) * (node i : ℤ) * (3 * (R : ℤ)))
    (hcl : ∀ a < q, a.Coprime q → ∀ i < N,
      tl i ≤ (Node.shortBox q R M a (J i)).lo ∧ (Node.shortBox q R M a (J (i+1))).hi ≤ th i) :
    CellsOKq q R M D := by
  refine ⟨node, J, Jt, N, nd, hJt, fun a ha hc i hi => ?_⟩
  have hs := hcl a ha hc i hi
  rw [box_loQ, box_hiQ]
  exact cellTest_of_thr (by positivity) (hl i hi) (hh i hi) hs.1 hs.2
def O2q (q : ℕ) (P : Plan) (D : ℕ) (tlW thW : ℕ → ℕ) : Prop :=
  (∀ i < P.N, (node P (i+1) : ℤ) * (Node.den q P.R : ℤ) * (3360 * (Jt P i : ℤ)) ≤
      (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * (Node.fac q : ℤ) * tlOf P tlW i +
      (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * kLoQ q P.R D (node P i) (J P i) +
      (Node.den q P.R : ℤ) * (Nat.totient q : ℤ) * (node P i : ℤ) * (3 * (P.R : ℤ))) ∧
  (∀ i < P.N, (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * (Node.fac q : ℤ) * thOf P thW i +
      (Nat.totient q : ℤ) * (3360 * (Jt P i : ℤ)) * kHiQ q P.R D (node P (i+1)) (J P (i+1)) ≤
      (node P i : ℤ) * (Node.den q P.R : ℤ) * (3360 * (Jt P i : ℤ)) +
      (Node.den q P.R : ℤ) * (Nat.totient q : ℤ) * (node P i : ℤ) * (3 * (P.R : ℤ)))
theorem o2_eq (P : Plan) (D : ℕ) (tlW thW : ℕ → ℕ) : O2 P D tlW thW = O2q 9 P D tlW thW := rfl
def O3box (q : ℕ) (P : Plan) (M : ℕ) (tlW thW : ℕ → ℕ) : Prop :=
  ∀ a < q, a.Coprime q → ∀ i < P.N,
    tlOf P tlW i ≤ (Node.shortBox q P.R M a (J P i)).lo ∧ (Node.shortBox q P.R M a (J P (i+1))).hi ≤ thOf P thW i
theorem o3box9 {P : Plan} {M : ℕ} {tlW thW : ℕ → ℕ} (h : O3 P M tlW thW) : O3box 9 P M tlW thW := by
  intro a _ hc i hi
  have hs := h (GroupCyclic.cls 9 a) (cls9_lt hc) i hi
  rw [shortBox_g9 P.R M (J P i) hc, shortBox_g9 P.R M (J P (i+1)) hc]
  exact hs
theorem cellsOK_planQ (q : ℕ) (P : Plan) (M D : ℕ) (tlW thW : ℕ → ℕ) (h1 : O1 P) (h2 : O2q q P D tlW thW)
    (h3 : O3box q P M tlW thW) : CellsOKq q P.R M D :=
  cellsOK_of_partsQ (node P) (J P) (Jt P) (tlOf P tlW) (thOf P thW) h1
    (fun i _ => by unfold J Jt; omega) h2.1 h2.2 h3
end CutSound.PagesIfaceQ
end
end
section
noncomputable section
namespace CutSound.PagesL4
open Finset CutSound.Word CutSound.PagesU1 CutSound.PagesU1b CutSound.PagesU4 CutSound.PagesU5 CutSound.PagesU6
  CutSound.PagesU7 CutSound.PagesQ9
theorem node_lane_gen {P : Plan} {h : ℕ} (hG : 0 < P.G) (hst : 0 < P.st) (hst5 : P.st + 5 ≤ 2^h)
    (hcov : P.N + 1 ≤ P.st * (P.G - 1) + P.st) {ν : ℕ} (hν : ν ≤ P.N) :
    gOf P ν < P.G ∧ gBase P (gOf P ν) ≤ ν ∧ ν - gBase P (gOf P ν) < 2^h - 5 := by
  have hdm := Nat.div_add_mod ν P.st
  have hml := Nat.mod_lt ν hst
  unfold gOf gBase
  by_cases hA : ν / P.st < P.G - 1
  · rw [min_eq_left (le_of_lt hA), if_pos (show ν / P.st + 1 < P.G by omega)]
    omega
  · rw [min_eq_right (show P.G - 1 ≤ ν / P.st by omega), if_neg (show ¬ (P.G - 1 + 1 < P.G) by omega)]
    have h1 : P.st * (P.G - 1) ≤ P.st * (ν / P.st) := Nat.mul_le_mul_left _ (by omega)
    omega
theorem gBase_step {P : Plan} {h : ℕ} (hst5 : P.st + 5 ≤ 2^h) (hcov : P.N + 1 ≤ P.st * (P.G - 1) + P.st)
    (hmono : P.st * (P.G - 1) ≤ P.N + 1) {g : ℕ} (hg : g + 1 < P.G) :
    gBase P g ≤ gBase P (g + 1) ∧ gBase P (g + 1) - gBase P g ≤ 2^h := by
  unfold gBase
  rw [if_pos hg]
  by_cases h2 : g + 1 + 1 < P.G
  · rw [if_pos h2]
    have e : P.st * (g + 1) = P.st * g + P.st := by ring
    omega
  · rw [if_neg h2]
    have e : P.st * (P.G - 1) = P.st * g + P.st := by
      rw [show P.G - 1 = g + 1 by omega]
      ring
    omega
theorem gBase_fit {P : Plan} {h nW : ℕ} (hmono : P.st * (P.G - 1) ≤ P.N + 1)
    (hfit : P.N + 1 - P.st + 2^h ≤ nW) {g : ℕ} (hg : g < P.G) : gBase P g + 2^h ≤ nW := by
  unfold gBase
  split_ifs with h1
  · have e1 : P.st * (g + 1) ≤ P.st * (P.G - 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : P.st * (g + 1) = P.st * g + P.st := by ring
    omega
  · exact hfit
set_option maxRecDepth 8192 in
theorem A_lt {g : ℕ → ℕ → ℕ → ℕ} {k s N : ℕ} (hN : N ≤ 2^24) (hD : ∀ b < N, 6 * g k b s ≤ 2^33) :
    A0 g k s N < 2^128 ∧ A1 g k s N < 2^128 := by
  have h0 : A0 g k s N ≤ N * 2^33 := sum_le_mul hD
  have h1 : A1 g k s N ≤ N * (N * 2^33) := msum_le hD
  have a0 : N * 2^33 ≤ 2^24 * 2^33 := Nat.mul_le_mul_right _ hN
  have a1 : N * (N * 2^33) ≤ 2^24 * (2^24 * 2^33) := Nat.mul_le_mul hN (Nat.mul_le_mul_right _ hN)
  have b0 : (2:ℕ)^24 * 2^33 < 2^128 := by norm_num
  have b1 : (2:ℕ)^24 * (2^24 * 2^33) < 2^128 := by norm_num
  constructor <;> omega
set_option maxHeartbeats 1000000 in
theorem slice_o3 {P : Plan} {h nW Wb0 : ℕ} (g : ℕ → ℕ → ℕ → ℕ) (st cw tlW thW : ℕ → ℕ)
    (hJ0 : Wb0 + 4 = P.J0) (hG : 0 < P.G) (hst : 0 < P.st) (hst5 : P.st + 5 ≤ 2^h)
    (hcov : P.N + 1 ≤ P.st * (P.G - 1) + P.st) (hmono : P.st * (P.G - 1) ≤ P.N + 1)
    (hfit : P.N + 1 - P.st + 2^h ≤ nW) (hb0 : gBase P 0 = 0) (htop : Wb0 + nW ≤ 2^24) (h3 : 3 ≤ h)
    (h16 : h ≤ 16)
    (hS0 : StOK g (st 0) Wb0)
    (hW : ∀ gi < P.G, ∀ i < 6, ∀ s < 6, Pilot.NodesU.fld (96 * 2^h) (6 * i + s) (cw gi) =
      packed 96 (2^h) (winF g (Wb0 + gBase P gi) s (i + 2)))
    (hD : ∀ s < 6, ∀ k b, b < Wb0 + nW → 6 * g k b s ≤ 2^33)
    (hZ : ∀ s < 6, ∀ b, Wb0 ≤ b → g 1 b s = 0)
    (hN : ∀ gi, gi + 1 < P.G → st (gi + 1) = Pilot.NodesU.nextState h (Wb0 + gBase P gi)
      (gBase P (gi + 1) - gBase P gi) (st gi) (cw gi))
    (hC : ∀ gi < P.G, Pilot.NodesU.checkGroup h (Wb0 + gBase P gi) (st gi) (cw gi) (tlW gi) (thW gi) = true) :
    ∀ s < 6, ∀ i < P.N,
      tlOf P tlW i ≤ (Split.shortF (fun k b => (g k b s : ℤ)) (J P i)).lo ∧
      (Split.shortF (fun k b => (g k b s : ℤ)) (J P (i + 1))).hi ≤ thOf P thW i := by
  have h2h : (2:ℕ)^h ≤ 2^16 := Nat.pow_le_pow_right (by norm_num) h16
  have hS : ∀ gi, gi < P.G → StOK g (st gi) (Wb0 + gBase P gi) := by
    intro gi
    induction gi with
    | zero =>
      intro _
      rw [hb0, Nat.add_zero]
      exact hS0
    | succ gi ih =>
      intro hgi
      have hprev := ih (by omega)
      obtain ⟨hle, hdl⟩ := gBase_step hst5 hcov hmono (g := gi) hgi
      have hfg := gBase_fit hmono hfit (g := gi) (by omega)
      have hn := nextState_ok g (h := h) (Wb := Wb0 + gBase P gi) (dl := gBase P (gi + 1) - gBase P gi)
        hdl (le_trans hdl h2h) hprev (hW gi (by omega))
        (fun s hs L _ => hZ s hs _ (by omega))
        (fun s hs k L hL => hD s hs k _ (by omega))
        (fun k _ _ s hs => A_lt (by omega) (fun b hb => hD s hs k b (by omega)))
      rw [show Wb0 + gBase P gi + (gBase P (gi + 1) - gBase P gi) = Wb0 + gBase P (gi + 1) by omega] at hn
      rw [hN gi hgi]
      exact hn
  have hGc : ∀ gi, gi < P.G → ∀ s < 6, ∀ j < 2^h - 5,
      (laneE 96 j (tlW gi) : ℤ) - 2^89 ≤
        (Split.shortF (fun k b => (g k b s : ℤ)) (Wb0 + gBase P gi + 4 + j)).lo ∧
      (Split.shortF (fun k b => (g k b s : ℤ)) (Wb0 + gBase P gi + 4 + j)).hi ≤
        (laneE 96 j (thW gi) : ℤ) - 2^89 := by
    intro gi hgi
    have hfg := gBase_fit hmono hfit hgi
    exact checkGroup_sound g h3 h16 (hS gi hgi) (hW gi hgi) (fun s hs L _ => hZ s hs _ (by omega))
      (fun s hs k L hL => hD s hs k _ (by omega)) (by omega) (hC gi hgi)
  intro s hs i hi
  obtain ⟨g0, b0, j0⟩ := node_lane_gen (h := h) hG hst hst5 hcov (ν := i) (by omega)
  obtain ⟨g1, b1, j1⟩ := node_lane_gen (h := h) hG hst hst5 hcov (ν := i + 1) (by omega)
  constructor
  · have hh := (hGc _ g0 s hs _ j0).1
    rw [show Wb0 + gBase P (gOf P i) + 4 + (i - gBase P (gOf P i)) = J P i by unfold J; omega] at hh
    unfold tlOf lane96
    exact hh
  · have hh := (hGc _ g1 s hs _ j1).2
    rw [show Wb0 + gBase P (gOf P (i + 1)) + 4 + (i + 1 - gBase P (gOf P (i + 1))) = J P (i + 1) by
      unfold J; omega] at hh
    unfold thOf lane96
    exact hh
def gq (q R M r : ℕ) (k b : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ 7 then Refined.cnt q (Refined.idx (B := Node.cap) R M k) r b else 0
theorem shortF_gq (q R M r J : ℕ) :
    (Split.shortF (fun k b => (gq q R M r k b : ℤ)) J).lo = (Node.shortBox q R M r J).lo ∧
    (Split.shortF (fun k b => (gq q R M r k b : ℤ)) J).hi = (Node.shortBox q R M r J).hi := by
  rw [Split.shortBox_eq]
  have h := Split.shortF_comb (g := fun k b => (gq q R M r k b : ℤ))
    (g₁ := fun k b => (Refined.cnt q (Refined.idx (B := Node.cap) R M k) r b : ℤ))
    (g₂ := fun k b => (Refined.cnt q (Refined.idx (B := Node.cap) R M k) r b : ℤ))
    (g₃ := fun k b => (Refined.cnt q (Refined.idx (B := Node.cap) R M k) r b : ℤ)) (α := 1) (β := 0) (γ := 0)
    (δ := 1) J (fun m hm b => by
      simp only [gq, if_pos (show 1 ≤ m + 1 ∧ m + 1 ≤ 7 by omega)]
      ring)
  constructor
  · linarith [h.1]
  · linarith [h.2]
theorem o3box_of {q M nS : ℕ} {P : Plan} {tlW thW : ℕ → ℕ} (res : ℕ → ℕ → ℕ)
    (hcls : ∀ a < q, a.Coprime q → ∃ σ < nS, ∃ s < 6, res σ s = a)
    (hsl : ∀ σ < nS, ∀ s < 6, ∀ i < P.N,
      tlOf P tlW i ≤ (Split.shortF (fun k b => (gq q P.R M (res σ s) k b : ℤ)) (J P i)).lo ∧
      (Split.shortF (fun k b => (gq q P.R M (res σ s) k b : ℤ)) (J P (i + 1))).hi ≤ thOf P thW i) :
    PagesIfaceQ.O3box q P M tlW thW := by
  intro a ha hc i hi
  obtain ⟨σ, hσ, s, hs, hr⟩ := hcls a ha hc
  obtain ⟨h1, h2⟩ := hsl σ hσ s hs i hi
  rw [hr] at h1 h2
  rw [← (shortF_gq q P.R M a (J P i)).1, ← (shortF_gq q P.R M a (J P (i + 1))).2]
  exact ⟨h1, h2⟩
end CutSound.PagesL4
end
end
section
noncomputable section
namespace CutSound.BridgeP
open Finset
def cntP (p : Pilot.NodesPK.ParamsP) (k x b : ℕ) : ℕ :=
  Refined.cnt p.q (Refined.idx (B := Node.cap) p.R p.M k) (p.t.res.getD x 0) b
def lenP (p : Pilot.NodesPK.ParamsP) (k : ℕ) : ℕ := if k = 1 then p.n1 else p.m.getD (k - 2) 0
def baseP (p : Pilot.NodesPK.ParamsP) (k : ℕ) : ℕ := if k = 1 then p.a0 else p.bs.getD (k - 2) 0
def slotD (p : Pilot.NodesPK.ParamsP) (j X l b : ℕ) : ℕ :=
  Nat.mod (X / 2 ^ (p.lb.getD j 0 * l + (p.hs + b) * p.w.getD j 0)) (2 ^ p.w.getD j 0)
def vOne (p : Pilot.NodesPK.ParamsP) (j : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ l ∈ range p.n1, ∑ b ∈ range p.hs, f l b * 2 ^ (p.lb.getD j 0 * l + (p.hs + b) * p.w.getD j 0)
structure LanesOKP (p : Pilot.NodesPK.ParamsP) (outs : List (List ℕ)) (d : ℕ → ℕ → ℕ → ℕ → ℤ) : Prop where
  len : outs.length = p.t.J
  one : ∀ j < p.t.J, ((outs.getD j []).getD 0 0 : ℤ) =
    (if p.pos1.getD j true then vOne p j (d j 1) else - vOne p j (d j 1))
  dig : ∀ j < p.t.J, ∀ k, 2 ≤ k → k ≤ 7 → ∀ l < lenP p k, ∀ b < p.hs,
    (slotD p j ((outs.getD j []).getD (k - 1) 0) l b : ℤ) = d j k l b + (p.t.biasA j : ℤ) * 2 ^ (p.w.getD j 0 - 1)
  top : ∀ j < p.t.J, ∀ k, 2 ≤ k → k ≤ 7 → (outs.getD j []).getD (k - 1) 0 < 2 ^ (p.lb.getD j 0 * lenP p k)
  bnd : ∀ j < p.t.J, ∀ k l b, |d j k l b| < 2 ^ (p.w.getD j 0 - 2)
  lane : ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < lenP p k, ∀ x < p.t.nc,
    (p.t.N : ℤ) * (cntP p k x (baseP p k + l) : ℤ) = ∑ j ∈ range p.t.J, p.t.kA j x * d j k l (p.slot.getD x 0)
  low : ∀ k, 1 ≤ k → k ≤ 7 → ∀ x < p.t.nc, ∀ b < baseP p k, cntP p k x b = 0
  high1 : ∀ x < p.t.nc, ∀ b, p.a0 + p.n1 ≤ b → cntP p 1 x b = 0
def NodeSoundP (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (D : ℕ) : Prop :=
  S1I.Cover p.R Node.cap p.a0 p.n → ∀ d, LanesOKP p (p.outs o) d → PagesIfaceQ.CellsOKq p.q p.R p.M D
def NodeSoundPB (nodes : Pilot.NodesPK.ParamsP → List (List ℕ) → Bool) (p : Pilot.NodesPK.ParamsP) (D : ℕ) :
    Prop :=
  ∀ outs d, S1I.Cover p.R Node.cap p.a0 p.n → LanesOKP p outs d → nodes p outs = true →
    PagesIfaceQ.CellsOKq p.q p.R p.M D
theorem nodeSoundP_of {nodes : Pilot.NodesPK.ParamsP → List (List ℕ) → Bool} {p : Pilot.NodesPK.ParamsP}
    {o : List Pilot.Check95.WR} {D : ℕ} (hN : NodeSoundPB nodes p D) (h : nodes p (p.outs o) = true) :
    NodeSoundP p o D :=
  fun hc d hl => hN _ d hc hl h
theorem lowCert_of_nodeSoundP {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {D : ℕ}
    (hq : p.q ∈ LogShort.L25) (hR : 0 < p.R) (lc : LongCert p.q D) (hN : NodeSoundP p o D)
    (hc : S1I.Cover p.R Node.cap p.a0 p.n) {d : ℕ → ℕ → ℕ → ℕ → ℤ} (hl : LanesOKP p (p.outs o) d) :
    LowCert p.q :=
  PagesIfaceQ.lowCertQ hq hR lc (hN hc d hl)
end CutSound.BridgeP
end
end
section
noncomputable section
namespace CutSound.SokG
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.LayoutNat CutSound.Guard
def castA (A : ℕ → ℕ → ℕ) : ℕ → ℕ → ℤ := fun l s => (A l s : ℤ)
theorem castA_ucv (h La Lb : ℕ) (A B : ℕ → ℕ → ℕ) :
    castA (ucv h La Lb A B) = ucv h La Lb (castA A) (castA B) := by
  funext L t
  simp only [castA, ucv, gconv]
  push_cast
  try rfl
theorem castA_fdat (h : ℕ) (U : ℕ → ℕ → ℕ) : castA (fdat h U) = fdat h (castA U) := by
  funext L s
  simp only [castA, fdat]
  split_ifs <;> simp
theorem castA_fgar (h : ℕ) (U : ℕ → ℕ → ℕ) : castA (fgar h U) = fgar h (castA U) := by
  funext L s
  simp only [castA, fgar]
  split_ifs <;> simp
theorem castA_lsh (A : ℕ → ℕ → ℕ) : castA (lsh A) = lsh (castA A) := by
  funext l s
  simp only [castA, lsh]
  split_ifs <;> simp
def Dom (a A : ℕ → ℕ → ℤ) : Prop := ∀ l s, |a l s| ≤ A l s
theorem abs_add_le' {x y X Y : ℤ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x + y| ≤ X + Y := by
  have a := abs_le.mp hx
  have b := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
theorem gconv_dom {n m : ℕ} {f g F G : ℕ → ℤ} (hf : ∀ i, |f i| ≤ F i) (hg : ∀ i, |g i| ≤ G i) (k : ℕ) :
    |gconv n m f g k| ≤ gconv n m F G k := by
  unfold gconv
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ => ?_))
  show |(if v.1 < n then f v.1 else 0) * (if v.2 < m then g v.2 else 0)| ≤
    (if v.1 < n then F v.1 else 0) * (if v.2 < m then G v.2 else 0)
  rw [abs_mul]
  have e1 : |(if v.1 < n then f v.1 else 0)| ≤ (if v.1 < n then F v.1 else 0) := by
    split_ifs
    · exact hf _
    · simp
  have e2 : |(if v.2 < m then g v.2 else 0)| ≤ (if v.2 < m then G v.2 else 0) := by
    split_ifs
    · exact hg _
    · simp
  exact mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)
theorem ucv_dom {h La Lb : ℕ} {a b A B : ℕ → ℕ → ℤ} (ha : Dom a A) (hb : Dom b B) :
    Dom (ucv h La Lb a b) (ucv h La Lb A B) := by
  intro L t
  show |∑ p ∈ antidiagonal L, (if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0)| ≤
    ∑ p ∈ antidiagonal L, (if p.1 < La ∧ p.2 < Lb then gconv h h (A p.1) (B p.2) t else 0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
  show |(if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) t else 0)| ≤
    (if p.1 < La ∧ p.2 < Lb then gconv h h (A p.1) (B p.2) t else 0)
  split_ifs
  · exact gconv_dom (fun i => ha p.1 i) (fun i => hb p.2 i) t
  · simp
theorem fdat_dom {h : ℕ} {u U : ℕ → ℕ → ℤ} (hu : Dom u U) : Dom (fdat h u) (fdat h U) := by
  intro L s
  show |(if 1 ≤ L then u (L - 1) s + u (L - 1) (h + s) else 0)| ≤
    (if 1 ≤ L then U (L - 1) s + U (L - 1) (h + s) else 0)
  split_ifs
  · exact abs_add_le' (hu _ _) (hu _ _)
  · simp
theorem fgar_dom {h : ℕ} {u U : ℕ → ℕ → ℤ} (hu : Dom u U) : Dom (fgar h u) (fgar h U) := by
  intro L s
  show |(if 1 ≤ L then u (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0)| ≤
    (if 1 ≤ L then U (L - 1) s else 0) + (if 2 ≤ L then U (L - 2) (h + s) else 0)
  apply abs_add_le'
  · split_ifs
    · exact hu _ _
    · simp
  · split_ifs
    · exact hu _ _
    · simp
theorem lsh_dom {a A : ℕ → ℕ → ℤ} (ha : Dom a A) : Dom (lsh a) (lsh A) := by
  intro l s
  show |(if 1 ≤ l then a (l - 1) s else 0)| ≤ (if 1 ≤ l then A (l - 1) s else 0)
  split_ifs
  · exact ha _ _
  · simp
theorem sg_dom {x y X Y : ℤ} (neg : Bool) (hx : |x| ≤ X) (hy : |y| ≤ Y) : |ChainR.sg neg x y| ≤ X + Y := by
  have a := abs_le.mp hx
  have b := abs_le.mp hy
  cases neg
  · show |x + y| ≤ X + Y
    exact abs_le.mpr ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩
  · show |y - x| ≤ X + Y
    exact abs_le.mpr ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩
theorem lev_dom {h La Lb : ℕ} {a b : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ} (ha : Dom a (castA A)) (hb : Dom b (castA B)) :
    Dom (fdat h (ucv h La Lb a b)) (castA (fdat h (ucv h La Lb A B))) ∧
      Dom (fgar h (ucv h La Lb a b)) (castA (fgar h (ucv h La Lb A B))) := by
  have hu := ucv_dom (h := h) (La := La) (Lb := Lb) ha hb
  rw [← castA_ucv] at hu
  refine ⟨?_, ?_⟩
  · rw [castA_fdat]
    exact fdat_dom hu
  · rw [castA_fgar]
    exact fgar_dom hu
theorem fgar_le_fdat (h : ℕ) (u : ℕ → ℕ → ℕ) (L s : ℕ) :
    fgar h u L s ≤ fdat h u L s + (if 1 ≤ L then fdat h u (L - 1) s else 0) := by
  have a1 : (if 1 ≤ L then u (L - 1) s else 0) ≤ fdat h u L s := by
    show (if 1 ≤ L then u (L - 1) s else 0) ≤ (if 1 ≤ L then u (L - 1) s + u (L - 1) (h + s) else 0)
    split_ifs <;> omega
  have a2 : (if 2 ≤ L then u (L - 2) (h + s) else 0) ≤ (if 1 ≤ L then fdat h u (L - 1) s else 0) := by
    show _ ≤ (if 1 ≤ L then (if 1 ≤ L - 1 then u (L - 1 - 1) s + u (L - 1 - 1) (h + s) else 0) else 0)
    rw [show L - 1 - 1 = L - 2 by omega]
    split_ifs <;> omega
  show (if 1 ≤ L then u (L - 1) s else 0) + (if 2 ≤ L then u (L - 2) (h + s) else 0) ≤ _
  omega
theorem two_mul_le {b w : ℕ} (hbw : b + 2 ≤ w) : 2^b * 2 ≤ 2^(w-1) := by
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem data_bound {h w b m : ℕ} {G : ℕ → ℕ → ℕ} (hbw : b + 2 ≤ w) (hG : ∀ l < m, ∀ s < h, G l s < 2^b) :
    ∀ l < m, ∀ s < h, castA G l s < 2^(w-1) := by
  intro l hl s hs
  have h1 : G l s < 2^(w-1) :=
    lt_of_lt_of_le (hG l hl s hs) (Nat.pow_le_pow_right (by norm_num) (by omega))
  show ((G l s : ℕ) : ℤ) < 2^(w-1)
  exact_mod_cast h1
theorem garb_bound {h w b m : ℕ} {U : ℕ → ℕ → ℕ} (hbw : b + 2 ≤ w)
    (hU : ∀ l < m, ∀ s < h, fdat h U l s < 2^b) : ∀ l < m, ∀ s < h, castA (fgar h U) l s < 2^(w-1) := by
  intro l hl s hs
  have g1 := fgar_le_fdat h U l s
  have d1 := hU l hl s hs
  have d2 : (if 1 ≤ l then fdat h U (l - 1) s else 0) < 2^b := by
    split_ifs
    · exact hU (l - 1) (by omega) s hs
    · exact Nat.two_pow_pos b
  have p := two_mul_le hbw
  have hN : fgar h U l s < 2^(w-1) := by omega
  show ((fgar h U l s : ℕ) : ℤ) < 2^(w-1)
  exact_mod_cast hN
theorem garb2_bound {h w b m : ℕ} {U V : ℕ → ℕ → ℕ} (hbw : b + 2 ≤ w)
    (hUV : ∀ l < m, ∀ s < h, fdat h U l s + fdat h V l s < 2^b) :
    ∀ l < m, ∀ s < h, castA (fgar h U) l s + castA (fgar h V) l s < 2^(w-1) := by
  intro l hl s hs
  have g1 := fgar_le_fdat h U l s
  have g2 := fgar_le_fdat h V l s
  have d1 := hUV l hl s hs
  have d2 : (if 1 ≤ l then fdat h U (l - 1) s else 0) + (if 1 ≤ l then fdat h V (l - 1) s else 0) < 2^b := by
    split_ifs
    · exact hUV (l - 1) (by omega) s hs
    · have := Nat.two_pow_pos b
      omega
  have p := two_mul_le hbw
  have hN : fgar h U l s + fgar h V l s < 2^(w-1) := by omega
  show ((fgar h U l s : ℕ) : ℤ) + ((fgar h V l s : ℕ) : ℤ) < 2^(w-1)
  exact_mod_cast hN
theorem sb_of_dom {h w m : ℕ} {G D Gm Dm : ℕ → ℕ → ℤ} (hG : Dom G Gm) (hD : Dom D Dm)
    (bG : ∀ l < m, ∀ s < h, Gm l s < 2^(w-1)) (bD : ∀ l < m, ∀ s < h, Dm l s < 2^(w-1)) :
    ChainR.SB h w m G D := by
  intro l hl s hs
  have g1 := abs_le.mp (hG l s)
  have d1 := abs_le.mp (hD l s)
  have g2 := bG l hl s hs
  have d2 := bD l hl s hs
  exact ⟨⟨by linarith [g1.1], by linarith [g1.2]⟩, ⟨by linarith [d1.1], by linarith [d1.2]⟩⟩
structure DomIn (I : ChainR.SIn) (J : ChainG.GIn) : Prop where
  n0 : I.n0 = J.n0
  nw : I.nw = J.nw
  nr : I.nr = J.nr
  na : I.na = J.na
  nm : I.nm = J.nm
  p0 : Dom I.p0 (castA J.p0)
  wv : Dom I.wv (castA J.wv)
  r1 : Dom I.r1 (castA J.r1)
  av : Dom I.av (castA J.av)
  am : Dom I.am (castA J.am)
theorem lshA_dom {a : ℕ → ℕ → ℤ} {A : ℕ → ℕ → ℕ} (ha : Dom a (castA A)) : Dom (lsh a) (castA (lsh A)) := by
  rw [castA_lsh]
  exact lsh_dom ha
theorem ua_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (D : DomIn I J) :
    Dom (ChainR.ua h I) (castA (ChainG.u2a h J)) := by
  show Dom (ucv h I.n0 I.nw I.p0 I.wv) (castA (ucv h J.n0 J.nw J.p0 J.wv))
  rw [D.n0, D.nw, castA_ucv]
  exact ucv_dom D.p0 D.wv
theorem ub_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (D : DomIn I J) :
    Dom (ChainR.ub h I) (castA (ChainG.u2b h J)) := by
  show Dom (ucv h I.nr (1 + I.nr) I.r1 (lsh I.r1)) (castA (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1)))
  rw [D.nr, castA_ucv]
  exact ucv_dom D.r1 (lshA_dom D.r1)
theorem r2_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (D : DomIn I J) :
    Dom (ChainR.r2 h neg I) (castA (ChainG.g2 h J)) := by
  have a1 := fdat_dom (h := h) (ua_dom (h := h) D)
  have b1 := fdat_dom (h := h) (ub_dom (h := h) D)
  rw [← castA_fdat] at a1 b1
  intro l s
  have e : castA (ChainG.g2 h J) l s =
      castA (fdat h (ChainG.u2a h J)) l s + castA (fdat h (ChainG.u2b h J)) l s := by
    simp only [castA, ChainG.g2, Nat.cast_add]
  rw [e]
  exact sg_dom neg (a1 l s) (b1 l s)
theorem q2_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (D : DomIn I J) :
    Dom (ChainR.q2 h neg I)
      (fun l s => castA (fgar h (ChainG.u2a h J)) l s + castA (fgar h (ChainG.u2b h J)) l s) := by
  have a1 := fgar_dom (h := h) (ua_dom (h := h) D)
  have b1 := fgar_dom (h := h) (ub_dom (h := h) D)
  rw [← castA_fgar] at a1 b1
  intro l s
  exact sg_dom neg (a1 l s) (b1 l s)
theorem r3_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (m : ChainG.Len) (D : DomIn I J) :
    Dom (ChainR.r3 h neg I m) (castA (ChainG.g3 h J m)) ∧
      Dom (fgar h (ChainR.u3 h neg I m)) (castA (fgar h (ChainG.u3 h J m))) := by
  show Dom (fdat h (ucv h m.m2 I.nm (ChainR.r2 h neg I) I.am))
      (castA (fdat h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am))) ∧
    Dom (fgar h (ucv h m.m2 I.nm (ChainR.r2 h neg I) I.am))
      (castA (fgar h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am)))
  rw [D.nm]
  exact lev_dom (r2_dom neg D) D.am
theorem r4_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (m : ChainG.Len) (D : DomIn I J) :
    Dom (ChainR.r4 h neg I m) (castA (ChainG.g4 h J m)) ∧
      Dom (fgar h (ChainR.u4 h neg I m)) (castA (fgar h (ChainG.u4 h J m))) := by
  show Dom (fdat h (ucv h m.m4 m.m4 (ChainR.r2 h neg I) (ChainR.r2 h neg I)))
      (castA (fdat h (ucv h m.m4 m.m4 (ChainG.g2 h J) (ChainG.g2 h J)))) ∧
    Dom (fgar h (ucv h m.m4 m.m4 (ChainR.r2 h neg I) (ChainR.r2 h neg I)))
      (castA (fgar h (ucv h m.m4 m.m4 (ChainG.g2 h J) (ChainG.g2 h J))))
  exact lev_dom (r2_dom neg D) (r2_dom neg D)
theorem r5_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (m : ChainG.Len) (D : DomIn I J) :
    Dom (ChainR.r5 h neg I m) (castA (ChainG.g5 h J m)) ∧
      Dom (fgar h (ChainR.u5 h neg I m)) (castA (fgar h (ChainG.u5 h J m))) := by
  show Dom (fdat h (ucv h m.m4 (1 + I.na) (ChainR.r4 h neg I m) (lsh I.av)))
      (castA (fdat h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av)))) ∧
    Dom (fgar h (ucv h m.m4 (1 + I.na) (ChainR.r4 h neg I m) (lsh I.av)))
      (castA (fgar h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av))))
  rw [D.na]
  exact lev_dom (r4_dom neg m D).1 (lshA_dom D.av)
theorem r6_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (m : ChainG.Len) (D : DomIn I J) :
    Dom (ChainR.r6 h neg I m) (castA (ChainG.g6 h J m)) ∧
      Dom (fgar h (ChainR.u6 h neg I m)) (castA (fgar h (ChainG.u6 h J m))) := by
  show Dom (fdat h (ucv h m.m6 m.m6 (ChainR.r4 h neg I m) (ChainR.r2 h neg I)))
      (castA (fdat h (ucv h m.m6 m.m6 (ChainG.g4 h J m) (ChainG.g2 h J)))) ∧
    Dom (fgar h (ucv h m.m6 m.m6 (ChainR.r4 h neg I m) (ChainR.r2 h neg I)))
      (castA (fgar h (ucv h m.m6 m.m6 (ChainG.g4 h J m) (ChainG.g2 h J))))
  exact lev_dom (r4_dom neg m D).1 (r2_dom neg D)
theorem r7_dom {h : ℕ} {I : ChainR.SIn} {J : ChainG.GIn} (neg : Bool) (m : ChainG.Len) (D : DomIn I J) :
    Dom (ChainR.r7 h neg I m) (castA (ChainG.g7 h J m)) ∧
      Dom (fgar h (ChainR.u7 h neg I m)) (castA (fgar h (ChainG.u7 h J m))) := by
  show Dom (fdat h (ucv h m.m7 m.m7 (ChainR.r5 h neg I m) (ChainR.r2 h neg I)))
      (castA (fdat h (ucv h m.m7 m.m7 (ChainG.g5 h J m) (ChainG.g2 h J)))) ∧
    Dom (fgar h (ucv h m.m7 m.m7 (ChainR.r5 h neg I m) (ChainR.r2 h neg I)))
      (castA (fgar h (ucv h m.m7 m.m7 (ChainG.g5 h J m) (ChainG.g2 h J))))
  exact lev_dom (r5_dom neg m D).1 (r2_dom neg D)
theorem sok_of_dom {h w b : ℕ} (hbw : b + 2 ≤ w) (neg : Bool) {I : ChainR.SIn} {J : ChainG.GIn}
    (m : ChainG.Len) (D : DomIn I J)
    (B2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2^b) (B3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2^b)
    (B4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2^b) (B5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2^b)
    (B6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2^b) (B7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2^b) :
    ChainR.SOK h w neg I m :=
  ⟨sb_of_dom (q2_dom neg D) (r2_dom neg D)
      (garb2_bound (U := ChainG.u2a h J) (V := ChainG.u2b h J) hbw B2) (data_bound hbw B2),
   sb_of_dom (r3_dom neg m D).2 (r3_dom neg m D).1 (garb_bound (U := ChainG.u3 h J m) hbw B3) (data_bound hbw B3),
   sb_of_dom (r4_dom neg m D).2 (r4_dom neg m D).1 (garb_bound (U := ChainG.u4 h J m) hbw B4) (data_bound hbw B4),
   sb_of_dom (r5_dom neg m D).2 (r5_dom neg m D).1 (garb_bound (U := ChainG.u5 h J m) hbw B5) (data_bound hbw B5),
   sb_of_dom (r6_dom neg m D).2 (r6_dom neg m D).1 (garb_bound (U := ChainG.u6 h J m) hbw B6) (data_bound hbw B6),
   sb_of_dom (r7_dom neg m D).2 (r7_dom neg m D).1 (garb_bound (U := ChainG.u7 h J m) hbw B7) (data_bound hbw B7)⟩
end CutSound.SokG
end
end
section
noncomputable section
namespace CutSound.GaussG
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.SokG
theorem gconv_lc_l (n m : ℕ) (x y : ℤ) (f f' g : ℕ → ℤ) (k : ℕ) :
    gconv n m (fun i => x * f i + y * f' i) g k = x * gconv n m f g k + y * gconv n m f' g k := by
  simp only [gconv]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring
theorem gconv_lc_r (n m : ℕ) (x y : ℤ) (f g g' : ℕ → ℤ) (k : ℕ) :
    gconv n m f (fun i => x * g i + y * g' i) k = x * gconv n m f g k + y * gconv n m f g' k := by
  simp only [gconv]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring
theorem ucv_lc_l (h La Lb : ℕ) (x y : ℤ) (a a' b : ℕ → ℕ → ℤ) (L t : ℕ) :
    ucv h La Lb (fun l s => x * a l s + y * a' l s) b L t =
      x * ucv h La Lb a b L t + y * ucv h La Lb a' b L t := by
  simp only [ucv]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact gconv_lc_l h h x y (a p.1) (a' p.1) (b p.2) t
  · ring
theorem ucv_lc_r (h La Lb : ℕ) (x y : ℤ) (a b b' : ℕ → ℕ → ℤ) (L t : ℕ) :
    ucv h La Lb a (fun l s => x * b l s + y * b' l s) L t =
      x * ucv h La Lb a b L t + y * ucv h La Lb a b' L t := by
  simp only [ucv]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact gconv_lc_r h h x y (a p.1) (b p.2) (b' p.2) t
  · ring
def zsv (s : Bool) (a : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ := fun l t => ChainC.sgv s (a l t)
theorem ucv_add_l (h La Lb : ℕ) (a a' b : ℕ → ℕ → ℤ) :
    ucv h La Lb (ChainC.zadd a a') b = ChainC.zadd (ucv h La Lb a b) (ucv h La Lb a' b) := by
  funext L t
  have e := ucv_lc_l h La Lb 1 1 a a' b L t
  simp only [one_mul] at e
  exact e
theorem ucv_sub_l (h La Lb : ℕ) (a a' b : ℕ → ℕ → ℤ) :
    ucv h La Lb (ChainC.zsub a a') b = ChainC.zsub (ucv h La Lb a b) (ucv h La Lb a' b) := by
  funext L t
  have e := ucv_lc_l h La Lb 1 (-1) a a' b L t
  have e2 : (fun l s => (1:ℤ) * a l s + (-1) * a' l s) = ChainC.zsub a a' := by
    funext l s
    show (1:ℤ) * a l s + (-1) * a' l s = a l s - a' l s
    ring
  rw [e2] at e
  rw [e]
  show 1 * ucv h La Lb a b L t + (-1) * ucv h La Lb a' b L t = ucv h La Lb a b L t - ucv h La Lb a' b L t
  ring
theorem ucv_add_r (h La Lb : ℕ) (a b b' : ℕ → ℕ → ℤ) :
    ucv h La Lb a (ChainC.zadd b b') = ChainC.zadd (ucv h La Lb a b) (ucv h La Lb a b') := by
  funext L t
  have e := ucv_lc_r h La Lb 1 1 a b b' L t
  simp only [one_mul] at e
  exact e
theorem ucv_sub_r (h La Lb : ℕ) (a b b' : ℕ → ℕ → ℤ) :
    ucv h La Lb a (ChainC.zsub b b') = ChainC.zsub (ucv h La Lb a b) (ucv h La Lb a b') := by
  funext L t
  have e := ucv_lc_r h La Lb 1 (-1) a b b' L t
  have e2 : (fun l s => (1:ℤ) * b l s + (-1) * b' l s) = ChainC.zsub b b' := by
    funext l s
    show (1:ℤ) * b l s + (-1) * b' l s = b l s - b' l s
    ring
  rw [e2] at e
  rw [e]
  show 1 * ucv h La Lb a b L t + (-1) * ucv h La Lb a b' L t = ucv h La Lb a b L t - ucv h La Lb a b' L t
  ring
theorem ucv_dbl_r (h La Lb : ℕ) (a b : ℕ → ℕ → ℤ) :
    ucv h La Lb a (ChainC.zdbl b) = ChainC.zdbl (ucv h La Lb a b) := by
  funext L t
  have e := ucv_lc_r h La Lb 2 0 a b b L t
  have e2 : (fun l s => (2:ℤ) * b l s + 0 * b l s) = ChainC.zdbl b := by
    funext l s
    show (2:ℤ) * b l s + 0 * b l s = 2 * b l s
    ring
  rw [e2] at e
  rw [e]
  show 2 * ucv h La Lb a b L t + 0 * ucv h La Lb a b L t = 2 * ucv h La Lb a b L t
  ring
theorem ucv_sv_l (h La Lb : ℕ) (s : Bool) (a b : ℕ → ℕ → ℤ) :
    ucv h La Lb (zsv s a) b = zsv s (ucv h La Lb a b) := by
  funext L t
  cases s
  · have e := ucv_lc_l h La Lb (-1) 0 a a b L t
    have e2 : (fun l s => (-1:ℤ) * a l s + 0 * a l s) = zsv false a := by
      funext l s
      show (-1:ℤ) * a l s + 0 * a l s = -(a l s)
      ring
    rw [e2] at e
    rw [e]
    show (-1) * ucv h La Lb a b L t + 0 * ucv h La Lb a b L t = -(ucv h La Lb a b L t)
    ring
  · rfl
theorem ucv_sv_r (h La Lb : ℕ) (s : Bool) (a b : ℕ → ℕ → ℤ) :
    ucv h La Lb a (zsv s b) = zsv s (ucv h La Lb a b) := by
  funext L t
  cases s
  · have e := ucv_lc_r h La Lb (-1) 0 a b b L t
    have e2 : (fun l s => (-1:ℤ) * b l s + 0 * b l s) = zsv false b := by
      funext l s
      show (-1:ℤ) * b l s + 0 * b l s = -(b l s)
      ring
    rw [e2] at e
    rw [e]
    show (-1) * ucv h La Lb a b L t + 0 * ucv h La Lb a b L t = -(ucv h La Lb a b L t)
    ring
  · rfl
theorem lsh_lc (x y : ℤ) (a a' : ℕ → ℕ → ℤ) :
    lsh (fun l s => x * a l s + y * a' l s) = fun l s => x * lsh a l s + y * lsh a' l s := by
  funext l s
  simp only [lsh]
  split_ifs <;> ring
theorem fdat_lc (h : ℕ) (x y : ℤ) (u u' : ℕ → ℕ → ℤ) :
    fdat h (fun L t => x * u L t + y * u' L t) = fun L s => x * fdat h u L s + y * fdat h u' L s := by
  funext L s
  simp only [fdat]
  split_ifs <;> ring
theorem fgar_lc (h : ℕ) (x y : ℤ) (u u' : ℕ → ℕ → ℤ) :
    fgar h (fun L t => x * u L t + y * u' L t) = fun L s => x * fgar h u L s + y * fgar h u' L s := by
  funext L s
  simp only [fgar]
  split_ifs <;> ring
theorem lsh_zero (a : ℕ → ℕ → ℤ) : lsh a 0 = fun _ => 0 := by
  funext s
  simp [lsh]
theorem lsh_succ (a : ℕ → ℕ → ℤ) (l : ℕ) : lsh a (l + 1) = a l := by
  funext s
  simp [lsh]
theorem gconv_zero_r (n m : ℕ) (f : ℕ → ℤ) (k : ℕ) : gconv n m f (fun _ => 0) k = 0 := by
  simp [gconv]
theorem gconv_comm (n : ℕ) (f g : ℕ → ℤ) (k : ℕ) : gconv n n f g k = gconv n n g f k := by
  simp only [gconv]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring
theorem ucv_comm (h n : ℕ) (a b : ℕ → ℕ → ℤ) : ucv h n n a b = ucv h n n b a := by
  funext L t
  simp only [ucv]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [gconv_comm h (a p.2) (b p.1) t]
  by_cases h1 : p.1 < n <;> by_cases h2 : p.2 < n <;> simp [h1, h2]
theorem ucv_lsh_comm (h n : ℕ) (a b : ℕ → ℕ → ℤ) :
    ucv h n (1 + n) a (lsh b) = ucv h n (1 + n) b (lsh a) := by
  funext L t
  cases L with
  | zero => simp [ucv, lsh_zero, gconv_zero_r]
  | succ L' =>
    simp only [ucv]
    rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [lsh_zero, lsh_succ, gconv_zero_r, ite_self, zero_add]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [gconv_comm h (a p.2) (b p.1) t]
    simp only [show p.1 + 1 < 1 + n ↔ p.1 < n by omega, show p.2 + 1 < 1 + n ↔ p.2 < n by omega]
    by_cases h1 : p.1 < n <;> by_cases h2 : p.2 < n <;> simp [h1, h2]
def Dom2 (ar ai A : ℕ → ℕ → ℤ) : Prop := ∀ l s, |ar l s| + |ai l s| ≤ A l s
theorem gauss_term (a b c d A B : ℤ) (h1 : |a| + |b| ≤ A) (h2 : |c| + |d| ≤ B) :
    |a * c - b * d| + |a * d + b * c| ≤ A * B := by
  have q1 := abs_le.mp (le_refl |a * c|)
  have q2 := abs_le.mp (le_refl |b * d|)
  have q3 := abs_le.mp (le_refl |a * d|)
  have q4 := abs_le.mp (le_refl |b * c|)
  have r1 : |a * c - b * d| ≤ |a * c| + |b * d| := abs_le.mpr ⟨by linarith [q1.1, q2.2], by linarith [q1.2, q2.1]⟩
  have r2 : |a * d + b * c| ≤ |a * d| + |b * c| := abs_le.mpr ⟨by linarith [q3.1, q4.1], by linarith [q3.2, q4.2]⟩
  have e : |a * c| + |b * d| + (|a * d| + |b * c|) = (|a| + |b|) * (|c| + |d|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    ring
  have m : (|a| + |b|) * (|c| + |d|) ≤ A * B :=
    mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  linarith
theorem gconv_gauss {n m : ℕ} {fr fi gr gi F G : ℕ → ℤ} (hf : ∀ i, |fr i| + |fi i| ≤ F i)
    (hg : ∀ i, |gr i| + |gi i| ≤ G i) (k : ℕ) :
    |gconv n m fr gr k - gconv n m fi gi k| + |gconv n m fr gi k + gconv n m fi gr k| ≤ gconv n m F G k := by
  simp only [gconv]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  split_ifs <;> first | exact gauss_term _ _ _ _ _ _ (hf _) (hg _) | simp
theorem ucv_gauss {h La Lb : ℕ} {ar ai br bi A B : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) (hb : Dom2 br bi B) :
    Dom2 (fun L t => ucv h La Lb ar br L t - ucv h La Lb ai bi L t)
      (fun L t => ucv h La Lb ar bi L t + ucv h La Lb ai br L t) (ucv h La Lb A B) := by
  intro L t
  show |ucv h La Lb ar br L t - ucv h La Lb ai bi L t| + |ucv h La Lb ar bi L t + ucv h La Lb ai br L t| ≤
    ucv h La Lb A B L t
  simp only [ucv]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  split_ifs <;> first | exact gconv_gauss (fun i => ha p.1 i) (fun i => hb p.2 i) t | simp
theorem fdat_dom2 {h : ℕ} {ur ui U : ℕ → ℕ → ℤ} (hu : Dom2 ur ui U) : Dom2 (fdat h ur) (fdat h ui) (fdat h U) := by
  intro L s
  show |(if 1 ≤ L then ur (L - 1) s + ur (L - 1) (h + s) else 0)| +
      |(if 1 ≤ L then ui (L - 1) s + ui (L - 1) (h + s) else 0)| ≤
    (if 1 ≤ L then U (L - 1) s + U (L - 1) (h + s) else 0)
  split_ifs
  · have a1 := hu (L - 1) s
    have a2 := hu (L - 1) (h + s)
    have b1 := abs_add_le' (le_refl |ur (L - 1) s|) (le_refl |ur (L - 1) (h + s)|)
    have b2 := abs_add_le' (le_refl |ui (L - 1) s|) (le_refl |ui (L - 1) (h + s)|)
    linarith
  · simp
theorem fgar_dom2 {h : ℕ} {ur ui U : ℕ → ℕ → ℤ} (hu : Dom2 ur ui U) : Dom2 (fgar h ur) (fgar h ui) (fgar h U) := by
  intro L s
  show |(if 1 ≤ L then ur (L - 1) s else 0) + (if 2 ≤ L then ur (L - 2) (h + s) else 0)| +
      |(if 1 ≤ L then ui (L - 1) s else 0) + (if 2 ≤ L then ui (L - 2) (h + s) else 0)| ≤
    (if 1 ≤ L then U (L - 1) s else 0) + (if 2 ≤ L then U (L - 2) (h + s) else 0)
  have t1 := abs_add_le' (le_refl |(if 1 ≤ L then ur (L - 1) s else 0)|)
    (le_refl |(if 2 ≤ L then ur (L - 2) (h + s) else 0)|)
  have t2 := abs_add_le' (le_refl |(if 1 ≤ L then ui (L - 1) s else 0)|)
    (le_refl |(if 2 ≤ L then ui (L - 2) (h + s) else 0)|)
  have c1 : |(if 1 ≤ L then ur (L - 1) s else 0)| + |(if 1 ≤ L then ui (L - 1) s else 0)| ≤
      (if 1 ≤ L then U (L - 1) s else 0) := by
    split_ifs
    · exact hu _ _
    · simp
  have c2 : |(if 2 ≤ L then ur (L - 2) (h + s) else 0)| + |(if 2 ≤ L then ui (L - 2) (h + s) else 0)| ≤
      (if 2 ≤ L then U (L - 2) (h + s) else 0) := by
    split_ifs
    · exact hu _ _
    · simp
  linarith
theorem lsh_dom2 {ar ai A : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) : Dom2 (lsh ar) (lsh ai) (lsh A) := by
  intro l s
  show |(if 1 ≤ l then ar (l - 1) s else 0)| + |(if 1 ≤ l then ai (l - 1) s else 0)| ≤
    (if 1 ≤ l then A (l - 1) s else 0)
  split_ifs
  · exact ha _ _
  · simp
theorem dom2_add {ar ai br bi A B : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) (hb : Dom2 br bi B) :
    Dom2 (ChainC.zadd ar br) (ChainC.zadd ai bi) (ChainC.zadd A B) := by
  intro l s
  show |ar l s + br l s| + |ai l s + bi l s| ≤ A l s + B l s
  have t1 := abs_add_le' (le_refl |ar l s|) (le_refl |br l s|)
  have t2 := abs_add_le' (le_refl |ai l s|) (le_refl |bi l s|)
  have c1 := ha l s
  have c2 := hb l s
  linarith
theorem dom_of_dom2_re {ar ai A : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) : Dom ar A := by
  intro l s
  have := ha l s
  have := abs_nonneg (ai l s)
  linarith
theorem dom_of_dom2_im {ar ai A : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) : Dom ai A := by
  intro l s
  have := ha l s
  have := abs_nonneg (ar l s)
  linarith
theorem dom_of_dom2_add {ar ai A : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) : Dom (ChainC.zadd ar ai) A := by
  intro l s
  show |ar l s + ai l s| ≤ A l s
  have t := abs_add_le' (le_refl |ar l s|) (le_refl |ai l s|)
  have := ha l s
  linarith
theorem dom_of_dom2_sub {ar ai A : ℕ → ℕ → ℤ} (ha : Dom2 ar ai A) : Dom (ChainC.zsub ar ai) A := by
  intro l s
  show |ar l s - ai l s| ≤ A l s
  have q1 := abs_le.mp (le_refl |ar l s|)
  have q2 := abs_le.mp (le_refl |ai l s|)
  have := ha l s
  exact abs_le.mpr ⟨by linarith [q1.1, q2.2], by linarith [q1.2, q2.1]⟩
theorem dom_sv {a A : ℕ → ℕ → ℤ} (s : Bool) (ha : Dom a A) : Dom (zsv s a) A := by
  intro l t
  cases s
  · show |-(a l t)| ≤ A l t
    have q := abs_le.mp (ha l t)
    exact abs_le.mpr ⟨by linarith [q.2], by linarith [q.1]⟩
  · exact ha l t
end CutSound.GaussG
end
end
section
namespace CutSound.SegQ
open CutSound.Word
def nlQ (h : ℕ) : ℕ := (2^h + 4) / 3
def cwQ (q m : ℕ) (cnt : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  packed 8 (q * m) (fun f => cnt (f / m) (t * m + Nat.mod f m))
def YwQ (q rb h : ℕ) (cnt : ℕ → ℕ → ℕ) : ℕ :=
  cwQ q (2^h / 8) cnt 0 + (cwQ q (2^h / 8) cnt 1 <<< (rb * 2^h)) + (cwQ q (2^h / 8) cnt 2 <<< (2 * rb * 2^h)) +
    (cwQ q (2^h / 8) cnt 3 <<< (3 * rb * 2^h)) + (cwQ q (2^h / 8) cnt 4 <<< (4 * rb * 2^h)) +
    (cwQ q (2^h / 8) cnt 5 <<< (5 * rb * 2^h)) + (cwQ q (2^h / 8) cnt 6 <<< (6 * rb * 2^h)) +
    (cwQ q (2^h / 8) cnt 7 <<< (7 * rb * 2^h))
abbrev rowAtom (q a m : ℕ) : Prop := m.Coprime SwarSieve.wheelProd ∧ Nat.mod m (2 * q) = 2 * a + 1
noncomputable def edgeQ (R cap j : ℕ) : ℕ := min (Edge.ideal R j) cap
noncomputable def fcntQ (q R cap a j : ℕ) : ℕ := HistCount.cntI (rowAtom q a) (edgeQ R cap j) (edgeQ R cap (j + 1))
noncomputable def bcnt (q R cap h j0 a i : ℕ) : ℕ := if i < 2^h - 1 then fcntQ q R cap a (j0 + i) else 0
def gB (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho a p : ℕ) : ℕ := if rho ≤ p ∧ p - rho < 2^h then cnt a (p - rho) else 0
def sumB (h : ℕ) (cnt : ℕ → ℕ → ℕ) (rho b p : ℕ) (ng : Bool) : List (ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | (a, c, g) :: r => (if c = b ∧ g = ng then gB h cnt rho a p else 0) + sumB h cnt rho b p ng r
def digP (h fs bia rho : ℕ) (cnt : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ × Bool)) (b p : ℕ) : ℕ :=
  if bia = 0 then sumB h cnt rho b p false es
  else sumB h cnt rho b p false es + (if rho ≤ p ∧ p - rho < 2^h - 1 then 2^(fs - 1) else 0) -
    sumB h cnt rho b p true es
def partW (h hs w fs bia rho : ℕ) (cnt : ℕ → ℕ → ℕ) (es : List (ℕ × ℕ × Bool)) : ℕ :=
  packed (hs * w) (nlQ h) (fun k => packed w hs (fun b => packed fs 3 (fun r => digP h fs bia rho cnt es b (3 * k + r))))
def recW (h rho : ℕ) (cnt : ℕ → ℕ → ℕ) : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool)) → ℕ
  | _, [] => 0
  | off, (hs, w, fs, _, bia, es) :: r => (partW h hs w fs bia rho cnt es <<< off) + recW h rho cnt (off + nlQ h * (hs * w)) r
def cfgWQ : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ × Bool)) → ℕ
  | [] => 0
  | (hs, w, _, _, _, _) :: r => hs * w + cfgWQ r
def triW (h w fs rho : ℕ) (cnt : ℕ → ℕ → ℕ) (a : ℕ) : ℕ :=
  packed w (nlQ h) (fun k => packed fs 3 (fun r => gB h cnt rho a (3 * k + r)))
def recUW (h w fs rho : ℕ) (cnt : ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | off, a :: r => (triW h w fs rho cnt a <<< off) + recUW h w fs rho cnt (off + nlQ h * w) r
def tslW (h ft : ℕ) (us : List ℕ) (cnt : ℕ → ℕ → ℕ) : ℕ :=
  packed ft (2^h) (fun i => (us.map (fun a => cnt a i)).sum)
end CutSound.SegQ
end
section
noncomputable section
namespace CutSound.S1Q9
open CutSound.Word
def nb : ℕ := 1767
def seed9 : ℕ := 1461503355128853352747505081643361321476154397482
def capQ9 : ℕ := 1000000001
def R3 : ℕ := 850800
def rowOf (c : ℕ) : ℕ := [0, 5, 6, 8, 3, 2].getD c 0
abbrev fineAtom (a m : ℕ) : Prop := m.Coprime SwarSieve.wheelProd ∧ Nat.mod m 18 = 2 * a + 1
def edgeC (j : ℕ) : ℕ := min (Edge.ideal R3 j) capQ9
def fcnt (a j : ℕ) : ℕ := HistCount.cntI (fineAtom a) (edgeC j) (edgeC (j + 1))
def fcntT (j : ℕ) : ℕ :=
  fcnt (rowOf 0) j + fcnt (rowOf 1) j + fcnt (rowOf 2) j + fcnt (rowOf 3) j + fcnt (rowOf 4) j + fcnt (rowOf 5) j
end CutSound.S1Q9
end
end
section
namespace CutSound.HistLane
open CutSound.Word CutSound.SwarWord
theorem packed_inj {w n : ℕ} {f g : ℕ → ℕ} (hf : Fits w n f) (hg : Fits w n g) :
    packed w n f = packed w n g ↔ ∀ i < n, f i = g i := by
  constructor
  · intro h i hi
    have a := laneE_word w n f hf hi
    have b := laneE_word w n g hg hi
    rw [h] at a
    exact a.symm.trans b
  · intro h
    exact pack_congr w n h
theorem packed_zero_iff {w n : ℕ} {f : ℕ → ℕ} (hf : Fits w n f) :
    packed w n f = 0 ↔ ∀ i < n, f i = 0 := by
  have z : packed w n (fun _ => 0) = 0 := by simp [packed, word]
  have h := packed_inj hf (show Fits w n (fun _ => 0) from fun i _ => Nat.two_pow_pos w)
  rw [z] at h
  exact h
theorem pow_ge {w k : ℕ} (hk : k ≤ w) : 2^k ≤ 2^w := Nat.pow_le_pow_right (by decide) hk
theorem low_lanes {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w (n+1) f) :
    packed w (n+1) f &&& lowMask (w * n) = packed w n f := by
  rw [and_lowMask]
  exact (split_word w n 1 f (fun i hi => fit i (by omega))).1
theorem high_lanes {w n : ℕ} (f : ℕ → ℕ) (fit : Fits w (n+1) f) :
    packed w (n+1) f >>> w = packed w n (fun i => f (i+1)) := by
  have h := (split_word w 1 n f (fun i hi => fit i (by omega))).2
  rw [show 1 + n = n + 1 by omega, Nat.mul_one] at h
  rw [h]
  apply pack_congr
  intro i _
  rw [Nat.add_comm]
theorem lane_mod {w n : ℕ} (A : ℕ) (e : ℕ → ℕ) :
    packed w n e - A * packed w n (fun i => e i / A) = packed w n (fun i => Nat.mod (e i) A) := by
  rw [scale_pack, pack_sub _ _ _ _ (fun i _ => Nat.mul_div_le (e i) A)]
  apply pack_congr
  intro i _
  have := nmod_add_div (e i) A
  show e i - A * (e i / A) = Nat.mod (e i) A
  omega
theorem lane_half {w n : ℕ} (hw : 9 ≤ w) (f : ℕ → ℕ) (fit : Fits w n f) (small : ∀ i < n, f i < 512) :
    (packed w n f >>> 1) &&& mask w n 8 = packed w n (fun i => f i / 2) := by
  have h := slice_div (show 0 < w by omega) 1 8 f fit (by omega)
    (fun i hi => by norm_num; exact small i hi)
  rw [pow_one] at h
  exact h
theorem set_last {w n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) (fit : Fits w n f) (v : ℕ) :
    packed w n f - (packed w n f &&& (lowMask w <<< (w * (n-1)))) + (v <<< (w * (n-1))) =
      packed w n (fun i => if i < n - 1 then f i else v) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 - 1 = m by omega]
  have hsplit : packed w (m+1) f = packed w m f + (f m <<< (w * m)) := by
    rw [packed_snoc]
    apply pack_congr
    intro i hi
    split_ifs with h
    · rfl
    · rw [show i = m by omega]
  have hlow : packed w m f < 2^(w*m) := packed_lt w m f (fun i hi => fit i (by omega))
  have htop : f m < 2^w := fit m (by omega)
  have hand : packed w (m+1) f &&& (lowMask w <<< (w * m)) = f m <<< (w * m) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, lowMask_eq,
      Nat.testBit_two_pow_sub_one]
    by_cases hj : w * m ≤ j
    · have e1 : (packed w (m+1) f).testBit j = (packed w (m+1) f >>> (w * m)).testBit (j - w * m) := by
        rw [Nat.testBit_shiftRight, show w * m + (j - w * m) = j by omega]
      have e2 : packed w (m+1) f >>> (w * m) = f m := by
        have h2 := (split_word w m 1 f (fun i hi => fit i (by omega))).2
        simp only [h2, packed_one, Nat.add_zero]
      rw [e1, e2]
      by_cases hj2 : j - w * m < w
      · simp [hj, hj2]
      · have : (f m).testBit (j - w * m) = false :=
          Nat.testBit_lt_two_pow (htop.trans_le (pow_ge (by omega)))
        simp [hj, hj2, this]
    · simp [hj]
  rw [hand, hsplit, Nat.add_sub_cancel, packed_snoc]
theorem lane_dd {w n cmin : ℕ} (wp : 0 < w) (c : ℕ → ℕ) (hc : cmin ≤ 64) :
    packed w n c + ones w n * 64 - ones w n * cmin = packed w n (fun i => c i + 64 - cmin) := by
  rw [constant_eq _ _ _ wp, constant_eq _ _ _ wp, pack_add,
    pack_sub _ _ _ _ (fun i _ => by show cmin ≤ c i + 64; omega)]
set_option maxRecDepth 100000 in
theorem byte_192 : ∀ x < 256, (x &&& 192 = 64 ↔ 64 ≤ x ∧ x < 128) := by decide +kernel
theorem okD_iff {w n cmin : ℕ} (hw : 8 ≤ w) (c : ℕ → ℕ) (hc : cmin ≤ 64) (hcu : ∀ i < n, c i < 128) :
    (packed w n (fun i => c i + 64 - cmin) &&& (ones w n * 192) == ones w n * 64) = true ↔
      ∀ i < n, cmin ≤ c i ∧ c i < cmin + 64 := by
  have wp : 0 < w := by omega
  have h256 : 256 ≤ 2^w := by
    have := pow_ge (k := 8) hw
    norm_num at this
    exact this
  have f1 : Fits w n (fun i => c i + 64 - cmin) := fun i hi => by
    have := hcu i hi
    show c i + 64 - cmin < 2^w
    omega
  have f2 : Fits w n (fun _ => 192) := fun i _ => by show 192 < 2^w; omega
  have f3 : Fits w n (fun i => (c i + 64 - cmin) &&& 192) := fun i hi =>
    lt_of_le_of_lt Nat.and_le_right (f2 i hi)
  have f4 : Fits w n (fun _ => 64) := fun i _ => by show 64 < 2^w; omega
  rw [constant_eq _ _ _ wp, constant_eq _ _ _ wp, beq_iff_eq]
  rw [show packed w n (fun i => c i + 64 - cmin) &&& packed w n (fun _ => 192) =
      packed w n (fun i => (c i + 64 - cmin) &&& 192) from word_and wp _ _ f1 f2]
  rw [packed_inj f3 f4]
  constructor
  · intro h i hi
    have := (byte_192 (c i + 64 - cmin) (by have := hcu i hi; omega)).mp (h i hi)
    omega
  · intro h i hi
    have := h i hi
    exact (byte_192 (c i + 64 - cmin) (by have := hcu i hi; omega)).mpr (by omega)
theorem lane_d {w n cmin : ℕ} (wp : 0 < w) (c : ℕ → ℕ) (hc : ∀ i < n, cmin ≤ c i) :
    packed w n (fun i => c i + 64 - cmin) - ones w n * 64 = packed w n (fun i => c i - cmin) := by
  rw [constant_eq _ _ _ wp, pack_sub _ _ _ _ (fun i hi => by have := hc i hi; show 64 ≤ c i + 64 - cmin; omega)]
  apply pack_congr
  intro i hi
  have := hc i hi
  show c i + 64 - cmin - 64 = c i - cmin
  omega
theorem and_pow_eq_zero {v k : ℕ} (hv : v < 2^(k+1)) : v &&& 2^k = 0 ↔ v < 2^k := by
  constructor
  · intro h
    by_contra hc
    have hb : v.testBit k = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hv
    have := congrArg (fun x => x.testBit k) h
    simp [Nat.testBit_and, Nat.testBit_two_pow_self, hb] at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : k = j
    · subst hj
      rw [Nat.testBit_lt_two_pow h, Bool.false_and]
    · simp [hj]
theorem okC_iff {w n hu : ℕ} (hw : 34 ≤ w) (hu32 : hu ≤ 32) (c : ℕ → ℕ) (hc : ∀ i < n, c i < 2^32) :
    ((packed w n c + ones w n * ((1 <<< 32) - (1 <<< hu) - 1)) &&& (ones w n <<< 32) == 0) = true ↔
      ∀ i < n, c i ≤ 2^hu := by
  have wp : 0 < w := by omega
  have hh : 2^hu ≤ 2^32 := pow_ge hu32
  have h33 : 2^33 ≤ 2^w := pow_ge (by omega)
  have e1 : (1 <<< 32) - (1 <<< hu) - 1 = 2^32 - 2^hu - 1 := by
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  have e2 : ones w n <<< 32 = packed w n (fun _ => 2^32) := by
    rw [Nat.shiftLeft_eq, constant_eq _ _ _ wp]
  have hp : (2:ℕ)^33 = 2 * 2^32 := by norm_num
  have hhp := Nat.two_pow_pos hu
  have f1 : Fits w n (fun i => c i + (2^32 - 2^hu - 1)) := fun i hi => by
    have := hc i hi
    show c i + (2^32 - 2^hu - 1) < 2^w
    omega
  have f2 : Fits w n (fun _ => 2^32) := fun i _ => by show 2^32 < 2^w; omega
  have f3 : Fits w n (fun i => (c i + (2^32 - 2^hu - 1)) &&& 2^32) := fun i hi =>
    lt_of_le_of_lt Nat.and_le_right (f2 i hi)
  rw [e1, e2, constant_eq _ _ _ wp, pack_add, beq_iff_eq,
    show packed w n (fun i => c i + (2^32 - 2^hu - 1)) &&& packed w n (fun _ => 2^32) =
      packed w n (fun i => (c i + (2^32 - 2^hu - 1)) &&& 2^32) from word_and wp _ _ f1 f2,
    packed_zero_iff f3]
  constructor
  · intro h i hi
    have hv : c i + (2^32 - 2^hu - 1) < 2^(32+1) := by have := hc i hi; rw [pow_succ]; omega
    have h1 := (and_pow_eq_zero hv).mp (h i hi)
    have h2 := hc i hi
    omega
  · intro h i hi
    have hv : c i + (2^32 - 2^hu - 1) < 2^(32+1) := by have := hc i hi; rw [pow_succ]; omega
    refine (and_pow_eq_zero hv).mpr ?_
    have h1 := h i hi
    have h2 := hc i hi
    omega
end CutSound.HistLane
end
section
namespace CutSound.Edge
def seed283600 : ℕ := 1461506790730811343248995397734056388269573160365
def seed850800 : ℕ := 1461503355128853352747505081643361321476154397482
theorem unit283600 : Covers 283600 1 (unit seed283600) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 283600 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 283600 by norm_num)
    (show (1 : ℝ) / 283600 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed283600 : ℝ) ≤ (scale : ℝ) * Real.exp (1 / 283600) ∧
    (scale : ℝ) * Real.exp (1 / 283600) ≤ ((seed283600+1 : ℕ) : ℝ)
  norm_num only [seed283600, scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem unit850800 : Covers 850800 1 (unit seed850800) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 850800 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 850800 by norm_num)
    (show (1 : ℝ) / 850800 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (seed850800 : ℝ) ≤ (scale : ℝ) * Real.exp (1 / 850800) ∧
    (scale : ℝ) * Real.exp (1 / 850800) ≤ ((seed850800+1 : ℕ) : ℝ)
  norm_num only [seed850800, scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
end CutSound.Edge
end
