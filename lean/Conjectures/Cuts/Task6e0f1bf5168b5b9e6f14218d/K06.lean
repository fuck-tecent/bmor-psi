import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Mathlib.Algebra.GroupWithZero.Units.Fintype
section
noncomputable section
namespace CutSound.LinkG
open Finset CutSound.Signed CutSound.Layout PairTree
structure Slot (G : Type*) [CommGroup G] (h : ℕ) where
  sl : G → ℕ
  lt : ∀ x, sl x < h
  hom : ∀ x y, sl (x * y) = Nat.mod (sl x + sl y) h
theorem Slot.pos {G : Type*} [CommGroup G] {h : ℕ} (S : Slot G h) : 0 < h :=
  lt_of_le_of_lt (Nat.zero_le _) (S.lt 1)
theorem mod_split {x h : ℕ} (hx : x < h + h) : Nat.mod x h = if x < h then x else x - h := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · have k1 : Nat.mod (x - h + h) h = Nat.mod (x - h) h := Nat.add_mod_right (x - h) h
    have k2 : Nat.mod (x - h) h = x - h := Nat.mod_eq_of_lt (by omega)
    calc Nat.mod x h = Nat.mod (x - h + h) h := by rw [Nat.sub_add_cancel (show h ≤ x by omega)]
      _ = Nat.mod (x - h) h := k1
      _ = x - h := k2
theorem slotH {h a c b : ℕ} (ha : a < h) (hc : c < h) (hb : b < h) :
    Nat.mod (a + c) h = b ↔ c = Nat.mod (b + h - a) h := by
  rw [mod_split (show a + c < h + h by omega), mod_split (show b + h - a < h + h by omega)]
  split_ifs <;> constructor <;> intro _ <;> omega
def cyc (h : ℕ) (f g : ℕ → ℤ) (b : ℕ) : ℤ := ∑ d ∈ range h, f d * g (Nat.mod (b + h - d) h)
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
def prjc (S : Slot G h) (c : G → ℤ) (F : G → ℕ → ℕ) (L b : ℕ) : ℤ := LaneG.prj S.sl c F L b
theorem prjc_cconv (c : G → ℤ) (F H : G → ℕ → ℕ) (L b : ℕ) :
    prjc S c (cconv F H) L b =
      ∑ p ∈ antidiagonal L, ∑ y : G, ∑ z : G,
        if S.sl (y * z) = b then c (y * z) * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0 := by
  unfold prjc LaneG.prj cconv
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have A : ∀ x : G, ∑ yz ∈ univ.filter (fun yz : G × G => yz.1 * yz.2 = x),
      c x * ((F yz.1 p.1 : ℤ) * (H yz.2 p.2 : ℤ)) =
      ∑ yz : G × G, if yz.1 * yz.2 = x then c (yz.1 * yz.2) * ((F yz.1 p.1 : ℤ) * (H yz.2 p.2 : ℤ))
        else 0 := by
    intro x
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun yz _ => ?_
    by_cases hx : yz.1 * yz.2 = x
    · rw [if_pos hx, if_pos hx, hx]
    · rw [if_neg hx, if_neg hx]
  simp only [A]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun yz _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem cyc_prjc (c1 c2 : G → ℤ) (F H : G → ℕ → ℕ) (j1 j2 b : ℕ) :
    cyc h (fun d => prjc S c1 F j1 d) (fun d => prjc S c2 H j2 d) b =
      ∑ y : G, ∑ z : G, if S.sl z = Nat.mod (b + h - S.sl y) h then
        c1 y * c2 z * ((F y j1 : ℤ) * (H z j2 : ℤ)) else 0 := by
  unfold cyc prjc LaneG.prj
  simp only [Finset.sum_mul_sum]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (S.lt y))]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring
theorem prjc_mul {cr ci : G → ℤ} (hr : ∀ y z, cr (y * z) = cr y * cr z - ci y * ci z)
    (hi : ∀ y z, ci (y * z) = cr y * ci z + ci y * cr z) (F H : G → ℕ → ℕ) (L b : ℕ) (hb : b < h) :
    prjc S cr (cconv F H) L b = ∑ p ∈ antidiagonal L,
        (cyc h (fun d => prjc S cr F p.1 d) (fun d => prjc S cr H p.2 d) b -
          cyc h (fun d => prjc S ci F p.1 d) (fun d => prjc S ci H p.2 d) b) ∧
      prjc S ci (cconv F H) L b = ∑ p ∈ antidiagonal L,
        (cyc h (fun d => prjc S cr F p.1 d) (fun d => prjc S ci H p.2 d) b +
          cyc h (fun d => prjc S ci F p.1 d) (fun d => prjc S cr H p.2 d) b) := by
  constructor
  · rw [prjc_cconv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cyc_prjc, cyc_prjc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have q := slotH (S.lt y) (S.lt z) hb
    rw [S.hom, hr]
    by_cases h1 : Nat.mod (S.sl y + S.sl z) h = b
    · rw [if_pos h1, if_pos (q.mp h1), if_pos (q.mp h1)]
      ring
    · have h2 : ¬ S.sl z = Nat.mod (b + h - S.sl y) h := fun e => h1 (q.mpr e)
      rw [if_neg h1, if_neg h2, if_neg h2]
      ring
  · rw [prjc_cconv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cyc_prjc, cyc_prjc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have q := slotH (S.lt y) (S.lt z) hb
    rw [S.hom, hi]
    by_cases h1 : Nat.mod (S.sl y + S.sl z) h = b
    · rw [if_pos h1, if_pos (q.mp h1), if_pos (q.mp h1)]
      ring
    · have h2 : ¬ S.sl z = Nat.mod (b + h - S.sl y) h := fun e => h1 (q.mpr e)
      rw [if_neg h1, if_neg h2, if_neg h2]
      ring
theorem prjc_zero (F : G → ℕ → ℕ) (j : ℕ) : (fun d => prjc S (fun _ => (0:ℤ)) F j d) = fun _ => 0 := by
  funext b
  simp [prjc, LaneG.prj]
theorem cyc_zero_l (h : ℕ) (g : ℕ → ℤ) (b : ℕ) : cyc h (fun _ => 0) g b = 0 := by
  simp [cyc]
theorem prjc_real {c : G → ℤ} (hc : ∀ y z, c (y * z) = c y * c z) (F H : G → ℕ → ℕ) (L b : ℕ)
    (hb : b < h) :
    prjc S c (cconv F H) L b =
      ∑ p ∈ antidiagonal L, cyc h (fun d => prjc S c F p.1 d) (fun d => prjc S c H p.2 d) b := by
  have hm := (prjc_mul (S := S) (cr := c) (ci := fun _ => (0:ℤ)) (fun y z => by simp [hc]) (fun y z => by simp)
    F H L b hb).1
  rw [hm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [prjc_zero, prjc_zero, cyc_zero_l, sub_zero]
theorem fold_cyc (h : ℕ) (f g : ℕ → ℤ) {s : ℕ} (hs : s < h) :
    gconv h h f g s + gconv h h f g (h + s) = cyc h f g s := by
  have eA0 : gconv h h f g s =
      ∑ d ∈ range (s + 1), (if d < h then f d else 0) * (if s - d < h then g (s - d) else 0) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if i < h then f i else 0) * (if j < h then g j else 0)) s
  have eB0 : gconv h h f g (h + s) =
      ∑ d ∈ range (h + s + 1), (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if i < h then f i else 0) * (if j < h then g j else 0)) (h + s)
  have eA1 : ∑ d ∈ range (s + 1), (if d < h then f d else 0) * (if s - d < h then g (s - d) else 0) =
      ∑ d ∈ range (s + 1), (if d ≤ s then f d * g (s - d) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < s + 1 := Finset.mem_range.mp hd
    rw [if_pos (show d < h by omega), if_pos (show s - d < h by omega), if_pos (show d ≤ s by omega)]
  have eA2 : ∑ d ∈ range (s + 1), (if d ≤ s then f d * g (s - d) else 0) =
      ∑ d ∈ range h, (if d ≤ s then f d * g (s - d) else 0) := by
    refine Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro d _ hd
    have hn : ¬ d ≤ s := fun h' => hd (Finset.mem_range.mpr (by omega))
    rw [if_neg hn]
  have eB1 : ∑ d ∈ range h, (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) =
      ∑ d ∈ range (h + s + 1), (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) := by
    refine Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro d _ hd
    have hn : ¬ d < h := fun h' => hd (Finset.mem_range.mpr h')
    rw [if_neg hn, zero_mul]
  have eB2 : ∑ d ∈ range h, (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) =
      ∑ d ∈ range h, (if s < d then f d * g (h + s - d) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < h := Finset.mem_range.mp hd
    rw [if_pos hd']
    by_cases h1 : s < d
    · rw [if_pos (show h + s - d < h by omega), if_pos h1]
    · rw [if_neg (show ¬ h + s - d < h by omega), if_neg h1, mul_zero]
  have eC : cyc h f g s =
      ∑ d ∈ range h, ((if d ≤ s then f d * g (s - d) else 0) + (if s < d then f d * g (h + s - d) else 0)) := by
    unfold cyc
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < h := Finset.mem_range.mp hd
    by_cases h1 : d ≤ s
    · have k1 : Nat.mod (s - d + h) h = Nat.mod (s - d) h := Nat.add_mod_right (s - d) h
      have k2 : Nat.mod (s - d) h = s - d := Nat.mod_eq_of_lt (by omega)
      rw [if_pos h1, if_neg (show ¬ s < d by omega), add_zero, show s + h - d = s - d + h by omega, k1, k2]
    · have k3 : Nat.mod (s + h - d) h = s + h - d := Nat.mod_eq_of_lt (by omega)
      rw [if_neg h1, if_pos (show s < d by omega), zero_add, k3, show s + h - d = h + s - d by omega]
  rw [eA0, eB0, eA1, eA2, ← eB1, eB2, eC, Finset.sum_add_distrib]
theorem fdat_ucv (h La Lb : ℕ) (a b : ℕ → ℕ → ℤ) (L : ℕ) {s : ℕ} (hs : s < h) :
    fdat h (ucv h La Lb a b) (L + 1) s =
      ∑ p ∈ antidiagonal L, if p.1 < La ∧ p.2 < Lb then cyc h (a p.1) (b p.2) s else 0 := by
  have e0 : fdat h (ucv h La Lb a b) (L + 1) s = ucv h La Lb a b L s + ucv h La Lb a b L (h + s) := by
    show (if 1 ≤ L + 1 then ucv h La Lb a b (L + 1 - 1) s + ucv h La Lb a b (L + 1 - 1) (h + s) else 0) = _
    rw [if_pos (show 1 ≤ L + 1 by omega), Nat.add_sub_cancel]
  rw [e0]
  simp only [ucv]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hc : p.1 < La ∧ p.2 < Lb
  · rw [if_pos hc, if_pos hc, if_pos hc]
    exact fold_cyc h (a p.1) (b p.2) hs
  · rw [if_neg hc, if_neg hc, if_neg hc, add_zero]
theorem adshift2 (Φ : ℕ → ℕ → ℤ) (bF bG L : ℕ) (h0 : ∀ i j, i < bF ∨ j < bG → Φ i j = 0) :
    ∑ p ∈ antidiagonal (bF + bG + L), Φ p.1 p.2 = ∑ p ∈ antidiagonal L, Φ (bF + p.1) (bG + p.2) := by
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
  have hz : ∀ x ∈ antidiagonal (bF + bG + L), x ∉ (antidiagonal L).map e → Φ x.1 x.2 = 0 := by
    intro x hx hnot
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < bF
    · exact h0 _ _ (Or.inl h1)
    · by_cases h2 : x.2 < bG
      · exact h0 _ _ (Or.inr h2)
      · exfalso
        apply hnot
        rw [Finset.mem_map]
        refine ⟨(x.1 - bF, x.2 - bG), ?_, ?_⟩
        · apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
          show (x.1 - bF) + (x.2 - bG) = L
          omega
        · show (bF + (x.1 - bF), bG + (x.2 - bG)) = x
          exact Prod.ext (show bF + (x.1 - bF) = x.1 by omega) (show bG + (x.2 - bG) = x.2 by omega)
  exact (Finset.sum_subset hsub hz).symm.trans (Finset.sum_map (antidiagonal L) e (fun x => Φ x.1 x.2))
def Low (F : G → ℕ → ℕ) (bs : ℕ) : Prop := ∀ j < bs, ∀ x, F x j = 0
def High (F : G → ℕ → ℕ) (bs n : ℕ) : Prop := ∀ l, n ≤ l → ∀ x, F x (bs + l) = 0
theorem cconv_low {F H : G → ℕ → ℕ} {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH) :
    Low (cconv F H) (bF + bH) := by
  intro j hj x
  unfold cconv
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  apply Finset.sum_eq_zero
  intro yz _
  by_cases h1 : p.1 < bF
  · rw [lF p.1 h1 yz.1, zero_mul]
  · rw [lH p.2 (by omega) yz.2, mul_zero]
theorem add_low {F H : G → ℕ → ℕ} {b : ℕ} (lF : Low F b) (lH : Low H b) :
    Low (fun x j => F x j + H x j) b := by
  intro j hj x
  show F x j + H x j = 0
  rw [lF j hj x, lH j hj x]
theorem lshift_low {F : G → ℕ → ℕ} {b : ℕ} (lF : Low F b) : Low (lshift F) (b + 1) := by
  intro j hj x
  unfold lshift
  split_ifs with h1
  · exact lF (j - 1) (by omega) x
  · rfl
theorem lshift_high {F : G → ℕ → ℕ} {b n : ℕ} (hF : High F b n) : High (lshift F) b (1 + n) := by
  intro l hl x
  unfold lshift
  rw [if_pos (show 1 ≤ b + l by omega), show b + l - 1 = b + (l - 1) by omega]
  exact hF (l - 1) (by omega) x
theorem prjc_zero_of {c : G → ℤ} {F : G → ℕ → ℕ} {j : ℕ} (h : ∀ x, F x j = 0) (b : ℕ) :
    prjc S c F j b = 0 := by
  unfold prjc LaneG.prj
  exact Finset.sum_eq_zero (fun x _ => by rw [h x]; simp)
theorem prjc_add (c : G → ℤ) (F H : G → ℕ → ℕ) (L b : ℕ) :
    prjc S c (fun x j => F x j + H x j) L b = prjc S c F L b + prjc S c H L b := by
  unfold prjc LaneG.prj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring
theorem prjc_lshift_succ (c : G → ℤ) (F : G → ℕ → ℕ) (j b : ℕ) :
    prjc S c (lshift F) (j + 1) b = prjc S c F j b := by
  unfold prjc LaneG.prj lshift
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (show 1 ≤ j + 1 by omega), Nat.add_sub_cancel]
theorem cyc_congr {f f' g g' : ℕ → ℤ} (hf : ∀ d < h, f d = f' d) (hg : ∀ d < h, g d = g' d) (s : ℕ) :
    cyc h f g s = cyc h f' g' s := by
  unfold cyc
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hf d (Finset.mem_range.mp hd),
      hg (Nat.mod (s + h - d) h) (Nat.mod_lt _ (by have := Finset.mem_range.mp hd; omega))]
theorem cyc_zero_l' {f g : ℕ → ℤ} (hf : ∀ d < h, f d = 0) (s : ℕ) : cyc h f g s = 0 := by
  unfold cyc
  exact Finset.sum_eq_zero (fun d hd => by rw [hf d (Finset.mem_range.mp hd), zero_mul])
theorem cyc_zero_r' {f g : ℕ → ℤ} (hg : ∀ d < h, g d = 0) (s : ℕ) : cyc h f g s = 0 := by
  unfold cyc
  exact Finset.sum_eq_zero (fun d hd => by rw [
      hg (Nat.mod (s + h - d) h) (Nat.mod_lt _ (by have := Finset.mem_range.mp hd; omega)), mul_zero])
theorem prod_link {c1 c2 : G → ℤ} {F H : G → ℕ → ℕ} {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH)
    {a b : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (ra : ∀ l < La, ∀ s < h, a l s = prjc S c1 F (bF + l) s)
    (rb : ∀ l < Lb, ∀ s < h, b l s = prjc S c2 H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    fdat h (ucv h La Lb a b) (L + 1) s =
      ∑ q ∈ antidiagonal (bF + bH + L), cyc h (fun d => prjc S c1 F q.1 d) (fun d => prjc S c2 H q.2 d) s := by
  rw [fdat_ucv h La Lb a b L hs]
  refine Eq.trans ?_ (adshift2 (fun i j => cyc h (fun d => prjc S c1 F i d) (fun d => prjc S c2 H j d) s)
    bF bH L ?_).symm
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    show (if p.1 < La ∧ p.2 < Lb then cyc h (a p.1) (b p.2) s else 0) =
      cyc h (fun d => prjc S c1 F (bF + p.1) d) (fun d => prjc S c2 H (bH + p.2) d) s
    by_cases h1 : p.1 < La ∧ p.2 < Lb
    · rw [if_pos h1]
      exact cyc_congr (fun d hd => ra p.1 h1.1 d hd) (fun d hd => rb p.2 h1.2 d hd) s
    · rw [if_neg h1]
      by_cases h2 : p.1 < La
      · have h3 : Lb ≤ p.2 := by
          by_contra h4
          exact h1 ⟨h2, by omega⟩
        exact (cyc_zero_r' (fun d _ => prjc_zero_of (tH p.2 h3 (by omega)) d) s).symm
      · exact (cyc_zero_l' (fun d _ => prjc_zero_of (tF p.1 (by omega) (by omega)) d) s).symm
  · intro i j hij
    show cyc h (fun d => prjc S c1 F i d) (fun d => prjc S c2 H j d) s = 0
    rcases hij with h1 | h1
    · exact cyc_zero_l' (fun d _ => prjc_zero_of (lF i h1) d) s
    · exact cyc_zero_r' (fun d _ => prjc_zero_of (lH j h1) d) s
theorem real_link {c : G → ℤ} (hc : ∀ y z, c (y * z) = c y * c z) {F H : G → ℕ → ℕ} {bF bH : ℕ}
    (lF : Low F bF) (lH : Low H bH) {a b : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (ra : ∀ l < La, ∀ s < h, a l s = prjc S c F (bF + l) s)
    (rb : ∀ l < Lb, ∀ s < h, b l s = prjc S c H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    fdat h (ucv h La Lb a b) (L + 1) s = prjc S c (cconv F H) (bF + bH + L) s := by
  rw [prod_link lF lH ra rb tF tH hs, prjc_real (S := S) hc F H (bF + bH + L) s hs]
theorem gauss_link {cr ci : G → ℤ} (hr : ∀ y z, cr (y * z) = cr y * cr z - ci y * ci z)
    (hi : ∀ y z, ci (y * z) = cr y * ci z + ci y * cr z) {F H : G → ℕ → ℕ} {bF bH : ℕ}
    (lF : Low F bF) (lH : Low H bH) {ar ai br bi : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    fdat h (ucv h La Lb ar br) (L + 1) s - fdat h (ucv h La Lb ai bi) (L + 1) s =
        prjc S cr (cconv F H) (bF + bH + L) s ∧
      fdat h (ucv h La Lb ar bi) (L + 1) s + fdat h (ucv h La Lb ai br) (L + 1) s =
        prjc S ci (cconv F H) (bF + bH + L) s := by
  obtain ⟨m1, m2⟩ := prjc_mul (S := S) hr hi F H (bF + bH + L) s hs
  constructor
  · rw [prod_link lF lH rar rbr tF tH hs, prod_link lF lH rai rbi tF tH hs, m1, Finset.sum_sub_distrib]
  · rw [prod_link lF lH rar rbi tF tH hs, prod_link lF lH rai rbr tF tH hs, m2, Finset.sum_add_distrib]
theorem rep_lsh {c : G → ℤ} {F : G → ℕ → ℕ} {bs n : ℕ} {a : ℕ → ℕ → ℤ} (lF : Low F bs)
    (ra : ∀ l < n, ∀ s < h, a l s = prjc S c F (bs + l) s) :
    ∀ l < 1 + n, ∀ s < h, lsh a l s = prjc S c (lshift F) (bs + l) s := by
  intro l hl s hs
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    have e1 : lsh a 0 s = 0 := by simp [lsh]
    have e2 : ∀ x, lshift F x (bs + 0) = 0 := by
      intro x
      unfold lshift
      split_ifs with h1
      · exact lF (bs + 0 - 1) (by omega) x
      · rfl
    rw [e1, prjc_zero_of e2 s]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [GaussG.lsh_succ, ← Nat.add_assoc, prjc_lshift_succ]
    exact ra k (by omega) s hs
theorem rep_succ {c : G → ℤ} {F : G → ℕ → ℕ} {B m : ℕ} {X : ℕ → ℕ → ℤ} (lF : Low F (B + 1))
    (h0 : ∀ s < h, X 0 s = 0) (hs : ∀ L, L + 1 < m → ∀ s < h, X (L + 1) s = prjc S c F (B + 1 + L) s) :
    ∀ l < m, ∀ s < h, X l s = prjc S c F (B + l) s := by
  intro l hl s hs9
  rcases Nat.eq_zero_or_pos l with e | hpos
  · subst e
    rw [h0 s hs9, prjc_zero_of (fun x => lF (B + 0) (by omega) x) s]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [hs k hl s hs9, show B + 1 + k = B + (k + 1) by omega]
theorem fdat_zero (h : ℕ) (u : ℕ → ℕ → ℤ) (s : ℕ) : fdat h u 0 s = 0 := by
  simp [fdat]
theorem lev2_real {c : G → ℤ} (hc : ∀ y z, c (y * z) = c y * c z) {P0 W R1 F2 : G → ℕ → ℕ}
    (hpair : ∀ x i, F2 x i = cconv P0 W x i + cconv R1 (lshift R1) x i) {a0 n0 nw nr : ℕ}
    (l0 : Low P0 a0) (lw : Low W a0) (lr : Low R1 a0)
    (h0 : High P0 a0 n0) (hw : High W a0 nw) (hr : High R1 a0 nr)
    {p0 wv r1 : ℕ → ℕ → ℤ}
    (rp : ∀ l < n0, ∀ s < h, p0 l s = prjc S c P0 (a0 + l) s)
    (rwv : ∀ l < nw, ∀ s < h, wv l s = prjc S c W (a0 + l) s)
    (rr : ∀ l < nr, ∀ s < h, r1 l s = prjc S c R1 (a0 + l) s) (L : ℕ) {s : ℕ} (hs : s < h) :
    fdat h (ucv h n0 nw p0 wv) (L + 1) s + fdat h (ucv h nr (1 + nr) r1 (lsh r1)) (L + 1) s =
      prjc S c F2 (a0 + a0 + L) s := by
  have hF : F2 = fun x i => cconv P0 W x i + cconv R1 (lshift R1) x i := by
    funext x i
    exact hpair x i
  have lls : Low (lshift R1) a0 := by
    intro j hj x
    unfold lshift
    split_ifs with h1
    · exact lr (j - 1) (by omega) x
    · rfl
  rw [hF, prjc_add,
    real_link hc l0 lw rp rwv (fun l h1 _ x => h0 l h1 x) (fun l h1 _ x => hw l h1 x) hs,
    real_link hc lr lls rr (rep_lsh lr rr) (fun l h1 _ x => hr l h1 x)
      (fun l h1 _ x => lshift_high hr l h1 x) hs]
end CutSound.LinkG
end
end
section
noncomputable section
namespace CutSound.SokC
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.SokG CutSound.GaussG
theorem sgv_sx (a b : Bool) (x : ℤ) :
    ChainC.sgv (Pilot.ChainH.sx a b) x = ChainC.sgv a (ChainC.sgv b x) := by
  cases a <;> cases b
  · show ChainC.sgv true x = ChainC.sgv false (ChainC.sgv false x)
    simp [ChainC.sgv]
  all_goals rfl
theorem zsv_true (a : ℕ → ℕ → ℤ) : zsv true a = a := rfl
theorem fdat_sv (h : ℕ) (s : Bool) (u : ℕ → ℕ → ℤ) : fdat h (zsv s u) = zsv s (fdat h u) := by
  funext L t
  cases s
  · simp only [fdat, zsv, ChainC.sgv_false]
    split_ifs <;> ring
  · first
    | rfl
    | simp only [fdat, zsv, ChainC.sgv_true]
theorem lsh_sv (s : Bool) (a : ℕ → ℕ → ℤ) : lsh (zsv s a) = zsv s (lsh a) := by
  funext l t
  cases s
  · simp only [lsh, zsv, ChainC.sgv_false]
    split_ifs <;> ring
  · first
    | rfl
    | simp only [lsh, zsv, ChainC.sgv_true]
theorem lsh_add (a b : ℕ → ℕ → ℤ) : lsh (ChainC.zadd a b) = ChainC.zadd (lsh a) (lsh b) := by
  funext l s
  simp only [lsh, ChainC.zadd]
  split_ifs <;> ring
theorem lsh_sub (a b : ℕ → ℕ → ℤ) : lsh (ChainC.zsub a b) = ChainC.zsub (lsh a) (lsh b) := by
  funext l s
  simp only [lsh, ChainC.zsub]
  split_ifs <;> ring
theorem lsh_dbl (a : ℕ → ℕ → ℤ) : lsh (ChainC.zdbl a) = ChainC.zdbl (lsh a) := by
  funext l s
  simp only [lsh, ChainC.zdbl]
  split_ifs <;> ring
theorem fdat_add' (h : ℕ) (u v : ℕ → ℕ → ℤ) (l s : ℕ) :
    fdat h (fun L t => u L t + v L t) l s = fdat h u l s + fdat h v l s := by
  simp only [fdat]
  split_ifs <;> ring
theorem fdat_sub' (h : ℕ) (u v : ℕ → ℕ → ℤ) (l s : ℕ) :
    fdat h (fun L t => u L t - v L t) l s = fdat h u l s - fdat h v l s := by
  simp only [fdat]
  split_ifs <;> ring
theorem fpd_sv (h La Lb : ℕ) (a b : Bool) (x y : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.sgv (Pilot.ChainH.sx a b) (ChainC.fpd h La Lb x y l s) =
      ChainC.fpd h La Lb (zsv a x) (zsv b y) l s := by
  have e : fdat h (ucv h La Lb (zsv a x) (zsv b y)) = zsv a (zsv b (fdat h (ucv h La Lb x y))) := by
    rw [ucv_sv_l, ucv_sv_r, fdat_sv, fdat_sv]
  have q := congrFun (congrFun e l) s
  rw [sgv_sx]
  exact q.symm
theorem fpd_sv_r (h La Lb : ℕ) (b : Bool) (x y : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.sgv b (ChainC.fpd h La Lb x y l s) = ChainC.fpd h La Lb x (zsv b y) l s := by
  have e : fdat h (ucv h La Lb x (zsv b y)) = zsv b (fdat h (ucv h La Lb x y)) := by
    rw [ucv_sv_r, fdat_sv]
  have q := congrFun (congrFun e l) s
  exact q.symm
theorem fpd_add_l (h La Lb : ℕ) (a a' b : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.fpd h La Lb (ChainC.zadd a a') b l s = ChainC.fpd h La Lb a b l s + ChainC.fpd h La Lb a' b l s := by
  show fdat h (ucv h La Lb (ChainC.zadd a a') b) l s = fdat h (ucv h La Lb a b) l s + fdat h (ucv h La Lb a' b) l s
  rw [ucv_add_l]
  exact fdat_add' h (ucv h La Lb a b) (ucv h La Lb a' b) l s
theorem fpd_add_r (h La Lb : ℕ) (a b b' : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.fpd h La Lb a (ChainC.zadd b b') l s = ChainC.fpd h La Lb a b l s + ChainC.fpd h La Lb a b' l s := by
  show fdat h (ucv h La Lb a (ChainC.zadd b b')) l s = fdat h (ucv h La Lb a b) l s + fdat h (ucv h La Lb a b') l s
  rw [ucv_add_r]
  exact fdat_add' h (ucv h La Lb a b) (ucv h La Lb a b') l s
theorem kara_pt (h La Lb : ℕ) (a b c d : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.fpd h La Lb (ChainC.zadd a b) (ChainC.zadd c d) l s =
      ChainC.fpd h La Lb a c l s + ChainC.fpd h La Lb a d l s +
        (ChainC.fpd h La Lb b c l s + ChainC.fpd h La Lb b d l s) := by
  have k1 := fpd_add_l h La Lb a b (ChainC.zadd c d) l s
  have k2 := fpd_add_r h La Lb a c d l s
  have k3 := fpd_add_r h La Lb b c d l s
  linarith
theorem r1_re (h n : ℕ) (a b : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.fpd h n (1 + n) (ChainC.zadd a b) (lsh (ChainC.zsub a b)) l s =
      ChainC.fpd h n (1 + n) a (lsh a) l s - ChainC.fpd h n (1 + n) b (lsh b) l s := by
  have e : ucv h n (1 + n) (ChainC.zadd a b) (lsh (ChainC.zsub a b)) =
      fun L t => ucv h n (1 + n) a (lsh a) L t - ucv h n (1 + n) b (lsh b) L t := by
    rw [lsh_sub, ucv_add_l, ucv_sub_r, ucv_sub_r, ucv_lsh_comm h n a b]
    funext L t
    simp only [ChainC.zadd, ChainC.zsub]
    ring
  show fdat h (ucv h n (1 + n) (ChainC.zadd a b) (lsh (ChainC.zsub a b))) l s =
    fdat h (ucv h n (1 + n) a (lsh a)) l s - fdat h (ucv h n (1 + n) b (lsh b)) l s
  rw [e]
  exact fdat_sub' h (ucv h n (1 + n) a (lsh a)) (ucv h n (1 + n) b (lsh b)) l s
theorem r1_im (h n : ℕ) (a b : ℕ → ℕ → ℤ) (l s : ℕ) :
    ChainC.fpd h n (1 + n) a (lsh (ChainC.zdbl b)) l s =
      ChainC.fpd h n (1 + n) a (lsh b) l s + ChainC.fpd h n (1 + n) b (lsh a) l s := by
  have e : ucv h n (1 + n) a (lsh (ChainC.zdbl b)) =
      fun L t => ucv h n (1 + n) a (lsh b) L t + ucv h n (1 + n) b (lsh a) L t := by
    rw [lsh_dbl, ucv_dbl_r, ← ucv_lsh_comm h n a b]
    funext L t
    simp only [ChainC.zdbl]
    ring
  show fdat h (ucv h n (1 + n) a (lsh (ChainC.zdbl b))) l s =
    fdat h (ucv h n (1 + n) a (lsh b)) l s + fdat h (ucv h n (1 + n) b (lsh a)) l s
  rw [e]
  exact fdat_add' h (ucv h n (1 + n) a (lsh b)) (ucv h n (1 + n) b (lsh a)) l s
theorem dom_unsv {a A : ℕ → ℕ → ℤ} (s : Bool) (ha : Dom (zsv s a) A) : Dom a A := by
  intro l t
  have q := ha l t
  cases s
  · have q' : |-(a l t)| ≤ A l t := q
    have r := abs_le.mp q'
    exact abs_le.mpr ⟨by linarith [r.2], by linarith [r.1]⟩
  · exact q
theorem dom_raw {s : Bool} {a T A : ℕ → ℕ → ℤ} (e : zsv s a = T) (hT : Dom T A) : Dom a A := by
  apply dom_unsv s
  rw [e]
  exact hT
theorem dom2_congr {ar ai A br bi B : ℕ → ℕ → ℤ} (H : Dom2 ar ai A)
    (er : ∀ l s, br l s = ar l s) (ei : ∀ l s, bi l s = ai l s) (eA : ∀ l s, A l s = B l s) : Dom2 br bi B := by
  intro l s
  rw [er l s, ei l s, ← eA l s]
  exact H l s
structure CT where
  P0re : ℕ → ℕ → ℤ
  P0im : ℕ → ℕ → ℤ
  Wre : ℕ → ℕ → ℤ
  Wim : ℕ → ℕ → ℤ
  R1re : ℕ → ℕ → ℤ
  R1im : ℕ → ℕ → ℤ
  Are : ℕ → ℕ → ℤ
  Aim : ℕ → ℕ → ℤ
  Amre : ℕ → ℕ → ℤ
  Amim : ℕ → ℕ → ℤ
structure DomC (g : Pilot.ChainH.GSg) (I : ChainC.CIn) (T : CT) (J : ChainG.GIn) : Prop where
  n0 : I.n0 = J.n0
  nw : I.nw = J.nw
  nr : I.nr = J.nr
  na : I.na = J.na
  nm : I.nm = J.nm
  p0r : zsv g.P0r I.p0r = T.P0re
  p0i : zsv g.P0i I.p0i = T.P0im
  p0s : zsv g.P0s I.p0s = ChainC.zadd T.P0re T.P0im
  wvr : zsv g.Wcr I.wvr = T.Wre
  wvi : zsv g.Wci I.wvi = T.Wim
  wvs : zsv g.Wcs I.wvs = ChainC.zadd T.Wre T.Wim
  r1s : zsv g.R1s I.r1s = ChainC.zadd T.R1re T.R1im
  r1d : zsv g.R1dcT I.r1d = ChainC.zsub T.R1re T.R1im
  r1r : zsv g.R1r I.r1r = T.R1re
  r1i : zsv g.R1i2cT I.r1i = ChainC.zdbl T.R1im
  avr : zsv g.AcTr I.avr = T.Are
  avi : zsv g.AcTi I.avi = T.Aim
  avs : zsv g.AcTs I.avs = ChainC.zadd T.Are T.Aim
  amr : zsv g.Amcr I.amr = T.Amre
  ami : zsv g.Amci I.ami = T.Amim
  ams : zsv g.Amcs I.ams = ChainC.zadd T.Amre T.Amim
  dp : Dom2 T.P0re T.P0im (castA J.p0)
  dw : Dom2 T.Wre T.Wim (castA J.wv)
  dr : Dom2 T.R1re T.R1im (castA J.r1)
  da : Dom2 T.Are T.Aim (castA J.av)
  dm : Dom2 T.Amre T.Amim (castA J.am)
theorem er2_eq (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (D : DomC g I T J)
    (l s : ℕ) :
    ChainC.er2 h g I l s =
      ChainC.fpd h I.n0 I.nw T.P0re T.Wre l s - ChainC.fpd h I.n0 I.nw T.P0im T.Wim l s +
        (ChainC.fpd h I.nr (1 + I.nr) T.R1re (lsh T.R1re) l s -
          ChainC.fpd h I.nr (1 + I.nr) T.R1im (lsh T.R1im) l s) := by
  have k := r1_re h I.nr T.R1re T.R1im l s
  show ChainC.sgv (Pilot.ChainH.sx g.P0r g.Wcr) (ChainC.fpd h I.n0 I.nw I.p0r I.wvr l s) -
      ChainC.sgv (Pilot.ChainH.sx g.P0i g.Wci) (ChainC.fpd h I.n0 I.nw I.p0i I.wvi l s) +
      ChainC.sgv (Pilot.ChainH.sx g.R1s g.R1dcT) (ChainC.fpd h I.nr (1 + I.nr) I.r1s (lsh I.r1d) l s) = _
  rw [fpd_sv, fpd_sv, fpd_sv, D.p0r, D.wvr, D.p0i, D.wvi, D.r1s, ← lsh_sv, D.r1d]
  linarith [k]
theorem ei2_eq (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (D : DomC g I T J)
    (l s : ℕ) :
    ChainC.ei2 h g I l s =
      ChainC.fpd h I.n0 I.nw T.P0re T.Wim l s + ChainC.fpd h I.n0 I.nw T.P0im T.Wre l s +
        (ChainC.fpd h I.nr (1 + I.nr) T.R1re (lsh T.R1im) l s +
          ChainC.fpd h I.nr (1 + I.nr) T.R1im (lsh T.R1re) l s) := by
  have k1 := kara_pt h I.n0 I.nw T.P0re T.P0im T.Wre T.Wim l s
  have k2 := r1_im h I.nr T.R1re T.R1im l s
  show ChainC.sgv (Pilot.ChainH.sx g.P0s g.Wcs) (ChainC.fpd h I.n0 I.nw I.p0s I.wvs l s) -
      ChainC.sgv (Pilot.ChainH.sx g.P0r g.Wcr) (ChainC.fpd h I.n0 I.nw I.p0r I.wvr l s) -
      ChainC.sgv (Pilot.ChainH.sx g.P0i g.Wci) (ChainC.fpd h I.n0 I.nw I.p0i I.wvi l s) +
      ChainC.sgv (Pilot.ChainH.sx g.R1r g.R1i2cT) (ChainC.fpd h I.nr (1 + I.nr) I.r1r (lsh I.r1i) l s) = _
  rw [fpd_sv, fpd_sv, fpd_sv, fpd_sv, D.p0s, D.wvs, D.p0r, D.wvr, D.p0i, D.wvi, D.r1r, ← lsh_sv, D.r1i]
  linarith [k1, k2]
theorem g2_cast (h : ℕ) (J : ChainG.GIn) :
    castA (ChainG.g2 h J) = ChainC.zadd (fdat h (ucv h J.n0 J.nw (castA J.p0) (castA J.wv)))
      (fdat h (ucv h J.nr (1 + J.nr) (castA J.r1) (lsh (castA J.r1)))) := by
  have e1 : castA (fdat h (ucv h J.n0 J.nw J.p0 J.wv)) = fdat h (ucv h J.n0 J.nw (castA J.p0) (castA J.wv)) := by
    rw [castA_fdat, castA_ucv]
  have e2 : castA (fdat h (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1))) =
      fdat h (ucv h J.nr (1 + J.nr) (castA J.r1) (lsh (castA J.r1))) := by
    rw [castA_fdat, castA_ucv, castA_lsh]
  funext L t
  have q1 := congrFun (congrFun e1 L) t
  have q2 := congrFun (congrFun e2 L) t
  have q3 : castA (ChainG.g2 h J) L t = castA (fdat h (ucv h J.n0 J.nw J.p0 J.wv)) L t +
      castA (fdat h (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1))) L t := by
    simp only [castA, ChainG.g2, ChainG.u2a, ChainG.u2b, Nat.cast_add]
  have q4 : ChainC.zadd (fdat h (ucv h J.n0 J.nw (castA J.p0) (castA J.wv)))
      (fdat h (ucv h J.nr (1 + J.nr) (castA J.r1) (lsh (castA J.r1)))) L t =
      fdat h (ucv h J.n0 J.nw (castA J.p0) (castA J.wv)) L t +
        fdat h (ucv h J.nr (1 + J.nr) (castA J.r1) (lsh (castA J.r1))) L t := rfl
  rw [q4, q3, q1, q2]
theorem lev2_dom2 (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (D : DomC g I T J) :
    Dom2 (ChainC.er2 h g I) (ChainC.ei2 h g I) (castA (ChainG.g2 h J)) := by
  have A := fdat_dom2 (h := h) (ucv_gauss (h := h) (La := I.n0) (Lb := I.nw) D.dp D.dw)
  have B := fdat_dom2 (h := h) (ucv_gauss (h := h) (La := I.nr) (Lb := 1 + I.nr) D.dr (lsh_dom2 D.dr))
  refine dom2_congr (dom2_add A B) ?_ ?_ ?_
  · intro l s
    have q1 : fdat h (fun L t => ucv h I.n0 I.nw T.P0re T.Wre L t - ucv h I.n0 I.nw T.P0im T.Wim L t) l s =
        ChainC.fpd h I.n0 I.nw T.P0re T.Wre l s - ChainC.fpd h I.n0 I.nw T.P0im T.Wim l s :=
      fdat_sub' h (ucv h I.n0 I.nw T.P0re T.Wre) (ucv h I.n0 I.nw T.P0im T.Wim) l s
    have q2 : fdat h (fun L t => ucv h I.nr (1 + I.nr) T.R1re (lsh T.R1re) L t -
        ucv h I.nr (1 + I.nr) T.R1im (lsh T.R1im) L t) l s =
        ChainC.fpd h I.nr (1 + I.nr) T.R1re (lsh T.R1re) l s -
          ChainC.fpd h I.nr (1 + I.nr) T.R1im (lsh T.R1im) l s :=
      fdat_sub' h (ucv h I.nr (1 + I.nr) T.R1re (lsh T.R1re)) (ucv h I.nr (1 + I.nr) T.R1im (lsh T.R1im)) l s
    rw [er2_eq h D l s]
    simp only [ChainC.zadd]
    linarith [q1, q2]
  · intro l s
    have q1 : fdat h (fun L t => ucv h I.n0 I.nw T.P0re T.Wim L t + ucv h I.n0 I.nw T.P0im T.Wre L t) l s =
        ChainC.fpd h I.n0 I.nw T.P0re T.Wim l s + ChainC.fpd h I.n0 I.nw T.P0im T.Wre l s :=
      fdat_add' h (ucv h I.n0 I.nw T.P0re T.Wim) (ucv h I.n0 I.nw T.P0im T.Wre) l s
    have q2 : fdat h (fun L t => ucv h I.nr (1 + I.nr) T.R1re (lsh T.R1im) L t +
        ucv h I.nr (1 + I.nr) T.R1im (lsh T.R1re) L t) l s =
        ChainC.fpd h I.nr (1 + I.nr) T.R1re (lsh T.R1im) l s +
          ChainC.fpd h I.nr (1 + I.nr) T.R1im (lsh T.R1re) l s :=
      fdat_add' h (ucv h I.nr (1 + I.nr) T.R1re (lsh T.R1im)) (ucv h I.nr (1 + I.nr) T.R1im (lsh T.R1re)) l s
    rw [ei2_eq h D l s]
    simp only [ChainC.zadd]
    linarith [q1, q2]
  · intro l s
    rw [g2_cast h J, D.n0, D.nw, D.nr]
theorem gsq_re (h n : ℕ) (a b : ℕ → ℕ → ℤ) :
    ucv h n n (ChainC.zadd a b) (ChainC.zsub a b) = fun L t => ucv h n n a a L t - ucv h n n b b L t := by
  rw [ucv_add_l, ucv_sub_r, ucv_sub_r, ucv_comm h n a b]
  funext L t
  simp only [ChainC.zadd, ChainC.zsub]
  ring
theorem gsq_im (h n : ℕ) (a b : ℕ → ℕ → ℤ) :
    ucv h n n a (ChainC.zdbl b) = fun L t => ucv h n n a b L t + ucv h n n b a L t := by
  rw [ucv_dbl_r, ucv_comm h n b a]
  funext L t
  simp only [ChainC.zdbl]
  ring
theorem gsq_dom2 {h n : ℕ} {Xr Xi : ℕ → ℕ → ℤ} {A : ℕ → ℕ → ℕ} (hX : Dom2 Xr Xi (castA A)) :
    Dom2 (ChainC.fpd h n n (ChainC.zadd Xr Xi) (ChainC.zsub Xr Xi)) (ChainC.fpd h n n Xr (ChainC.zdbl Xi))
      (castA (fdat h (ucv h n n A A))) := by
  have U := fdat_dom2 (h := h) (ucv_gauss (h := h) (La := n) (Lb := n) hX hX)
  refine dom2_congr U ?_ ?_ ?_
  · intro l s
    show fdat h (ucv h n n (ChainC.zadd Xr Xi) (ChainC.zsub Xr Xi)) l s = _
    rw [gsq_re h n Xr Xi]
  · intro l s
    show fdat h (ucv h n n Xr (ChainC.zdbl Xi)) l s = _
    rw [gsq_im h n Xr Xi]
  · intro l s
    rw [castA_fdat, castA_ucv]
theorem gsq_gar_dom2 {h n : ℕ} {Xr Xi : ℕ → ℕ → ℤ} {A : ℕ → ℕ → ℕ} (hX : Dom2 Xr Xi (castA A)) :
    Dom2 (ChainC.fpg h n n (ChainC.zadd Xr Xi) (ChainC.zsub Xr Xi)) (ChainC.fpg h n n Xr (ChainC.zdbl Xi))
      (castA (fgar h (ucv h n n A A))) := by
  have U := fgar_dom2 (h := h) (ucv_gauss (h := h) (La := n) (Lb := n) hX hX)
  refine dom2_congr U ?_ ?_ ?_
  · intro l s
    show fgar h (ucv h n n (ChainC.zadd Xr Xi) (ChainC.zsub Xr Xi)) l s = _
    rw [gsq_re h n Xr Xi]
  · intro l s
    show fgar h (ucv h n n Xr (ChainC.zdbl Xi)) l s = _
    rw [gsq_im h n Xr Xi]
  · intro l s
    rw [castA_fgar, castA_ucv]
theorem kara_dom2 {h La Lb : ℕ} {s1 s2 s3 : Bool} {Xr Xi y0 y1 y2 Yr Yi : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ}
    (hX : Dom2 Xr Xi (castA A)) (hY : Dom2 Yr Yi (castA B))
    (e0 : zsv s1 y0 = Yr) (e1 : zsv s2 y1 = Yi) (e2 : zsv s3 y2 = ChainC.zadd Yr Yi) :
    Dom2 (ChainC.kRe h La Lb s1 s2 Xr Xi y0 y1) (ChainC.kIm h La Lb s1 s2 s3 Xr Xi (ChainC.zadd Xr Xi) y0 y1 y2)
      (castA (fdat h (ucv h La Lb A B))) := by
  have U := fdat_dom2 (h := h) (ucv_gauss (h := h) (La := La) (Lb := Lb) hX hY)
  refine dom2_congr U ?_ ?_ ?_
  · intro l s
    have q : fdat h (fun L t => ucv h La Lb Xr Yr L t - ucv h La Lb Xi Yi L t) l s =
        ChainC.fpd h La Lb Xr Yr l s - ChainC.fpd h La Lb Xi Yi l s :=
      fdat_sub' h (ucv h La Lb Xr Yr) (ucv h La Lb Xi Yi) l s
    show ChainC.sgv s1 (ChainC.fpd h La Lb Xr y0 l s) - ChainC.sgv s2 (ChainC.fpd h La Lb Xi y1 l s) = _
    rw [fpd_sv_r, fpd_sv_r, e0, e1]
    linarith [q]
  · intro l s
    have q : fdat h (fun L t => ucv h La Lb Xr Yi L t + ucv h La Lb Xi Yr L t) l s =
        ChainC.fpd h La Lb Xr Yi l s + ChainC.fpd h La Lb Xi Yr l s :=
      fdat_add' h (ucv h La Lb Xr Yi) (ucv h La Lb Xi Yr) l s
    have k := kara_pt h La Lb Xr Xi Yr Yi l s
    show ChainC.sgv s3 (ChainC.fpd h La Lb (ChainC.zadd Xr Xi) y2 l s) -
        ChainC.sgv s1 (ChainC.fpd h La Lb Xr y0 l s) - ChainC.sgv s2 (ChainC.fpd h La Lb Xi y1 l s) = _
    rw [fpd_sv_r, fpd_sv_r, fpd_sv_r, e2, e0, e1]
    linarith [q, k]
  · intro l s
    rw [castA_fdat, castA_ucv]
theorem lev3_dom2 (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (m : ChainG.Len)
    (D : DomC g I T J) :
    Dom2 (ChainC.cre3 h g I m) (ChainC.cim3 h g I m) (castA (ChainG.g3 h J m)) := by
  have K := kara_dom2 (h := h) (La := m.m2) (Lb := I.nm) (lev2_dom2 h D) D.dm D.amr D.ami D.ams
  have e : castA (ChainG.g3 h J m) = castA (fdat h (ucv h m.m2 I.nm (ChainG.g2 h J) J.am)) := by
    show castA (fdat h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am)) = _
    rw [D.nm]
  rw [e]
  exact K
theorem lev4_dom2 (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (m : ChainG.Len)
    (D : DomC g I T J) :
    Dom2 (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (castA (ChainG.g4 h J m)) :=
  gsq_dom2 (h := h) (n := m.m4) (lev2_dom2 h D)
theorem lev5_dom2 (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (m : ChainG.Len)
    (D : DomC g I T J) :
    Dom2 (ChainC.cre5 h g I m) (ChainC.cim5 h g I m) (castA (ChainG.g5 h J m)) := by
  have dA : Dom2 (lsh T.Are) (lsh T.Aim) (castA (lsh J.av)) := by
    rw [castA_lsh]
    exact lsh_dom2 D.da
  have a0 : zsv g.AcTr (lsh I.avr) = lsh T.Are := by rw [← lsh_sv, D.avr]
  have a1 : zsv g.AcTi (lsh I.avi) = lsh T.Aim := by rw [← lsh_sv, D.avi]
  have a2 : zsv g.AcTs (lsh I.avs) = ChainC.zadd (lsh T.Are) (lsh T.Aim) := by rw [← lsh_sv, D.avs, lsh_add]
  have K := kara_dom2 (h := h) (La := m.m4) (Lb := 1 + I.na) (lev4_dom2 h m D) dA a0 a1 a2
  have e : castA (ChainG.g5 h J m) = castA (fdat h (ucv h m.m4 (1 + I.na) (ChainG.g4 h J m) (lsh J.av))) := by
    show castA (fdat h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av))) = _
    rw [D.na]
  rw [e]
  exact K
theorem sb_fold_u {h w b m La Lb : ℕ} (hbw : b + 2 ≤ w) {X Y : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ}
    (hu : Dom (ucv h La Lb X Y) (castA (ucv h La Lb A B)))
    (hB : ∀ l < m, ∀ s < h, fdat h (ucv h La Lb A B) l s < 2^b) :
    ChainR.SB h w m (ChainC.fpg h La Lb X Y) (ChainC.fpd h La Lb X Y) := by
  have d1 : Dom (fdat h (ucv h La Lb X Y)) (castA (fdat h (ucv h La Lb A B))) := by
    rw [castA_fdat]
    exact fdat_dom hu
  have d2 : Dom (fgar h (ucv h La Lb X Y)) (castA (fgar h (ucv h La Lb A B))) := by
    rw [castA_fgar]
    exact fgar_dom hu
  exact sb_of_dom d2 d1 (garb_bound (U := ucv h La Lb A B) hbw hB) (data_bound hbw hB)
theorem sb_fold {h w b m La Lb : ℕ} (hbw : b + 2 ≤ w) {X Y : ℕ → ℕ → ℤ} {A B : ℕ → ℕ → ℕ}
    (dX : Dom X (castA A)) (dY : Dom Y (castA B))
    (hB : ∀ l < m, ∀ s < h, fdat h (ucv h La Lb A B) l s < 2^b) :
    ChainR.SB h w m (ChainC.fpg h La Lb X Y) (ChainC.fpd h La Lb X Y) := by
  have hu : Dom (ucv h La Lb X Y) (castA (ucv h La Lb A B)) := by
    rw [castA_ucv]
    exact ucv_dom dX dY
  exact sb_fold_u hbw hu hB
theorem ks_of_dom {h w b m La Lb : ℕ} (hbw : b + 2 ≤ w) {X0 X1 X2 Y0 Y1 Y2 : ℕ → ℕ → ℤ}
    {A B : ℕ → ℕ → ℕ} (d0 : Dom X0 (castA A)) (d1 : Dom X1 (castA A)) (d2 : Dom X2 (castA A))
    (e0 : Dom Y0 (castA B)) (e1 : Dom Y1 (castA B)) (e2 : Dom Y2 (castA B))
    (hB : ∀ l < m, ∀ s < h, fdat h (ucv h La Lb A B) l s < 2^b) :
    ChainC.KS h w m La Lb X0 X1 X2 Y0 Y1 Y2 :=
  ⟨sb_fold hbw d0 e0 hB, sb_fold hbw d1 e1 hB, sb_fold hbw d2 e2 hB⟩
theorem dr_of_dom {h w b m : ℕ} (hbw : b + 2 ≤ w) {E : ℕ → ℕ → ℤ} {G : ℕ → ℕ → ℕ} (hE : Dom E (castA G))
    (hG : ∀ l < m, ∀ s < h, G l s < 2^b) : ChainC.DR h w m E := by
  intro l hl s hs
  have q := abs_le.mp (hE l s)
  have r := data_bound hbw hG l hl s hs
  exact ⟨by linarith [q.1], by linarith [q.2]⟩
theorem b2_split {h b m2 : ℕ} {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn}
    (D : DomC g I T J) (B2 : ∀ l < m2, ∀ s < h, ChainG.g2 h J l s < 2^b) :
    (∀ l < m2, ∀ s < h, fdat h (ucv h I.n0 I.nw J.p0 J.wv) l s < 2^b) ∧
      (∀ l < m2, ∀ s < h, fdat h (ucv h I.nr (1 + I.nr) J.r1 (lsh J.r1)) l s < 2^b) := by
  rw [D.n0, D.nw, D.nr]
  constructor
  · intro l hl s hs
    have q := B2 l hl s hs
    have e : ChainG.g2 h J l s = fdat h (ucv h J.n0 J.nw J.p0 J.wv) l s +
        fdat h (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1)) l s := rfl
    omega
  · intro l hl s hs
    have q := B2 l hl s hs
    have e : ChainG.g2 h J l s = fdat h (ucv h J.n0 J.nw J.p0 J.wv) l s +
        fdat h (ucv h J.nr (1 + J.nr) J.r1 (lsh J.r1)) l s := rfl
    omega
theorem r1i_dom (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT} {J : ChainG.GIn} (D : DomC g I T J) :
    Dom (ucv h I.nr (1 + I.nr) I.r1r (lsh I.r1i)) (castA (ucv h I.nr (1 + I.nr) J.r1 (lsh J.r1))) := by
  have B := dom_of_dom2_im (ucv_gauss (h := h) (La := I.nr) (Lb := 1 + I.nr) D.dr (lsh_dom2 D.dr))
  have e : zsv g.R1r (zsv g.R1i2cT (ucv h I.nr (1 + I.nr) I.r1r (lsh I.r1i))) =
      fun L t => ucv h I.nr (1 + I.nr) T.R1re (lsh T.R1im) L t + ucv h I.nr (1 + I.nr) T.R1im (lsh T.R1re) L t := by
    rw [← ucv_sv_r, ← ucv_sv_l, ← lsh_sv, D.r1r, D.r1i, lsh_dbl, ucv_dbl_r, ucv_lsh_comm h I.nr T.R1re T.R1im]
    funext L t
    simp only [ChainC.zdbl]
    ring
  have B' : Dom (zsv g.R1r (zsv g.R1i2cT (ucv h I.nr (1 + I.nr) I.r1r (lsh I.r1i))))
      (ucv h I.nr (1 + I.nr) (castA J.r1) (lsh (castA J.r1))) := by
    rw [e]
    exact B
  have B2 := dom_unsv g.R1i2cT (dom_unsv g.R1r B')
  rw [castA_ucv, castA_lsh]
  exact B2
theorem sokc_of_dom {h w b : ℕ} (hbw : b + 2 ≤ w) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : CT}
    {J : ChainG.GIn} (m : ChainG.Len) (D : DomC g I T J)
    (B2 : ∀ l < m.m2, ∀ s < h, ChainG.g2 h J l s < 2^b) (B3 : ∀ l < m.m3, ∀ s < h, ChainG.g3 h J m l s < 2^b)
    (B4 : ∀ l < m.m4, ∀ s < h, ChainG.g4 h J m l s < 2^b) (B5 : ∀ l < m.m5, ∀ s < h, ChainG.g5 h J m l s < 2^b)
    (B6 : ∀ l < m.m6, ∀ s < h, ChainG.g6 h J m l s < 2^b) (B7 : ∀ l < m.m7, ∀ s < h, ChainG.g7 h J m l s < 2^b) :
    ChainC.SOKC h w g I m := by
  have L2 := lev2_dom2 h D
  have L3 := lev3_dom2 h m D
  have L4 := lev4_dom2 h m D
  have L4g : Dom2 (ChainC.fpg h m.m4 m.m4 (ChainC.zadd (ChainC.er2 h g I) (ChainC.ei2 h g I))
        (ChainC.zsub (ChainC.er2 h g I) (ChainC.ei2 h g I)))
      (ChainC.fpg h m.m4 m.m4 (ChainC.er2 h g I) (ChainC.zdbl (ChainC.ei2 h g I)))
      (castA (fgar h (ChainG.u4 h J m))) :=
    gsq_gar_dom2 (h := h) (n := m.m4) L2
  have L5 := lev5_dom2 h m D
  have L6 : Dom2 (ChainC.cre6 h g I m) (ChainC.cim6 h g I m) (castA (ChainG.g6 h J m)) :=
    kara_dom2 (h := h) (La := m.m6) (Lb := m.m6) L4 L2 (zsv_true _) (zsv_true _) (zsv_true _)
  have L7 : Dom2 (ChainC.cre7 h g I m) (ChainC.cim7 h g I m) (castA (ChainG.g7 h J m)) :=
    kara_dom2 (h := h) (La := m.m7) (Lb := m.m7) L5 L2 (zsv_true _) (zsv_true _) (zsv_true _)
  have hB := b2_split D B2
  have hB3 : ∀ l < m.m3, ∀ s < h, fdat h (ucv h m.m2 I.nm (ChainG.g2 h J) J.am) l s < 2^b := by
    rw [D.nm]
    exact B3
  have hB4 : ∀ l < m.m4, ∀ s < h, fdat h (ChainG.u4 h J m) l s < 2^b := B4
  have hB5 : ∀ l < m.m5, ∀ s < h, fdat h (ucv h m.m4 (1 + I.na) (ChainG.g4 h J m) (lsh J.av)) l s < 2^b := by
    rw [D.na]
    exact B5
  have hB6 : ∀ l < m.m6, ∀ s < h, fdat h (ucv h m.m6 m.m6 (ChainG.g4 h J m) (ChainG.g2 h J)) l s < 2^b := B6
  have hB7 : ∀ l < m.m7, ∀ s < h, fdat h (ucv h m.m7 m.m7 (ChainG.g5 h J m) (ChainG.g2 h J)) l s < 2^b := B7
  exact
    { a1 := sb_fold hbw (dom_raw D.p0r (dom_of_dom2_re D.dp)) (dom_raw D.wvr (dom_of_dom2_re D.dw)) hB.1
      a2 := sb_fold hbw (dom_raw D.p0i (dom_of_dom2_im D.dp)) (dom_raw D.wvi (dom_of_dom2_im D.dw)) hB.1
      a3 := sb_fold hbw (dom_raw D.p0s (dom_of_dom2_add D.dp)) (dom_raw D.wvs (dom_of_dom2_add D.dw)) hB.1
      b1 := sb_fold hbw (dom_raw D.r1s (dom_of_dom2_add D.dr)) (lshA_dom (dom_raw D.r1d (dom_of_dom2_sub D.dr)))
        hB.2
      b2 := sb_fold_u hbw (r1i_dom h D) hB.2
      e2r := fun l hl s hs => (dr_of_dom hbw (dom_of_dom2_re L2) B2 l hl s hs).1
      e2i := fun l hl s hs => (dr_of_dom hbw (dom_of_dom2_im L2) B2 l hl s hs).1
      k3 := ks_of_dom hbw (dom_of_dom2_re L2) (dom_of_dom2_im L2) (dom_of_dom2_add L2)
        (dom_raw D.amr (dom_of_dom2_re D.dm)) (dom_raw D.ami (dom_of_dom2_im D.dm))
        (dom_raw D.ams (dom_of_dom2_add D.dm)) hB3
      d3r := dr_of_dom hbw (dom_of_dom2_re L3) B3
      d3i := dr_of_dom hbw (dom_of_dom2_im L3) B3
      s4r := sb_of_dom (dom_of_dom2_re L4g) (dom_of_dom2_re L4) (garb_bound hbw hB4) (data_bound hbw B4)
      s4i := sb_of_dom (dom_of_dom2_im L4g) (dom_of_dom2_im L4) (garb_bound hbw hB4) (data_bound hbw B4)
      k5 := ks_of_dom hbw (dom_of_dom2_re L4) (dom_of_dom2_im L4) (dom_of_dom2_add L4)
        (lshA_dom (dom_raw D.avr (dom_of_dom2_re D.da))) (lshA_dom (dom_raw D.avi (dom_of_dom2_im D.da)))
        (lshA_dom (dom_raw D.avs (dom_of_dom2_add D.da))) hB5
      d5r := dr_of_dom hbw (dom_of_dom2_re L5) B5
      d5i := dr_of_dom hbw (dom_of_dom2_im L5) B5
      k6 := ks_of_dom hbw (dom_of_dom2_re L4) (dom_of_dom2_im L4) (dom_of_dom2_add L4)
        (dom_of_dom2_re L2) (dom_of_dom2_im L2) (dom_of_dom2_add L2) hB6
      d6r := dr_of_dom hbw (dom_of_dom2_re L6) B6
      d6i := dr_of_dom hbw (dom_of_dom2_im L6) B6
      k7 := ks_of_dom hbw (dom_of_dom2_re L5) (dom_of_dom2_im L5) (dom_of_dom2_add L5)
        (dom_of_dom2_re L2) (dom_of_dom2_im L2) (dom_of_dom2_add L2) hB7
      d7r := dr_of_dom hbw (dom_of_dom2_re L7) B7
      d7i := dr_of_dom hbw (dom_of_dom2_im L7) B7 }
end CutSound.SokC
end
end
section
noncomputable section
namespace CutSound.ChainLinkG
open Finset CutSound.Signed CutSound.Layout PairTree LinkG SokG
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
structure Tree (P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ) : Prop where
  t2 : ∀ x i, F2 x i = cconv P0 W x i + cconv R1 (lshift R1) x i
  t3 : ∀ x i, F3 x i = cconv F2 Am x i
  t4 : ∀ x i, F4 x i = cconv F2 F2 x i
  t5 : ∀ x i, F5 x i = cconv F4 A x i
  t6 : ∀ x i, F6 x i = cconv F4 F2 x i
  t7 : ∀ x i, F7 x i = cconv F5 F2 x i
def P0c (κ : ℕ → G) (R B : ℕ) : G → ℕ → ℕ := Pa κ R B 0
def Wc (κ : ℕ → G) (R B : ℕ) : G → ℕ → ℕ :=
  fun y j => Pa κ R B 0 y j + 2 * Pa κ R B 1 y j + 2 * lshift (Pa κ R B 2) y j
def R1c (κ : ℕ → G) (R B : ℕ) : G → ℕ → ℕ := fun y j => Pa κ R B 1 y j + Pa κ R B 2 y j
def Ac (κ : ℕ → G) (R M B : ℕ) : G → ℕ → ℕ := arr (tupPoly κ (Refined.idx (B := B) R M 1))
def Amc (κ : ℕ → G) (R M B : ℕ) : G → ℕ → ℕ := arr (tupPoly κ (Refined.mixT (B := B) R M))
def Fk (κ : ℕ → G) (R M B k : ℕ) : G → ℕ → ℕ := arr (tupPoly κ (Refined.idx (B := B) R M k))
theorem treeQ (κ : ℕ → G) (hκ : MulAt κ) (R M B : ℕ) :
    Tree (P0c κ R B) (Wc κ R B) (R1c κ R B) (Ac κ R M B) (Amc κ R M B)
      (Fk κ R M B 2) (Fk κ R M B 3) (Fk κ R M B 4) (Fk κ R M B 5) (Fk κ R M B 6) (Fk κ R M B 7) := by
  refine ⟨fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x i => ?_⟩
  · show arr (tupPoly κ (Refined.pairT (B := B) R)) x i = _
    exact pair_arr κ hκ R B x i
  · show arr (tupPoly κ (Refined.idx (B := B) R M 3)) x i = _
    rw [tree3 κ hκ R M B, arr_mul]
    rfl
  · show arr (tupPoly κ (Refined.idx (B := B) R M 4)) x i = _
    rw [tree4 κ hκ R M B, arr_mul]
    rfl
  · show arr (tupPoly κ (Refined.idx (B := B) R M 5)) x i = _
    rw [tree5 κ hκ R M B, arr_mul]
    rfl
  · show arr (tupPoly κ (Refined.idx (B := B) R M 6)) x i = _
    rw [tree6 κ hκ R M B, arr_mul]
    rfl
  · show arr (tupPoly κ (Refined.idx (B := B) R M 7)) x i = _
    rw [tree7 κ hκ R M B, arr_mul]
    rfl
structure OWin (a0 : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (n0 nw nr na nm : ℕ) : Prop where
  l0 : Low P0 a0
  lw : Low W a0
  lr : Low R1 a0
  la : Low A a0
  lm : Low Am a0
  h0 : High P0 a0 n0
  hw : High W a0 nw
  hr : High R1 a0 nr
  ha : High A a0 na
  hm : High Am a0 nm
structure ORep (S : Slot G h) (c : G → ℤ) (a0 : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (I : ChainR.SIn) : Prop where
  p0 : ∀ l < I.n0, ∀ s < h, I.p0 l s = prjc S c P0 (a0 + l) s
  wv : ∀ l < I.nw, ∀ s < h, I.wv l s = prjc S c W (a0 + l) s
  r1 : ∀ l < I.nr, ∀ s < h, I.r1 l s = prjc S c R1 (a0 + l) s
  av : ∀ l < I.na, ∀ s < h, I.av l s = prjc S c A (a0 + l) s
  am : ∀ l < I.nm, ∀ s < h, I.am l s = prjc S c Am (a0 + l) s
structure LevRep (S : Slot G h) (c : G → ℤ) (a0 : ℕ) (m : ChainG.Len) (F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ)
    (X2 X3 X4 X5 X6 X7 : ℕ → ℕ → ℤ) : Prop where
  l2 : ∀ l < m.m2, ∀ s < h, X2 l s = prjc S c F2 (2 * a0 - 1 + l) s
  l3 : ∀ l < m.m3, ∀ s < h, X3 l s = prjc S c F3 (3 * a0 - 2 + l) s
  l4 : ∀ l < m.m4, ∀ s < h, X4 l s = prjc S c F4 (4 * a0 - 3 + l) s
  l5 : ∀ l < m.m5, ∀ s < h, X5 l s = prjc S c F5 (5 * a0 - 5 + l) s
  l6 : ∀ l < m.m6, ∀ s < h, X6 l s = prjc S c F6 (6 * a0 - 5 + l) s
  l7 : ∀ l < m.m7, ∀ s < h, X7 l s = prjc S c F7 (7 * a0 - 7 + l) s
theorem low_mono {F : G → ℕ → ℕ} {b b' : ℕ} (h : Low F b) (hb : b' ≤ b) : Low F b' :=
  fun j hj x => h j (by omega) x
theorem tree_lows {a0 : ℕ} {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ}
    (T : Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7) {n0 nw nr na nm : ℕ} (Wn : OWin a0 P0 W R1 A Am n0 nw nr na nm) :
    Low F2 (a0 + a0) ∧ Low F4 (a0 + a0 + (a0 + a0)) ∧ Low F5 (a0 + a0 + (a0 + a0) + a0) := by
  have lF2 : Low F2 (a0 + a0) := by
    intro j hj x
    rw [T.t2, cconv_low Wn.l0 Wn.lw j hj x, cconv_low Wn.lr (low_mono (lshift_low Wn.lr) (by omega)) j hj x, add_zero]
  have lF4 : Low F4 (a0 + a0 + (a0 + a0)) := by
    intro j hj x
    rw [T.t4]
    exact cconv_low lF2 lF2 j hj x
  have lF5 : Low F5 (a0 + a0 + (a0 + a0) + a0) := by
    intro j hj x
    rw [T.t5]
    exact cconv_low lF4 Wn.la j hj x
  exact ⟨lF2, lF4, lF5⟩
theorem rep_lsh_base {c : G → ℤ} {F : G → ℕ → ℕ} {bs n : ℕ} {a : ℕ → ℕ → ℤ} (hb : 1 ≤ bs)
    (lF : Low F bs) (ra : ∀ l < n, ∀ s < h, a l s = prjc S c F (bs + l) s) :
    ∀ l < 1 + n, ∀ s < h, lsh a l s = prjc S c F (bs - 1 + l) s := by
  intro l hl s hs
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    have e1 : lsh a 0 s = 0 := by simp [lsh]
    rw [e1, prjc_zero_of (fun x => lF (bs - 1 + 0) (by omega) x) s]
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [GaussG.lsh_succ, show bs - 1 + (k + 1) = bs + k by omega]
    exact ra k (by omega) s hs
theorem rep_fold {c : G → ℤ} (hc : ∀ y z, c (y * z) = c y * c z) {F H K : G → ℕ → ℕ} {bF bH B : ℕ}
    (hK : ∀ x i, K x i = cconv F H x i) (hB : B + 1 = bF + bH) (lF : Low F bF) (lH : Low H bH)
    {a b : ℕ → ℕ → ℤ} {La Lb m : ℕ}
    (ra : ∀ l < La, ∀ s < h, a l s = prjc S c F (bF + l) s)
    (rb : ∀ l < Lb, ∀ s < h, b l s = prjc S c H (bH + l) s) (hmA : m ≤ La + 1)
    (tH : ∀ l, Lb ≤ l → l + 2 ≤ m → ∀ x, H x (bH + l) = 0) :
    ∀ l < m, ∀ s < h, fdat h (ucv h La Lb a b) l s = prjc S c K (B + l) s := by
  have lK : Low K (B + 1) := by
    intro j hj x
    rw [hK]
    exact cconv_low lF lH j (by omega) x
  have hK' : K = cconv F H := funext fun x => funext fun i => hK x i
  refine rep_succ lK (fun s _ => fdat_zero h _ s) ?_
  intro L hL s hs
  have e := real_link (L := L) hc lF lH ra rb (fun l h1 h2 => absurd h1 (by omega))
    (fun l h1 h2 x => tH l h1 (by omega) x) hs
  rw [e, show B + 1 + L = bF + bH + L by omega, hK']
theorem chainR_rep {c : G → ℤ} (hc : ∀ y z, c (y * z) = c y * c z) {a0 : ℕ} (ha0 : 1 ≤ a0)
    {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ} (T : Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7)
    {I : ChainR.SIn} (Wn : OWin a0 P0 W R1 A Am I.n0 I.nw I.nr I.na I.nm) (O : ORep S c a0 P0 W R1 A Am I)
    (m : ChainG.Len) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) :
    LevRep S c a0 m F2 F3 F4 F5 F6 F7 (ChainR.r2 h false I) (ChainR.r3 h false I m) (ChainR.r4 h false I m)
      (ChainR.r5 h false I m) (ChainR.r6 h false I m) (ChainR.r7 h false I m) := by
  obtain ⟨lF2, lF4, lF5⟩ := tree_lows T Wn
  have r2 : ∀ l < m.m2, ∀ s < h, ChainR.r2 h false I l s = prjc S c F2 (2 * a0 - 1 + l) s := by
    refine rep_succ (X := ChainR.r2 h false I) (low_mono lF2 (by omega)) ?_ ?_
    · intro s _
      show fdat h (ChainR.ua h I) 0 s + fdat h (ChainR.ub h I) 0 s = 0
      rw [fdat_zero, fdat_zero, add_zero]
    · intro L _ s hs
      have e := lev2_real hc T.t2 Wn.l0 Wn.lw Wn.lr Wn.h0 Wn.hw Wn.hr O.p0 O.wv O.r1 L hs
      show fdat h (ucv h I.n0 I.nw I.p0 I.wv) (L + 1) s +
        fdat h (ucv h I.nr (1 + I.nr) I.r1 (lsh I.r1)) (L + 1) s = _
      rw [e, show 2 * a0 - 1 + 1 + L = a0 + a0 + L by omega]
  have r3 : ∀ l < m.m3, ∀ s < h, ChainR.r3 h false I m l s = prjc S c F3 (3 * a0 - 2 + l) s :=
    rep_fold (F := F2) (H := Am) (bF := 2 * a0 - 1) (bH := a0) (La := m.m2) (Lb := I.nm) hc T.t3
      (by omega) (low_mono lF2 (by omega)) Wn.lm r2 O.am (by omega) (fun l h1 _ x => Wn.hm l h1 x)
  have r4 : ∀ l < m.m4, ∀ s < h, ChainR.r4 h false I m l s = prjc S c F4 (4 * a0 - 3 + l) s :=
    rep_fold (F := F2) (H := F2) (bF := 2 * a0 - 1) (bH := 2 * a0 - 1) (La := m.m4) (Lb := m.m4) hc T.t4
      (by omega) (low_mono lF2 (by omega)) (low_mono lF2 (by omega))
      (fun l hl s hs => r2 l (by omega) s hs) (fun l hl s hs => r2 l (by omega) s hs) (by omega)
      (fun l h1 h2 => absurd h2 (by omega))
  have r5 : ∀ l < m.m5, ∀ s < h, ChainR.r5 h false I m l s = prjc S c F5 (5 * a0 - 5 + l) s :=
    rep_fold (F := F4) (H := A) (bF := 4 * a0 - 3) (bH := a0 - 1) (La := m.m4) (Lb := 1 + I.na) hc T.t5
      (by omega) (low_mono lF4 (by omega)) (low_mono Wn.la (by omega)) r4 (rep_lsh_base ha0 Wn.la O.av)
      (by omega) (fun l h1 _ x => by
        rw [show a0 - 1 + l = a0 + (l - 1) by omega]
        exact Wn.ha (l - 1) (by omega) x)
  have r6 : ∀ l < m.m6, ∀ s < h, ChainR.r6 h false I m l s = prjc S c F6 (6 * a0 - 5 + l) s :=
    rep_fold (F := F4) (H := F2) (bF := 4 * a0 - 3) (bH := 2 * a0 - 1) (La := m.m6) (Lb := m.m6) hc T.t6
      (by omega) (low_mono lF4 (by omega)) (low_mono lF2 (by omega))
      (fun l hl s hs => r4 l (by omega) s hs) (fun l hl s hs => r2 l (by omega) s hs) (by omega)
      (fun l h1 h2 => absurd h2 (by omega))
  have r7 : ∀ l < m.m7, ∀ s < h, ChainR.r7 h false I m l s = prjc S c F7 (7 * a0 - 7 + l) s :=
    rep_fold (F := F5) (H := F2) (bF := 5 * a0 - 5) (bH := 2 * a0 - 1) (La := m.m7) (Lb := m.m7) hc T.t7
      (by omega) (low_mono lF5 (by omega)) (low_mono lF2 (by omega))
      (fun l hl s hs => r5 l (by omega) s hs) (fun l hl s hs => r2 l (by omega) s hs) (by omega)
      (fun l h1 h2 => absurd h2 (by omega))
  exact ⟨r2, r3, r4, r5, r6, r7⟩
def toS (J : ChainG.GIn) : ChainR.SIn :=
  ⟨J.n0, J.nw, J.nr, J.na, J.nm, castA J.p0, castA J.wv, castA J.r1, castA J.av, castA J.am⟩
theorem g2_eq (h : ℕ) (J : ChainG.GIn) : castA (ChainG.g2 h J) = ChainR.r2 h false (toS J) := by
  rw [SokC.g2_cast h J]
  rfl
theorem g3_eq (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    castA (ChainG.g3 h J m) = ChainR.r3 h false (toS J) m := by
  show castA (fdat h (ucv h m.m2 J.nm (ChainG.g2 h J) J.am)) = _
  rw [castA_fdat, castA_ucv, g2_eq]
  rfl
theorem g4_eq (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    castA (ChainG.g4 h J m) = ChainR.r4 h false (toS J) m := by
  show castA (fdat h (ucv h m.m4 m.m4 (ChainG.g2 h J) (ChainG.g2 h J))) = _
  rw [castA_fdat, castA_ucv, g2_eq]
  rfl
theorem g5_eq (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    castA (ChainG.g5 h J m) = ChainR.r5 h false (toS J) m := by
  show castA (fdat h (ucv h m.m4 (1 + J.na) (ChainG.g4 h J m) (lsh J.av))) = _
  rw [castA_fdat, castA_ucv, castA_lsh, g4_eq]
  rfl
theorem g6_eq (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    castA (ChainG.g6 h J m) = ChainR.r6 h false (toS J) m := by
  show castA (fdat h (ucv h m.m6 m.m6 (ChainG.g4 h J m) (ChainG.g2 h J))) = _
  rw [castA_fdat, castA_ucv, g4_eq, g2_eq]
  rfl
theorem g7_eq (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    castA (ChainG.g7 h J m) = ChainR.r7 h false (toS J) m := by
  show castA (fdat h (ucv h m.m7 m.m7 (ChainG.g5 h J m) (ChainG.g2 h J))) = _
  rw [castA_fdat, castA_ucv, g5_eq, g2_eq]
  rfl
theorem chainG_rep {c : G → ℤ} (hc : ∀ y z, c (y * z) = c y * c z) {a0 : ℕ} (ha0 : 1 ≤ a0)
    {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ} (T : Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7) {J : ChainG.GIn}
    (Wn : OWin a0 P0 W R1 A Am J.n0 J.nw J.nr J.na J.nm) (O : ORep S c a0 P0 W R1 A Am (toS J))
    (m : ChainG.Len) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) :
    LevRep S c a0 m F2 F3 F4 F5 F6 F7 (castA (ChainG.g2 h J)) (castA (ChainG.g3 h J m))
      (castA (ChainG.g4 h J m)) (castA (ChainG.g5 h J m)) (castA (ChainG.g6 h J m))
      (castA (ChainG.g7 h J m)) := by
  rw [g2_eq, g3_eq, g4_eq, g5_eq, g6_eq, g7_eq]
  exact chainR_rep hc ha0 T Wn O m o3 o4 o5 o6 o75
end CutSound.ChainLinkG
end
end
section
noncomputable section
namespace CutSound.ChainLinkCG
open Finset CutSound.Signed CutSound.Layout PairTree LinkG SokG ChainLinkG
def rmul (h La Lb : ℕ) (a1 a2 a3 : ℤ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) : ℤ :=
  a1 * fdat h (ucv h La Lb ar br) l s + a2 * (fdat h (ucv h La Lb ar bi) l s + fdat h (ucv h La Lb ai br) l s) +
    a3 * fdat h (ucv h La Lb ai bi) l s
structure PLev where
  r2 : ℕ → ℕ → ℤ
  r3 : ℕ → ℕ → ℤ
  r4 : ℕ → ℕ → ℤ
  r5 : ℕ → ℕ → ℤ
  r6 : ℕ → ℕ → ℤ
  r7 : ℕ → ℕ → ℤ
  i2 : ℕ → ℕ → ℤ
  i3 : ℕ → ℕ → ℤ
  i4 : ℕ → ℕ → ℤ
  i5 : ℕ → ℕ → ℤ
  i6 : ℕ → ℕ → ℤ
  i7 : ℕ → ℕ → ℤ
structure AChain (h : ℕ) (p q : ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) (X : PLev) : Prop where
  r2 : ∀ l s, X.r2 l s = rmul h n0 nw 1 0 p T.P0re T.P0im T.Wre T.Wim l s +
    rmul h nr (1 + nr) 1 0 p T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  i2 : ∀ l s, X.i2 l s = rmul h n0 nw 0 1 q T.P0re T.P0im T.Wre T.Wim l s +
    rmul h nr (1 + nr) 0 1 q T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  r3 : ∀ l s, X.r3 l s = rmul h m.m2 nm 1 0 p X.r2 X.i2 T.Amre T.Amim l s
  i3 : ∀ l s, X.i3 l s = rmul h m.m2 nm 0 1 q X.r2 X.i2 T.Amre T.Amim l s
  r4 : ∀ l s, X.r4 l s = rmul h m.m4 m.m4 1 0 p X.r2 X.i2 X.r2 X.i2 l s
  i4 : ∀ l s, X.i4 l s = rmul h m.m4 m.m4 0 1 q X.r2 X.i2 X.r2 X.i2 l s
  r5 : ∀ l s, X.r5 l s = rmul h m.m4 (1 + na) 1 0 p X.r4 X.i4 (lsh T.Are) (lsh T.Aim) l s
  i5 : ∀ l s, X.i5 l s = rmul h m.m4 (1 + na) 0 1 q X.r4 X.i4 (lsh T.Are) (lsh T.Aim) l s
  r6 : ∀ l s, X.r6 l s = rmul h m.m6 m.m6 1 0 p X.r4 X.i4 X.r2 X.i2 l s
  i6 : ∀ l s, X.i6 l s = rmul h m.m6 m.m6 0 1 q X.r4 X.i4 X.r2 X.i2 l s
  r7 : ∀ l s, X.r7 l s = rmul h m.m7 m.m7 1 0 p X.r5 X.i5 X.r2 X.i2 l s
  i7 : ∀ l s, X.i7 l s = rmul h m.m7 m.m7 0 1 q X.r5 X.i5 X.r2 X.i2 l s
structure CSg (g : Pilot.ChainH.GSg) (I : ChainC.CIn) (T : SokC.CT) : Prop where
  p0r : GaussG.zsv g.P0r I.p0r = T.P0re
  p0i : GaussG.zsv g.P0i I.p0i = T.P0im
  p0s : GaussG.zsv g.P0s I.p0s = ChainC.zadd T.P0re T.P0im
  wvr : GaussG.zsv g.Wcr I.wvr = T.Wre
  wvi : GaussG.zsv g.Wci I.wvi = T.Wim
  wvs : GaussG.zsv g.Wcs I.wvs = ChainC.zadd T.Wre T.Wim
  r1s : GaussG.zsv g.R1s I.r1s = ChainC.zadd T.R1re T.R1im
  r1d : GaussG.zsv g.R1dcT I.r1d = ChainC.zsub T.R1re T.R1im
  r1r : GaussG.zsv g.R1r I.r1r = T.R1re
  r1i : GaussG.zsv g.R1i2cT I.r1i = ChainC.zdbl T.R1im
  avr : GaussG.zsv g.AcTr I.avr = T.Are
  avi : GaussG.zsv g.AcTi I.avi = T.Aim
  avs : GaussG.zsv g.AcTs I.avs = ChainC.zadd T.Are T.Aim
  amr : GaussG.zsv g.Amcr I.amr = T.Amre
  ami : GaussG.zsv g.Amci I.ami = T.Amim
  ams : GaussG.zsv g.Amcs I.ams = ChainC.zadd T.Amre T.Amim
theorem csg_of_domc {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} {J : ChainG.GIn}
    (D : SokC.DomC g I T J) : CSg g I T :=
  ⟨D.p0r, D.p0i, D.p0s, D.wvr, D.wvi, D.wvs, D.r1s, D.r1d, D.r1r, D.r1i, D.avr, D.avi, D.avs, D.amr, D.ami,
    D.ams⟩
theorem er2_eq' (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} (Sg : CSg g I T) (l s : ℕ) :
    ChainC.er2 h g I l s =
      ChainC.fpd h I.n0 I.nw T.P0re T.Wre l s - ChainC.fpd h I.n0 I.nw T.P0im T.Wim l s +
        (ChainC.fpd h I.nr (1 + I.nr) T.R1re (lsh T.R1re) l s -
          ChainC.fpd h I.nr (1 + I.nr) T.R1im (lsh T.R1im) l s) := by
  have k := SokC.r1_re h I.nr T.R1re T.R1im l s
  show ChainC.sgv (Pilot.ChainH.sx g.P0r g.Wcr) (ChainC.fpd h I.n0 I.nw I.p0r I.wvr l s) -
      ChainC.sgv (Pilot.ChainH.sx g.P0i g.Wci) (ChainC.fpd h I.n0 I.nw I.p0i I.wvi l s) +
      ChainC.sgv (Pilot.ChainH.sx g.R1s g.R1dcT) (ChainC.fpd h I.nr (1 + I.nr) I.r1s (lsh I.r1d) l s) = _
  rw [SokC.fpd_sv, SokC.fpd_sv, SokC.fpd_sv, Sg.p0r, Sg.wvr, Sg.p0i, Sg.wvi, Sg.r1s, ← SokC.lsh_sv, Sg.r1d]
  linarith [k]
theorem ei2_eq' (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} (Sg : CSg g I T) (l s : ℕ) :
    ChainC.ei2 h g I l s =
      ChainC.fpd h I.n0 I.nw T.P0re T.Wim l s + ChainC.fpd h I.n0 I.nw T.P0im T.Wre l s +
        (ChainC.fpd h I.nr (1 + I.nr) T.R1re (lsh T.R1im) l s +
          ChainC.fpd h I.nr (1 + I.nr) T.R1im (lsh T.R1re) l s) := by
  have k1 := SokC.kara_pt h I.n0 I.nw T.P0re T.P0im T.Wre T.Wim l s
  have k2 := SokC.r1_im h I.nr T.R1re T.R1im l s
  show ChainC.sgv (Pilot.ChainH.sx g.P0s g.Wcs) (ChainC.fpd h I.n0 I.nw I.p0s I.wvs l s) -
      ChainC.sgv (Pilot.ChainH.sx g.P0r g.Wcr) (ChainC.fpd h I.n0 I.nw I.p0r I.wvr l s) -
      ChainC.sgv (Pilot.ChainH.sx g.P0i g.Wci) (ChainC.fpd h I.n0 I.nw I.p0i I.wvi l s) +
      ChainC.sgv (Pilot.ChainH.sx g.R1r g.R1i2cT) (ChainC.fpd h I.nr (1 + I.nr) I.r1r (lsh I.r1i) l s) = _
  rw [SokC.fpd_sv, SokC.fpd_sv, SokC.fpd_sv, SokC.fpd_sv, Sg.p0s, Sg.wvs, Sg.p0r, Sg.wvr, Sg.p0i, Sg.wvi,
    Sg.r1r, ← SokC.lsh_sv, Sg.r1i]
  linarith [k1, k2]
theorem kRe_eq {h La Lb : ℕ} {s1 s2 : Bool} {Xr Xi y0 y1 Yr Yi : ℕ → ℕ → ℤ}
    (e0 : GaussG.zsv s1 y0 = Yr) (e1 : GaussG.zsv s2 y1 = Yi) (l s : ℕ) :
    ChainC.kRe h La Lb s1 s2 Xr Xi y0 y1 l s = ChainC.fpd h La Lb Xr Yr l s - ChainC.fpd h La Lb Xi Yi l s := by
  show ChainC.sgv s1 (ChainC.fpd h La Lb Xr y0 l s) - ChainC.sgv s2 (ChainC.fpd h La Lb Xi y1 l s) = _
  rw [SokC.fpd_sv_r, SokC.fpd_sv_r, e0, e1]
theorem kIm_eq {h La Lb : ℕ} {s1 s2 s3 : Bool} {Xr Xi y0 y1 y2 Yr Yi : ℕ → ℕ → ℤ}
    (e0 : GaussG.zsv s1 y0 = Yr) (e1 : GaussG.zsv s2 y1 = Yi) (e2 : GaussG.zsv s3 y2 = ChainC.zadd Yr Yi)
    (l s : ℕ) :
    ChainC.kIm h La Lb s1 s2 s3 Xr Xi (ChainC.zadd Xr Xi) y0 y1 y2 l s =
      ChainC.fpd h La Lb Xr Yi l s + ChainC.fpd h La Lb Xi Yr l s := by
  have k := SokC.kara_pt h La Lb Xr Xi Yr Yi l s
  show ChainC.sgv s3 (ChainC.fpd h La Lb (ChainC.zadd Xr Xi) y2 l s) -
      ChainC.sgv s1 (ChainC.fpd h La Lb Xr y0 l s) - ChainC.sgv s2 (ChainC.fpd h La Lb Xi y1 l s) = _
  rw [SokC.fpd_sv_r, SokC.fpd_sv_r, SokC.fpd_sv_r, e2, e0, e1]
  linarith [k]
theorem cre4_eq (h : ℕ) (g : Pilot.ChainH.GSg) (I : ChainC.CIn) (m : ChainG.Len) (l s : ℕ) :
    ChainC.cre4 h g I m l s =
      fdat h (ucv h m.m4 m.m4 (ChainC.er2 h g I) (ChainC.er2 h g I)) l s -
        fdat h (ucv h m.m4 m.m4 (ChainC.ei2 h g I) (ChainC.ei2 h g I)) l s := by
  show fdat h (ucv h m.m4 m.m4 (ChainC.zadd (ChainC.er2 h g I) (ChainC.ei2 h g I))
    (ChainC.zsub (ChainC.er2 h g I) (ChainC.ei2 h g I))) l s = _
  rw [SokC.gsq_re h m.m4]
  exact SokC.fdat_sub' h (ucv h m.m4 m.m4 (ChainC.er2 h g I) (ChainC.er2 h g I))
    (ucv h m.m4 m.m4 (ChainC.ei2 h g I) (ChainC.ei2 h g I)) l s
theorem cim4_eq (h : ℕ) (g : Pilot.ChainH.GSg) (I : ChainC.CIn) (m : ChainG.Len) (l s : ℕ) :
    ChainC.cim4 h g I m l s =
      fdat h (ucv h m.m4 m.m4 (ChainC.er2 h g I) (ChainC.ei2 h g I)) l s +
        fdat h (ucv h m.m4 m.m4 (ChainC.ei2 h g I) (ChainC.er2 h g I)) l s := by
  show fdat h (ucv h m.m4 m.m4 (ChainC.er2 h g I) (ChainC.zdbl (ChainC.ei2 h g I))) l s = _
  rw [SokC.gsq_im h m.m4]
  exact SokC.fdat_add' h (ucv h m.m4 m.m4 (ChainC.er2 h g I) (ChainC.ei2 h g I))
    (ucv h m.m4 m.m4 (ChainC.ei2 h g I) (ChainC.er2 h g I)) l s
def gLev (h : ℕ) (g : Pilot.ChainH.GSg) (I : ChainC.CIn) (m : ChainG.Len) : PLev :=
  ⟨ChainC.er2 h g I, ChainC.cre3 h g I m, ChainC.cre4 h g I m, ChainC.cre5 h g I m, ChainC.cre6 h g I m,
    ChainC.cre7 h g I m, ChainC.ei2 h g I, ChainC.cim3 h g I m, ChainC.cim4 h g I m, ChainC.cim5 h g I m,
    ChainC.cim6 h g I m, ChainC.cim7 h g I m⟩
theorem gauss_achain (h : ℕ) {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} (Sg : CSg g I T)
    (m : ChainG.Len) : AChain h (-1) 0 I.n0 I.nw I.nr I.na I.nm m T (gLev h g I m) := by
  have a0r : GaussG.zsv g.AcTr (lsh I.avr) = lsh T.Are := by rw [← SokC.lsh_sv, Sg.avr]
  have a0i : GaussG.zsv g.AcTi (lsh I.avi) = lsh T.Aim := by rw [← SokC.lsh_sv, Sg.avi]
  have a0s : GaussG.zsv g.AcTs (lsh I.avs) = ChainC.zadd (lsh T.Are) (lsh T.Aim) := by
    rw [← SokC.lsh_sv, Sg.avs, SokC.lsh_add]
  refine ⟨fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_,
    fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_, fun l s => ?_⟩
  · show ChainC.er2 h g I l s = _
    rw [er2_eq' h Sg l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.ei2 h g I l s = _
    rw [ei2_eq' h Sg l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kRe h m.m2 I.nm g.Amcr g.Amci (ChainC.er2 h g I) (ChainC.ei2 h g I) I.amr I.ami l s =
      rmul h m.m2 I.nm 1 0 (-1) (ChainC.er2 h g I) (ChainC.ei2 h g I) T.Amre T.Amim l s
    rw [kRe_eq Sg.amr Sg.ami l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kIm h m.m2 I.nm g.Amcr g.Amci g.Amcs (ChainC.er2 h g I) (ChainC.ei2 h g I)
      (ChainC.zadd (ChainC.er2 h g I) (ChainC.ei2 h g I)) I.amr I.ami I.ams l s =
      rmul h m.m2 I.nm 0 1 0 (ChainC.er2 h g I) (ChainC.ei2 h g I) T.Amre T.Amim l s
    rw [kIm_eq Sg.amr Sg.ami Sg.ams l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.cre4 h g I m l s =
      rmul h m.m4 m.m4 1 0 (-1) (ChainC.er2 h g I) (ChainC.ei2 h g I) (ChainC.er2 h g I) (ChainC.ei2 h g I) l s
    rw [cre4_eq h g I m l s]
    simp only [rmul]
    ring
  · show ChainC.cim4 h g I m l s =
      rmul h m.m4 m.m4 0 1 0 (ChainC.er2 h g I) (ChainC.ei2 h g I) (ChainC.er2 h g I) (ChainC.ei2 h g I) l s
    rw [cim4_eq h g I m l s]
    simp only [rmul]
    ring
  · show ChainC.kRe h m.m4 (1 + I.na) g.AcTr g.AcTi (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (lsh I.avr)
      (lsh I.avi) l s =
      rmul h m.m4 (1 + I.na) 1 0 (-1) (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (lsh T.Are) (lsh T.Aim) l s
    rw [kRe_eq a0r a0i l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kIm h m.m4 (1 + I.na) g.AcTr g.AcTi g.AcTs (ChainC.cre4 h g I m) (ChainC.cim4 h g I m)
      (ChainC.zadd (ChainC.cre4 h g I m) (ChainC.cim4 h g I m)) (lsh I.avr) (lsh I.avi) (lsh I.avs) l s =
      rmul h m.m4 (1 + I.na) 0 1 0 (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (lsh T.Are) (lsh T.Aim) l s
    rw [kIm_eq a0r a0i a0s l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kRe h m.m6 m.m6 true true (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (ChainC.er2 h g I)
      (ChainC.ei2 h g I) l s =
      rmul h m.m6 m.m6 1 0 (-1) (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (ChainC.er2 h g I)
        (ChainC.ei2 h g I) l s
    rw [kRe_eq (SokC.zsv_true _) (SokC.zsv_true _) l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kIm h m.m6 m.m6 true true true (ChainC.cre4 h g I m) (ChainC.cim4 h g I m)
      (ChainC.zadd (ChainC.cre4 h g I m) (ChainC.cim4 h g I m)) (ChainC.er2 h g I) (ChainC.ei2 h g I)
      (ChainC.zadd (ChainC.er2 h g I) (ChainC.ei2 h g I)) l s =
      rmul h m.m6 m.m6 0 1 0 (ChainC.cre4 h g I m) (ChainC.cim4 h g I m) (ChainC.er2 h g I)
        (ChainC.ei2 h g I) l s
    rw [kIm_eq (SokC.zsv_true _) (SokC.zsv_true _) (SokC.zsv_true _) l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kRe h m.m7 m.m7 true true (ChainC.cre5 h g I m) (ChainC.cim5 h g I m) (ChainC.er2 h g I)
      (ChainC.ei2 h g I) l s =
      rmul h m.m7 m.m7 1 0 (-1) (ChainC.cre5 h g I m) (ChainC.cim5 h g I m) (ChainC.er2 h g I)
        (ChainC.ei2 h g I) l s
    rw [kRe_eq (SokC.zsv_true _) (SokC.zsv_true _) l s]
    simp only [rmul, ChainC.fpd]
    ring
  · show ChainC.kIm h m.m7 m.m7 true true true (ChainC.cre5 h g I m) (ChainC.cim5 h g I m)
      (ChainC.zadd (ChainC.cre5 h g I m) (ChainC.cim5 h g I m)) (ChainC.er2 h g I) (ChainC.ei2 h g I)
      (ChainC.zadd (ChainC.er2 h g I) (ChainC.ei2 h g I)) l s =
      rmul h m.m7 m.m7 0 1 0 (ChainC.cre5 h g I m) (ChainC.cim5 h g I m) (ChainC.er2 h g I)
        (ChainC.ei2 h g I) l s
    rw [kIm_eq (SokC.zsv_true _) (SokC.zsv_true _) (SokC.zsv_true _) l s]
    simp only [rmul, ChainC.fpd]
    ring
section Link
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
abbrev Rule (a1 a2 a3 : ℤ) (cr ci c : G → ℤ) : Prop :=
  ∀ y z, c (y * z) = a1 * (cr y * cr z) + a2 * (cr y * ci z + ci y * cr z) + a3 * (ci y * ci z)
theorem prjc_rule {a1 a2 a3 : ℤ} {cr ci c : G → ℤ} (hc : Rule a1 a2 a3 cr ci c) (F H : G → ℕ → ℕ) (L b : ℕ)
    (hb : b < h) :
    prjc S c (cconv F H) L b = ∑ p ∈ antidiagonal L,
      (a1 * cyc h (fun d => prjc S cr F p.1 d) (fun d => prjc S cr H p.2 d) b +
        a2 * (cyc h (fun d => prjc S cr F p.1 d) (fun d => prjc S ci H p.2 d) b +
          cyc h (fun d => prjc S ci F p.1 d) (fun d => prjc S cr H p.2 d) b) +
        a3 * cyc h (fun d => prjc S ci F p.1 d) (fun d => prjc S ci H p.2 d) b) := by
  rw [prjc_cconv]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cyc_prjc, cyc_prjc, cyc_prjc, cyc_prjc]
  have e : ∀ y z : G, (if S.sl (y * z) = b then c (y * z) * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) =
      a1 * (if S.sl z = Nat.mod (b + h - S.sl y) h then cr y * cr z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
      a2 * ((if S.sl z = Nat.mod (b + h - S.sl y) h then cr y * ci z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
        (if S.sl z = Nat.mod (b + h - S.sl y) h then ci y * cr z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0)) +
      a3 * (if S.sl z = Nat.mod (b + h - S.sl y) h then ci y * ci z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) := by
    intro y z
    have q := slotH (S.lt y) (S.lt z) hb
    rw [S.hom, hc y z]
    by_cases h1 : Nat.mod (S.sl y + S.sl z) h = b
    · rw [if_pos h1, if_pos (q.mp h1), if_pos (q.mp h1), if_pos (q.mp h1), if_pos (q.mp h1)]
      ring
    · have h2 : ¬ S.sl z = Nat.mod (b + h - S.sl y) h := fun e => h1 (q.mpr e)
      rw [if_neg h1, if_neg h2, if_neg h2, if_neg h2, if_neg h2]
      ring
  simp only [e, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
theorem rule_link {a1 a2 a3 : ℤ} {cr ci c : G → ℤ} (hc : Rule a1 a2 a3 cr ci c) {F H : G → ℕ → ℕ}
    {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH) {ar ai br bi : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    rmul h La Lb a1 a2 a3 ar ai br bi (L + 1) s = prjc S c (cconv F H) (bF + bH + L) s := by
  unfold rmul
  rw [prod_link lF lH rar rbr tF tH hs, prod_link lF lH rar rbi tF tH hs, prod_link lF lH rai rbr tF tH hs,
    prod_link lF lH rai rbi tF tH hs, prjc_rule (S := S) hc F H (bF + bH + L) s hs]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
theorem rep_rfold {a1 a2 a3 : ℤ} {cr ci c : G → ℤ} (hc : Rule a1 a2 a3 cr ci c) {F H K : G → ℕ → ℕ}
    {bF bH B : ℕ} (hK : ∀ x i, K x i = cconv F H x i) (hB : B + 1 = bF + bH) (lF : Low F bF) (lH : Low H bH)
    {ar ai br bi : ℕ → ℕ → ℤ} {La Lb m : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s) (hmA : m ≤ La + 1)
    (tH : ∀ l, Lb ≤ l → l + 2 ≤ m → ∀ x, H x (bH + l) = 0) :
    ∀ l < m, ∀ s < h, rmul h La Lb a1 a2 a3 ar ai br bi l s = prjc S c K (B + l) s := by
  have lK : Low K (B + 1) := by
    intro j hj x
    rw [hK]
    exact cconv_low lF lH j (by omega) x
  have hK' : K = cconv F H := funext fun x => funext fun i => hK x i
  refine rep_succ (X := rmul h La Lb a1 a2 a3 ar ai br bi) lK ?_ ?_
  · intro s _
    simp only [rmul, fdat_zero]
    ring
  · intro L hL s hs
    rw [rule_link (L := L) hc lF lH rar rai rbr rbi (fun l h1 h2 => absurd h1 (by omega))
      (fun l h1 h2 x => tH l h1 (by omega) x) hs, show B + 1 + L = bF + bH + L by omega, hK']
theorem rep_pfold {p q : ℤ} {cr ci : G → ℤ} (hr : Rule 1 0 p cr ci cr) (hi : Rule 0 1 q cr ci ci)
    {F H K : G → ℕ → ℕ} {bF bH B : ℕ} (hK : ∀ x i, K x i = cconv F H x i) (hB : B + 1 = bF + bH)
    (lF : Low F bF) (lH : Low H bH) {ar ai br bi : ℕ → ℕ → ℤ} {La Lb m : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s) (hmA : m ≤ La + 1)
    (tH : ∀ l, Lb ≤ l → l + 2 ≤ m → ∀ x, H x (bH + l) = 0) :
    (∀ l < m, ∀ s < h, rmul h La Lb 1 0 p ar ai br bi l s = prjc S cr K (B + l) s) ∧
      (∀ l < m, ∀ s < h, rmul h La Lb 0 1 q ar ai br bi l s = prjc S ci K (B + l) s) :=
  ⟨rep_rfold hr hK hB lF lH rar rai rbr rbi hmA tH, rep_rfold hi hK hB lF lH rar rai rbr rbi hmA tH⟩
theorem lev2_rule {a1 a2 a3 : ℤ} {cr ci c : G → ℤ} (hc : Rule a1 a2 a3 cr ci c) {P0 W R1 F2 : G → ℕ → ℕ}
    (hpair : ∀ x i, F2 x i = cconv P0 W x i + cconv R1 (lshift R1) x i) {a0 n0 nw nr : ℕ}
    (l0 : Low P0 a0) (lw : Low W a0) (lr : Low R1 a0) (h0 : High P0 a0 n0) (hw : High W a0 nw)
    (hR : High R1 a0 nr) {pr pi wr wi rr ri : ℕ → ℕ → ℤ}
    (rpr : ∀ l < n0, ∀ s < h, pr l s = prjc S cr P0 (a0 + l) s)
    (rpi : ∀ l < n0, ∀ s < h, pi l s = prjc S ci P0 (a0 + l) s)
    (rwr : ∀ l < nw, ∀ s < h, wr l s = prjc S cr W (a0 + l) s)
    (rwi : ∀ l < nw, ∀ s < h, wi l s = prjc S ci W (a0 + l) s)
    (rrr : ∀ l < nr, ∀ s < h, rr l s = prjc S cr R1 (a0 + l) s)
    (rri : ∀ l < nr, ∀ s < h, ri l s = prjc S ci R1 (a0 + l) s) (L : ℕ) {s : ℕ} (hs : s < h) :
    rmul h n0 nw a1 a2 a3 pr pi wr wi (L + 1) s + rmul h nr (1 + nr) a1 a2 a3 rr ri (lsh rr) (lsh ri) (L + 1) s =
      prjc S c F2 (a0 + a0 + L) s := by
  have hF : F2 = fun x i => cconv P0 W x i + cconv R1 (lshift R1) x i := by
    funext x i
    exact hpair x i
  have lls : Low (lshift R1) a0 := low_mono (lshift_low lr) (by omega)
  rw [hF, prjc_add,
    rule_link hc l0 lw rpr rpi rwr rwi (fun l h1 _ x => h0 l h1 x) (fun l h1 _ x => hw l h1 x) hs,
    rule_link hc lr lls rrr rri (rep_lsh lr rrr) (rep_lsh lr rri) (fun l h1 _ x => hR l h1 x)
      (fun l h1 _ x => lshift_high hR l h1 x) hs]
structure ORepP (S : Slot G h) (cr ci : G → ℤ) (a0 : ℕ) (P0 W R1 A Am : G → ℕ → ℕ) (n0 nw nr na nm : ℕ)
    (T : SokC.CT) : Prop where
  p0r : ∀ l < n0, ∀ s < h, T.P0re l s = prjc S cr P0 (a0 + l) s
  p0i : ∀ l < n0, ∀ s < h, T.P0im l s = prjc S ci P0 (a0 + l) s
  wr : ∀ l < nw, ∀ s < h, T.Wre l s = prjc S cr W (a0 + l) s
  wi : ∀ l < nw, ∀ s < h, T.Wim l s = prjc S ci W (a0 + l) s
  rr : ∀ l < nr, ∀ s < h, T.R1re l s = prjc S cr R1 (a0 + l) s
  ri : ∀ l < nr, ∀ s < h, T.R1im l s = prjc S ci R1 (a0 + l) s
  ar : ∀ l < na, ∀ s < h, T.Are l s = prjc S cr A (a0 + l) s
  ai : ∀ l < na, ∀ s < h, T.Aim l s = prjc S ci A (a0 + l) s
  mr : ∀ l < nm, ∀ s < h, T.Amre l s = prjc S cr Am (a0 + l) s
  mi : ∀ l < nm, ∀ s < h, T.Amim l s = prjc S ci Am (a0 + l) s
theorem achain_rep {p q : ℤ} {cr ci : G → ℤ} (hr : Rule 1 0 p cr ci cr) (hi : Rule 0 1 q cr ci ci) {a0 : ℕ}
    (ha0 : 1 ≤ a0) {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ} (T : Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7)
    {n0 nw nr na nm : ℕ} {m : ChainG.Len} {Tt : SokC.CT} {X : PLev} (Ch : AChain h p q n0 nw nr na nm m Tt X)
    (Wn : OWin a0 P0 W R1 A Am n0 nw nr na nm) (O : ORepP S cr ci a0 P0 W R1 A Am n0 nw nr na nm Tt)
    (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o75 : m.m7 ≤ m.m5) :
    LevRep S cr a0 m F2 F3 F4 F5 F6 F7 X.r2 X.r3 X.r4 X.r5 X.r6 X.r7 ∧
      LevRep S ci a0 m F2 F3 F4 F5 F6 F7 X.i2 X.i3 X.i4 X.i5 X.i6 X.i7 := by
  obtain ⟨lF2, lF4, lF5⟩ := tree_lows T Wn
  have e2r : ∀ l < m.m2, ∀ s < h, X.r2 l s = prjc S cr F2 (2 * a0 - 1 + l) s := by
    refine rep_succ (X := X.r2) (low_mono lF2 (by omega)) ?_ ?_
    · intro s _
      rw [Ch.r2]
      simp only [rmul, fdat_zero]
      ring
    · intro L _ s hs
      rw [Ch.r2, show 2 * a0 - 1 + 1 + L = a0 + a0 + L by omega]
      exact lev2_rule hr T.t2 Wn.l0 Wn.lw Wn.lr Wn.h0 Wn.hw Wn.hr O.p0r O.p0i O.wr O.wi O.rr O.ri L hs
  have e2i : ∀ l < m.m2, ∀ s < h, X.i2 l s = prjc S ci F2 (2 * a0 - 1 + l) s := by
    refine rep_succ (X := X.i2) (low_mono lF2 (by omega)) ?_ ?_
    · intro s _
      rw [Ch.i2]
      simp only [rmul, fdat_zero]
      ring
    · intro L _ s hs
      rw [Ch.i2, show 2 * a0 - 1 + 1 + L = a0 + a0 + L by omega]
      exact lev2_rule hi T.t2 Wn.l0 Wn.lw Wn.lr Wn.h0 Wn.hw Wn.hr O.p0r O.p0i O.wr O.wi O.rr O.ri L hs
  have g3 := rep_pfold (F := F2) (H := Am) (K := F3) (bF := 2 * a0 - 1) (bH := a0) (B := 3 * a0 - 2)
    (La := m.m2) (Lb := nm) (m := m.m3) hr hi T.t3 (by omega) (low_mono lF2 (by omega)) Wn.lm e2r e2i
    O.mr O.mi (by omega) (fun l h1 _ x => Wn.hm l h1 x)
  have c3r : ∀ l < m.m3, ∀ s < h, X.r3 l s = prjc S cr F3 (3 * a0 - 2 + l) s := by
    intro l hl s hs
    rw [Ch.r3]
    exact g3.1 l hl s hs
  have c3i : ∀ l < m.m3, ∀ s < h, X.i3 l s = prjc S ci F3 (3 * a0 - 2 + l) s := by
    intro l hl s hs
    rw [Ch.i3]
    exact g3.2 l hl s hs
  have g4 := rep_pfold (F := F2) (H := F2) (K := F4) (bF := 2 * a0 - 1) (bH := 2 * a0 - 1) (B := 4 * a0 - 3)
    (La := m.m4) (Lb := m.m4) (m := m.m4) hr hi T.t4 (by omega) (low_mono lF2 (by omega))
    (low_mono lF2 (by omega)) (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs)
    (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs) (by omega)
    (fun l h1 h2 => absurd h2 (by omega))
  have c4r : ∀ l < m.m4, ∀ s < h, X.r4 l s = prjc S cr F4 (4 * a0 - 3 + l) s := by
    intro l hl s hs
    rw [Ch.r4]
    exact g4.1 l hl s hs
  have c4i : ∀ l < m.m4, ∀ s < h, X.i4 l s = prjc S ci F4 (4 * a0 - 3 + l) s := by
    intro l hl s hs
    rw [Ch.i4]
    exact g4.2 l hl s hs
  have g5 := rep_pfold (F := F4) (H := A) (K := F5) (bF := 4 * a0 - 3) (bH := a0 - 1) (B := 5 * a0 - 5)
    (La := m.m4) (Lb := 1 + na) (m := m.m5) hr hi T.t5 (by omega) (low_mono lF4 (by omega))
    (low_mono Wn.la (by omega)) c4r c4i (rep_lsh_base ha0 Wn.la O.ar) (rep_lsh_base ha0 Wn.la O.ai) (by omega)
    (fun l h1 _ x => by
      rw [show a0 - 1 + l = a0 + (l - 1) by omega]
      exact Wn.ha (l - 1) (by omega) x)
  have c5r : ∀ l < m.m5, ∀ s < h, X.r5 l s = prjc S cr F5 (5 * a0 - 5 + l) s := by
    intro l hl s hs
    rw [Ch.r5]
    exact g5.1 l hl s hs
  have c5i : ∀ l < m.m5, ∀ s < h, X.i5 l s = prjc S ci F5 (5 * a0 - 5 + l) s := by
    intro l hl s hs
    rw [Ch.i5]
    exact g5.2 l hl s hs
  have g6 := rep_pfold (F := F4) (H := F2) (K := F6) (bF := 4 * a0 - 3) (bH := 2 * a0 - 1) (B := 6 * a0 - 5)
    (La := m.m6) (Lb := m.m6) (m := m.m6) hr hi T.t6 (by omega) (low_mono lF4 (by omega))
    (low_mono lF2 (by omega)) (fun l hl s hs => c4r l (by omega) s hs) (fun l hl s hs => c4i l (by omega) s hs)
    (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs) (by omega)
    (fun l h1 h2 => absurd h2 (by omega))
  have c6r : ∀ l < m.m6, ∀ s < h, X.r6 l s = prjc S cr F6 (6 * a0 - 5 + l) s := by
    intro l hl s hs
    rw [Ch.r6]
    exact g6.1 l hl s hs
  have c6i : ∀ l < m.m6, ∀ s < h, X.i6 l s = prjc S ci F6 (6 * a0 - 5 + l) s := by
    intro l hl s hs
    rw [Ch.i6]
    exact g6.2 l hl s hs
  have g7 := rep_pfold (F := F5) (H := F2) (K := F7) (bF := 5 * a0 - 5) (bH := 2 * a0 - 1) (B := 7 * a0 - 7)
    (La := m.m7) (Lb := m.m7) (m := m.m7) hr hi T.t7 (by omega) (low_mono lF5 (by omega))
    (low_mono lF2 (by omega)) (fun l hl s hs => c5r l (by omega) s hs) (fun l hl s hs => c5i l (by omega) s hs)
    (fun l hl s hs => e2r l (by omega) s hs) (fun l hl s hs => e2i l (by omega) s hs) (by omega)
    (fun l h1 h2 => absurd h2 (by omega))
  have c7r : ∀ l < m.m7, ∀ s < h, X.r7 l s = prjc S cr F7 (7 * a0 - 7 + l) s := by
    intro l hl s hs
    rw [Ch.r7]
    exact g7.1 l hl s hs
  have c7i : ∀ l < m.m7, ∀ s < h, X.i7 l s = prjc S ci F7 (7 * a0 - 7 + l) s := by
    intro l hl s hs
    rw [Ch.i7]
    exact g7.2 l hl s hs
  exact ⟨⟨e2r, c3r, c4r, c5r, c6r, c7r⟩, ⟨e2i, c3i, c4i, c5i, c6i, c7i⟩⟩
theorem chainC_rep {cr ci : G → ℤ} (hr : Rule 1 0 (-1) cr ci cr) (hi : Rule 0 1 0 cr ci ci) {a0 : ℕ}
    (ha0 : 1 ≤ a0) {P0 W R1 A Am F2 F3 F4 F5 F6 F7 : G → ℕ → ℕ} (T : Tree P0 W R1 A Am F2 F3 F4 F5 F6 F7)
    {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {Tt : SokC.CT} (Sg : CSg g I Tt)
    (Wn : OWin a0 P0 W R1 A Am I.n0 I.nw I.nr I.na I.nm)
    (O : ORepP S cr ci a0 P0 W R1 A Am I.n0 I.nw I.nr I.na I.nm Tt)
    (m : ChainG.Len) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) :
    LevRep S cr a0 m F2 F3 F4 F5 F6 F7 (ChainC.er2 h g I) (ChainC.cre3 h g I m) (ChainC.cre4 h g I m)
        (ChainC.cre5 h g I m) (ChainC.cre6 h g I m) (ChainC.cre7 h g I m) ∧
      LevRep S ci a0 m F2 F3 F4 F5 F6 F7 (ChainC.ei2 h g I) (ChainC.cim3 h g I m) (ChainC.cim4 h g I m)
        (ChainC.cim5 h g I m) (ChainC.cim6 h g I m) (ChainC.cim7 h g I m) :=
  achain_rep hr hi ha0 T (gauss_achain h Sg m) Wn O o3 o4 o5 o6 o75
end Link
end CutSound.ChainLinkCG
end
end
section
noncomputable section
namespace CutSound.ClassQ
open Finset PairTree LinkG
def kq (q n : ℕ) : (ZMod q)ˣ := if hn : n.Coprime q then ZMod.unitOfCoprime n hn else 1
theorem kq_val {q n : ℕ} (hn : n.Coprime q) : ((kq q n : (ZMod q)ˣ) : ZMod q) = (n : ZMod q) := by
  have e : kq q n = ZMod.unitOfCoprime n hn := dif_pos hn
  exact (congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) e).trans (ZMod.coe_unitOfCoprime n hn)
theorem kq_mul {q : ℕ} (hq : q ∣ LogShort.wheel) : MulAt (kq q) := by
  intro a b ha hb
  have ha' : a.Coprime q := Nat.Coprime.coprime_dvd_right hq ha
  have hb' : b.Coprime q := Nat.Coprime.coprime_dvd_right hq hb
  have hab : (a * b).Coprime q := Nat.coprime_mul_iff_left.mpr ⟨ha', hb'⟩
  apply Units.ext
  rw [Units.val_mul, kq_val hab, kq_val ha', kq_val hb']
  exact Nat.cast_mul a b
theorem kq_eq_iff {q a b : ℕ} (ha : a.Coprime q) (hb : b.Coprime q) :
    kq q a = kq q b ↔ Nat.mod a q = Nat.mod b q := by
  constructor
  · intro e
    have e1 : ((kq q a : (ZMod q)ˣ) : ZMod q) = ((kq q b : (ZMod q)ˣ) : ZMod q) := by rw [e]
    rw [kq_val ha, kq_val hb] at e1
    exact (ZMod.natCast_eq_natCast_iff' a b q).mp e1
  · intro e
    apply Units.ext
    rw [kq_val ha, kq_val hb]
    exact (ZMod.natCast_eq_natCast_iff' a b q).mpr e
theorem cnt_kq {q : ℕ} (hq : q ∣ LogShort.wheel) {B k : ℕ} (ix : AtomTuples.Tuple B k → ℕ) {a : ℕ}
    (ha : a.Coprime q) (i : ℕ) : Refined.cnt q ix a i = arr (tupPoly (kq q) ix) (kq q a) i := by
  rw [gcount, Refined.cnt]
  congr 1
  refine Finset.filter_congr fun t _ => ?_
  exact and_congr Iff.rfl (kq_eq_iff (Nat.Coprime.coprime_dvd_right hq (product_coprime t)) ha).symm
def posOf : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: as, r => if a = r then 0 else posOf as r + 1
def ixq {q : ℕ} (t : Pilot.NodesL.Tab) (u : (ZMod q)ˣ) : ℕ := posOf t.res (u : ZMod q).val
def slq {q : ℕ} (t : Pilot.NodesL.Tab) (u : (ZMod q)ˣ) : ℕ := t.slA (ixq t u)
def chq {q : ℕ} (t : Pilot.NodesL.Tab) (j : ℕ) (u : (ZMod q)ˣ) : ℤ := t.chA j (ixq t u)
def kkq {q : ℕ} (t : Pilot.NodesL.Tab) (j : ℕ) (u : (ZMod q)ˣ) : ℤ := t.kA j (ixq t u)
theorem allBelow_iff (n : ℕ) (p : ℕ → Bool) : Pilot.NodesL.allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro _
      rfl
  | succ n ih =>
    show (Pilot.NodesL.allBelow n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h3 : i < n
      · exact h1 i h3
      · have h4 : i = n := by omega
        rw [h4]
        exact h2
    · intro h1
      exact ⟨fun i hi => h1 i (by omega), h1 n (by omega)⟩
theorem gD_succ (x : ℤ) (xs : List ℤ) (i : ℕ) : (x :: xs).getD (i + 1) 0 = xs.getD i 0 := rfl
theorem gD_zero (x : ℤ) (xs : List ℤ) : (x :: xs).getD 0 0 = x := rfl
theorem dotL_eq : ∀ (a b : List ℤ) (n : ℕ), a.length = n → b.length = n →
    Pilot.NodesL.dotL a b = ∑ j ∈ range n, a.getD j 0 * b.getD j 0
  | [], b, n, ha, _ => by
    simp only [List.length_nil] at ha
    subst ha
    rw [Finset.sum_range_zero]
    cases b <;> rfl
  | _ :: _, [], n, ha, hb => by
    simp only [List.length_cons, List.length_nil] at ha hb
    exfalso
    omega
  | x :: xs, y :: ys, n, ha, hb => by
    simp only [List.length_cons] at ha hb
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e := dotL_eq xs ys k (by omega) (by omega)
    rw [Finset.sum_range_succ']
    simp only [gD_succ, gD_zero]
    rw [← e]
    show x * y + Pilot.NodesL.dotL xs ys = _
    ring
def resB (t : Pilot.NodesL.Tab) (q : ℕ) : Bool :=
  Pilot.NodesL.allBelow q (fun r => decide (Nat.gcd r q ≠ 1 ∨
    (posOf t.res r < t.nc ∧ t.res.getD (posOf t.res r) 0 = r))) &&
  Pilot.NodesL.allBelow t.nc (fun x => decide (t.res.getD x 0 < q ∧ Nat.gcd (t.res.getD x 0) q = 1 ∧
    posOf t.res (t.res.getD x 0) = x))
theorem resB_spec {t : Pilot.NodesL.Tab} {q : ℕ} (hR : resB t q = true) :
    (∀ r < q, Nat.gcd r q ≠ 1 ∨ (posOf t.res r < t.nc ∧ t.res.getD (posOf t.res r) 0 = r)) ∧
      (∀ x < t.nc, t.res.getD x 0 < q ∧ Nat.gcd (t.res.getD x 0) q = 1 ∧ posOf t.res (t.res.getD x 0) = x) := by
  unfold resB at hR
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at hR
  exact hR
def mulIx (t : Pilot.NodesL.Tab) (q a b : ℕ) : ℕ := posOf t.res (Nat.mod (t.res.getD a 0 * t.res.getD b 0) q)
abbrev RuleP (e : ℕ) (ar ai br bi cr ci : ℤ) : Prop :=
  (e ≠ 0 ∨ cr = ar * br) ∧ (e ≠ 1 ∨ (cr = ar * br - ai * bi ∧ ci = ar * bi + ai * br)) ∧
    (e ≠ 3 ∨ (cr = ar * br - ai * bi ∧ ci = ar * bi + ai * br - ai * bi))
def mulB (t : Pilot.NodesL.Tab) (q h : ℕ) (kd : List ℕ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun a => decide (t.slA a < h) && Pilot.NodesL.allBelow t.nc (fun b =>
    decide (t.slA (mulIx t q a b) = Nat.mod (t.slA a + t.slA b) h) &&
    Pilot.NodesL.allBelow t.J (fun j => decide (RuleP (kd.getD j 0) (t.chA j a) (t.chA (j + 1) a) (t.chA j b)
      (t.chA (j + 1) b) (t.chA j (mulIx t q a b)) (t.chA (j + 1) (mulIx t q a b))))))
theorem mulB_spec {t : Pilot.NodesL.Tab} {q h : ℕ} {kd : List ℕ} (hM : mulB t q h kd = true) {a b : ℕ}
    (ha : a < t.nc) (hb : b < t.nc) :
    t.slA a < h ∧ t.slA (mulIx t q a b) = Nat.mod (t.slA a + t.slA b) h ∧
      ∀ j < t.J, RuleP (kd.getD j 0) (t.chA j a) (t.chA (j + 1) a) (t.chA j b) (t.chA (j + 1) b)
        (t.chA j (mulIx t q a b)) (t.chA (j + 1) (mulIx t q a b)) := by
  unfold mulB at hM
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at hM
  obtain ⟨h1, h2⟩ := hM a ha
  obtain ⟨h3, h4⟩ := h2 b hb
  exact ⟨h1, h3, h4⟩
def kdB (kd : List ℕ) (J : ℕ) : Bool :=
  Pilot.NodesL.allBelow J (fun j => decide (kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3))))
theorem kdB_spec {kd : List ℕ} {J : ℕ} (hK : kdB kd J = true) :
    ∀ j < J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)) := by
  unfold kdB at hK
  simp only [allBelow_iff, decide_eq_true_eq] at hK
  exact hK
section Units
variable {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab}
theorem ix_spec (hR : resB t q = true) (u : (ZMod q)ˣ) :
    ixq t u < t.nc ∧ t.res.getD (ixq t u) 0 = (u : ZMod q).val := by
  rcases (resB_spec hR).1 (u : ZMod q).val (ZMod.val_lt _) with h2 | h2
  · exact (h2 (ZMod.val_coe_unit_coprime u)).elim
  · exact h2
theorem ix_mul (hR : resB t q = true) (x y : (ZMod q)ˣ) : ixq t (x * y) = mulIx t q (ixq t x) (ixq t y) := by
  show posOf t.res ((x * y : (ZMod q)ˣ) : ZMod q).val =
    posOf t.res (Nat.mod (t.res.getD (ixq t x) 0 * t.res.getD (ixq t y) 0) q)
  rw [(ix_spec hR x).2, (ix_spec hR y).2, Units.val_mul]
  exact congrArg (posOf t.res) (ZMod.val_mul _ _)
theorem ix_res (hR : resB t q = true) {x : ℕ} (hx : x < t.nc) : ixq t (kq q (t.res.getD x 0)) = x := by
  obtain ⟨hlt, hco, hpos⟩ := (resB_spec hR).2 x hx
  show posOf t.res ((kq q (t.res.getD x 0) : ZMod q)).val = x
  rw [kq_val hco, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact hpos
theorem chq_mul (hR : resB t q = true) (j : ℕ) (x y : (ZMod q)ˣ) :
    chq t j (x * y) = t.chA j (mulIx t q (ixq t x) (ixq t y)) := by
  show t.chA j (ixq t (x * y)) = _
  rw [ix_mul hR x y]
theorem ruleQ {h : ℕ} {kd : List ℕ} (hR : resB t q = true) (hM : mulB t q h kd = true) {j : ℕ} (hj : j < t.J)
    (x y : (ZMod q)ˣ) :
    RuleP (kd.getD j 0) (chq t j x) (chq t (j + 1) x) (chq t j y) (chq t (j + 1) y) (chq t j (x * y))
      (chq t (j + 1) (x * y)) := by
  rw [chq_mul hR j x y, chq_mul hR (j + 1) x y]
  exact (mulB_spec hM (ix_spec hR x).1 (ix_spec hR y).1).2.2 j hj
end Units
def slotQ (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (hR : resB t q = true)
    (hM : mulB t q h kd = true) : Slot (ZMod q)ˣ h :=
  ⟨slq t, fun u => (mulB_spec hM (ix_spec hR u).1 (ix_spec hR u).1).1, fun x y => by
    show t.slA (ixq t (x * y)) = Nat.mod (t.slA (ixq t x) + t.slA (ixq t y)) h
    rw [ix_mul hR x y]
    exact (mulB_spec hM (ix_spec hR x).1 (ix_spec hR y).1).2.1⟩
theorem orthB_spec {t : Pilot.NodesL.Tab} (hO : t.orthB = true) {x0 x : ℕ} (h0 : x0 < t.nc) (hx : x < t.nc)
    (hs : t.slA x = t.slA x0) :
    ∑ j ∈ range t.J, t.kA j x0 * t.chA j x = if x = x0 then (t.N : ℤ) else 0 := by
  unfold Pilot.NodesL.Tab.orthB at hO
  simp only [Bool.and_eq_true, allBelow_iff, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hO
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hrow⟩, hdot⟩ := hO
  have e : ∑ j ∈ range t.J, t.kA j x0 * t.chA j x = Pilot.NodesL.dotL (t.k.getD x0 []) (t.ch.getD x []) :=
    (dotL_eq _ _ t.J (hrow x0 h0).2 (hrow x hx).1).symm
  rw [e]
  rcases hdot x0 h0 x hx with hne | hd
  · exact absurd hs hne
  · exact hd
theorem orthQ {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hR : resB t q = true) (hO : t.orthB = true) :
    LaneG.Orth (slq (q := q) t) t.J t.N (chq t) (kkq t) := by
  intro x0 x hs
  have i0 := ix_spec hR x0
  have i1 := ix_spec hR x
  have e := orthB_spec hO i0.1 i1.1 hs
  have hiff : ixq t x = ixq t x0 ↔ x = x0 := by
    constructor
    · intro he
      apply Units.ext
      exact ZMod.val_injective q (by rw [← i1.2, ← i0.2, he])
    · intro he
      rw [he]
  show ∑ j ∈ range t.J, t.kA j (ixq t x0) * t.chA j (ixq t x) = _
  rw [e]
  by_cases hx : x = x0
  · rw [if_pos hx, if_pos (hiff.mpr hx)]
  · rw [if_neg hx, if_neg (fun he => hx (hiff.mp he))]
theorem orthQF {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hR : resB t q = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val)) :
    LaneG.Orth (slq (q := q) t) t.J t.N (chq t) (kkq t) := by
  intro x0 x hs
  have i0 := ix_spec hR x0
  have i1 := ix_spec hR x
  have e : ∑ j ∈ range t.J, t.kA j (ixq t x0) * t.chA j (ixq t x) =
      if (⟨ixq t x, i1.1⟩ : Fin t.nc) = ⟨ixq t x0, i0.1⟩ then (t.N : ℤ) else 0 :=
    hF ⟨ixq t x0, i0.1⟩ ⟨ixq t x, i1.1⟩ hs
  have hiff : (⟨ixq t x, i1.1⟩ : Fin t.nc) = ⟨ixq t x0, i0.1⟩ ↔ x = x0 := by
    constructor
    · intro he
      have hv : ixq t x = ixq t x0 := congrArg Fin.val he
      apply Units.ext
      exact ZMod.val_injective q (by rw [← i1.2, ← i0.2, hv])
    · intro he
      exact Fin.ext (show ixq t x = ixq t x0 by rw [he])
  show ∑ j ∈ range t.J, t.kA j (ixq t x0) * t.chA j (ixq t x) = _
  rw [e]
  by_cases hx : x = x0
  · rw [if_pos hx, if_pos (hiff.mpr hx)]
  · rw [if_neg hx, if_neg (fun he => hx (hiff.mp he))]
end CutSound.ClassQ
end
end
section
noncomputable section
namespace CutSound.LaneQ
open Finset CutSound.Signed CutSound.Layout PairTree LinkG SokG ChainLinkG ChainLinkCG ClassQ
def bsk (a0 k : ℕ) : ℕ :=
  match k with
  | 1 => a0
  | 2 => 2 * a0 - 1
  | 3 => 3 * a0 - 2
  | 4 => 4 * a0 - 3
  | 5 => 5 * a0 - 5
  | 6 => 6 * a0 - 5
  | _ => 7 * a0 - 7
def mlk (na : ℕ) (m : ChainG.Len) (k : ℕ) : ℕ :=
  match k with
  | 1 => na
  | 2 => m.m2
  | 3 => m.m3
  | 4 => m.m4
  | 5 => m.m5
  | 6 => m.m6
  | _ => m.m7
def levR (h : ℕ) (I : ChainR.SIn) (m : ChainG.Len) (k : ℕ) : ℕ → ℕ → ℤ :=
  match k with
  | 1 => I.av
  | 2 => ChainR.r2 h false I
  | 3 => ChainR.r3 h false I m
  | 4 => ChainR.r4 h false I m
  | 5 => ChainR.r5 h false I m
  | 6 => ChainR.r6 h false I m
  | _ => ChainR.r7 h false I m
structure PIn where
  T : SokC.CT
  X : PLev
def levPr (P : PIn) (k : ℕ) : ℕ → ℕ → ℤ :=
  match k with
  | 1 => P.T.Are
  | 2 => P.X.r2
  | 3 => P.X.r3
  | 4 => P.X.r4
  | 5 => P.X.r5
  | 6 => P.X.r6
  | _ => P.X.r7
def levPi (P : PIn) (k : ℕ) : ℕ → ℕ → ℤ :=
  match k with
  | 1 => P.T.Aim
  | 2 => P.X.i2
  | 3 => P.X.i3
  | 4 => P.X.i4
  | 5 => P.X.i5
  | 6 => P.X.i6
  | _ => P.X.i7
def compX (h : ℕ) (kd : List ℕ) (IR : ℕ → ChainR.SIn) (IP : ℕ → PIn) (m : ChainG.Len) (j : ℕ) :
    ℕ → ℕ → ℕ → ℤ :=
  if kd.getD j 0 = 0 then levR h (IR j) m else if kd.getD j 0 = 2 then levPi (IP (j - 1)) else levPr (IP j)
structure NS (n0 nw nr na nm m0 mw mr ma mm : ℕ) : Prop where
  e0 : m0 = n0
  ew : mw = nw
  er : mr = nr
  ea : ma = na
  em : mm = nm
def gIn (h : ℕ) (g : Pilot.ChainH.GSg) (I : ChainC.CIn) (T : SokC.CT) (m : ChainG.Len) : PIn := ⟨T, gLev h g I m⟩
theorem gauss_ac {h n0 nw nr na nm : ℕ} {g : Pilot.ChainH.GSg} {I : ChainC.CIn} {T : SokC.CT} (Sg : CSg g I T)
    (N : NS n0 nw nr na nm I.n0 I.nw I.nr I.na I.nm) (m : ChainG.Len) :
    AChain h (-1) 0 n0 nw nr na nm m (gIn h g I T m).T (gIn h g I T m).X := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := N
  rw [← h0, ← h1, ← h2, ← h3, ← h4]
  exact gauss_achain h Sg m
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
def LevAll (S : Slot G h) (c : G → ℤ) (a0 na : ℕ) (m : ChainG.Len) (F : ℕ → G → ℕ → ℕ)
    (X : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 7 → ∀ l < mlk na m k, ∀ s < h, X k l s = prjc S c (F k) (bsk a0 k + l) s
theorem levAll_of {c : G → ℤ} {a0 na : ℕ} {m : ChainG.Len} {F : ℕ → G → ℕ → ℕ} {X : ℕ → ℕ → ℕ → ℤ}
    (h1 : ∀ l < na, ∀ s < h, X 1 l s = prjc S c (F 1) (a0 + l) s)
    (R : LevRep S c a0 m (F 2) (F 3) (F 4) (F 5) (F 6) (F 7) (X 2) (X 3) (X 4) (X 5) (X 6) (X 7)) :
    LevAll S c a0 na m F X := by
  intro k hk1 hk7
  interval_cases k
  · exact h1
  · exact R.l2
  · exact R.l3
  · exact R.l4
  · exact R.l5
  · exact R.l6
  · exact R.l7
theorem lane_allQ {J N : ℕ} {ch kk : ℕ → G → ℤ} (hO : LaneG.Orth S.sl J N ch kk) {a0 na : ℕ}
    {m : ChainG.Len} {F : ℕ → G → ℕ → ℕ} {X : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hX : ∀ j < J, LevAll S (ch j) a0 na m F (X j)) {cf : ℕ → ℕ → ℤ} {x0 : G}
    (hcf : ∀ k i, cf k i = (F k x0 i : ℤ)) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF S.sl J N kk (cf k) x0 (bsk a0 k) (mlk na m k) (fun j => X j k) :=
  LaneG.lane_of hO (hcf k) (fun j hj l hl => hX j hj k hk1 hk7 l hl _ (S.lt x0))
theorem owin_of {a0 : ℕ} {P0 W R1 A Am : G → ℕ → ℕ} {n0 nw nr na nm m0 mw mr ma mm : ℕ}
    (Wn : OWin a0 P0 W R1 A Am n0 nw nr na nm) (N : NS n0 nw nr na nm m0 mw mr ma mm) :
    OWin a0 P0 W R1 A Am m0 mw mr ma mm := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := N
  subst h0 h1 h2 h3 h4
  exact Wn
structure RulesQ (ch : ℕ → G → ℤ) (kd : List ℕ) (J : ℕ) : Prop where
  real : ∀ j < J, kd.getD j 0 = 0 → ∀ y z, ch j (y * z) = ch j y * ch j z
  gr : ∀ j < J, kd.getD j 0 = 1 → Rule 1 0 (-1) (ch j) (ch (j + 1)) (ch j)
  gi : ∀ j < J, kd.getD j 0 = 1 → Rule 0 1 0 (ch j) (ch (j + 1)) (ch (j + 1))
  er : ∀ j < J, kd.getD j 0 = 3 → Rule 1 0 (-1) (ch j) (ch (j + 1)) (ch j)
  ei : ∀ j < J, kd.getD j 0 = 3 → Rule 0 1 (-1) (ch j) (ch (j + 1)) (ch (j + 1))
  shape : ∀ j < J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3))
structure OrdQ (S : Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (J a0 n0 nw nr na nm : ℕ) (m : ChainG.Len)
    (P0 W R1 A Am : G → ℕ → ℕ) (IR : ℕ → ChainR.SIn) (IP : ℕ → PIn) : Prop where
  ns : ∀ j < J, kd.getD j 0 = 0 → NS n0 nw nr na nm (IR j).n0 (IR j).nw (IR j).nr (IR j).na (IR j).nm
  rr : ∀ j < J, kd.getD j 0 = 0 → ORep S (ch j) a0 P0 W R1 A Am (IR j)
  ag : ∀ j < J, kd.getD j 0 = 1 → AChain h (-1) 0 n0 nw nr na nm m (IP j).T (IP j).X
  ae : ∀ j < J, kd.getD j 0 = 3 → AChain h (-1) (-1) n0 nw nr na nm m (IP j).T (IP j).X
  rp : ∀ j < J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 →
    ORepP S (ch j) (ch (j + 1)) a0 P0 W R1 A Am n0 nw nr na nm (IP j).T
theorem plan_rep {ch : ℕ → G → ℤ} {kd : List ℕ} {J a0 n0 nw nr na nm : ℕ} {m : ChainG.Len}
    {P0 W R1 Am : G → ℕ → ℕ} {F : ℕ → G → ℕ → ℕ} {IR : ℕ → ChainR.SIn} {IP : ℕ → PIn}
    (Rl : RulesQ ch kd J) (O : OrdQ S ch kd J a0 n0 nw nr na nm m P0 W R1 (F 1) Am IR IP)
    (T : Tree P0 W R1 (F 1) Am (F 2) (F 3) (F 4) (F 5) (F 6) (F 7))
    (Wn : OWin a0 P0 W R1 (F 1) Am n0 nw nr na nm) (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2)
    (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4) (o75 : m.m7 ≤ m.m5) :
    ∀ j < J, LevAll S (ch j) a0 na m F (compX h kd IR IP m j) := by
  have pr : ∀ i < J, (kd.getD i 0 = 1 ∨ kd.getD i 0 = 3) →
      LevAll S (ch i) a0 na m F (levPr (IP i)) ∧ LevAll S (ch (i + 1)) a0 na m F (levPi (IP i)) := by
    intro i hi hk
    have O1 := O.rp i hi hk
    have R : LevRep S (ch i) a0 m (F 2) (F 3) (F 4) (F 5) (F 6) (F 7) (IP i).X.r2 (IP i).X.r3 (IP i).X.r4
          (IP i).X.r5 (IP i).X.r6 (IP i).X.r7 ∧
        LevRep S (ch (i + 1)) a0 m (F 2) (F 3) (F 4) (F 5) (F 6) (F 7) (IP i).X.i2 (IP i).X.i3 (IP i).X.i4
          (IP i).X.i5 (IP i).X.i6 (IP i).X.i7 := by
      rcases hk with hk | hk
      · exact achain_rep (Rl.gr i hi hk) (Rl.gi i hi hk) ha0 T (O.ag i hi hk) Wn O1 o3 o4 o5 o6 o75
      · exact achain_rep (Rl.er i hi hk) (Rl.ei i hi hk) ha0 T (O.ae i hi hk) Wn O1 o3 o4 o5 o6 o75
    exact ⟨levAll_of (X := levPr (IP i)) (F := F) O1.ar R.1, levAll_of (X := levPi (IP i)) (F := F) O1.ai R.2⟩
  intro j hj
  rcases Rl.shape j hj with hk | hk | hk | ⟨hk, hj1, hk'⟩
  · have e : compX h kd IR IP m j = levR h (IR j) m := by
      unfold compX
      rw [if_pos hk]
    rw [e]
    have N := O.ns j hj hk
    have O1 := O.rr j hj hk
    refine levAll_of (X := levR h (IR j) m) (F := F) (fun l hl s hs => O1.av l (lt_of_lt_of_eq hl N.ea.symm) s hs) ?_
    exact chainR_rep (Rl.real j hj hk) ha0 T (owin_of Wn N) O1 m o3 o4 o5 o6 o75
  · have e : compX h kd IR IP m j = levPr (IP j) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_neg (show ¬ kd.getD j 0 = 2 by omega)]
    rw [e]
    exact (pr j hj (Or.inl hk)).1
  · have e : compX h kd IR IP m j = levPr (IP j) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_neg (show ¬ kd.getD j 0 = 2 by omega)]
    rw [e]
    exact (pr j hj (Or.inr hk)).1
  · have e : compX h kd IR IP m j = levPi (IP (j - 1)) := by
      unfold compX
      rw [if_neg (show ¬ kd.getD j 0 = 0 by omega), if_pos hk]
    rw [e]
    have hj' : j - 1 + 1 = j := by omega
    have q := (pr (j - 1) (by omega) hk').2
    rw [hj'] at q
    exact q
end Gen
section Tab
variable {q : ℕ} [NeZero q]
theorem rulesQ_of {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} (hR : resB t q = true)
    (hM : mulB t q h kd = true) (hK : kdB kd t.J = true) : RulesQ (chq (q := q) t) kd t.J := by
  refine ⟨fun j hj hk y z => ?_, fun j hj hk y z => ?_, fun j hj hk y z => ?_, fun j hj hk y z => ?_,
    fun j hj hk y z => ?_, kdB_spec hK⟩
  · exact (ruleQ hR hM hj y z).1.resolve_left (fun hne => hne hk)
  · obtain ⟨e1, _⟩ := (ruleQ hR hM hj y z).2.1.resolve_left (fun hne => hne hk)
    rw [e1]
    ring
  · obtain ⟨_, e2⟩ := (ruleQ hR hM hj y z).2.1.resolve_left (fun hne => hne hk)
    rw [e2]
    ring
  · obtain ⟨e1, _⟩ := (ruleQ hR hM hj y z).2.2.resolve_left (fun hne => hne hk)
    rw [e1]
    ring
  · obtain ⟨_, e2⟩ := (ruleQ hR hM hj y z).2.2.resolve_left (fun hne => hne hk)
    rw [e2]
    ring
theorem laneTab {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} (hq : q ∣ LogShort.wheel)
    (hR : resB t q = true) (hM : mulB t q h kd = true) (hK : kdB kd t.J = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n0 nw nr na nm : ℕ} {m : ChainG.Len} {IR : ℕ → ChainR.SIn} {IP : ℕ → PIn}
    (O : OrdQ (slotQ t q h kd hR hM) (chq t) kd t.J a0 n0 nw nr na nm m (P0c (kq q) R B) (Wc (kq q) R B)
      (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B) IR IP)
    (Wn : OWin a0 (P0c (kq q) R B) (Wc (kq q) R B) (R1c (kq q) R B) (Fk (kq q) R M B 1) (Amc (kq q) R M B)
      n0 nw nr na nm)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk na m k)
      (fun j => compX h kd IR IP m j k) := by
  have hx := x.isLt
  have hix := ix_res hR hx
  have hco := ((resB_spec hR).2 x hx).2.1
  have L := lane_allQ (S := slotQ t q h kd hR hM) (orthQF hR hF)
    (plan_rep (F := Fk (kq q) R M B) (rulesQ_of hR hM hK) O (treeQ (kq q) (kq_mul hq) R M B) Wn ha0 o3 o4 o5
      o6 o75)
    (cf := fun k i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ))
    (x0 := kq q (t.res.getD x 0))
    (fun k i => congrArg (fun v : ℕ => (v : ℤ)) (cnt_kq hq (Refined.idx (B := B) R M k) hco i)) hk1 hk7
  have e2 : ∀ j, kkq t j (kq q (t.res.getD x 0)) = t.kA j x := by
    intro j
    show t.kA j (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  have e3 : (slotQ t q h kd hR hM).sl (kq q (t.res.getD x 0)) = t.slA x := by
    show t.slA (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  intro l hl
  have e := L l hl
  simp only [e2, e3] at e
  exact e
end Tab
theorem word_tab {t : Pilot.NodesL.Tab} {cf : ℕ → ℤ} {x : Fin t.nc} {bs n : ℕ} {X : ℕ → ℕ → ℕ → ℤ}
    (H : LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y) cf x bs n X) {beta : ℕ}
    {d : ℕ → ℕ} {l : ℕ} (hl : l < n) (hd : ∀ j < t.J, (d j : ℤ) = X j l (t.slA x) + ((t.biasA j * beta : ℕ) : ℤ)) :
    LaneG.wval t.J (fun j => (t.kA j x).toNat) (fun j => (-t.kA j x).toNat) d
        (∑ j ∈ range t.J, (-t.kA j x).toNat * (t.biasA j * beta))
        (∑ j ∈ range t.J, (t.kA j x).toNat * (t.biasA j * beta)) =
      (t.N : ℤ) * cf (bs + l) :=
  LaneG.word_lane H (fun j _ => LaneG.toNat_pq (t.kA j x)) hl hd
theorem levR_toS (h : ℕ) (J : ChainG.GIn) (m : ChainG.Len) :
    levR h (toS J) m 1 = castA J.av ∧ levR h (toS J) m 2 = castA (ChainG.g2 h J) ∧
      levR h (toS J) m 3 = castA (ChainG.g3 h J m) ∧ levR h (toS J) m 4 = castA (ChainG.g4 h J m) ∧
      levR h (toS J) m 5 = castA (ChainG.g5 h J m) ∧ levR h (toS J) m 6 = castA (ChainG.g6 h J m) ∧
      levR h (toS J) m 7 = castA (ChainG.g7 h J m) :=
  ⟨rfl, (g2_eq h J).symm, (g3_eq h J m).symm, (g4_eq h J m).symm, (g5_eq h J m).symm, (g6_eq h J m).symm,
    (g7_eq h J m).symm⟩
end CutSound.LaneQ
end
end
section
noncomputable section
namespace CutSound.PDesc
structure PDesc where
  R : ℕ
  M : ℕ
  a0 : ℕ
  n : ℕ
  lm : ℕ
  p0 : ℕ
  rt : ℕ
  lo : ℕ
  hi : ℕ
  hs : ℕ
  wG : ℕ
  fsG : ℕ
  w : ℕ
  fs : ℕ
  ft : ℕ
  TW : ℕ
  bG : ℕ
  lw : ℕ
  m2 : ℕ
  m3 : ℕ
  m4 : ℕ
  m5 : ℕ
  m6 : ℕ
  m7 : ℕ
  t2 : ℕ
  t3 : ℕ
  t4 : ℕ
  t5 : ℕ
  t6 : ℕ
  t7 : ℕ
  lb : ℕ
  lbG : ℕ
structure NumOK (D : PDesc) : Prop where
  R0 : 0 < D.R
  n2 : 2 ≤ D.n
  lmn : D.lm ≤ D.n
  p02 : D.p0 ≤ 2
  rt2 : D.rt ≤ 2
  a01 : 1 ≤ D.a0
  hlo : 3 * D.a0 + D.p0 = D.lo
  hhi : 3 * D.a0 + 3 * (D.n - 1) + D.rt + 1 = D.hi
  hs0 : 0 < D.hs
  wG2 : D.bG + 2 ≤ D.wG
  w2 : D.bG + 2 ≤ D.w
  bG2 : 2 ≤ D.bG
  fsG1 : 3 * 2 ^ D.fsG ≤ 2 ^ (D.w - 2)
  fsG0 : 3 * 2 ^ D.fsG ≤ 2 ^ (D.wG - 2)
  ft0 : 0 < D.ft
  hTW : 3 * D.ft = D.TW
  hT5 : 5 * 2 ^ D.ft ≤ 2 ^ (D.TW - 1)
  o3 : D.m3 ≤ D.m2
  o4 : D.m4 ≤ D.m2
  o5 : D.m5 ≤ D.m4
  o6 : D.m6 ≤ D.m4
  o7 : D.m7 ≤ D.m6
  o75 : D.m7 ≤ D.m5
  hlb : 2 * D.hs * D.w = D.lb
  hlbG : 2 * D.hs * D.wG = D.lbG
  hlb2 : 2 ≤ 2 * D.hs * D.w
  hlbG2 : 2 ≤ 2 * D.hs * D.wG
structure PCtx (q : ℕ) (D : PDesc) (p : Pilot.NodesPK.ParamsP) : Prop where
  pq : p.q = q
  pR : p.R = D.R
  pM : p.M = D.M
  pa0 : p.a0 = D.a0
  pn : p.n = D.n
  pn1 : p.n1 = D.n
  phs : p.hs = D.hs
  pm : p.m = [D.m2, D.m3, D.m4, D.m5, D.m6, D.m7]
  pbs : p.bs = [LaneQ.bsk D.a0 2, LaneQ.bsk D.a0 3, LaneQ.bsk D.a0 4, LaneQ.bsk D.a0 5, LaneQ.bsk D.a0 6,
    LaneQ.bsk D.a0 7]
section Ctx
variable {q : ℕ} {D : PDesc} {p : Pilot.NodesPK.ParamsP}
theorem lenP_eq (X : PCtx q D p) {k : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    BridgeP.lenP p k = LaneQ.mlk D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k := by
  unfold BridgeP.lenP
  rw [X.pm, X.pn1]
  interval_cases k <;> rfl
theorem baseP_eq (X : PCtx q D p) {k : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    BridgeP.baseP p k = LaneQ.bsk D.a0 k := by
  unfold BridgeP.baseP
  rw [X.pbs, X.pa0]
  interval_cases k <;> rfl
theorem cntP_eq (X : PCtx q D p) (k x b : ℕ) :
    BridgeP.cntP p k x b = Refined.cnt q (Refined.idx (B := Node.cap) D.R D.M k) (p.t.res.getD x 0) b := by
  unfold BridgeP.cntP
  rw [X.pq, X.pR, X.pM]
end Ctx
end CutSound.PDesc
end
end
section
noncomputable section
namespace CutSound.LinkGT
open Finset CutSound.Signed CutSound.Layout PairTree LinkG
def cycW (h : ℕ) (f g : ℕ → ℤ) (s : ℕ) : ℤ :=
  ∑ d ∈ range h, if d ≤ s then f d * g (Nat.mod (s + h - d) h) else 0
def cycV (h : ℕ) (f g : ℕ → ℤ) (s : ℕ) : ℤ :=
  ∑ d ∈ range h, if s < d then f d * g (Nat.mod (s + h - d) h) else 0
theorem gconv_lo (h : ℕ) (f g : ℕ → ℤ) {s : ℕ} (hs : s < h) : gconv h h f g s = cycW h f g s := by
  have eA0 : gconv h h f g s =
      ∑ d ∈ range (s + 1), (if d < h then f d else 0) * (if s - d < h then g (s - d) else 0) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if i < h then f i else 0) * (if j < h then g j else 0)) s
  have eA1 : ∑ d ∈ range (s + 1), (if d < h then f d else 0) * (if s - d < h then g (s - d) else 0) =
      ∑ d ∈ range (s + 1), (if d ≤ s then f d * g (Nat.mod (s + h - d) h) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < s + 1 := Finset.mem_range.mp hd
    have k1 : Nat.mod (s - d + h) h = Nat.mod (s - d) h := Nat.add_mod_right (s - d) h
    have k2 : Nat.mod (s - d) h = s - d := Nat.mod_eq_of_lt (by omega)
    rw [if_pos (show d < h by omega), if_pos (show s - d < h by omega), if_pos (show d ≤ s by omega),
      show s + h - d = s - d + h by omega, k1, k2]
  have eA2 : ∑ d ∈ range (s + 1), (if d ≤ s then f d * g (Nat.mod (s + h - d) h) else 0) =
      ∑ d ∈ range h, (if d ≤ s then f d * g (Nat.mod (s + h - d) h) else 0) := by
    refine Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro d _ hd
    have hn : ¬ d ≤ s := fun h' => hd (Finset.mem_range.mpr (by omega))
    rw [if_neg hn]
  unfold cycW
  rw [eA0, eA1, eA2]
theorem gconv_hi (h : ℕ) (f g : ℕ → ℤ) {s : ℕ} (hs : s < h) : gconv h h f g (h + s) = cycV h f g s := by
  have eB0 : gconv h h f g (h + s) =
      ∑ d ∈ range (h + s + 1), (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if i < h then f i else 0) * (if j < h then g j else 0)) (h + s)
  have eB1 : ∑ d ∈ range h, (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) =
      ∑ d ∈ range (h + s + 1), (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) := by
    refine Finset.sum_subset (by intro x hx; simp only [Finset.mem_range] at hx ⊢; omega) ?_
    intro d _ hd
    have hn : ¬ d < h := fun h' => hd (Finset.mem_range.mpr h')
    rw [if_neg hn, zero_mul]
  have eB2 : ∑ d ∈ range h, (if d < h then f d else 0) * (if h + s - d < h then g (h + s - d) else 0) =
      ∑ d ∈ range h, (if s < d then f d * g (Nat.mod (s + h - d) h) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < h := Finset.mem_range.mp hd
    rw [if_pos hd']
    by_cases h1 : s < d
    · have k3 : Nat.mod (s + h - d) h = s + h - d := Nat.mod_eq_of_lt (by omega)
      rw [if_pos (show h + s - d < h by omega), if_pos h1, k3, show s + h - d = h + s - d by omega]
    · rw [if_neg (show ¬ h + s - d < h by omega), if_neg h1, mul_zero]
  unfold cycV
  rw [eB0, ← eB1, eB2]
theorem cyc_split (h : ℕ) (f g : ℕ → ℤ) (s : ℕ) : cyc h f g s = cycW h f g s + cycV h f g s := by
  unfold cyc cycW cycV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h1 : d ≤ s
  · rw [if_pos h1, if_neg (show ¬ s < d by omega), add_zero]
  · rw [if_neg h1, if_pos (show s < d by omega), zero_add]
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
theorem cycW_congr (s : ℕ) : ∀ f f' g g' : ℕ → ℤ, (∀ d < h, f d = f' d) → (∀ d < h, g d = g' d) →
    cycW h f g s = cycW h f' g' s := by
  intro f f' g g' hf hg
  unfold cycW
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_range.mp hd
  rw [hf d hd', hg (Nat.mod (s + h - d) h) (Nat.mod_lt _ (by omega))]
theorem cycV_congr (s : ℕ) : ∀ f f' g g' : ℕ → ℤ, (∀ d < h, f d = f' d) → (∀ d < h, g d = g' d) →
    cycV h f g s = cycV h f' g' s := by
  intro f f' g g' hf hg
  unfold cycV
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_range.mp hd
  rw [hf d hd', hg (Nat.mod (s + h - d) h) (Nat.mod_lt _ (by omega))]
theorem cycW_zl (s : ℕ) : ∀ f g : ℕ → ℤ, (∀ d < h, f d = 0) → cycW h f g s = 0 := by
  intro f g hf
  unfold cycW
  exact Finset.sum_eq_zero (fun d hd => by rw [hf d (Finset.mem_range.mp hd), zero_mul, ite_self])
theorem cycW_zr (s : ℕ) : ∀ f g : ℕ → ℤ, (∀ d < h, g d = 0) → cycW h f g s = 0 := by
  intro f g hg
  unfold cycW
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have hd' := Finset.mem_range.mp hd
  rw [hg (Nat.mod (s + h - d) h) (Nat.mod_lt _ (by omega)), mul_zero, ite_self]
theorem cycV_zl (s : ℕ) : ∀ f g : ℕ → ℤ, (∀ d < h, f d = 0) → cycV h f g s = 0 := by
  intro f g hf
  unfold cycV
  exact Finset.sum_eq_zero (fun d hd => by rw [hf d (Finset.mem_range.mp hd), zero_mul, ite_self])
theorem cycV_zr (s : ℕ) : ∀ f g : ℕ → ℤ, (∀ d < h, g d = 0) → cycV h f g s = 0 := by
  intro f g hg
  unfold cycV
  refine Finset.sum_eq_zero (fun d hd => ?_)
  have hd' := Finset.mem_range.mp hd
  rw [hg (Nat.mod (s + h - d) h) (Nat.mod_lt _ (by omega)), mul_zero, ite_self]
theorem prod_link_gen (Φ : (ℕ → ℤ) → (ℕ → ℤ) → ℤ)
    (hc : ∀ f f' g g' : ℕ → ℤ, (∀ d < h, f d = f' d) → (∀ d < h, g d = g' d) → Φ f g = Φ f' g')
    (hl : ∀ f g : ℕ → ℤ, (∀ d < h, f d = 0) → Φ f g = 0) (hr : ∀ f g : ℕ → ℤ, (∀ d < h, g d = 0) → Φ f g = 0)
    {c1 c2 : G → ℤ} {F H : G → ℕ → ℕ} {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH)
    {a b : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (ra : ∀ l < La, ∀ s < h, a l s = prjc S c1 F (bF + l) s)
    (rb : ∀ l < Lb, ∀ s < h, b l s = prjc S c2 H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) :
    ∑ p ∈ antidiagonal L, (if p.1 < La ∧ p.2 < Lb then Φ (a p.1) (b p.2) else 0) =
      ∑ q ∈ antidiagonal (bF + bH + L), Φ (fun d => prjc S c1 F q.1 d) (fun d => prjc S c2 H q.2 d) := by
  refine Eq.trans ?_ (adshift2 (fun i j => Φ (fun d => prjc S c1 F i d) (fun d => prjc S c2 H j d))
    bF bH L ?_).symm
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    show (if p.1 < La ∧ p.2 < Lb then Φ (a p.1) (b p.2) else 0) =
      Φ (fun d => prjc S c1 F (bF + p.1) d) (fun d => prjc S c2 H (bH + p.2) d)
    by_cases h1 : p.1 < La ∧ p.2 < Lb
    · rw [if_pos h1]
      exact hc _ _ _ _ (fun d hd => ra p.1 h1.1 d hd) (fun d hd => rb p.2 h1.2 d hd)
    · rw [if_neg h1]
      by_cases h2 : p.1 < La
      · have h3 : Lb ≤ p.2 := by
          by_contra h4
          exact h1 ⟨h2, by omega⟩
        exact (hr _ _ (fun d _ => prjc_zero_of (tH p.2 h3 (by omega)) d)).symm
      · exact (hl _ _ (fun d _ => prjc_zero_of (tF p.1 (by omega) (by omega)) d)).symm
  · intro i j hij
    show Φ (fun d => prjc S c1 F i d) (fun d => prjc S c2 H j d) = 0
    rcases hij with h1 | h1
    · exact hl _ _ (fun d _ => prjc_zero_of (lF i h1) d)
    · exact hr _ _ (fun d _ => prjc_zero_of (lH j h1) d)
theorem ucv_lo_link {c1 c2 : G → ℤ} {F H : G → ℕ → ℕ} {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH)
    {a b : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (ra : ∀ l < La, ∀ s < h, a l s = prjc S c1 F (bF + l) s)
    (rb : ∀ l < Lb, ∀ s < h, b l s = prjc S c2 H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    ucv h La Lb a b L s =
      ∑ q ∈ antidiagonal (bF + bH + L), cycW h (fun d => prjc S c1 F q.1 d) (fun d => prjc S c2 H q.2 d) s := by
  have e : ucv h La Lb a b L s =
      ∑ p ∈ antidiagonal L, (if p.1 < La ∧ p.2 < Lb then cycW h (a p.1) (b p.2) s else 0) := by
    show (∑ p ∈ antidiagonal L, if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) s else 0) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : p.1 < La ∧ p.2 < Lb
    · rw [if_pos hc, if_pos hc]
      exact gconv_lo h _ _ hs
    · rw [if_neg hc, if_neg hc]
  rw [e]
  exact prod_link_gen (fun f g => cycW h f g s) (cycW_congr s) (cycW_zl s) (cycW_zr s) lF lH ra rb tF tH
theorem ucv_hi_link {c1 c2 : G → ℤ} {F H : G → ℕ → ℕ} {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH)
    {a b : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (ra : ∀ l < La, ∀ s < h, a l s = prjc S c1 F (bF + l) s)
    (rb : ∀ l < Lb, ∀ s < h, b l s = prjc S c2 H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    ucv h La Lb a b L (h + s) =
      ∑ q ∈ antidiagonal (bF + bH + L), cycV h (fun d => prjc S c1 F q.1 d) (fun d => prjc S c2 H q.2 d) s := by
  have e : ucv h La Lb a b L (h + s) =
      ∑ p ∈ antidiagonal L, (if p.1 < La ∧ p.2 < Lb then cycV h (a p.1) (b p.2) s else 0) := by
    show (∑ p ∈ antidiagonal L, if p.1 < La ∧ p.2 < Lb then gconv h h (a p.1) (b p.2) (h + s) else 0) = _
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hc : p.1 < La ∧ p.2 < Lb
    · rw [if_pos hc, if_pos hc]
      exact gconv_hi h _ _ hs
    · rw [if_neg hc, if_neg hc]
  rw [e]
  exact prod_link_gen (fun f g => cycV h f g s) (cycV_congr s) (cycV_zl s) (cycV_zr s) lF lH ra rb tF tH
end Gen
end CutSound.LinkGT
end
end
section
noncomputable section
namespace CutSound.ChainLinkT
open Finset CutSound.Signed CutSound.Layout PairTree LinkG LinkGT ChainLinkG ChainLinkCG
theorem carry_iff {a c b h : ℕ} (ha : a < h) (hc : c < h) (e : Nat.mod (a + c) h = b) : a + c < h ↔ a ≤ b := by
  rw [mod_split (show a + c < h + h by omega)] at e
  split_ifs at e with h1 <;> constructor <;> intro _ <;> omega
section Gen
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ} {S : Slot G h}
abbrev RuleT (S : Slot G h) (a1 a2 a3 b1 b2 b3 : ℤ) (cr ci c : G → ℤ) : Prop :=
  ∀ y z, c (y * z) = if S.sl y + S.sl z < h then
      a1 * (cr y * cr z) + a2 * (cr y * ci z + ci y * cr z) + a3 * (ci y * ci z)
    else b1 * (cr y * cr z) + b2 * (cr y * ci z + ci y * cr z) + b3 * (ci y * ci z)
theorem prjc_cutW (b : ℕ) (c : G → ℤ) (F : G → ℕ → ℕ) (j d : ℕ) :
    prjc S (fun y => if S.sl y ≤ b then c y else 0) F j d = if d ≤ b then prjc S c F j d else 0 := by
  show (∑ x ∈ univ.filter (fun x : G => S.sl x = d), (if S.sl x ≤ b then c x else 0) * (F x j : ℤ)) =
    if d ≤ b then ∑ x ∈ univ.filter (fun x : G => S.sl x = d), c x * (F x j : ℤ) else 0
  by_cases hd : d ≤ b
  · rw [if_pos hd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, if_pos hd]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, if_neg hd, zero_mul]
theorem prjc_cutV (b : ℕ) (c : G → ℤ) (F : G → ℕ → ℕ) (j d : ℕ) :
    prjc S (fun y => if b < S.sl y then c y else 0) F j d = if b < d then prjc S c F j d else 0 := by
  show (∑ x ∈ univ.filter (fun x : G => S.sl x = d), (if b < S.sl x then c x else 0) * (F x j : ℤ)) =
    if b < d then ∑ x ∈ univ.filter (fun x : G => S.sl x = d), c x * (F x j : ℤ) else 0
  by_cases hd : b < d
  · rw [if_pos hd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, if_pos hd]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, if_neg hd, zero_mul]
theorem cycW_cut (b : ℕ) (c1 c2 : G → ℤ) (F H : G → ℕ → ℕ) (j1 j2 : ℕ) :
    cycW h (fun d => prjc S c1 F j1 d) (fun d => prjc S c2 H j2 d) b =
      cyc h (fun d => prjc S (fun y => if S.sl y ≤ b then c1 y else 0) F j1 d) (fun d => prjc S c2 H j2 d) b := by
  simp only [cycW, cyc]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [prjc_cutW]
  by_cases hd : d ≤ b
  · rw [if_pos hd, if_pos hd]
  · rw [if_neg hd, if_neg hd, zero_mul]
theorem cycV_cut (b : ℕ) (c1 c2 : G → ℤ) (F H : G → ℕ → ℕ) (j1 j2 : ℕ) :
    cycV h (fun d => prjc S c1 F j1 d) (fun d => prjc S c2 H j2 d) b =
      cyc h (fun d => prjc S (fun y => if b < S.sl y then c1 y else 0) F j1 d) (fun d => prjc S c2 H j2 d) b := by
  simp only [cycV, cyc]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [prjc_cutV]
  by_cases hd : b < d
  · rw [if_pos hd, if_pos hd]
  · rw [if_neg hd, if_neg hd, zero_mul]
theorem prjc_ruleT {a1 a2 a3 b1 b2 b3 : ℤ} {cr ci c : G → ℤ} (hc : RuleT S a1 a2 a3 b1 b2 b3 cr ci c)
    (F H : G → ℕ → ℕ) (L b : ℕ) (hb : b < h) :
    prjc S c (cconv F H) L b = ∑ p ∈ antidiagonal L,
      (a1 * cycW h (fun d => prjc S cr F p.1 d) (fun d => prjc S cr H p.2 d) b +
        a2 * (cycW h (fun d => prjc S cr F p.1 d) (fun d => prjc S ci H p.2 d) b +
          cycW h (fun d => prjc S ci F p.1 d) (fun d => prjc S cr H p.2 d) b) +
        a3 * cycW h (fun d => prjc S ci F p.1 d) (fun d => prjc S ci H p.2 d) b +
      (b1 * cycV h (fun d => prjc S cr F p.1 d) (fun d => prjc S cr H p.2 d) b +
        b2 * (cycV h (fun d => prjc S cr F p.1 d) (fun d => prjc S ci H p.2 d) b +
          cycV h (fun d => prjc S ci F p.1 d) (fun d => prjc S cr H p.2 d) b) +
        b3 * cycV h (fun d => prjc S ci F p.1 d) (fun d => prjc S ci H p.2 d) b)) := by
  rw [prjc_cconv]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cycW_cut, cycW_cut, cycW_cut, cycW_cut, cycV_cut, cycV_cut, cycV_cut, cycV_cut,
    cyc_prjc, cyc_prjc, cyc_prjc, cyc_prjc, cyc_prjc, cyc_prjc, cyc_prjc, cyc_prjc]
  have e : ∀ y z : G, (if S.sl (y * z) = b then c (y * z) * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) =
      a1 * (if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if S.sl y ≤ b then cr y else 0) * cr z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
        a2 * ((if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if S.sl y ≤ b then cr y else 0) * ci z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
          (if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if S.sl y ≤ b then ci y else 0) * cr z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0)) +
        a3 * (if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if S.sl y ≤ b then ci y else 0) * ci z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
      (b1 * (if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if b < S.sl y then cr y else 0) * cr z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
        b2 * ((if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if b < S.sl y then cr y else 0) * ci z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0) +
          (if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if b < S.sl y then ci y else 0) * cr z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0)) +
        b3 * (if S.sl z = Nat.mod (b + h - S.sl y) h then
          (if b < S.sl y then ci y else 0) * ci z * ((F y p.1 : ℤ) * (H z p.2 : ℤ)) else 0)) := by
    intro y z
    have q := slotH (S.lt y) (S.lt z) hb
    rw [S.hom, hc y z]
    by_cases h1 : Nat.mod (S.sl y + S.sl z) h = b
    · have hC := q.mp h1
      have hk := carry_iff (S.lt y) (S.lt z) h1
      rw [if_pos h1]
      simp only [if_pos hC]
      by_cases h2 : S.sl y ≤ b
      · simp only [if_pos (hk.mpr h2), if_pos h2, if_neg (show ¬ b < S.sl y by omega)]
        ring
      · simp only [if_neg (show ¬ (S.sl y + S.sl z < h) from fun e => h2 (hk.mp e)), if_neg h2,
          if_pos (show b < S.sl y by omega)]
        ring
    · have hC : ¬ S.sl z = Nat.mod (b + h - S.sl y) h := fun e => h1 (q.mpr e)
      rw [if_neg h1]
      simp only [if_neg hC]
      ring
  simp only [e, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
def rmulT (h La Lb : ℕ) (a1 a2 a3 b1 b2 b3 : ℤ) (ar ai br bi : ℕ → ℕ → ℤ) (l s : ℕ) : ℤ :=
  if 1 ≤ l then
    a1 * ucv h La Lb ar br (l - 1) s + a2 * (ucv h La Lb ar bi (l - 1) s + ucv h La Lb ai br (l - 1) s) +
      a3 * ucv h La Lb ai bi (l - 1) s +
    (b1 * ucv h La Lb ar br (l - 1) (h + s) +
      b2 * (ucv h La Lb ar bi (l - 1) (h + s) + ucv h La Lb ai br (l - 1) (h + s)) +
      b3 * ucv h La Lb ai bi (l - 1) (h + s))
  else 0
theorem rule_linkT {a1 a2 a3 b1 b2 b3 : ℤ} {cr ci c : G → ℤ} (hc : RuleT S a1 a2 a3 b1 b2 b3 cr ci c)
    {F H : G → ℕ → ℕ} {bF bH : ℕ} (lF : Low F bF) (lH : Low H bH) {ar ai br bi : ℕ → ℕ → ℤ} {La Lb L : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s)
    (tF : ∀ l, La ≤ l → l ≤ L → ∀ x, F x (bF + l) = 0)
    (tH : ∀ l, Lb ≤ l → l ≤ L → ∀ x, H x (bH + l) = 0) {s : ℕ} (hs : s < h) :
    rmulT h La Lb a1 a2 a3 b1 b2 b3 ar ai br bi (L + 1) s = prjc S c (cconv F H) (bF + bH + L) s := by
  unfold rmulT
  rw [if_pos (show 1 ≤ L + 1 by omega), Nat.add_sub_cancel,
    ucv_lo_link lF lH rar rbr tF tH hs, ucv_lo_link lF lH rar rbi tF tH hs, ucv_lo_link lF lH rai rbr tF tH hs,
    ucv_lo_link lF lH rai rbi tF tH hs, ucv_hi_link lF lH rar rbr tF tH hs, ucv_hi_link lF lH rar rbi tF tH hs,
    ucv_hi_link lF lH rai rbr tF tH hs, ucv_hi_link lF lH rai rbi tF tH hs,
    prjc_ruleT hc F H (bF + bH + L) s hs]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
theorem rep_rfoldT {a1 a2 a3 b1 b2 b3 : ℤ} {cr ci c : G → ℤ} (hc : RuleT S a1 a2 a3 b1 b2 b3 cr ci c)
    {F H K : G → ℕ → ℕ} {bF bH B : ℕ} (hK : ∀ x i, K x i = cconv F H x i) (hB : B + 1 = bF + bH)
    (lF : Low F bF) (lH : Low H bH) {ar ai br bi : ℕ → ℕ → ℤ} {La Lb m : ℕ}
    (rar : ∀ l < La, ∀ s < h, ar l s = prjc S cr F (bF + l) s)
    (rai : ∀ l < La, ∀ s < h, ai l s = prjc S ci F (bF + l) s)
    (rbr : ∀ l < Lb, ∀ s < h, br l s = prjc S cr H (bH + l) s)
    (rbi : ∀ l < Lb, ∀ s < h, bi l s = prjc S ci H (bH + l) s) (hmA : m ≤ La + 1)
    (tH : ∀ l, Lb ≤ l → l + 2 ≤ m → ∀ x, H x (bH + l) = 0) :
    ∀ l < m, ∀ s < h, rmulT h La Lb a1 a2 a3 b1 b2 b3 ar ai br bi l s = prjc S c K (B + l) s := by
  have lK : Low K (B + 1) := by
    intro j hj x
    rw [hK]
    exact cconv_low lF lH j (by omega) x
  have hK' : K = cconv F H := funext fun x => funext fun i => hK x i
  refine rep_succ (X := rmulT h La Lb a1 a2 a3 b1 b2 b3 ar ai br bi) lK ?_ ?_
  · intro s _
    unfold rmulT
    rw [if_neg (show ¬ 1 ≤ 0 by omega)]
  · intro L hL s hs
    rw [rule_linkT (L := L) hc lF lH rar rai rbr rbi (fun l h1 h2 => absurd h1 (by omega))
      (fun l h1 h2 x => tH l h1 (by omega) x) hs, show B + 1 + L = bF + bH + L by omega, hK']
theorem lev2_ruleT {a1 a2 a3 b1 b2 b3 : ℤ} {cr ci c : G → ℤ} (hc : RuleT S a1 a2 a3 b1 b2 b3 cr ci c)
    {P0 W R1 F2 : G → ℕ → ℕ} (hpair : ∀ x i, F2 x i = cconv P0 W x i + cconv R1 (lshift R1) x i)
    {a0 n0 nw nr : ℕ} (l0 : Low P0 a0) (lw : Low W a0) (lr : Low R1 a0) (h0 : High P0 a0 n0)
    (hw : High W a0 nw) (hR : High R1 a0 nr) {pr pi wr wi rr ri : ℕ → ℕ → ℤ}
    (rpr : ∀ l < n0, ∀ s < h, pr l s = prjc S cr P0 (a0 + l) s)
    (rpi : ∀ l < n0, ∀ s < h, pi l s = prjc S ci P0 (a0 + l) s)
    (rwr : ∀ l < nw, ∀ s < h, wr l s = prjc S cr W (a0 + l) s)
    (rwi : ∀ l < nw, ∀ s < h, wi l s = prjc S ci W (a0 + l) s)
    (rrr : ∀ l < nr, ∀ s < h, rr l s = prjc S cr R1 (a0 + l) s)
    (rri : ∀ l < nr, ∀ s < h, ri l s = prjc S ci R1 (a0 + l) s) (L : ℕ) {s : ℕ} (hs : s < h) :
    rmulT h n0 nw a1 a2 a3 b1 b2 b3 pr pi wr wi (L + 1) s +
        rmulT h nr (1 + nr) a1 a2 a3 b1 b2 b3 rr ri (lsh rr) (lsh ri) (L + 1) s =
      prjc S c F2 (a0 + a0 + L) s := by
  have hF : F2 = fun x i => cconv P0 W x i + cconv R1 (lshift R1) x i := by
    funext x i
    exact hpair x i
  have lls : Low (lshift R1) a0 := low_mono (lshift_low lr) (by omega)
  rw [hF, prjc_add,
    rule_linkT hc l0 lw rpr rpi rwr rwi (fun l h1 _ x => h0 l h1 x) (fun l h1 _ x => hw l h1 x) hs,
    rule_linkT hc lr lls rrr rri (rep_lsh lr rrr) (rep_lsh lr rri) (fun l h1 _ x => hR l h1 x)
      (fun l h1 _ x => lshift_high hR l h1 x) hs]
end Gen
end CutSound.ChainLinkT
end
end
