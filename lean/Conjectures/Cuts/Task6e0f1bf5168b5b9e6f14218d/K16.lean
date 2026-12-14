import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K01
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MThr
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K02
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Mathlib.Analysis.Complex.Exponential
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd95
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd55
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd77
section
noncomputable section
namespace CutSound.NdRec1G
open Finset CutSound.Word
theorem pair_lt {x y : ℕ} (hx : x < 2 ^ 128) (hy : y < 2 ^ 128) : x + (y <<< 128) < 2 ^ 256 :=
  calc x + (y <<< 128) < 2 ^ (128 + 128) := PagesU1.add_shl_lt hx hy
    _ = 2 ^ 256 := by norm_num
theorem catW_range_lt (hs : ℕ) (F : ℕ → ℕ) (hF : ∀ b < hs, F b < 2 ^ 256) :
    Pilot.NodesU.catW 256 ((List.range hs).map F) < 2 ^ (256 * hs) := by
  have h := PagesPKRec.catW_lt 256 ((List.range hs).map F) (by
    intro x hx
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hx
    rw [← e]
    exact hF b (List.mem_range.mp hb))
  rw [List.length_map, List.length_range] at h
  exact h
abbrev RB (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) (t : Pilot.NodesL.Tab) (j : ℕ) : ℕ :=
  Pilot.NodesPK.rec1 (p.lb.getD j 0) p.hs (p.w.getD j 0) p.n1 (t.biasA j) (p.pos1.getD j true)
    (((p.outs o).getD j []).getD 0 0)
theorem box_of {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab} {R1s : List ℕ}
    {i j1 j2 v W hs n1 lb1 w1 b1 lb2 w2 b2 A1 A2 : ℕ} {s1 s2 : Bool}
    (hv : v = Pilot.NodesU.catW W
      [Pilot.NodesPK.rec1 lb1 hs w1 n1 b1 s1 A1, Pilot.NodesPK.rec1 lb2 hs w2 n1 b2 s2 A2])
    (hRv : R1s.getD i 0 = v) (hW : 256 * p.hs = W) (hhs : p.hs = hs) (hn1 : p.n1 = n1)
    (hlb1 : p.lb.getD j1 0 = lb1) (hw1 : p.w.getD j1 0 = w1) (hb1 : t.biasA j1 = b1)
    (hs1 : p.pos1.getD j1 true = s1) (hA1 : ((p.outs o).getD j1 []).getD 0 0 = A1)
    (hlb2 : p.lb.getD j2 0 = lb2) (hw2 : p.w.getD j2 0 = w2) (hb2 : t.biasA j2 = b2)
    (hs2 : p.pos1.getD j2 true = s2) (hA2 : ((p.outs o).getD j2 []).getD 0 0 = A2) :
    R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [RB p o t j1, RB p o t j2] := by
  rw [hRv, hv]
  unfold RB
  rw [hW, hhs, hn1, hlb1, hw1, hb1, hs1, hA1, hlb2, hw2, hb2, hs2, hA2]
section Ctx
variable {q : ℕ} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR} {t : Pilot.NodesL.Tab}
  {pP : Pilot.NodesPK.PlanP} {P : PagesQ9.Plan} {Kc KA : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}
set_option maxHeartbeats 1000000 in
theorem rec1_lt (C : NdG.NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {j : ℕ}
    (hj : j < t.J) :
    Pilot.NodesPK.rec1 (p.lb.getD j 0) p.hs (p.w.getD j 0) p.n1 (t.biasA j) (p.pos1.getD j true)
      (((p.outs o).getD j []).getD 0 0) < 2 ^ (256 * p.hs) := by
  have hA := hl.one j (by rw [C.ht]; exact hj)
  unfold BridgeP.vOne at hA
  have hw := C.hw j hj
  have hsm := fun b' : ℕ => NdRecG.dsum_lt (c := p.n1)
    (fun l => (d j 1 l b' + ((t.biasA j * 2 ^ (p.w.getD j 0 - 1) : ℕ) : ℤ)).toNat)
    (fun l => NdG.dig1_lt C hl hj l b') C.hn19 (by omega) hw.2
  have hr := PagesPKRec2.rec1_eq2 (lb := p.lb.getD j 0) (hs := p.hs) (w := p.w.getD j 0) (Kc := Kc) (n1 := p.n1)
    (bias := t.biasA j) (pos := p.pos1.getD j true)
    (A := ((p.outs o).getD j []).getD 0 0) (f := d j 1)
    (by omega) C.hKc C.hhs (C.hlbw j hj) (fun l hl' b' hb' => NdG.dig1_ok C hl hj hl' hb') hA
    (fun b' _ => (hsm b').1) (fun b' _ => (hsm b').2.1)
  rw [hr]
  exact catW_range_lt p.hs _ (fun b _ => pair_lt (hsm b).2.2.1 (hsm b).2.2.2)
theorem rec1_pair (C : NdG.NdCtx q p t pP P Kc KA) (hl : BridgeP.LanesOKP p (p.outs o) d) {R1s : List ℕ}
    {i j1 j2 : ℕ} (hj1 : j1 < t.J) (hj2 : j2 < t.J)
    (hs1 : pP.src1.getD j1 (0, 0) = (i, 0)) (hs2 : pP.src1.getD j2 (0, 0) = (i, 1)) (hpH : pP.hs = p.hs)
    (hR : R1s.getD i 0 = Pilot.NodesU.catW (256 * p.hs) [RB p o t j1, RB p o t j2]) :
    NdG.REC1 p o t pP R1s j1 ∧ NdG.REC1 p o t pP R1s j2 := by
  have hx : ∀ x ∈ [RB p o t j1, RB p o t j2], x < 2 ^ (256 * p.hs) := by
    intro x hx
    rcases List.mem_cons.mp hx with e | hx2
    · rw [e]
      exact rec1_lt C hl hj1
    · rcases List.mem_cons.mp hx2 with e | hx3
      · rw [e]
        exact rec1_lt C hl hj2
      · simp at hx3
  refine ⟨?_, ?_⟩
  · unfold NdG.REC1
    rw [hs1, hpH]
    show Pilot.NodesU.fld (256 * p.hs) 0 (R1s.getD i 0) = _
    rw [hR, PagesU1.fld_catW (i := 0) hx (by simp), List.getD_cons_zero]
  · unfold NdG.REC1
    rw [hs2, hpH]
    show Pilot.NodesU.fld (256 * p.hs) 1 (R1s.getD i 0) = _
    rw [hR, PagesU1.fld_catW (i := 1) hx (by simp), List.getD_cons_succ, List.getD_cons_zero]
end Ctx
end CutSound.NdRec1G
end
end
section
namespace CutSound.EdgeG
open Finset CutSound.Word CutSound.SwarWord
def scale (P : ℕ) : ℕ := 1 <<< P
def one (P : ℕ) : ℕ × ℕ := (scale P, scale P)
def unit (s : ℕ) : ℕ × ℕ := (s, s+1)
def mul (P : ℕ) (p r : ℕ × ℕ) : ℕ × ℕ := (p.1*r.1/scale P, (p.2*r.2+scale P-1)/scale P)
def descend (P s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => one P
  | k+1, j =>
    if j = 0 then one P else
    let p := descend P s k (j/2)
    let sq := mul P p p
    if Nat.mod j 2 = 0 then sq else mul P sq (unit s)
def atIdx (P s j : ℕ) : ℕ × ℕ := descend P s 40 j
def up (P v : ℕ) : ℕ := (v + scale P - 1)/scale P
def isExact (P : ℕ) (p : ℕ × ℕ) : Bool := up P p.1 == up P p.2
def edgeOk (P s j v : ℕ) : Bool := isExact P (atIdx P s j) && up P (atIdx P s j).1 == v
theorem scale_eq (P : ℕ) : scale P = 2^P := Nat.one_shiftLeft P
theorem scale_pos (P : ℕ) : 0 < scale P := by rw [scale_eq]; exact Nat.two_pow_pos P
theorem scale_sq (P : ℕ) : scale P * scale P = 2^(2*P) := by rw [scale_eq, ← pow_add, two_mul]
def Covers (P R j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1:ℝ) ≤ (scale P:ℝ) * Real.exp ((j:ℝ)/(R:ℝ)) ∧ (scale P:ℝ) * Real.exp ((j:ℝ)/(R:ℝ)) ≤ p.2
theorem covers_160 (R j : ℕ) (p : ℕ × ℕ) : CutSound.Edge.Covers R j p ↔ Covers 160 R j p := Iff.rfl
theorem cdiv_le (T v n : ℕ) (hT : 0 < T) : (v + (T - 1)) / T ≤ n ↔ v ≤ n * T := by
  have h1 := Nat.div_add_mod' (v + (T - 1)) T
  have h2 := Nat.mod_lt (v + (T - 1)) hT
  constructor
  · intro h
    have := Nat.mul_le_mul_right T h
    omega
  · intro h
    by_contra hc
    have hc' : n + 1 ≤ (v + (T - 1)) / T := by omega
    have := Nat.mul_le_mul_right T hc'
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
theorem up_le (P v n : ℕ) : up P v ≤ n ↔ v ≤ n * scale P := by
  unfold up
  rw [Nat.add_sub_assoc (show 1 ≤ scale P from scale_pos P)]
  exact cdiv_le _ _ _ (scale_pos P)
theorem le_up_mul (P x : ℕ) : x ≤ (x + scale P - 1)/scale P * scale P :=
  (up_le P x (up P x)).mp le_rfl
theorem one_covers (P R : ℕ) : Covers P R 0 (one P) := by norm_num [Covers, one]
theorem covers_le {P R j : ℕ} {p : ℕ × ℕ} (h : Covers P R j p) : p.1 ≤ p.2 := by
  exact_mod_cast h.1.trans h.2
theorem mul_covers {P R a b : ℕ} {p r : ℕ × ℕ} (hp : Covers P R a p) (hr : Covers P R b r) :
    Covers P R (a+b) (mul P p r) := by
  have hs : (0:ℝ) < scale P := by exact_mod_cast scale_pos P
  have low := mul_le_mul hp.1 hr.1 (Nat.cast_nonneg r.1) (mul_nonneg hs.le (Real.exp_pos _).le)
  have high := mul_le_mul hp.2 hr.2 (mul_nonneg hs.le (Real.exp_pos _).le) (Nat.cast_nonneg p.2)
  have l : ((mul P p r).1:ℝ) * scale P ≤ (p.1:ℝ)*r.1 := by
    exact_mod_cast Nat.div_mul_le_self (p.1*r.1) (scale P)
  have u : (p.2:ℝ)*r.2 ≤ ((mul P p r).2:ℝ)*scale P := by
    have h : p.2*r.2 ≤ ((p.2*r.2+scale P-1)/scale P)*scale P := le_up_mul P _
    exact_mod_cast h
  unfold Covers
  rw [Nat.cast_add,add_div,Real.exp_add]
  constructor
  · apply (le_of_mul_le_mul_right · hs)
    exact (l.trans low).trans_eq (by ring)
  · apply (le_of_mul_le_mul_right · hs)
    exact le_trans (le_of_eq (by ring)) (high.trans u)
theorem descend_covers {P R s : ℕ} (hs : Covers P R 1 (unit s)) :
    ∀ (k j : ℕ), j < 2^k → Covers P R j (descend P s k j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hz : j = 0 := by simpa using hj
    subst hz
    exact one_covers P R
  | succ k ih =>
    intro j hj
    have hdiv : Nat.mod j 2 + 2 * (j/2) = j := Nat.mod_add_div j 2
    have hrem : Nat.mod j 2 < 2 := Nat.mod_lt j (by decide)
    have hhalf : j/2 < 2^k := by
      rw [pow_succ] at hj
      omega
    simp only [descend]
    split_ifs with hz hpar
    · subst hz; exact one_covers P R
    · have h := ih (j/2) hhalf
      have h2 := mul_covers h h
      rwa [show j/2+j/2 = j by omega] at h2
    · have h := ih (j/2) hhalf
      have h2 := mul_covers (mul_covers h h) hs
      rwa [show j/2+j/2+1 = j by omega] at h2
theorem atIdx_covers {P R s j : ℕ} (hs : Covers P R 1 (unit s)) (hj : j < 2^40) :
    Covers P R j (atIdx P s j) := descend_covers hs 40 j hj
theorem boundary {P R j : ℕ} {p : ℕ × ℕ} (h : Covers P R j p) (eq : isExact P p = true) (n : ℕ) :
    up P p.1 ≤ n ↔ Real.exp ((j:ℝ)/(R:ℝ)) ≤ n := by
  have hs : (0:ℝ) < scale P := by exact_mod_cast scale_pos P
  have e : up P p.1 = up P p.2 := beq_iff_eq.mp eq
  constructor
  · intro le
    have hn : p.2 ≤ n*scale P := (up_le _ _ _).mp (e ▸ le)
    have hu : (p.2:ℝ) ≤ (n:ℝ)*scale P := by exact_mod_cast hn
    apply (le_of_mul_le_mul_left · hs)
    simpa only [mul_comm (scale P:ℝ) (n:ℝ)] using h.2.trans hu
  · intro le
    apply (up_le _ _ _).mpr
    have hl := h.1.trans (mul_le_mul_of_nonneg_left le hs.le)
    exact_mod_cast (by simpa only [mul_comm (scale P:ℝ) (n:ℝ)] using hl : (p.1:ℝ) ≤ (n:ℝ)*scale P)
theorem index_le {P R j n : ℕ} {p : ℕ × ℕ} (hR : 0 < R) (hp : Covers P R j p)
    (ep : isExact P p = true) (hn : 0 < n) :
    j ≤ CutSound.Edge.logBin R n ↔ up P p.1 ≤ n := by
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have nz := mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n))
  rw [boundary hp ep, ← Real.le_log_iff_exp_le npos, div_le_iff₀ hr, mul_comm (Real.log _)]
  exact Nat.le_floor_iff nz
theorem terminal {P R j : ℕ} {p : ℕ × ℕ} (c : Covers P R j p) (ok : isExact P p = true) :
    up P p.1 = CutSound.Edge.ideal R j := by
  have h := boundary c ok
  exact Nat.le_antisymm ((h _).2 (Nat.le_ceil _)) (Nat.ceil_le.mpr ((h _).1 le_rfl))
theorem edgeOk_sound {P R s j v : ℕ} (hs : Covers P R 1 (unit s)) (hj : j < 2^40)
    (ok : edgeOk P s j v = true) : v = CutSound.Edge.ideal R j := by
  simp only [edgeOk, Bool.and_eq_true, beq_iff_eq] at ok
  have t := terminal (atIdx_covers hs hj) ok.1
  rw [← ok.2]
  exact t
def ceilProd (P x y : ℕ) := (x*y+(2^(2*P)-1))/2^(2*P)
theorem ceilProd_le (P x y n : ℕ) : ceilProd P x y ≤ n ↔ x*y ≤ n*2^(2*P) :=
  cdiv_le _ _ _ (Nat.two_pow_pos _)
theorem ceilProd_lt {P q x y : ℕ} (h : x*y + 2^(2*P) ≤ 2^(2*P+q)) : ceilProd P x y < 2^q := by
  unfold ceilProd
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have e : 2^q * 2^(2*P) = 2^(2*P+q) := by rw [← pow_add, Nat.add_comm]
  have hp := Nat.two_pow_pos (2*P)
  rw [e]
  omega
theorem tight_product {P R a b : ℕ} {p r : ℕ×ℕ}
    (ha : Covers P R a p) (hb : Covers P R b r)
    (eqn : ceilProd P p.1 r.1 = ceilProd P p.2 r.2) :
    ceilProd P p.1 r.1 = CutSound.Edge.ideal R (a+b) := by
  have hT : (0:ℝ) < 2^(2*P) := pow_pos (by norm_num) _
  have eqprod : ((scale P:ℝ)*Real.exp ((a:ℝ)/(R:ℝ)))*((scale P:ℝ)*Real.exp ((b:ℝ)/(R:ℝ))) =
      (2:ℝ)^(2*P) * Real.exp (((a+b:ℕ):ℝ)/(R:ℝ)) := by
    rw [Nat.cast_add,add_div,Real.exp_add]
    have sq : (scale P : ℝ)*scale P=2^(2*P) := by exact_mod_cast scale_sq P
    rw [← sq]
    ring
  have hs0 : (0:ℝ) ≤ scale P := Nat.cast_nonneg _
  have low := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg hs0 (Real.exp_pos _).le)
  have up := mul_le_mul ha.2 hb.2 (mul_nonneg hs0 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  rw [eqprod] at low up
  have eqbound (n : ℕ) : ceilProd P p.1 r.1 ≤ n ↔ Real.exp (((a+b:ℕ):ℝ)/(R:ℝ)) ≤ n := by
    constructor
    · intro h
      have le := (ceilProd_le _ _ _ _).1 (eqn ▸ h)
      have z : (p.2:ℝ)*r.2 ≤ (n:ℝ)*2^(2*P) := by exact_mod_cast le
      apply (le_of_mul_le_mul_left · hT)
      simpa only [mul_comm (n:ℝ) ((2:ℝ)^(2*P))] using up.trans z
    · intro h
      apply (ceilProd_le _ _ _ _).2
      have z := low.trans (mul_le_mul_of_nonneg_left h hT.le)
      exact_mod_cast (by simpa only [mul_comm ((2:ℝ)^(2*P)) (n:ℝ)] using z :
        (p.1:ℝ)*r.1 ≤ (n:ℝ)*2^(2*P))
  exact Nat.le_antisymm ((eqbound _).2 (Nat.le_ceil _)) (Nat.ceil_le.mpr ((eqbound _).1 le_rfl))
def roundW (W n P q micro x : ℕ) : ℕ :=
  ((micro * x + ones W n * lowMask (2*P)) >>> (2*P)) &&& mask W n q
theorem rounded_gen {W n P q x : ℕ} (wp : 0 < W) (hW : 2*P + q ≤ W) (f : ℕ → ℕ)
    (hb : ∀ i < n, f i * x + 2^(2*P) ≤ 2^(2*P+q)) :
    roundW W n P q (packed W n f) x = packed W n (fun i => ceilProd P x (f i)) := by
  have hp := Nat.two_pow_pos (2*P)
  have h2 : 2^(2*P+q) ≤ 2^W := Nat.pow_le_pow_right (by decide) hW
  have fit : Fits W n (fun i => f i * x + (2^(2*P) - 1)) := fun i hi => by
    show f i * x + (2^(2*P) - 1) < 2^W
    have h1 := hb i hi
    omega
  have hsum : packed W n f * x + ones W n * lowMask (2*P) =
      packed W n (fun i => f i * x + (2^(2*P) - 1)) := by
    rw [pack_scale, lowMask_eq, constant_eq _ _ _ wp, pack_add]
  unfold roundW
  rw [hsum]
  change slice W n (2*P) q _ = _
  rw [slice_div wp (2*P) q _ fit hW (fun i hi => by
    show f i * x + (2^(2*P) - 1) < 2^(2*P) * 2^q
    rw [← pow_add]
    have := hb i hi
    omega)]
  apply pack_congr
  intro i _
  rw [ceilProd, Nat.mul_comm x]
theorem tile_sound {R W n j P q : ℕ} (wp : 0 < W) (hW : 2*P + q ≤ W) (b : ℕ → ℕ × ℕ)
    (hb : ∀ i < n, Covers P R i (b i)) {p : ℕ × ℕ} (cp : Covers P R j p)
    (hcap : ∀ i < n, p.2 * (b i).2 + 2^(2*P) ≤ 2^(2*P+q))
    (same : roundW W n P q (packed W n (fun i => (b i).1)) p.1 =
      roundW W n P q (packed W n (fun i => (b i).2)) p.2) :
    roundW W n P q (packed W n (fun i => (b i).1)) p.1 =
      packed W n (fun i => CutSound.Edge.ideal R (j + i)) := by
  have ordp : p.1 ≤ p.2 := covers_le cp
  have ord (i : ℕ) (hi : i < n) : (b i).1 ≤ (b i).2 := covers_le (hb i hi)
  have bu (i : ℕ) (hi : i < n) : (b i).2 * p.2 + 2^(2*P) ≤ 2^(2*P+q) := by
    have h2 := hcap i hi
    rw [Nat.mul_comm p.2] at h2
    exact h2
  have bl (i : ℕ) (hi : i < n) : (b i).1 * p.1 + 2^(2*P) ≤ 2^(2*P+q) := by
    have := Nat.mul_le_mul (ord i hi) ordp
    have h2 := bu i hi
    omega
  have a := rounded_gen wp hW (fun i => (b i).1) bl
  have c := rounded_gen wp hW (fun i => (b i).2) bu
  have eqw := (a.symm.trans same).trans c
  rw [a]
  apply pack_congr
  intro i hi
  have hq : 2^q ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
  have fitA : Fits W n (fun i => ceilProd P p.1 (b i).1) := fun t ht =>
    (ceilProd_lt (by rw [Nat.mul_comm p.1]; exact bl t ht)).trans_le hq
  have fitC : Fits W n (fun i => ceilProd P p.2 (b i).2) := fun t ht =>
    (ceilProd_lt (by rw [Nat.mul_comm p.2]; exact bu t ht)).trans_le hq
  have eqi := congrArg (lane W i) eqw
  rw [lane_word _ _ _ fitA hi, lane_word _ _ _ fitC hi] at eqi
  exact tight_product cp (hb i hi) eqi
def lmul (W P B n Wd a : ℕ) (hi : Bool) : ℕ :=
  (if hi then (Wd * a + ones W n * (scale P - 1)) >>> P else (Wd * a) >>> P) &&& mask W n B
def microPair (W P B s : ℕ) : ℕ → ℕ × ℕ × (ℕ × ℕ)
  | 0 => (scale P, scale P, (s, s+1))
  | k+1 =>
    let r := microPair W P B s k
    let n := 1 <<< k
    (r.1 + (lmul W P B n r.1 r.2.2.1 false <<< (W * n)),
     r.2.1 + (lmul W P B n r.2.1 r.2.2.2 true <<< (W * n)),
     mul P r.2.2 r.2.2)
def microX (W P B s h : ℕ) : ℕ × ℕ :=
  let r := microPair W P B s h
  (r.1 + (r.2.2.1 <<< (W * (1 <<< h))), r.2.1 + (r.2.2.2 <<< (W * (1 <<< h))))
def edgesX (W P B q T s h j0 : ℕ) : Bool × ℕ :=
  let m := microX W P B s h
  let p := atIdx P s j0
  let n := (1 <<< h) + 1
  let a := roundW W n P q m.1 p.1
  (Nat.ble p.2 (1 <<< T) && (a == roundW W n P q m.2 p.2), a)
def pw (P s : ℕ) : ℕ → ℕ × ℕ
  | 0 => unit s
  | k+1 => mul P (pw P s k) (pw P s k)
def mlane (P s : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => one P
  | k+1, i => if i < 2^k then mlane P s k i else mul P (mlane P s k (i - 2^k)) (pw P s k)
def mext (P s h i : ℕ) : ℕ × ℕ := if i < 2^h then mlane P s h i else pw P s h
theorem pw_covers {P R s : ℕ} (hs : Covers P R 1 (unit s)) : ∀ k, Covers P R (2^k) (pw P s k)
  | 0 => by
    show Covers P R (2^0) (unit s)
    rw [pow_zero]; exact hs
  | k+1 => by
    have h := mul_covers (pw_covers hs k) (pw_covers hs k)
    rw [pow_succ, Nat.mul_two]
    exact h
theorem mlane_covers {P R s : ℕ} (hs : Covers P R 1 (unit s)) :
    ∀ k i, i < 2^k → Covers P R i (mlane P s k i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have hz : i = 0 := by simpa using hi
    subst hz
    exact one_covers P R
  | succ k ih =>
    intro i hi
    rw [pow_succ] at hi
    simp only [mlane]
    split_ifs with h
    · exact ih i h
    · have h1 := mul_covers (ih (i - 2^k) (by omega)) (pw_covers hs k)
      rwa [show i - 2^k + 2^k = i by omega] at h1
theorem mext_covers {P R s h : ℕ} (hs : Covers P R 1 (unit s)) (i : ℕ) (hi : i < 2^h + 1) :
    Covers P R i (mext P s h i) := by
  unfold mext
  split_ifs with h1
  · exact mlane_covers hs h i h1
  · rw [show i = 2^h by omega]; exact pw_covers hs h
theorem mul_hi_le {P : ℕ} {p r : ℕ × ℕ} {A Bd : ℕ} (hp : p.2 ≤ A) (hr : r.2 ≤ Bd) :
    (mul P p r).2 ≤ (A*Bd+scale P-1)/scale P :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.mul_le_mul hp hr) _) _)
def mhi (P s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale P, s+1)
  | k+1 => (max (mhi P s k).1 (((mhi P s k).1*(mhi P s k).2+scale P-1)/scale P),
      ((mhi P s k).2*(mhi P s k).2+scale P-1)/scale P)
theorem mhi_spec (P s : ℕ) :
    ∀ k, (pw P s k).2 ≤ (mhi P s k).2 ∧ ∀ i < 2^k, (mlane P s k i).2 ≤ (mhi P s k).1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    intro i hi
    have hz : i = 0 := by simpa using hi
    subst hz
    exact le_refl _
  | succ k ih =>
    refine ⟨mul_hi_le ih.1 ih.1, ?_⟩
    intro i hi
    rw [pow_succ] at hi
    simp only [mlane, mhi]
    split_ifs with h
    · exact (ih.2 i h).trans (le_max_left _ _)
    · exact (mul_hi_le (ih.2 (i - 2^k) (by omega)) ih.1).trans (le_max_right _ _)
theorem mhi_scale (P s : ℕ) : ∀ k, scale P ≤ (mhi P s k).1 := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact ih.trans (le_max_left _ _)
theorem mhi_succ1 (P s k : ℕ) : (mhi P s k).1 ≤ (mhi P s (k+1)).1 := le_max_left _ _
theorem mhi_succ2 (P s k : ℕ) : (mhi P s k).2 ≤ (mhi P s (k+1)).1 := by
  have hH := mhi_scale P s k
  have hsp := scale_pos P
  have h1 : scale P * (mhi P s k).2 ≤ (mhi P s k).1 * (mhi P s k).2 := Nat.mul_le_mul_right _ hH
  have h2 : (mhi P s k).2 = scale P * (mhi P s k).2 / scale P := (Nat.mul_div_cancel_left _ hsp).symm
  have h3 : scale P * (mhi P s k).2 / scale P ≤
      ((mhi P s k).1 * (mhi P s k).2 + scale P - 1) / scale P :=
    Nat.div_le_div_right (by omega)
  have h4 : ((mhi P s k).1 * (mhi P s k).2 + scale P - 1) / scale P ≤ (mhi P s (k+1)).1 :=
    le_max_right _ _
  calc (mhi P s k).2 = scale P * (mhi P s k).2 / scale P := h2
    _ ≤ ((mhi P s k).1 * (mhi P s k).2 + scale P - 1) / scale P := h3
    _ ≤ (mhi P s (k+1)).1 := h4
theorem mhi_mono (P s : ℕ) {k h : ℕ} (hk : k ≤ h) : (mhi P s k).1 ≤ (mhi P s h).1 := by
  induction h with
  | zero => rw [show k = 0 by omega]
  | succ h ih =>
    rcases Nat.lt_or_ge k (h+1) with hlt | hge
    · exact (ih (by omega)).trans (mhi_succ1 P s h)
    · rw [show k = h + 1 by omega]
theorem lmul_false (W P B n Wd a : ℕ) : lmul W P B n Wd a false = slice W n P B (Wd * a) := by
  rw [lmul, if_neg Bool.false_ne_true]
  rfl
theorem lmul_true (W P B n Wd a : ℕ) :
    lmul W P B n Wd a true = slice W n P B (Wd * a + ones W n * (scale P - 1)) := by
  rw [lmul, if_pos rfl]
  rfl
theorem lmul_lo {W P B : ℕ} (wp : 0 < W) (hPB : P + B ≤ W) (n a : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i * a < 2^(P+B)) :
    lmul W P B n (packed W n f) a false = packed W n (fun i => f i * a / scale P) := by
  have fit : Fits W n (fun i => f i * a) := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hPB)
  rw [lmul_false, pack_scale, slice_div wp P B _ fit hPB
    (fun i hi => by rw [← pow_add]; exact hf i hi), scale_eq]
theorem lmul_hi {W P B : ℕ} (wp : 0 < W) (hPB : P + B ≤ W) (n a : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i * a + (scale P - 1) < 2^(P+B)) :
    lmul W P B n (packed W n f) a true = packed W n (fun i => (f i * a + scale P - 1) / scale P) := by
  have fit : Fits W n (fun i => f i * a + (scale P - 1)) := fun i hi =>
    (hf i hi).trans_le (Nat.pow_le_pow_right (by decide) hPB)
  have hsum : packed W n f * a + ones W n * (scale P - 1) =
      packed W n (fun i => f i * a + (scale P - 1)) := by
    rw [pack_scale, constant_eq _ _ _ wp, pack_add]
  rw [lmul_true, hsum, slice_div wp P B _ fit hPB
    (fun i hi => by rw [← pow_add]; exact hf i hi), scale_eq]
  apply pack_congr
  intro i _
  rw [Nat.add_sub_assoc (Nat.one_le_two_pow)]
theorem lane_bound {P R s h H : ℕ} (hs : Covers P R 1 (unit s)) (hb : (mhi P s h).1 ≤ 2^H)
    {k i : ℕ} (hk : k ≤ h) (hi : i < 2^k) :
    (mlane P s k i).1 ≤ 2^H ∧ (mlane P s k i).2 ≤ 2^H := by
  have h2 := ((mhi_spec P s k).2 i hi).trans ((mhi_mono P s hk).trans hb)
  exact ⟨(covers_le (mlane_covers hs k i hi)).trans h2, h2⟩
theorem pw_bound {P R s h H : ℕ} (hs : Covers P R 1 (unit s)) (hb : (mhi P s h).1 ≤ 2^H)
    {k : ℕ} (hk : k < h) : (pw P s k).1 ≤ 2^H ∧ (pw P s k).2 ≤ 2^H := by
  have h2 := (mhi_spec P s k).1.trans
    ((mhi_succ2 P s k).trans ((mhi_mono P s (show k + 1 ≤ h from hk)).trans hb))
  exact ⟨(covers_le (pw_covers hs k)).trans h2, h2⟩
theorem prod_small {P B H x y : ℕ} (hlm : 2^H * 2^H + 2^P ≤ 2^(P+B)) (hx : x ≤ 2^H)
    (hy : y ≤ 2^H) : x * y + (scale P - 1) < 2^(P+B) := by
  have h := Nat.mul_le_mul hx hy
  have hs : scale P - 1 < 2^P := by
    rw [scale_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  omega
theorem microPair_eq {W P B R s h H : ℕ} (hs : Covers P R 1 (unit s)) (wp : 0 < W)
    (hPB : P + B ≤ W) (hlm : 2^H * 2^H + 2^P ≤ 2^(P+B)) (hb : (mhi P s h).1 ≤ 2^H) :
    ∀ k ≤ h, microPair W P B s k = (packed W (2^k) (fun i => (mlane P s k i).1),
      packed W (2^k) (fun i => (mlane P s k i).2), pw P s k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [microPair, packed, word, mlane, one, pw, unit]
  | succ k ih =>
    intro hk
    have hr := ih (by omega)
    have hpw := pw_bound hs hb (k := k) (by omega)
    have hl : ∀ i < 2^k, (mlane P s k i).1 ≤ 2^H ∧ (mlane P s k i).2 ≤ 2^H :=
      fun i hi => lane_bound hs hb (by omega) hi
    have hlo := lmul_lo wp hPB (2^k) (pw P s k).1 (fun i => (mlane P s k i).1)
      (fun i hi => lt_of_le_of_lt (Nat.le_add_right _ _) (prod_small hlm (hl i hi).1 hpw.1))
    have hhi := lmul_hi wp hPB (2^k) (pw P s k).2 (fun i => (mlane P s k i).2)
      (fun i hi => prod_small hlm (hl i hi).2 hpw.2)
    have e2 : 2^(k+1) = 2^k + 2^k := by rw [pow_succ, Nat.mul_two]
    simp only [microPair, hr, Nat.one_shiftLeft]
    rw [hlo, hhi, packed_append, packed_append, e2]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · dsimp only
      apply pack_congr
      intro i _
      simp only [mlane]
      split_ifs <;> rfl
    · dsimp only
      apply pack_congr
      intro i _
      simp only [mlane]
      split_ifs <;> rfl
theorem microX_eq {W P B R s h H : ℕ} (hs : Covers P R 1 (unit s)) (wp : 0 < W)
    (hPB : P + B ≤ W) (hlm : 2^H * 2^H + 2^P ≤ 2^(P+B)) (hb : (mhi P s h).1 ≤ 2^H) :
    microX W P B s h = (packed W (2^h + 1) (fun i => (mext P s h i).1),
      packed W (2^h + 1) (fun i => (mext P s h i).2)) := by
  simp only [microX, microPair_eq hs wp hPB hlm hb h le_rfl, Nat.one_shiftLeft]
  rw [packed_snoc, packed_snoc]
  refine Prod.ext ?_ ?_
  · dsimp only
    apply pack_congr
    intro i _
    simp only [mext]
    split_ifs <;> rfl
  · dsimp only
    apply pack_congr
    intro i _
    simp only [mext]
    split_ifs <;> rfl
theorem edgesX_eq {W P B q T H R s h j0 : ℕ} (hs : Covers P R 1 (unit s)) (hj : j0 < 2^40)
    (wp : 0 < W) (hPB : P + B ≤ W) (hlm : 2^H * 2^H + 2^P ≤ 2^(P+B))
    (hW : 2*P + q ≤ W) (hrd : 2^T * 2^H + 2^(2*P) ≤ 2^(2*P+q))
    (hb : (mhi P s h).1 ≤ 2^H ∧ (mhi P s h).2 ≤ 2^H) (ok : (edgesX W P B q T s h j0).1 = true) :
    (edgesX W P B q T s h j0).2 = packed W (2^h + 1) (fun i => CutSound.Edge.ideal R (j0 + i)) := by
  have hcap : ∀ i < 2^h + 1, (mext P s h i).2 ≤ 2^H := by
    intro i _
    unfold mext
    split_ifs with h1
    · exact ((mhi_spec P s h).2 i h1).trans hb.1
    · exact (mhi_spec P s h).1.trans hb.2
  simp only [edgesX, microX_eq hs wp hPB hlm hb.1, Nat.one_shiftLeft, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq] at ok ⊢
  have hp : (atIdx P s j0).2 ≤ 2^T := ok.1
  exact tile_sound wp hW (mext P s h) (fun i hi => mext_covers hs i hi) (atIdx_covers hs hj)
    (fun i hi => le_trans (Nat.add_le_add_right (Nat.mul_le_mul hp (hcap i hi)) _) hrd) ok.2
end CutSound.EdgeG
end
section
noncomputable section
namespace CutSound.ThrLeaf
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord
  CutSound.PagesShort CutSound.PagesClass
theorem descend_link (P s : ℕ) : ∀ k j, Pilot.Thr.descend P s k j = EdgeG.descend P s k j := by
  intro k
  induction k with
  | zero =>
    intro j
    rfl
  | succ k ih =>
    intro j
    simp only [Pilot.Thr.descend, EdgeG.descend, ih]
    all_goals rfl
theorem atIdx_link (P s j : ℕ) : Pilot.Thr.atIdx P s j = EdgeG.atIdx P s j := by
  unfold Pilot.Thr.atIdx EdgeG.atIdx
  exact descend_link P s 40 j
theorem microPair_link (W P B s : ℕ) : ∀ k, Pilot.Thr.microPair W P B s k = EdgeG.microPair W P B s k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Pilot.Thr.microPair, EdgeG.microPair, ih]
    all_goals rfl
theorem microX_link (W P B s h : ℕ) : Pilot.Thr.microX W P B s h = EdgeG.microX W P B s h := by
  unfold Pilot.Thr.microX EdgeG.microX
  rw [microPair_link]
  all_goals rfl
theorem roundW_link (W n P q micro x : ℕ) : Pilot.Thr.roundW W n P q micro x = EdgeG.roundW W n P q micro x := rfl
theorem edgesX_link (W P B q T s h j0 : ℕ) :
    Pilot.Thr.edgesX W P B q T s h j0 = EdgeG.edgesX W P B q T s h j0 := by
  unfold Pilot.Thr.edgesX EdgeG.edgesX
  simp only [microX_link, atIdx_link, roundW_link]
theorem smulI_rep {w n x : ℕ} (z : ℤ) {a : ℕ → ℤ} (hx : x ≤ Pilot.lowMask (w*n)) (h : Rep w n x a) :
    Rep w n (Pilot.Thr.smulI (Pilot.lowMask (w*n)) z x) (fun L => z * a L) := by
  have h1 := smulZ_rep (w := w) (n := n) z.toNat (-z).toNat hx h
  apply rep_congr h1
  intro L _
  rw [Int.toNat_sub_toNat_neg]
theorem smulI_le (Mn : ℕ) (z : ℤ) (x : ℕ) : Pilot.Thr.smulI Mn z x ≤ Mn := Nat.and_le_right
theorem subW_rep {w n a b : ℕ} {va vb : ℕ → ℤ} (hb : b ≤ Pilot.lowMask (w*n)) (ha : Rep w n a va)
    (hbr : Rep w n b vb) :
    Rep w n (Pilot.Thr.subW (Pilot.lowMask (w*n)) a b) (fun L => va L - vb L) := by
  unfold Pilot.Thr.subW
  apply rep_lm
  have hs := lm_succ (w*n)
  exact rep_subp hs (by omega) ha hbr
def polyV (c0 c1 c2 c3 : ℤ) (t : ℕ) : ℤ := c0 + c1 * t + c2 * ((t : ℤ) * t) + c3 * ((t : ℤ) * ((t : ℤ) * t))
theorem polyW_le (Mn O T1 T2 T3 : ℕ) (c0 c1 c2 c3 : ℤ) : Pilot.Thr.polyW Mn O T1 T2 T3 c0 c1 c2 c3 ≤ Mn :=
  Nat.and_le_right
theorem polyW_rep {w n O T1 T2 T3 : ℕ} (c0 c1 c2 c3 : ℤ)
    (h0 : O = packed w n (fun _ => 1)) (h1 : T1 = packed w n (fun t => t))
    (h2 : T2 = packed w n (fun t => t * t)) (h3 : T3 = packed w n (fun t => t * (t * t)))
    (f0 : Fits w n (fun _ => 1)) (f1 : Fits w n (fun t => t)) (f2 : Fits w n (fun t => t * t))
    (f3 : Fits w n (fun t => t * (t * t))) :
    Rep w n (Pilot.Thr.polyW (Pilot.lowMask (w*n)) O T1 T2 T3 c0 c1 c2 c3) (fun t => polyV c0 c1 c2 c3 t) := by
  subst h0 h1 h2 h3
  unfold Pilot.Thr.polyW
  apply rep_lm
  have r0 := smulI_rep c0 (packed_le_lm f0) (rep_packed w n (fun _ => 1))
  have r1 := smulI_rep c1 (packed_le_lm f1) (rep_packed w n (fun t => t))
  have r2 := smulI_rep c2 (packed_le_lm f2) (rep_packed w n (fun t => t * t))
  have r3 := smulI_rep c3 (packed_le_lm f3) (rep_packed w n (fun t => t * (t * t)))
  apply rep_congr (rep_add (rep_add (rep_add r0 r1) r2) r3)
  intro t _
  simp only [polyV, Nat.cast_mul, Nat.cast_one, mul_one]
theorem two_pow_pred {w : ℕ} (hw : 0 < w) : (2:ℕ)^w = 2^(w-1) + 2^(w-1) := by
  have e : w = (w - 1) + 1 := by omega
  conv_lhs => rw [e]
  rw [pow_succ]
  ring
theorem nonnegIn_sound {w n k m s : ℕ} {v : ℕ → ℤ} (hw : 0 < w) (hkm : k + m ≤ n) (h : Rep w n s v)
    (hb : ∀ L < n, -(2:ℤ)^(w-1) ≤ v L ∧ v L < 2^(w-1)) (ok : Pilot.Thr.nonnegIn w n k m s = true) :
    ∀ j < m, 0 ≤ v (k + j) := by
  intro j hj
  unfold Pilot.Thr.nonnegIn at ok
  rw [beq_iff_eq, Nat.one_shiftLeft] at ok
  have hc : ((2^(w-1) : ℕ) : ℤ) = (2:ℤ)^(w-1) := by push_cast; ring
  have hw2 : (2:ℤ)^w = 2^(w-1) + 2^(w-1) := by exact_mod_cast two_pow_pred hw
  have r1 : Rep w n (s + Pilot.ones w n * 2^(w-1)) (fun L => v L + (2:ℤ)^(w-1)) := by
    have hr := rep_add h (rep_scal (2^(w-1)) (ones_rep w n hw))
    apply rep_congr hr
    intro L _
    rw [hc]
    ring
  have hv : ∀ i < n, 0 ≤ v i + (2:ℤ)^(w-1) ∧ v i + (2:ℤ)^(w-1) < 2^w := by
    intro i hi
    have := hb i hi
    constructor
    · linarith [this.1]
    · rw [hw2]; linarith [this.2]
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ, u = fun i => (v i + (2:ℤ)^(w-1)).toNat := ⟨_, rfl⟩
  have hfit : Fits w n u := by
    rw [hu]
    exact toNat_fits hv
  have d1 : (s + Pilot.ones w n * 2^(w-1)) &&& Pilot.lowMask (w*n) = packed w n u := by
    rw [hu]
    exact decode_nat w n _ _ hv r1
  have e1 : n = k + (n - k) := by omega
  have d2 : packed w n u >>> (w*k) = packed w (n - k) (fun i => u (k + i)) := by
    have hu : packed w n u = packed w (k + (n - k)) u := by rw [← e1]
    rw [hu]
    exact shr_packed w k (n - k) u (fun i hi => hfit i (by omega))
  have hfit2 : Fits w (n - k) (fun i => u (k + i)) := fun i hi => hfit (k + i) (by omega)
  have hM : Pilot.ones w m * 2^(w-1) = packed w m (fun _ => 2^(w-1)) := by
    rw [pones]
    exact constant_eq w m _ hw
  rw [d1, d2, hM] at ok
  have hjn : j < n - k := by omega
  have hbit := congrArg (fun z : ℕ => z.testBit (w * j + (w - 1))) ok
  simp only [Nat.testBit_and] at hbit
  have hfc : ∀ r < m, (fun _ => 2^(w-1)) r < 2^w := by
    intro r _
    show 2^(w-1) < 2^w
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [word_testBit (fun _ => 2^(w-1)) hfc hj (by omega : w - 1 < w),
    word_testBit (fun i => u (k + i)) hfit2 hjn (by omega : w - 1 < w)] at hbit
  have htop : (2^(w-1) : ℕ).testBit (w - 1) = true := Nat.testBit_two_pow_self
  simp only [htop, Bool.and_true] at hbit
  have hge : 2^(w-1) ≤ u (k + j) := Nat.ge_two_pow_of_testBit hbit
  have hcast : ((u (k + j) : ℕ) : ℤ) = v (k + j) + (2:ℤ)^(w-1) := by
    rw [hu]
    exact Int.toNat_of_nonneg (hv (k + j) (by omega)).1
  have hge' : ((2^(w-1) : ℕ) : ℤ) ≤ ((u (k + j) : ℕ) : ℤ) := by exact_mod_cast hge
  rw [hcast, hc] at hge'
  linarith
theorem laneE_cut (w n k t X : ℕ) (ht : t < n) :
    laneE w t ((X >>> (w*k)) &&& Pilot.lowMask (w*n)) = laneE w (k + t) X := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [laneE, plm, lowMask_eq, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < w
  · have h1 : w * t + j < w * n := by
      have h2 : w * (t + 1) ≤ w * n := Nat.mul_le_mul_left w ht
      rw [Nat.mul_succ] at h2
      omega
    have e : w * k + (w * t + j) = w * (k + t) + j := by ring
    simp only [hj, h1, e, decide_true, Bool.and_true]
  · simp only [hj, decide_false, Bool.and_false]
theorem lanes_of_cut {w n k X V : ℕ} {v : ℕ → ℤ} (hv : ∀ i < n, 0 ≤ v i ∧ v i < 2^w) (h : Rep w n V v)
    (hV : V ≤ Pilot.lowMask (w*n)) (eq : V = (X >>> (w*k)) &&& Pilot.lowMask (w*n)) :
    ∀ t < n, ((laneE w (k + t) X : ℕ) : ℤ) = v t := by
  intro t ht
  have d := decode_le w n V v hv h hV
  have e2 := laneE_cut w n k t X ht
  rw [← eq, d, laneE_word w n _ (toNat_fits hv) ht] at e2
  rw [← e2]
  exact Int.toNat_of_nonneg (hv t ht).1
theorem small_abs {k : ℕ} {z : ℤ} (h : Pilot.Thr.small k z = true) : |z| < 2^k := by
  unfold Pilot.Thr.small at h
  rw [Nat.blt_eq, Nat.one_shiftLeft] at h
  have h1 : ((z.natAbs : ℕ) : ℤ) < ((2^k : ℕ) : ℤ) := by exact_mod_cast h
  rw [Int.natCast_natAbs] at h1
  exact_mod_cast h1
theorem abs_mul_lt {a b : ℤ} {A B : ℤ} (ha : |a| < A) (hb : |b| ≤ B) (hB : 0 ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha.le hb (abs_nonneg _) (lt_of_le_of_lt (abs_nonneg _) ha).le
def gw0 : Pilot.Thr.GW :=
  ⟨Pilot.ones 256 4096, Pilot.Nodes.ramp 256 4096 (Pilot.lowMask (256 * 4096)),
   Pilot.Nodes.hadIdx 256 4096 (Pilot.Nodes.ramp 256 4096 (Pilot.lowMask (256 * 4096))) 12,
   Pilot.Nodes.hadIdx 256 4096 (Pilot.Nodes.hadIdx 256 4096 (Pilot.Nodes.ramp 256 4096
     (Pilot.lowMask (256 * 4096))) 12) 12,
   Pilot.ones 96 4096, Pilot.Nodes.ramp 96 4096 (Pilot.lowMask (96 * 4096)),
   Pilot.Nodes.hadIdx 96 4096 (Pilot.Nodes.ramp 96 4096 (Pilot.lowMask (96 * 4096))) 12,
   Pilot.Nodes.hadIdx 96 4096 (Pilot.Nodes.hadIdx 96 4096 (Pilot.Nodes.ramp 96 4096
     (Pilot.lowMask (96 * 4096))) 12) 12⟩
theorem withGW_eq (k : Pilot.Thr.GW → Bool) : Pilot.Thr.withGW k = k gw0 := by
  simp only [Pilot.Thr.withGW, natStrict_eq]
  rfl
theorem fits_cube {w n : ℕ} (hn : n ≤ 4096) (hw : 36 ≤ w) :
    Fits w n (fun _ => 1) ∧ Fits w n (fun t => t) ∧ Fits w n (fun t => t * t) ∧ Fits w n (fun t => t * (t * t)) := by
  have h36 : (2:ℕ)^36 ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
  have e36 : (2:ℕ)^36 = 68719476736 := by norm_num
  have b3 : ∀ t < n, t * (t * t) < 68719476736 := by
    intro t ht
    have h1 : t ≤ 4095 := by omega
    have h2 : t * t ≤ 4095 * 4095 := Nat.mul_le_mul h1 h1
    have h3 : t * (t * t) ≤ 4095 * (4095 * 4095) := Nat.mul_le_mul h1 h2
    omega
  have b2 : ∀ t < n, t * t < 68719476736 := by
    intro t ht
    have h1 : t ≤ 4095 := by omega
    have h2 : t * t ≤ 4095 * 4095 := Nat.mul_le_mul h1 h1
    omega
  refine ⟨fun t _ => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · show 1 < 2^w
    omega
  · show t < 2^w
    omega
  · show t * t < 2^w
    have := b2 t ht
    omega
  · show t * (t * t) < 2^w
    have := b3 t ht
    omega
theorem gw_eq (w : ℕ) (hw : w = 256 ∨ w = 96) :
    Pilot.ones w 4096 = packed w 4096 (fun _ => 1) ∧
    Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096)) = packed w 4096 (fun t => t) ∧
    Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096))) 12 =
      packed w 4096 (fun t => t * t) ∧
    Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096))) 12) 12 =
      packed w 4096 (fun t => t * (t * t)) := by
  have hw0 : 0 < w := by omega
  have hw36 : 36 ≤ w := by omega
  obtain ⟨f0, f1, f2, f3⟩ := fits_cube (w := w) (n := 4096) (le_refl _) hw36
  have hn : (4096:ℕ) ≤ 2^40 := by norm_num
  have e0 : Pilot.ones w 4096 = packed w 4096 (fun _ => 1) := ones_eq w 4096 hw0
  have hr := ramp_rep w 4096 hw0
  have e1 : Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096)) = packed w 4096 (fun t => t) := by
    have hv : ∀ i < 4096, 0 ≤ ((i : ℕ) : ℤ) ∧ ((i : ℕ) : ℤ) < 2^w := by
      intro i hi
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast f1 i hi⟩
    have d := decode_le w 4096 _ _ hv hr Nat.and_le_right
    rw [d]
    apply pack_congr
    intro i _
    simp
  have hmod : ∀ L < 4096, Nat.mod L (2^12) = L := fun L hL => lmod_of_lt (by norm_num; omega)
  have e2 : Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096))) 12 =
      packed w 4096 (fun t => t * t) := by
    rw [e1, hadIdx_packed w 4096 hw0 hn (fun t => t) f1 12]
    apply pack_congr
    intro L hL
    rw [hmod L hL]
  refine ⟨e0, e1, e2, ?_⟩
  rw [e2, hadIdx_packed w 4096 hw0 hn (fun t => t * t) f2 12]
  apply pack_congr
  intro L hL
  rw [hmod L hL]
end CutSound.ThrLeaf
end
end
section
noncomputable section
namespace CutSound.ThrLeaf
open Finset CutSound.Word CutSound.Signed CutSound.Layout CutSound.ChainUW CutSound.PagesWord
  CutSound.PagesShort CutSound.PagesClass
def xv (C : Pilot.Thr.Cst) (L : Pilot.Thr.Leaf) (i : ℕ) : ℕ := Edge.ideal C.R (C.J0 + L.s - 1 + i)
def vLo (C : Pilot.Thr.Cst) (p : Pilot.Thr.Page) (L : Pilot.Thr.Leaf) (t : ℕ) : ℤ :=
  Pilot.Thr.cXc C p L * (xv C L (t + 1) : ℤ) + Pilot.Thr.cXu C L * (xv C L (t + 2) : ℤ) +
    Pilot.Thr.cJX C p L * ((t : ℤ) * (xv C L (t + 1) : ℤ)) + Pilot.Thr.cOne C p L + Pilot.Thr.cRm C p L * (t : ℤ) +
    Pilot.Thr.cTL C L * polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t
def vHi (C : Pilot.Thr.Cst) (p : Pilot.Thr.Page) (L : Pilot.Thr.Leaf) (t : ℕ) : ℤ :=
  Pilot.Thr.dXd C L * (xv C L t : ℤ) + Pilot.Thr.dXc C p L * (xv C L (t + 1) : ℤ) +
    Pilot.Thr.dJX C p L * ((t : ℤ) * (xv C L (t + 1) : ℤ)) + Pilot.Thr.dOne C p L + Pilot.Thr.dRm C p L * (t : ℤ) +
    Pilot.Thr.dTH C L * polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t
structure LeafFacts (C : Pilot.Thr.Cst) (tlW thW gb : ℕ) (p : Pilot.Thr.Page) (L : Pilot.Thr.Leaf) : Prop where
  len1 : 1 ≤ L.len
  lenh : L.len + 1 ≤ 2^L.h
  h12 : L.h ≤ 12
  lo_le : L.lo ≤ L.len
  hs_le : L.hs ≤ L.len
  gb_le : gb ≤ L.s
  j1 : 1 ≤ C.J0 + L.s
  memb : ∀ t < L.len, p.a * C.cap ≤ xv C L (t + 1) ∧ xv C L (t + 1) + 1 ≤ p.b * C.cap
  tl : ∀ t < L.len, ((laneE 96 (L.s - gb + t) tlW : ℕ) : ℤ) - 2^89 = polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t
  th : ∀ t < L.len, ((laneE 96 (L.s - gb + t) thW : ℕ) : ℤ) - 2^89 = polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t
  lo : ∀ t < L.lo, 0 ≤ vLo C p L t
  hi : ∀ t, L.hs ≤ t → t < L.len → 0 ≤ vHi C p L t
theorem term_bd {c x : ℤ} {A B : ℕ} (hc : |c| < 2^A) (hx : |x| ≤ 2^B) :
    -(2:ℤ)^(A+B) ≤ c * x ∧ c * x ≤ 2^(A+B) := by
  have h := abs_mul_lt hc hx (by positivity)
  rw [← pow_add] at h
  exact abs_le.mp h
theorem nat_abs_le {x B : ℕ} (h : x < 2^B) : |((x : ℕ) : ℤ)| ≤ 2^B := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast h.le
theorem polyV_bd {c0 c1 c2 c3 : ℤ} {t : ℕ} (ht : t < 4096) (h0 : |c0| < 2^201) (h1 : |c1| < 2^200)
    (h2 : |c2| < 2^200) (h3 : |c3| < 2^200) :
    -(2:ℤ)^238 ≤ polyV c0 c1 c2 c3 t ∧ polyV c0 c1 c2 c3 t ≤ 2^238 := by
  have t0 : |(t:ℤ)| ≤ 2^12 := nat_abs_le (by norm_num; omega)
  have t2 : |(t:ℤ) * t| ≤ 2^24 := by
    rw [abs_mul]
    calc |(t:ℤ)| * |(t:ℤ)| ≤ 2^12 * 2^12 := mul_le_mul t0 t0 (abs_nonneg _) (by positivity)
      _ = 2^24 := by norm_num
  have t3 : |(t:ℤ) * ((t:ℤ) * t)| ≤ 2^36 := by
    rw [abs_mul]
    calc |(t:ℤ)| * |(t:ℤ) * t| ≤ 2^12 * 2^24 := mul_le_mul t0 t2 (abs_nonneg _) (by positivity)
      _ = 2^36 := by norm_num
  have b0 := abs_le.mp h0.le
  have b1 := term_bd h1 t0
  have b2 := term_bd h2 t2
  have b3 := term_bd h3 t3
  unfold polyV
  norm_num at b0 b1 b2 b3 ⊢
  constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
theorem bias_eq : (Pilot.Thr.bias : ℤ) = 2^89 := by
  show (618970019642690137449562112 : ℤ) = 2^89
  norm_num
theorem polyV_bias (c0 c1 c2 c3 : ℤ) (t : ℕ) :
    polyV (c0 + Pilot.Thr.bias) c1 c2 c3 t = polyV c0 c1 c2 c3 t + 2^89 := by
  unfold polyV
  rw [bias_eq]
  ring
theorem gw0_mask (w n : ℕ) (hw : w = 256 ∨ w = 96) (hn : n ≤ 4096) :
    Pilot.ones w 4096 &&& Pilot.lowMask (w * n) = packed w n (fun _ => 1) ∧
    Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096)) &&& Pilot.lowMask (w * n) = packed w n (fun t => t) ∧
    Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096))) 12 &&& Pilot.lowMask (w * n) =
      packed w n (fun t => t * t) ∧
    Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.hadIdx w 4096 (Pilot.Nodes.ramp w 4096 (Pilot.lowMask (w * 4096))) 12) 12
      &&& Pilot.lowMask (w * n) = packed w n (fun t => t * (t * t)) := by
  obtain ⟨e0, e1, e2, e3⟩ := gw_eq w hw
  obtain ⟨f0, f1, f2, f3⟩ := fits_cube (w := w) (n := 4096) (le_refl _) (by omega)
  have hs : 4096 = n + (4096 - n) := by omega
  have m : ∀ g : ℕ → ℕ, Fits w 4096 g → packed w 4096 g &&& Pilot.lowMask (w * n) = packed w n g := by
    intro g hg
    have hg' : Fits w n g := fun i hi => hg i (by omega)
    have h := mask_packed w n (4096 - n) g hg'
    rw [← hs] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]
    exact m _ f0
  · rw [e1]
    exact m _ f1
  · rw [e2]
    exact m _ f2
  · rw [e3]
    exact m _ f3
set_option maxHeartbeats 4000000 in
theorem leaf_sound {C : Pilot.Thr.Cst} {tlW thW gb : ℕ} {p : Pilot.Thr.Page} {L : Pilot.Thr.Leaf}
    (hs : EdgeG.Covers 96 C.R 1 (EdgeG.unit C.seed)) (hm : (EdgeG.mhi 96 C.seed 13).1 ≤ 2^97)
    (hX : ∀ i ≤ 4096, xv C L i < 2^48) (hj : C.J0 + L.s - 1 < 2^40)
    (h : Pilot.Thr.leafOk C gw0 tlW thW gb p L = true) : LeafFacts C tlW thW gb p L := by
  unfold Pilot.Thr.leafOk at h
  simp only [Bool.and_eq_true, natStrict_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hsc, he, hpa, hpb, hb1, hb2, hb3, hb4, h96a, h96b, hlo, hhi⟩ := h
  unfold Pilot.Thr.scalOk at hsc
  simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc, Nat.one_shiftLeft] at hsc
  obtain ⟨hl1, hlh, hh12, hlolen, hhslen, hgb, hj1, sa0, sa1, sa2, sa3, sb0, sb1, sb2, sb3,
    sXc, sXu, sJX, sOne, sRm, sTL, tXd, tXc, tJX, tOne, tRm, tTH, sAc, sBc⟩ := hsc
  have h2h : 2^L.h ≤ 4096 := by
    calc 2^L.h ≤ 2^12 := Nat.pow_le_pow_right (by norm_num) hh12
      _ = 4096 := by norm_num
  have hn4 : L.len ≤ 4095 := by omega
  have hn40 : L.len ≤ 2^40 := le_trans (by omega) (by norm_num : (4095:ℕ) ≤ 2^40)
  have hnh : L.len ≤ 2^L.h := by omega
  have hmh : (EdgeG.mhi 96 C.seed L.h).1 ≤ 2^97 ∧ (EdgeG.mhi 96 C.seed L.h).2 ≤ 2^97 :=
    ⟨(EdgeG.mhi_mono 96 C.seed (by omega : L.h ≤ 13)).trans hm,
     ((EdgeG.mhi_succ2 96 C.seed L.h).trans (EdgeG.mhi_mono 96 C.seed (by omega : L.h + 1 ≤ 13))).trans hm⟩
  rw [edgesX_link] at he
  have hE : (Pilot.Thr.edgesX 256 96 100 48 141 C.seed L.h (C.J0 + L.s - 1)).2 =
      packed 256 (2^L.h + 1) (fun i => xv C L i) := by
    rw [edgesX_link]
    exact EdgeG.edgesX_eq (H := 97) hs hj (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hmh he
  have hfE : Fits 256 (2^L.h + 1) (fun i => xv C L i) := by
    intro i hi
    have := hX i (by omega)
    exact lt_trans this (by norm_num)
  set E := (Pilot.Thr.edgesX 256 96 100 48 141 C.seed L.h (C.J0 + L.s - 1)).2 with hEdef
  set n := L.len with hndef
  have hXd : E &&& Pilot.lowMask (256 * n) = packed 256 n (fun t => xv C L t) := by
    rw [hE]
    have h1 := mask_packed 256 n (2^L.h + 1 - n) (fun i => xv C L i) (fun i hi => hfE i (by omega))
    rw [show n + (2^L.h + 1 - n) = 2^L.h + 1 by omega] at h1
    exact h1
  have hXc : (E >>> 256) &&& Pilot.lowMask (256 * n) = packed 256 n (fun t => xv C L (t + 1)) := by
    rw [hE, HistLane.high_lanes (fun i => xv C L i) hfE]
    have hf1 : Fits 256 n (fun t => xv C L (t + 1)) := fun i hi => hfE (i + 1) (by omega)
    have h1 := mask_packed 256 n (2^L.h - n) (fun t => xv C L (t + 1)) hf1
    rw [show n + (2^L.h - n) = 2^L.h by omega] at h1
    exact h1
  have hXu : (E >>> 512) &&& Pilot.lowMask (256 * n) = packed 256 n (fun t => xv C L (t + 2)) := by
    have e512 : E >>> 512 = E >>> (256 * 2) := rfl
    have hsplit : packed 256 (2^L.h + 1) (fun i => xv C L i) = packed 256 (2 + (2^L.h - 1)) (fun i => xv C L i) := by
      rw [show 2 + (2^L.h - 1) = 2^L.h + 1 by omega]
    rw [e512, hE, hsplit, shr_packed 256 2 (2^L.h - 1) (fun i => xv C L i) (fun i hi => hfE i (by omega))]
    have hf2 : Fits 256 n (fun t => xv C L (2 + t)) := fun i hi => hfE (2 + i) (by omega)
    have h1 := mask_packed 256 n (2^L.h - 1 - n) (fun t => xv C L (2 + t)) hf2
    rw [show n + (2^L.h - 1 - n) = 2^L.h - 1 by omega] at h1
    rw [h1]
    apply pack_congr
    intro t _
    rw [Nat.add_comm 2 t]
  have hfc : Fits 256 n (fun t => xv C L (t + 1)) := fun i hi => hfE (i + 1) (by omega)
  have hJX : Pilot.Nodes.hadIdx 256 n (packed 256 n (fun t => xv C L (t + 1))) L.h =
      packed 256 n (fun t => t * xv C L (t + 1)) := by
    rw [hadIdx_packed 256 n (by norm_num) hn40 _ hfc L.h]
    apply pack_congr
    intro t ht
    rw [lmod_of_lt (by omega : t < 2^L.h)]
  have hgO : gw0.O = Pilot.ones 256 4096 := rfl
  have hgT1 : gw0.T1 = Pilot.Nodes.ramp 256 4096 (Pilot.lowMask (256 * 4096)) := rfl
  have hgT2 : gw0.T2 = Pilot.Nodes.hadIdx 256 4096 (Pilot.Nodes.ramp 256 4096 (Pilot.lowMask (256 * 4096))) 12 := rfl
  have hgT3 : gw0.T3 = Pilot.Nodes.hadIdx 256 4096 (Pilot.Nodes.hadIdx 256 4096
      (Pilot.Nodes.ramp 256 4096 (Pilot.lowMask (256 * 4096))) 12) 12 := rfl
  have hgP0 : gw0.P0 = Pilot.ones 96 4096 := rfl
  have hgP1 : gw0.P1 = Pilot.Nodes.ramp 96 4096 (Pilot.lowMask (96 * 4096)) := rfl
  have hgP2 : gw0.P2 = Pilot.Nodes.hadIdx 96 4096 (Pilot.Nodes.ramp 96 4096 (Pilot.lowMask (96 * 4096))) 12 := rfl
  have hgP3 : gw0.P3 = Pilot.Nodes.hadIdx 96 4096 (Pilot.Nodes.hadIdx 96 4096
      (Pilot.Nodes.ramp 96 4096 (Pilot.lowMask (96 * 4096))) 12) 12 := rfl
  obtain ⟨mO, mT1, mT2, mT3⟩ := gw0_mask 256 n (Or.inl rfl) (by omega)
  obtain ⟨mP0, mP1, mP2, mP3⟩ := gw0_mask 96 n (Or.inr rfl) (by omega)
  have eO : gw0.O &&& Pilot.lowMask (256 * n) = packed 256 n (fun _ => 1) := by rw [hgO]; exact mO
  have eT1 : gw0.T1 &&& Pilot.lowMask (256 * n) = packed 256 n (fun t => t) := by rw [hgT1]; exact mT1
  have eT2 : gw0.T2 &&& Pilot.lowMask (256 * n) = packed 256 n (fun t => t * t) := by rw [hgT2]; exact mT2
  have eT3 : gw0.T3 &&& Pilot.lowMask (256 * n) = packed 256 n (fun t => t * (t * t)) := by
    rw [hgT3]; exact mT3
  have eP0 : gw0.P0 &&& Pilot.lowMask (96 * n) = packed 96 n (fun _ => 1) := by rw [hgP0]; exact mP0
  have eP1 : gw0.P1 &&& Pilot.lowMask (96 * n) = packed 96 n (fun t => t) := by rw [hgP1]; exact mP1
  have eP2 : gw0.P2 &&& Pilot.lowMask (96 * n) = packed 96 n (fun t => t * t) := by rw [hgP2]; exact mP2
  have eP3 : gw0.P3 &&& Pilot.lowMask (96 * n) = packed 96 n (fun t => t * (t * t)) := by
    rw [hgP3]; exact mP3
  rw [eO, eT1, eT2, eT3] at hb1 hb2 hb3 hb4
  rw [eP0, eP1, eP2, eP3] at h96a h96b
  rw [eO, hXc] at hpa hpb
  rw [eO, eT1, eT2, eT3, hXc, hXu, hJX] at hlo
  rw [eO, eT1, eT2, eT3, hXd, hXc, hJX] at hhi
  obtain ⟨f0, f1, f2, f3⟩ := fits_cube (w := 256) (n := n) (by omega) (by norm_num)
  obtain ⟨g0, g1, g2, g3⟩ := fits_cube (w := 96) (n := n) (by omega) (by norm_num)
  have xb : ∀ i ≤ n + 1, |((xv C L i : ℕ) : ℤ)| ≤ 2^48 := fun i hi => nat_abs_le (hX i (by omega))
  have tb : ∀ t < n, |((t : ℕ) : ℤ)| ≤ 2^12 := fun t ht => nat_abs_le (by norm_num; omega)
  have txb : ∀ t < n, |((t : ℤ) * (xv C L (t + 1) : ℤ))| ≤ 2^60 := by
    intro t ht
    rw [abs_mul]
    calc |(t:ℤ)| * |((xv C L (t + 1) : ℕ) : ℤ)| ≤ 2^12 * 2^48 :=
          mul_le_mul (tb t ht) (xb (t + 1) (by omega)) (abs_nonneg _) (by positivity)
      _ = 2^60 := by norm_num
  have hfx : Fits 256 n (fun t => xv C L t) := fun i hi => hfE i (by omega)
  have hfu : Fits 256 n (fun t => xv C L (t + 2)) := fun i hi => hfE (i + 2) (by omega)
  have hftx : Fits 256 n (fun t => t * xv C L (t + 1)) := by
    intro t ht
    have h1 : t * xv C L (t + 1) ≤ 4096 * 2^48 :=
      Nat.mul_le_mul (by omega) (hX (t + 1) (by omega)).le
    exact lt_of_le_of_lt h1 (by norm_num)
  have rXd := rep_packed 256 n (fun t => xv C L t)
  have rXc := rep_packed 256 n (fun t => xv C L (t + 1))
  have rXu := rep_packed 256 n (fun t => xv C L (t + 2))
  have rJX := rep_packed 256 n (fun t => t * xv C L (t + 1))
  have rO := rep_packed 256 n (fun _ => 1)
  have rT1 := rep_packed 256 n (fun t => t)
  have lXd := packed_le_lm hfx
  have lXc := packed_le_lm hfc
  have lXu := packed_le_lm hfu
  have lJX := packed_le_lm hftx
  have lO := packed_le_lm f0
  have lT1 := packed_le_lm f1
  have pTL := polyW_rep (w := 256) (n := n) (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) rfl rfl rfl rfl f0 f1 f2 f3
  have pTH := polyW_rep (w := 256) (n := n) (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) rfl rfl rfl rfl f0 f1 f2 f3
  have pTLB := polyW_rep (w := 256) (n := n) ((Pilot.Thr.ca0 C p L) + Pilot.Thr.bias) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) rfl rfl rfl rfl f0 f1 f2 f3
  have pTHB := polyW_rep (w := 256) (n := n) ((Pilot.Thr.cb0 C p L) + Pilot.Thr.bias) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) rfl rfl rfl rfl f0 f1 f2 f3
  have qTL := polyW_rep (w := 96) (n := n) ((Pilot.Thr.ca0 C p L) + Pilot.Thr.bias) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) rfl rfl rfl rfl g0 g1 g2 g3
  have qTH := polyW_rep (w := 96) (n := n) ((Pilot.Thr.cb0 C p L) + Pilot.Thr.bias) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) rfl rfl rfl rfl g0 g1 g2 g3
  have aa0 := small_abs sa0
  have aa1 := small_abs sa1
  have aa2 := small_abs sa2
  have aa3 := small_abs sa3
  have ab0 := small_abs sb0
  have ab1 := small_abs sb1
  have ab2 := small_abs sb2
  have ab3 := small_abs sb3
  have hbias : |Pilot.Thr.bias| < 2^90 := by rw [bias_eq]; norm_num
  have aa0' : |(Pilot.Thr.ca0 C p L) + Pilot.Thr.bias| < 2^201 := by
    calc |(Pilot.Thr.ca0 C p L) + Pilot.Thr.bias| ≤ |(Pilot.Thr.ca0 C p L)| + |Pilot.Thr.bias| := abs_add_le _ _
      _ < 2^200 + 2^90 := add_lt_add aa0 hbias
      _ ≤ 2^201 := by norm_num
  have ab0' : |(Pilot.Thr.cb0 C p L) + Pilot.Thr.bias| < 2^201 := by
    calc |(Pilot.Thr.cb0 C p L) + Pilot.Thr.bias| ≤ |(Pilot.Thr.cb0 C p L)| + |Pilot.Thr.bias| := abs_add_le _ _
      _ < 2^200 + 2^90 := add_lt_add ab0 hbias
      _ ≤ 2^201 := by norm_num
  have aa0'' : |(Pilot.Thr.ca0 C p L)| < 2^201 := lt_trans aa0 (by norm_num)
  have ab0'' : |(Pilot.Thr.cb0 C p L)| < 2^201 := lt_trans ab0 (by norm_num)
  have hw : (0:ℕ) < 256 := by norm_num
  have h255 : (2:ℤ)^(256 - 1) = 2^255 := by norm_num
  have hTOP : ((((1 <<< 90) - 1 : ℕ) : ℤ)) = 2^90 - 1 := by
    rw [Nat.one_shiftLeft]
    norm_num
  have rng : ∀ (c0 c1 c2 c3 : ℤ) (hc0 : |c0 + Pilot.Thr.bias| < 2^201) (hc1 : |c1| < 2^200) (hc2 : |c2| < 2^200)
      (hc3 : |c3| < 2^200) (K : ℤ) (hK : K = 2^90 - 1),
      Pilot.Thr.nonnegIn 256 n 0 n (Pilot.Thr.polyW (Pilot.lowMask (256 * n)) (packed 256 n (fun _ => 1))
        (packed 256 n (fun t => t)) (packed 256 n (fun t => t * t)) (packed 256 n (fun t => t * (t * t)))
        (c0 + Pilot.Thr.bias) c1 c2 c3) = true →
      Pilot.Thr.nonnegIn 256 n 0 n (Pilot.Thr.subW (Pilot.lowMask (256 * n))
        (Pilot.Thr.smulI (Pilot.lowMask (256 * n)) K (packed 256 n (fun _ => 1)))
        (Pilot.Thr.polyW (Pilot.lowMask (256 * n)) (packed 256 n (fun _ => 1))
        (packed 256 n (fun t => t)) (packed 256 n (fun t => t * t)) (packed 256 n (fun t => t * (t * t)))
        (c0 + Pilot.Thr.bias) c1 c2 c3)) = true →
      ∀ t < n, 0 ≤ polyV (c0 + Pilot.Thr.bias) c1 c2 c3 t ∧ polyV (c0 + Pilot.Thr.bias) c1 c2 c3 t ≤ 2^90 - 1 := by
    intro c0 c1 c2 c3 hc0 hc1 hc2 hc3 K hK k1 k2 t ht
    have pr := polyW_rep (w := 256) (n := n) (c0 + Pilot.Thr.bias) c1 c2 c3 rfl rfl rfl rfl f0 f1 f2 f3
    have pb : ∀ L < n, -(2:ℤ)^(256-1) ≤ polyV (c0 + Pilot.Thr.bias) c1 c2 c3 L ∧
        polyV (c0 + Pilot.Thr.bias) c1 c2 c3 L < 2^(256-1) := by
      intro L hL
      have := polyV_bd (t := L) (by omega) hc0 hc1 hc2 hc3
      rw [h255]
      constructor <;> linarith [this.1, this.2]
    have n1 := nonnegIn_sound hw (by omega) pr pb k1
    have sr := subW_rep (polyW_le _ _ _ _ _ _ _ _ _) (smulI_rep K lO rO) pr
    have sb : ∀ L < n, -(2:ℤ)^(256-1) ≤ (K * (((fun _ => 1) L : ℕ) : ℤ) -
        polyV (c0 + Pilot.Thr.bias) c1 c2 c3 L) ∧ (K * (((fun _ => 1) L : ℕ) : ℤ) -
        polyV (c0 + Pilot.Thr.bias) c1 c2 c3 L) < 2^(256-1) := by
      intro L hL
      have := polyV_bd (t := L) (by omega) hc0 hc1 hc2 hc3
      rw [h255, hK]
      simp only [Nat.cast_one, mul_one]
      constructor <;> linarith [this.1, this.2]
    have n2 := nonnegIn_sound hw (by omega) sr sb k2
    have a1 := n1 t ht
    have a2 := n2 t ht
    simp only [Nat.zero_add, hK, Nat.cast_one, mul_one] at a1 a2
    exact ⟨a1, by linarith⟩
  have rTL := rng (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) aa0' aa1 aa2 aa3 _ (by first | norm_num | (rw [Nat.one_shiftLeft]; norm_num)) hb1 hb2
  have rTH := rng (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) ab0' ab1 ab2 ab3 _ (by first | norm_num | (rw [Nat.one_shiftLeft]; norm_num)) hb3 hb4
  have tlb : ∀ t < n, |polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t| ≤ 2^89 := by
    intro t ht
    have := rTL t ht
    rw [polyV_bias] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have thb : ∀ t < n, |polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t| ≤ 2^89 := by
    intro t ht
    have := rTH t ht
    rw [polyV_bias] at this
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have stl : ∀ t < n, ((laneE 96 (L.s - gb + t) tlW : ℕ) : ℤ) - 2^89 = polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t := by
    have hv : ∀ i < n, 0 ≤ polyV ((Pilot.Thr.ca0 C p L) + Pilot.Thr.bias) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) i ∧
        polyV ((Pilot.Thr.ca0 C p L) + Pilot.Thr.bias) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) i < 2^96 := by
      intro i hi
      have := rTL i hi
      exact ⟨this.1, by linarith [this.2]⟩
    have k := lanes_of_cut hv qTL (polyW_le _ _ _ _ _ _ _ _ _) h96a
    intro t ht
    rw [k t ht, polyV_bias]
    ring
  have sth : ∀ t < n, ((laneE 96 (L.s - gb + t) thW : ℕ) : ℤ) - 2^89 = polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t := by
    have hv : ∀ i < n, 0 ≤ polyV ((Pilot.Thr.cb0 C p L) + Pilot.Thr.bias) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) i ∧
        polyV ((Pilot.Thr.cb0 C p L) + Pilot.Thr.bias) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) i < 2^96 := by
      intro i hi
      have := rTH i hi
      exact ⟨this.1, by linarith [this.2]⟩
    have k := lanes_of_cut hv qTH (polyW_le _ _ _ _ _ _ _ _ _) h96b
    intro t ht
    rw [k t ht, polyV_bias]
    ring
  have acb := small_abs sAc
  have bcb := small_abs sBc
  have memA : ∀ t < n, p.a * C.cap ≤ xv C L (t + 1) := by
    have sr := subW_rep (smulI_le _ _ _) rXc (smulI_rep ((p.a * C.cap : ℕ) : ℤ) lO rO)
    have sb : ∀ L' < n, -(2:ℤ)^(256-1) ≤ (((fun t => xv C L (t + 1)) L' : ℕ) : ℤ) -
        ((p.a * C.cap : ℕ) : ℤ) * (((fun _ => 1) L' : ℕ) : ℤ) ∧
        (((fun t => xv C L (t + 1)) L' : ℕ) : ℤ) - ((p.a * C.cap : ℕ) : ℤ) * (((fun _ => 1) L' : ℕ) : ℤ) <
          2^(256-1) := by
      intro L' hL'
      have x1 := abs_le.mp (xb (L' + 1) (by omega))
      have x2 := abs_le.mp acb.le
      rw [h255]
      simp only [Nat.cast_one, mul_one]
      constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]
    have k := nonnegIn_sound hw (by omega) sr sb hpa
    intro t ht
    have := k t ht
    simp only [Nat.zero_add, Nat.cast_one, mul_one, sub_nonneg] at this
    exact_mod_cast this
  have memB : ∀ t < n, xv C L (t + 1) + 1 ≤ p.b * C.cap := by
    have sr := subW_rep lXc (smulI_rep ((p.b * C.cap - 1 : ℕ) : ℤ) lO rO) rXc
    have sb : ∀ L' < n, -(2:ℤ)^(256-1) ≤ ((p.b * C.cap - 1 : ℕ) : ℤ) * (((fun _ => 1) L' : ℕ) : ℤ) -
        (((fun t => xv C L (t + 1)) L' : ℕ) : ℤ) ∧
        ((p.b * C.cap - 1 : ℕ) : ℤ) * (((fun _ => 1) L' : ℕ) : ℤ) - (((fun t => xv C L (t + 1)) L' : ℕ) : ℤ) <
          2^(256-1) := by
      intro L' hL'
      have x1 := abs_le.mp (xb (L' + 1) (by omega))
      have hb1' : ((p.b * C.cap - 1 : ℕ) : ℤ) ≤ ((p.b * C.cap : ℕ) : ℤ) := by exact_mod_cast Nat.sub_le _ _
      have hb0' : (0:ℤ) ≤ ((p.b * C.cap - 1 : ℕ) : ℤ) := Nat.cast_nonneg _
      have x2 := abs_le.mp bcb.le
      rw [h255]
      simp only [Nat.cast_one, mul_one]
      constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]
    have k := nonnegIn_sound hw (by omega) sr sb hpb
    intro t ht
    have := k t ht
    simp only [Nat.zero_add, Nat.cast_one, mul_one, sub_nonneg] at this
    have h1 : xv C L (t + 1) ≤ p.b * C.cap - 1 := by exact_mod_cast this
    have h2 : 0 < xv C L (t + 1) := Edge.ideal_pos _ _
    omega
  have bnd : ∀ (a b c d e g : ℤ) (A B Cc Dd Ee Gg : ℤ),
      -A ≤ a ∧ a ≤ A → -B ≤ b ∧ b ≤ B → -Cc ≤ c ∧ c ≤ Cc → -Dd ≤ d ∧ d ≤ Dd → -Ee ≤ e ∧ e ≤ Ee →
      -Gg ≤ g ∧ g ≤ Gg → A + B + Cc + Dd + Ee + Gg < 2^255 →
      -(2:ℤ)^(256-1) ≤ a + b + c + d + e + g ∧ a + b + c + d + e + g < 2^(256-1) := by
    intro a b c d e g A B Cc Dd Ee Gg ha hb hc hd he hg hs
    rw [h255]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2, he.1, he.2, hg.1, hg.2]
  have vlo : ∀ t < L.lo, 0 ≤ vLo C p L t := by
    have r := rep_lm (rep_add (rep_add (rep_add (rep_add (rep_add (smulI_rep (Pilot.Thr.cXc C p L) lXc rXc)
      (smulI_rep (Pilot.Thr.cXu C L) lXu rXu)) (smulI_rep (Pilot.Thr.cJX C p L) lJX rJX))
      (smulI_rep (Pilot.Thr.cOne C p L) lO rO)) (smulI_rep (Pilot.Thr.cRm C p L) lT1 rT1))
      (smulI_rep (Pilot.Thr.cTL C L) (polyW_le _ _ _ _ _ _ _ _ _) pTL))
    have r' := rep_congr (v' := fun t => vLo C p L t) r (by
      intro t _
      simp only [vLo, Nat.cast_mul, Nat.cast_one, mul_one]
      try ring)
    have sb : ∀ t < n, -(2:ℤ)^(256-1) ≤ vLo C p L t ∧ vLo C p L t < 2^(256-1) := by
      intro t ht
      unfold vLo
      exact bnd _ _ _ _ _ _ (2^248) (2^248) (2^250) (2^250) (2^252) (2^244)
        (term_bd (small_abs sXc) (xb (t + 1) (by omega)))
        (term_bd (small_abs sXu) (xb (t + 2) (by omega)))
        (term_bd (small_abs sJX) (txb t ht))
        (by have := abs_le.mp (small_abs sOne).le; exact ⟨this.1, this.2⟩)
        (term_bd (small_abs sRm) (tb t ht))
        (term_bd (small_abs sTL) (tlb t ht))
        (by norm_num)
    have k := nonnegIn_sound hw (by omega) r' sb hlo
    intro t ht
    have := k t ht
    simp only [Nat.zero_add] at this
    exact this
  have vhi : ∀ t, L.hs ≤ t → t < n → 0 ≤ vHi C p L t := by
    have r := rep_lm (rep_add (rep_add (rep_add (rep_add (rep_add (smulI_rep (Pilot.Thr.dXd C L) lXd rXd)
      (smulI_rep (Pilot.Thr.dXc C p L) lXc rXc)) (smulI_rep (Pilot.Thr.dJX C p L) lJX rJX))
      (smulI_rep (Pilot.Thr.dOne C p L) lO rO)) (smulI_rep (Pilot.Thr.dRm C p L) lT1 rT1))
      (smulI_rep (Pilot.Thr.dTH C L) (polyW_le _ _ _ _ _ _ _ _ _) pTH))
    have r' := rep_congr (v' := fun t => vHi C p L t) r (by
      intro t _
      simp only [vHi, Nat.cast_mul, Nat.cast_one, mul_one]
      try ring)
    have sb : ∀ t < n, -(2:ℤ)^(256-1) ≤ vHi C p L t ∧ vHi C p L t < 2^(256-1) := by
      intro t ht
      unfold vHi
      exact bnd _ _ _ _ _ _ (2^248) (2^248) (2^250) (2^250) (2^252) (2^244)
        (term_bd (small_abs tXd) (xb t (by omega)))
        (term_bd (small_abs tXc) (xb (t + 1) (by omega)))
        (term_bd (small_abs tJX) (txb t ht))
        (by have := abs_le.mp (small_abs tOne).le; exact ⟨this.1, this.2⟩)
        (term_bd (small_abs tRm) (tb t ht))
        (term_bd (small_abs tTH) (thb t ht))
        (by norm_num)
    have k := nonnegIn_sound hw (by omega) r' sb hhi
    intro t h1 h2
    have := k (t - L.hs) (by omega)
    rw [show L.hs + (t - L.hs) = t by omega] at this
    exact this
  exact ⟨hl1, hlh, hh12, hlolen, hhslen, hgb, hj1, fun t ht => ⟨memA t ht, memB t ht⟩, stl, sth, vlo, vhi⟩
end CutSound.ThrLeaf
end
end
section
noncomputable section
namespace CutSound.ThrReg
open Finset CutSound.Boxes CutSound.Node CutSound.Long CutSound.LogShort CutSound.ThrMu
open scoped ArithmeticFunction.Moebius
def record (R : ℕ) : ℕ → Pilot.Thr.Reg
  | 0 => Pilot.Thr.regEmpty
  | n + 1 => Pilot.Thr.update (record R n) (moeb (n + 1)) (LogBin.logBin R (n + 1)) (n + 1)
def dividers (n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun d => d.Coprime wheel)
def refState (R : ℕ) (D : Finset ℕ) : Pilot.Thr.Reg :=
  ⟨(invBox D).lo, (invBox D).hi, total D, (logBox R D).lo, (logBox R D).hi, (D.filter fun d => μ d ≠ 0).card⟩
theorem tLoP {z : ℤ} (b : Box) (hz : 0 ≤ z) : (times z b).lo = z * b.lo := by
  unfold times
  rw [if_pos hz]
theorem tLoN {z : ℤ} (b : Box) (hz : ¬ 0 ≤ z) : (times z b).lo = z * b.hi := by
  unfold times
  rw [if_neg hz]
theorem tHiP {z : ℤ} (b : Box) (hz : 0 ≤ z) : (times z b).hi = z * b.hi := by
  unfold times
  rw [if_pos hz]
theorem tHiN {z : ℤ} (b : Box) (hz : ¬ 0 ≤ z) : (times z b).hi = z * b.lo := by
  unfold times
  rw [if_neg hz]
theorem no_change (s : Pilot.Thr.Reg) (j d : ℕ) : Pilot.Thr.update s 0 j d = s := by
  cases s
  simp [Pilot.Thr.update]
theorem record_succ (R n : ℕ) :
    record R (n + 1) = Pilot.Thr.update (record R n) (moeb (n + 1)) (LogBin.logBin R (n + 1)) (n + 1) := rfl
theorem addTerm (R : ℕ) {d : ℕ} {D : Finset ℕ} (fresh : d ∉ D) :
    refState R (insert d D) = Pilot.Thr.update (refState R D) (μ d) (LogBin.logBin R d) d := by
  unfold refState Pilot.Thr.update
  simp only [invBox, logBox, total, Boxes.sum, Finset.sum_insert fresh, Finset.filter_insert]
  congr 1
  · rw [add_comm]
    rfl
  · rw [add_comm]
    rfl
  · exact add_comm _ _
  · rw [add_comm]
    unfold logarithm
    by_cases hm : 0 ≤ μ d
    · rw [tLoP _ hm, if_pos hm]
    · rw [tLoN _ hm, if_neg hm]
  · rw [add_comm]
    unfold logarithm
    by_cases hm : 0 ≤ μ d
    · rw [tHiP _ hm, if_pos hm]
    · rw [tHiN _ hm, if_neg hm]
  · have hnot : d ∉ D.filter (fun e => μ e ≠ 0) := fun h => fresh (Finset.mem_filter.mp h).1
    by_cases hm : μ d = 0
    · rw [if_neg (fun h => h hm), if_pos hm, add_zero]
    · rw [if_pos hm, if_neg hm, Finset.card_insert_of_notMem hnot]
theorem record_eq (R : ℕ) (n : ℕ) : record R n = refState R (dividers n) := by
  induction n with
  | zero => simp [record, Pilot.Thr.regEmpty, refState, dividers, invBox, logBox, total, Boxes.sum]
  | succ n ih =>
    have upto : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext d
      simp only [mem_Icc, mem_insert]
      omega
    have fresh : n+1 ∉ dividers n := by simp [dividers]
    rw [record_succ, ih]
    by_cases cop : (n+1).Coprime wheel
    · have changeD : dividers (n+1) = insert (n+1) (dividers n) := by
        simp [dividers, upto, filter_insert, cop]
      rw [changeD, addTerm R fresh, moeb, if_pos cop]
    · have changeD : dividers (n+1) = dividers n := by
        simp [dividers, upto, filter_insert, cop]
      rw [changeD, moeb, if_neg cop, no_change]
theorem center_record (R B x J : ℕ) :
    Node.center R B x J =
      sub (times (x:ℤ) (posProd ⟨3*(J:ℤ) - 3*(R:ℤ), 3*(J:ℤ) + 1 - 3*(R:ℤ)⟩
          ⟨(record (3*R) (x/B)).il, (record (3*R) (x/B)).iu⟩))
        (times ((B:ℤ)*F) (add (times (record (3*R) (x/B)).mass (sub (logarithm (3*R) B) (point ((3*R : ℕ) : ℤ))))
          ⟨(record (3*R) (x/B)).ll, (record (3*R) (x/B)).lu⟩)) := by
  rw [record_eq]
  rfl
theorem nz_record (R B x : ℕ) : (nonzeroDivs B x).card = (record (3*R) (x/B)).nz := by
  rw [record_eq]
  rfl
def adHi (R jb : ℕ) (st : Pilot.Thr.Reg) : ℤ :=
  (if 0 ≤ st.mass then st.mass * ((jb : ℤ) + 1 - 3 * (R : ℤ)) else st.mass * ((jb : ℤ) - 3 * (R : ℤ))) + st.lu
def adLo (R jb : ℕ) (st : Pilot.Thr.Reg) : ℤ :=
  (if 0 ≤ st.mass then st.mass * ((jb : ℤ) - 3 * (R : ℤ)) else st.mass * ((jb : ℤ) + 1 - 3 * (R : ℤ))) + st.ll
theorem center_lo (R B x J : ℕ) :
    (Node.center R B x J).lo =
      (x:ℤ) * (if 0 ≤ (record (3*R) (x/B)).il then (record (3*R) (x/B)).il * (3*(J:ℤ) - 3*(R:ℤ))
        else (record (3*R) (x/B)).il * (3*(J:ℤ) + 1 - 3*(R:ℤ))) -
      (B:ℤ) * (F:ℤ) * adHi R (LogBin.logBin (3*R) B) (record (3*R) (x/B)) := by
  rw [center_record]
  generalize record (3*R) (x/B) = st
  have hx : (0:ℤ) ≤ (x:ℤ) := Nat.cast_nonneg x
  have hBF : (0:ℤ) ≤ (B:ℤ) * (F:ℤ) := by positivity
  show (times (x:ℤ) _).lo + -(times ((B:ℤ)*F) _).hi = _
  rw [tLoP _ hx, tHiP _ hBF]
  show (x:ℤ) * (times st.il _).lo + -(((B:ℤ)*F) * ((times st.mass _).hi + st.lu)) = _
  unfold adHi
  by_cases h1 : 0 ≤ st.il <;> by_cases h2 : 0 ≤ st.mass
  · rw [tLoP _ h1, tHiP _ h2, if_pos h1, if_pos h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
  · rw [tLoP _ h1, tHiN _ h2, if_pos h1, if_neg h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
  · rw [tLoN _ h1, tHiP _ h2, if_neg h1, if_pos h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
  · rw [tLoN _ h1, tHiN _ h2, if_neg h1, if_neg h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
theorem center_hi (R B x J : ℕ) :
    (Node.center R B x J).hi =
      (x:ℤ) * (if 0 ≤ (record (3*R) (x/B)).iu then (record (3*R) (x/B)).iu * (3*(J:ℤ) + 1 - 3*(R:ℤ))
        else (record (3*R) (x/B)).iu * (3*(J:ℤ) - 3*(R:ℤ))) -
      (B:ℤ) * (F:ℤ) * adLo R (LogBin.logBin (3*R) B) (record (3*R) (x/B)) := by
  rw [center_record]
  generalize record (3*R) (x/B) = st
  have hx : (0:ℤ) ≤ (x:ℤ) := Nat.cast_nonneg x
  have hBF : (0:ℤ) ≤ (B:ℤ) * (F:ℤ) := by positivity
  show (times (x:ℤ) _).hi + -(times ((B:ℤ)*F) _).lo = _
  rw [tHiP _ hx, tLoP _ hBF]
  show (x:ℤ) * (times st.iu _).hi + -(((B:ℤ)*F) * ((times st.mass _).lo + st.ll)) = _
  unfold adLo
  by_cases h1 : 0 ≤ st.iu <;> by_cases h2 : 0 ≤ st.mass
  · rw [tHiP _ h1, tLoP _ h2, if_pos h1, if_pos h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
  · rw [tHiP _ h1, tLoN _ h2, if_pos h1, if_neg h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
  · rw [tHiN _ h1, tLoP _ h2, if_neg h1, if_pos h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
  · rw [tHiN _ h1, tLoN _ h2, if_neg h1, if_neg h2]
    simp only [Boxes.sub, Boxes.add, Boxes.neg, Boxes.logarithm, Boxes.point]
    push_cast
    ring
theorem descend_link (s : ℕ) : ∀ k j, Pilot.Edge.descend s k j = Edge.descend s k j := by
  intro k
  induction k with
  | zero =>
    intro j
    rfl
  | succ k ih =>
    intro j
    simp only [Pilot.Edge.descend, Edge.descend, ih]
    all_goals rfl
theorem atIdx_link (s j : ℕ) : Pilot.Edge.atIdx s j = Edge.atIdx s j := by
  unfold Pilot.Edge.atIdx Edge.atIdx
  exact descend_link s 40 j
theorem mul_link (p : ℕ × ℕ) (s : ℕ) : Pilot.Edge.mul p (Pilot.Edge.unit s) = Edge.mul p (Edge.unit s) := rfl
theorem pin_sound {R s d j : ℕ} (hR : 0 < R) (hs : Edge.Covers R 1 (Edge.unit s)) (hd : 0 < d)
    (h : Pilot.Thr.pin s d j = true) : LogBin.logBin R d = j := by
  unfold Pilot.Thr.pin at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.one_shiftLeft] at h
  obtain ⟨⟨hj, h1⟩, h2⟩ := h
  have e1 : Pilot.Edge.atIdx s j = Edge.atIdx s j := atIdx_link s j
  have e2 : Pilot.Edge.mul (Edge.atIdx s j) (Pilot.Edge.unit s) = Edge.mul (Edge.atIdx s j) (Edge.unit s) :=
    mul_link _ s
  rw [e1] at h1 h2
  rw [e2] at h2
  have cp := Edge.atIdx_covers hs hj
  have cr := Edge.mul_covers cp hs
  have hS : (0:ℝ) < (Edge.scale : ℝ) := by exact_mod_cast Edge.scale_pos
  have h1n : (Edge.atIdx s j).2 ≤ d * Edge.scale := by
    rw [Edge.scale_eq, ← Nat.shiftLeft_eq]
    exact h1
  have h2n : d * Edge.scale < (Edge.mul (Edge.atIdx s j) (Edge.unit s)).1 := by
    rw [Edge.scale_eq, ← Nat.shiftLeft_eq]
    exact h2
  have h1' : ((Edge.atIdx s j).2 : ℝ) ≤ (d : ℝ) * (Edge.scale : ℝ) := by exact_mod_cast h1n
  have h2' : (d : ℝ) * (Edge.scale : ℝ) < ((Edge.mul (Edge.atIdx s j) (Edge.unit s)).1 : ℝ) := by
    exact_mod_cast h2n
  have c1 := cp.2
  have c2 := cr.1
  have lo : Edge.ideal R j ≤ d := by
    have e : Real.exp ((j:ℝ)/(R:ℝ)) ≤ (d:ℝ) := by
      have k : (Edge.scale:ℝ) * Real.exp ((j:ℝ)/(R:ℝ)) ≤ (Edge.scale:ℝ) * (d:ℝ) := by
        calc (Edge.scale:ℝ) * Real.exp ((j:ℝ)/(R:ℝ)) ≤ ((Edge.atIdx s j).2 : ℝ) := c1
          _ ≤ (d:ℝ) * (Edge.scale:ℝ) := h1'
          _ = (Edge.scale:ℝ) * (d:ℝ) := mul_comm _ _
      exact le_of_mul_le_mul_left k hS
    unfold Edge.ideal
    exact Nat.ceil_le.mpr e
  have hi : d < Edge.ideal R (j + 1) := by
    have e : (d:ℝ) < Real.exp (((j + 1 : ℕ) : ℝ)/(R:ℝ)) := by
      have k : (Edge.scale:ℝ) * (d:ℝ) < (Edge.scale:ℝ) * Real.exp (((j + 1 : ℕ) : ℝ)/(R:ℝ)) := by
        calc (Edge.scale:ℝ) * (d:ℝ) = (d:ℝ) * (Edge.scale:ℝ) := mul_comm _ _
          _ < ((Edge.mul (Edge.atIdx s j) (Edge.unit s)).1 : ℝ) := h2'
          _ ≤ (Edge.scale:ℝ) * Real.exp (((j + 1 : ℕ) : ℝ)/(R:ℝ)) := c2
      exact lt_of_mul_lt_mul_left k hS.le
    unfold Edge.ideal
    exact Nat.lt_ceil.mpr e
  exact Edge.logBin_of_edges hR hd lo hi
theorem adv_sound {R3 s3 : ℕ} (hR : 0 < R3) (hs : Edge.Covers R3 1 (Edge.unit s3)) :
    ∀ (k n : ℕ) (st : Pilot.Thr.Reg) (logs : List ℕ) (st' : Pilot.Thr.Reg) (logs' : List ℕ),
    n + k < 11449 → st = record R3 n →
    Pilot.Thr.adv wheel s3 k n st logs = some (st', logs') → st' = record R3 (n + k) := by
  intro k
  induction k with
  | zero =>
    intro n st logs st' logs' _ hst h
    simp only [Pilot.Thr.adv, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, hst, Nat.add_zero]
  | succ k ih =>
    intro n st logs st' logs' hk hst h
    have hmu : Pilot.Thr.muW wheel (n + 1) = moeb (n + 1) := muW_moeb (by omega) (by omega)
    simp only [Pilot.Thr.adv] at h
    rw [hmu] at h
    have e : n + 1 + k = n + (k + 1) := by omega
    by_cases hm : moeb (n + 1) = 0
    · rw [if_pos hm] at h
      have hr : st = record R3 (n + 1) := by rw [record_succ, hm, no_change, hst]
      have := ih (n + 1) st logs st' logs' (by omega) hr h
      rw [this, e]
    · rw [if_neg hm] at h
      cases logs with
      | nil => simp at h
      | cons j ls =>
        simp only at h
        by_cases hp : Pilot.Thr.pin s3 (n + 1) j = true
        · rw [if_pos hp] at h
          have hl := pin_sound hR hs (by omega : 0 < n + 1) hp
          have hr : Pilot.Thr.update st (moeb (n + 1)) j (n + 1) = record R3 (n + 1) := by
            rw [record_succ, hl, hst]
          have := ih (n + 1) _ ls st' logs' (by omega) hr h
          rw [this, e]
        · rw [if_neg hp] at h
          simp at h
theorem quiet_sound {R3 : ℕ} : ∀ (k n : ℕ), n + k < 11449 → Pilot.Thr.quiet wheel k n = true →
    ∀ m, n ≤ m → m ≤ n + k → record R3 m = record R3 n := by
  intro k
  induction k with
  | zero =>
    intro n _ _ m h1 h2
    have : m = n := by omega
    rw [this]
  | succ k ih =>
    intro n hk h m h1 h2
    simp only [Pilot.Thr.quiet, Bool.and_eq_true, beq_iff_eq] at h
    have hmu : Pilot.Thr.muW wheel (n + 1) = moeb (n + 1) := muW_moeb (by omega) (by omega)
    rw [hmu] at h
    have hstep : record R3 (n + 1) = record R3 n := by rw [record_succ, h.1, no_change]
    by_cases hmn : m = n
    · rw [hmn]
    · rw [ih (n + 1) (by omega) h.2 m (by omega) (by omega), hstep]
theorem walk_sound {R s3 jb : ℕ} (hR : 0 < R) (hs : Edge.Covers (3*R) 1 (Edge.unit s3)) :
    ∀ (ps : List Pilot.Thr.Page) (n : ℕ) (st : Pilot.Thr.Reg) (pa : ℕ) (sa : Pilot.Thr.Reg) (logs : List ℕ),
    st = record (3*R) n → (∀ m, pa ≤ m → m ≤ n → record (3*R) m = sa) → pa ≤ n → n < 11449 →
    Pilot.Thr.walk wheel s3 R jb ps n st pa sa logs = true →
    ∀ p ∈ ps, ∀ m, p.a ≤ m → m < p.b → Pilot.Thr.derivedOk R jb (record (3*R) m) p = true := by
  have hR3 : 0 < 3 * R := by omega
  intro ps
  induction ps with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ p hp
    simp at hp
  | cons q qs ih =>
    intro n st pa sa logs hst hsa hpa hn h p hp m hm1 hm2
    simp only [Pilot.Thr.walk] at h
    by_cases hqa : q.a = pa
    · rw [if_pos hqa] at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨⟨hb, hd⟩, hw⟩ := h
      rcases List.mem_cons.mp hp with hpq | hp'
      · rw [hpq] at hm1 hm2 ⊢
        rw [hsa m (by omega) (by omega)]
        exact hd
      · exact ih n st pa sa logs hst hsa hpa hn hw p hp' m hm1 hm2
    · rw [if_neg hqa] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      cases hadv : Pilot.Thr.adv wheel s3 (q.a - n) n st logs with
      | none =>
        rw [hadv] at h4
        simp at h4
      | some r =>
        obtain ⟨st', logs'⟩ := r
        rw [hadv] at h4
        simp only [Bool.and_eq_true] at h4
        obtain ⟨⟨hd, hq⟩, hw⟩ := h4
        have hst' : st' = record (3*R) q.a := by
          have := adv_sound hR3 hs (q.a - n) n st logs st' logs' (by omega) hst hadv
          rwa [show n + (q.a - n) = q.a by omega] at this
        have hqu := quiet_sound (R3 := 3*R) (q.b - 1 - q.a) q.a (by omega) hq
        rcases List.mem_cons.mp hp with hpq | hp'
        · rw [hpq] at hm1 hm2 ⊢
          rw [hqu m hm1 (by omega), ← hst']
          exact hd
        · refine ih (q.b - 1) st' q.a st' logs' ?_ ?_ (by omega) (by omega) hw p hp' m hm1 hm2
          · rw [hqu (q.b - 1) (by omega) (by omega), hst']
          · intro m' h1' h2'
            rw [hqu m' h1' (by omega), hst']
theorem derivedOk_eq {R jb : ℕ} {st : Pilot.Thr.Reg} {p : Pilot.Thr.Page}
    (h : Pilot.Thr.derivedOk R jb st p = true) :
    st.il = p.il ∧ st.iu = p.iu ∧ adLo R jb st = p.adlo ∧ adHi R jb st = p.adhi ∧ st.nz = p.nz := by
  unfold Pilot.Thr.derivedOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩
theorem kLo_page {R D x J : ℕ} {p : Pilot.Thr.Page}
    (h : Pilot.Thr.derivedOk R (LogBin.logBin (3*R) Node.cap) (record (3*R) (x / Node.cap)) p = true) :
    PagesThr.kLo R D x J =
      840 * (Rank.numerator : ℤ) * ((x:ℤ) * (if 0 ≤ p.il then p.il * (3*(J:ℤ) - 3*(R:ℤ))
        else p.il * (3*(J:ℤ) + 1 - 3*(R:ℤ))) - (Node.cap:ℤ) * (Node.F:ℤ) * p.adhi) -
      840 * (Node.fac 9 : ℤ) * (p.nz : ℤ) * (D:ℤ) * (3*(J:ℤ) + 1) := by
  obtain ⟨e1, _, _, e4, e5⟩ := derivedOk_eq h
  unfold PagesThr.kLo
  rw [center_lo, nz_record R, e1, e4, e5]
theorem kHi_page {R D x J : ℕ} {p : Pilot.Thr.Page}
    (h : Pilot.Thr.derivedOk R (LogBin.logBin (3*R) Node.cap) (record (3*R) (x / Node.cap)) p = true) :
    PagesThr.kHi R D x J =
      840 * (Rank.numerator : ℤ) * ((x:ℤ) * (if 0 ≤ p.iu then p.iu * (3*(J:ℤ) + 1 - 3*(R:ℤ))
        else p.iu * (3*(J:ℤ) - 3*(R:ℤ))) - (Node.cap:ℤ) * (Node.F:ℤ) * p.adlo) +
      840 * (Node.fac 9 : ℤ) * ((p.nz : ℤ) * (D:ℤ) + 13) * (3*(J:ℤ) + 1) := by
  obtain ⟨_, e2, e3, _, e5⟩ := derivedOk_eq h
  unfold PagesThr.kHi
  rw [center_hi, nz_record R, e2, e3, e5]
end CutSound.ThrReg
end
end
section
noncomputable section
namespace CutSound.ThrO2
open CutSound.ThrLeaf CutSound.ThrReg
theorem tilesL_sound (N : ℕ) : ∀ (Ls : List Pilot.Thr.Leaf) (a a' : ℕ), Pilot.Thr.tilesL N a Ls = some a' →
    a ≤ a' ∧ ∀ ν, a ≤ ν → ν < a' → ∃ L ∈ Ls, L.s ≤ ν ∧ ν < L.s + L.len ∧ (ν < N → ν < L.s + L.lo) ∧
      (1 ≤ ν → L.s + L.hs ≤ ν)
  | [], a, a', h => by
    simp only [Pilot.Thr.tilesL, Option.some.injEq] at h
    exact ⟨h.le, fun ν h1 h2 => absurd h2 (by omega)⟩
  | L :: Ls, a, a', h => by
    simp only [Pilot.Thr.tilesL] at h
    by_cases hc : (L.s == a && Nat.ble 1 L.len && Nat.ble (min (L.s + L.len) N) (L.s + L.lo) &&
        Nat.ble (L.s + L.hs) (max L.s 1)) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
      obtain ⟨⟨⟨hs, hl⟩, hlo⟩, hhs⟩ := hc
      obtain ⟨hle, ih⟩ := tilesL_sound N Ls (L.s + L.len) a' h
      refine ⟨by omega, fun ν h1 h2 => ?_⟩
      by_cases hν : ν < L.s + L.len
      · refine ⟨L, List.mem_cons.mpr (Or.inl rfl), by omega, hν, fun hN => ?_, fun h1' => ?_⟩
        · omega
        · omega
      · obtain ⟨L', hL', h'⟩ := ih ν (by omega) h2
        exact ⟨L', List.mem_cons.mpr (Or.inr hL'), h'⟩
    · rw [if_neg hc] at h
      simp at h
theorem tiles_sound (N : ℕ) : ∀ (ps : List Pilot.Thr.Page) (a b : ℕ), Pilot.Thr.tiles N a ps b = true →
    ∀ ν, a ≤ ν → ν < b → ∃ p ∈ ps, ∃ L ∈ p.leaves, L.s ≤ ν ∧ ν < L.s + L.len ∧ (ν < N → ν < L.s + L.lo) ∧
      (1 ≤ ν → L.s + L.hs ≤ ν)
  | [], a, b, h => by
    simp only [Pilot.Thr.tiles, beq_iff_eq] at h
    intro ν h1 h2
    omega
  | p :: ps, a, b, h => by
    simp only [Pilot.Thr.tiles] at h
    cases ht : Pilot.Thr.tilesL N a p.leaves with
    | none =>
      rw [ht] at h
      simp at h
    | some a' =>
      rw [ht] at h
      simp only at h
      obtain ⟨_, hcov⟩ := tilesL_sound N p.leaves a a' ht
      intro ν h1 h2
      by_cases hν : ν < a'
      · obtain ⟨L, hL, hh⟩ := hcov ν h1 hν
        exact ⟨p, List.mem_cons.mpr (Or.inl rfl), L, hL, hh⟩
      · obtain ⟨p', hp', L, hL, hh⟩ := tiles_sound N ps a' b h ν (by omega) h2
        exact ⟨p', List.mem_cons.mpr (Or.inr hp'), L, hL, hh⟩
theorem groupOk_sound {C : Pilot.Thr.Cst} {N tlW thW gb A B : ℕ} {ps : List Pilot.Thr.Page}
    (h : Pilot.Thr.groupOk C N tlW thW gb A B ps = true) :
    Pilot.Thr.tiles N A ps B = true ∧ ∀ p ∈ ps, ∀ L ∈ p.leaves, Pilot.Thr.leafOk C gw0 tlW thW gb p L = true := by
  unfold Pilot.Thr.groupOk at h
  rw [withGW_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩
theorem jt_cases {Jt Jm Q Y : ℤ} (h0 : 0 ≤ Jt) (h1 : Jt ≤ Jm) (hY : 0 ≤ Y) (hv : 0 ≤ Y - Jm * Q) :
    0 ≤ Y - Jt * Q := by
  by_cases hQ : 0 ≤ Q
  · have : Jt * Q ≤ Jm * Q := mul_le_mul_of_nonneg_right h1 hQ
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (show Q ≤ 0 by linarith) h0
    rw [mul_zero] at h2
    linarith
theorem cell_lo {R f H BF D X U T il adhi nz Jm Jt J clo kl : ℤ}
    (hkl : kl = 840 * H * (X * (il * (3 * J + clo)) - BF * adhi) - 840 * f * nz * D * (3 * J + 1))
    (h0 : 0 ≤ Jt) (h1 : Jt ≤ Jm) (hY : 0 ≤ 9 * R * R * f * X)
    (hv : 0 ≤ 9 * R * R * f * X - Jm * (1680 * R * f * U - 4 * f * T -
      3360 * (H * (X * (il * (3 * J + clo)) - BF * adhi) - f * nz * D * (3 * J + 1)))) :
    U * (840 * (3 * R) * f) * (3360 * Jt) ≤
      6 * (3360 * Jt) * f * T + 6 * (3360 * Jt) * kl + (840 * (3 * R) * f) * 6 * X * (3 * R) := by
  have k := jt_cases h0 h1 hY hv
  have e : (6 * (3360 * Jt) * f * T + 6 * (3360 * Jt) * kl + (840 * (3 * R) * f) * 6 * X * (3 * R)) -
      U * (840 * (3 * R) * f) * (3360 * Jt) =
      5040 * (9 * R * R * f * X - Jt * (1680 * R * f * U - 4 * f * T -
        3360 * (H * (X * (il * (3 * J + clo)) - BF * adhi) - f * nz * D * (3 * J + 1)))) := by
    rw [hkl]
    ring
  linarith
theorem cell_hi {R f H BF D L U T iu adlo nz Jm Jt J chi kh : ℤ}
    (hkh : kh = 840 * H * (U * (iu * (3 * J + chi)) - BF * adlo) + 840 * f * (nz * D + 13) * (3 * J + 1))
    (h0 : 0 ≤ Jt) (h1 : Jt ≤ Jm) (hY : 0 ≤ 9 * R * R * f * L)
    (hv : 0 ≤ 9 * R * R * f * L - Jm * (4 * f * T + 3360 * (H * (U * (iu * (3 * J + chi)) - BF * adlo) +
      f * (nz * D + 13) * (3 * J + 1)) - 1680 * R * f * L)) :
    6 * (3360 * Jt) * f * T + 6 * (3360 * Jt) * kh ≤
      L * (840 * (3 * R) * f) * (3360 * Jt) + (840 * (3 * R) * f) * 6 * L * (3 * R) := by
  have k := jt_cases h0 h1 hY hv
  have e : (L * (840 * (3 * R) * f) * (3360 * Jt) + (840 * (3 * R) * f) * 6 * L * (3 * R)) -
      (6 * (3360 * Jt) * f * T + 6 * (3360 * Jt) * kh) =
      5040 * (9 * R * R * f * L - Jt * (4 * f * T + 3360 * (H * (U * (iu * (3 * J + chi)) - BF * adlo) +
        f * (nz * D + 13) * (3 * J + 1)) - 1680 * R * f * L)) := by
    rw [hkh]
    ring
  linarith
theorem il_clo (il J R : ℤ) :
    (if 0 ≤ il then il * (3 * J - 3 * R) else il * (3 * J + 1 - 3 * R)) =
      il * (3 * J + (if 0 ≤ il then -3 * R else 1 - 3 * R)) := by
  split_ifs <;> ring
theorem iu_chi (iu J R : ℤ) :
    (if 0 ≤ iu then iu * (3 * J + 1 - 3 * R) else iu * (3 * J - 3 * R)) =
      iu * (3 * J + (if 0 ≤ iu then 1 - 3 * R else -3 * R)) := by
  split_ifs <;> ring
theorem vLo_eq (C : Pilot.Thr.Cst) (p : Pilot.Thr.Page) (L : Pilot.Thr.Leaf) (t : ℕ) :
    vLo C p L t = (C.phi:ℤ) * (9 * (C.R:ℤ) * C.R * C.f * (xv C L (t + 1) : ℤ)) - (Pilot.Thr.jm C L : ℤ) *
      (10080 * (C.R:ℤ) * C.f * (xv C L (t + 2) : ℤ) - 4 * (C.phi:ℤ) * (C.f:ℤ) * polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t -
        3360 * (C.phi:ℤ) * ((C.H:ℤ) * ((xv C L (t + 1) : ℤ) *
          (p.il * (3 * ((C.J0 + L.s + t : ℕ) : ℤ) + Pilot.Thr.clo C p)) -
          (C.BF:ℤ) * p.adhi) - (C.f:ℤ) * (p.nz:ℤ) * (C.D:ℤ) * (3 * ((C.J0 + L.s + t : ℕ) : ℤ) + 1))) := by
  unfold vLo Pilot.Thr.cXc Pilot.Thr.cXu Pilot.Thr.cJX Pilot.Thr.cOne Pilot.Thr.cRm Pilot.Thr.cTL Pilot.Thr.j1
  push_cast
  ring
theorem vHi_eq (C : Pilot.Thr.Cst) (p : Pilot.Thr.Page) (L : Pilot.Thr.Leaf) (t : ℕ) :
    vHi C p L t = (C.phi:ℤ) * (9 * (C.R:ℤ) * C.R * C.f * (xv C L t : ℤ)) - (Pilot.Thr.jm C L : ℤ) *
      (4 * (C.phi:ℤ) * (C.f:ℤ) * polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t +
        3360 * (C.phi:ℤ) * ((C.H:ℤ) * ((xv C L (t + 1) : ℤ) *
          (p.iu * (3 * ((C.J0 + L.s + t : ℕ) : ℤ) + Pilot.Thr.chi C p)) -
          (C.BF:ℤ) * p.adlo) + (C.f:ℤ) * ((p.nz:ℤ) * (C.D:ℤ) + 13) * (3 * ((C.J0 + L.s + t : ℕ) : ℤ) + 1)) -
        10080 * (C.R:ℤ) * C.f * (xv C L t : ℤ)) := by
  unfold vHi Pilot.Thr.dXd Pilot.Thr.dXc Pilot.Thr.dJX Pilot.Thr.dOne Pilot.Thr.dRm Pilot.Thr.dTH Pilot.Thr.j1
  push_cast
  ring
theorem kLoQ_page {q R D x J : ℕ} {p : Pilot.Thr.Page}
    (h : Pilot.Thr.derivedOk R (LogBin.logBin (3*R) Node.cap) (record (3*R) (x / Node.cap)) p = true) :
    PagesIfaceQ.kLoQ q R D x J =
      840 * (Rank.numerator : ℤ) * ((x:ℤ) * (if 0 ≤ p.il then p.il * (3*(J:ℤ) - 3*(R:ℤ))
        else p.il * (3*(J:ℤ) + 1 - 3*(R:ℤ))) - (Node.cap:ℤ) * (Node.F:ℤ) * p.adhi) -
      840 * (Node.fac q : ℤ) * (p.nz : ℤ) * (D:ℤ) * (3*(J:ℤ) + 1) := by
  obtain ⟨e1, _, _, e4, e5⟩ := derivedOk_eq h
  unfold PagesIfaceQ.kLoQ
  rw [center_lo, nz_record R, e1, e4, e5]
theorem kHiQ_page {q R D x J : ℕ} {p : Pilot.Thr.Page}
    (h : Pilot.Thr.derivedOk R (LogBin.logBin (3*R) Node.cap) (record (3*R) (x / Node.cap)) p = true) :
    PagesIfaceQ.kHiQ q R D x J =
      840 * (Rank.numerator : ℤ) * ((x:ℤ) * (if 0 ≤ p.iu then p.iu * (3*(J:ℤ) + 1 - 3*(R:ℤ))
        else p.iu * (3*(J:ℤ) - 3*(R:ℤ))) - (Node.cap:ℤ) * (Node.F:ℤ) * p.adlo) +
      840 * (Node.fac q : ℤ) * ((p.nz : ℤ) * (D:ℤ) + 13) * (3*(J:ℤ) + 1) := by
  obtain ⟨_, e2, e3, _, e5⟩ := derivedOk_eq h
  unfold PagesIfaceQ.kHiQ
  rw [center_hi, nz_record R, e2, e3, e5]
theorem cell_lo_of_leaf {q : ℕ} {C : Pilot.Thr.Cst} {p : Pilot.Thr.Page} {L : Pilot.Thr.Leaf} {t D : ℕ} {T : ℤ}
    (hphi : C.phi = Nat.totient q) (hf : C.f = Node.fac q) (hH : C.H = Rank.numerator)
    (hBF : C.BF = Node.cap * Node.F) (hD : C.D = D)
    (hd : Pilot.Thr.derivedOk C.R (LogBin.logBin (3*C.R) Node.cap)
      (record (3*C.R) (xv C L (t + 1) / Node.cap)) p = true)
    (hJm : 3 * (C.J0 + L.s + t + 1) + 1 ≤ Pilot.Thr.jm C L)
    (hT : polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t = T) (hv : 0 ≤ vLo C p L t) :
    (xv C L (t + 2) : ℤ) * (Node.den q C.R : ℤ) * (3360 * ((3 * (C.J0 + L.s + t + 1) + 1 : ℕ) : ℤ)) ≤
      (Nat.totient q : ℤ) * (3360 * ((3 * (C.J0 + L.s + t + 1) + 1 : ℕ) : ℤ)) * (Node.fac q : ℤ) * T +
      (Nat.totient q : ℤ) * (3360 * ((3 * (C.J0 + L.s + t + 1) + 1 : ℕ) : ℤ)) *
        PagesIfaceQ.kLoQ q C.R D (xv C L (t + 1)) (C.J0 + L.s + t) +
      (Node.den q C.R : ℤ) * (Nat.totient q : ℤ) * (xv C L (t + 1) : ℤ) * (3 * (C.R : ℤ)) := by
  rw [vLo_eq, hphi, hf, hH, hBF, hD, hT] at hv
  rw [kLoQ_page hd, il_clo]
  have h0 : (0:ℤ) ≤ ((3 * (C.J0 + L.s + t + 1) + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
  have h1 : ((3 * (C.J0 + L.s + t + 1) + 1 : ℕ) : ℤ) ≤ (Pilot.Thr.jm C L : ℤ) := by exact_mod_cast hJm
  have hY : 0 ≤ ((Nat.totient q : ℕ) : ℤ) *
      (9 * (C.R:ℤ) * C.R * ((Node.fac q : ℕ) : ℤ) * (xv C L (t + 1) : ℤ)) := by positivity
  have k := jt_cases h0 h1 hY hv
  rw [show (Node.den q C.R : ℤ) = 840 * (3 * (C.R:ℤ)) * (Node.fac q : ℤ) by unfold Node.den; push_cast; ring]
  simp only [Pilot.Thr.clo] at k
  push_cast at k ⊢
  linarith [k]
theorem cell_hi_of_leaf {q : ℕ} {C : Pilot.Thr.Cst} {p : Pilot.Thr.Page} {L : Pilot.Thr.Leaf} {t D : ℕ} {T : ℤ}
    (hphi : C.phi = Nat.totient q) (hf : C.f = Node.fac q) (hH : C.H = Rank.numerator)
    (hBF : C.BF = Node.cap * Node.F) (hD : C.D = D)
    (hd : Pilot.Thr.derivedOk C.R (LogBin.logBin (3*C.R) Node.cap)
      (record (3*C.R) (xv C L (t + 1) / Node.cap)) p = true)
    (hJm : 3 * (C.J0 + L.s + t) + 1 ≤ Pilot.Thr.jm C L)
    (hT : polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t = T) (hv : 0 ≤ vHi C p L t) :
    (Nat.totient q : ℤ) * (3360 * ((3 * (C.J0 + L.s + t) + 1 : ℕ) : ℤ)) * (Node.fac q : ℤ) * T +
      (Nat.totient q : ℤ) * (3360 * ((3 * (C.J0 + L.s + t) + 1 : ℕ) : ℤ)) *
        PagesIfaceQ.kHiQ q C.R D (xv C L (t + 1)) (C.J0 + L.s + t) ≤
      (xv C L t : ℤ) * (Node.den q C.R : ℤ) * (3360 * ((3 * (C.J0 + L.s + t) + 1 : ℕ) : ℤ)) +
      (Node.den q C.R : ℤ) * (Nat.totient q : ℤ) * (xv C L t : ℤ) * (3 * (C.R : ℤ)) := by
  rw [vHi_eq, hphi, hf, hH, hBF, hD, hT] at hv
  rw [kHiQ_page hd, iu_chi]
  have h0 : (0:ℤ) ≤ ((3 * (C.J0 + L.s + t) + 1 : ℕ) : ℤ) := Nat.cast_nonneg _
  have h1 : ((3 * (C.J0 + L.s + t) + 1 : ℕ) : ℤ) ≤ (Pilot.Thr.jm C L : ℤ) := by exact_mod_cast hJm
  have hY : 0 ≤ ((Nat.totient q : ℕ) : ℤ) *
      (9 * (C.R:ℤ) * C.R * ((Node.fac q : ℕ) : ℤ) * (xv C L t : ℤ)) := by positivity
  have k := jt_cases h0 h1 hY hv
  rw [show (Node.den q C.R : ℤ) = 840 * (3 * (C.R:ℤ)) * (Node.fac q : ℤ) by unfold Node.den; push_cast; ring]
  simp only [Pilot.Thr.chi] at k
  push_cast at k ⊢
  linarith [k]
end CutSound.ThrO2
end
end
section
namespace CutSound.EdgeG
def taylorStep (R k : ℕ) (t : ℕ × ℕ) : ℕ × ℕ :=
  (t.1 * (R^k * k.factorial) + t.2, t.2 * (R^k * k.factorial))
def taylor (R : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k+1 => taylorStep R k (taylor R k)
theorem taylor_pos {R : ℕ} (hR : 0 < R) : ∀ n : ℕ, 0 < (taylor R n).2
  | 0 => Nat.one_pos
  | n+1 => by
    show 0 < (taylor R n).2 * (R^n * n.factorial)
    exact Nat.mul_pos (taylor_pos hR n) (Nat.mul_pos (pow_pos hR n) (Nat.factorial_pos n))
theorem taylor_eq {R : ℕ} (hR : 0 < R) : ∀ n : ℕ,
    ((taylor R n).1 : ℝ) / ((taylor R n).2 : ℝ) =
      ∑ k ∈ Finset.range n, (1/(R:ℝ))^k / (k.factorial : ℝ)
  | 0 => by simp [taylor]
  | n+1 => by
    rw [Finset.sum_range_succ, ← taylor_eq hR n]
    have hd : ((taylor R n).2 : ℝ) ≠ 0 := by exact_mod_cast (taylor_pos hR n).ne'
    have hr : (0:ℝ) < R := by exact_mod_cast hR
    have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hm : (R:ℝ)^n * (n.factorial : ℝ) ≠ 0 := (mul_pos (pow_pos hr n) hf).ne'
    simp only [taylor, taylorStep, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
    rw [one_div_pow, div_div, div_add_div _ _ hd hm, mul_one]
def seedOk (P R n s : ℕ) : Bool :=
  Nat.ble (s * (taylor R n).2) ((1 <<< P) * (taylor R n).1) &&
  Nat.ble ((1 <<< P) * ((taylor R n).1 * (R^n * n.factorial * n) + (taylor R n).2 * (n+1)))
    ((s+1) * ((taylor R n).2 * (R^n * n.factorial * n)))
theorem seed_covers {P R n s : ℕ} (hR : 0 < R) (hn : 0 < n) (ok : seedOk P R n s = true) :
    Covers P R 1 (unit s) := by
  simp only [seedOk, Bool.and_eq_true, Nat.ble_eq, Nat.one_shiftLeft] at ok
  obtain ⟨hlo, hhi⟩ := ok
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hb : (0:ℝ) < ((taylor R n).2 : ℝ) := by exact_mod_cast taylor_pos hR n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hD : (0:ℝ) < (R:ℝ)^n * (n.factorial : ℝ) * n := mul_pos (mul_pos (pow_pos hr n) hf) hn'
  have hS : (0:ℝ) ≤ (2:ℝ)^P := by positivity
  have x0 : (0:ℝ) ≤ 1/(R:ℝ) := by positivity
  have x1 : 1/(R:ℝ) ≤ 1 := by
    rw [div_le_one hr]
    exact Nat.one_le_cast.mpr hR
  have lo := Real.sum_le_exp_of_nonneg x0 n
  have hi := Real.exp_bound' x0 x1 hn
  have rem : (1/(R:ℝ))^n * ((n:ℝ)+1) / ((n.factorial:ℝ) * n) =
      ((n:ℝ)+1) / ((R:ℝ)^n * (n.factorial : ℝ) * n) := by
    rw [one_div_pow, one_div_mul_eq_div, div_div, ← mul_assoc]
  rw [← taylor_eq hR n] at lo hi
  rw [rem] at hi
  have clo : (s:ℝ) * ((taylor R n).2 : ℝ) ≤ (2:ℝ)^P * ((taylor R n).1 : ℝ) := by
    exact_mod_cast hlo
  have chi : (2:ℝ)^P * (((taylor R n).1 : ℝ) * ((R:ℝ)^n * (n.factorial : ℝ) * n) +
      ((taylor R n).2 : ℝ) * ((n:ℝ)+1)) ≤
      ((s:ℝ)+1) * (((taylor R n).2 : ℝ) * ((R:ℝ)^n * (n.factorial : ℝ) * n)) := by
    exact_mod_cast hhi
  simp only [Covers, unit, scale_eq, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  constructor
  · calc (s:ℝ) ≤ (2:ℝ)^P * (((taylor R n).1 : ℝ) / ((taylor R n).2 : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hb]
          exact clo
      _ ≤ (2:ℝ)^P * Real.exp (1/(R:ℝ)) := mul_le_mul_of_nonneg_left lo hS
  · calc (2:ℝ)^P * Real.exp (1/(R:ℝ))
        ≤ (2:ℝ)^P * (((taylor R n).1 : ℝ) / ((taylor R n).2 : ℝ) +
          ((n:ℝ)+1) / ((R:ℝ)^n * (n.factorial : ℝ) * n)) := mul_le_mul_of_nonneg_left hi hS
      _ ≤ (s:ℝ) + 1 := by
          rw [div_add_div _ _ hb.ne' hD.ne', mul_div_assoc', div_le_iff₀ (mul_pos hb hD)]
          exact chi
def seed283600_96 : ℕ := 79228441880633157645230483684
def seed283600_128 : ℕ := 340283566790356147859477297806659803788
theorem unit283600_96 : Covers 96 283600 1 (unit seed283600_96) :=
  seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem unit283600_128 : Covers 128 283600 1 (unit seed283600_128) :=
  seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
end CutSound.EdgeG
end
section
noncomputable section
namespace CutSound.ThrGen
open CutSound.ThrLeaf CutSound.ThrReg CutSound.ThrO2 CutSound.PagesQ9 CutSound.PagesIfaceQ
def gEnd (P : Plan) (g : ℕ) : ℕ := if g + 1 < P.G then P.st * (g + 1) else P.N + 1
theorem mem_flat {G : ℕ} {F : ℕ → List Pilot.Thr.Page} :
    ∀ g < G, ∀ p ∈ F g, p ∈ (List.range G).flatMap F := by
  intro g hg p hp
  exact List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hp⟩
theorem covers160 {R j : ℕ} {p : ℕ × ℕ} (h : EdgeG.Covers 160 R j p) : Edge.Covers R j p := h
theorem gof_range (P : Plan) (hst : 0 < P.st) (hG : 0 < P.G) (ν : ℕ) (hν : ν ≤ P.N) :
    P.st * gOf P ν ≤ ν ∧ ν < gEnd P (gOf P ν) ∧ gOf P ν < P.G := by
  have e : gOf P ν = min (ν / P.st) (P.G - 1) := rfl
  have a1 : P.st * (ν / P.st) ≤ ν := Nat.mul_div_le ν P.st
  have a2 : ν < P.st * (ν / P.st + 1) := Nat.lt_mul_div_succ ν hst
  rcases Nat.le_total (ν / P.st) (P.G - 1) with h | h
  · rw [e, min_eq_left h]
    unfold gEnd
    have a4 : P.G - 1 < P.G := Nat.sub_lt hG Nat.one_pos
    split_ifs with h'
    · exact ⟨a1, a2, Nat.lt_of_succ_lt h'⟩
    · exact ⟨a1, Nat.lt_succ_of_le hν, lt_of_le_of_lt h a4⟩
  · rw [e, min_eq_right h]
    unfold gEnd
    have a3 : P.st * (P.G - 1) ≤ P.st * (ν / P.st) := Nat.mul_le_mul_left _ h
    have a4 : P.G - 1 < P.G := Nat.sub_lt hG Nat.one_pos
    split_ifs with h'
    · exact absurd h' (by omega)
    · exact ⟨le_trans a3 a1, Nat.lt_succ_of_le hν, a4⟩
theorem gOf_eq (P : Plan) (hst : 0 < P.st) {g ν : ℕ} (hg : g < P.G) (h1 : P.st * g ≤ ν)
    (h2 : ν < gEnd P g) : gOf P ν = g := by
  unfold gOf
  unfold gEnd at h2
  have a1 : g ≤ ν / P.st := (Nat.le_div_iff_mul_le hst).mpr (by rw [Nat.mul_comm]; exact h1)
  split_ifs at h2 with hc
  · have a2 : ν / P.st < g + 1 := (Nat.div_lt_iff_lt_mul hst).mpr (by rw [Nat.mul_comm]; exact h2)
    have hd : ν / P.st = g := by omega
    rw [hd]
    exact min_eq_left (by omega)
  · rw [min_eq_right (by omega)]
    omega
theorem cover_aux (N K : ℕ) (sA sB : ℕ → ℕ) (hlast : sB (K - 1) = N + 1)
    (hstep : ∀ k < K - 1, sB k = sA (k + 1)) (ν : ℕ) (hν : ν ≤ N) :
    ∀ d m, m + d + 1 = K → sA m ≤ ν → ∃ k < K, sA k ≤ ν ∧ ν < sB k := by
  intro d
  induction d with
  | zero =>
    intro m hm h
    refine ⟨m, by omega, h, ?_⟩
    have e : m = K - 1 := by omega
    rw [e, hlast]
    omega
  | succ d ih =>
    intro m hm h
    by_cases hlt : ν < sB m
    · exact ⟨m, by omega, h, hlt⟩
    · have e := hstep m (by omega)
      exact ih (m + 1) (by omega) (by omega)
theorem o2_gen (q : ℕ) (P : Plan) (C : Pilot.Thr.Cst) (D : ℕ) (tlW thW : ℕ → ℕ)
    (K : ℕ) (sg sA sB : ℕ → ℕ) (sp : ℕ → List Pilot.Thr.Page) (pagesAll : List Pilot.Thr.Page)
    (s3 jb : ℕ) (logs : List ℕ)
    (hR : C.R = P.R) (hJ0 : C.J0 = P.J0) (hphi : C.phi = Nat.totient q) (hf : C.f = Node.fac q)
    (hH : C.H = Rank.numerator) (hBF : C.BF = Node.cap * Node.F) (hD : C.D = D) (hcap : C.cap = Node.cap)
    (hRpos : 0 < C.R) (hst : 0 < P.st) (hK : 0 < K)
    (hs96 : EdgeG.Covers 96 C.R 1 (EdgeG.unit C.seed)) (hm : (EdgeG.mhi 96 C.seed 13).1 ≤ 2^97)
    (htop : Edge.ideal C.R (C.J0 + P.N + 4096) < 2^48) (hj40 : C.J0 + P.N + 4096 < 2^40)
    (hs3 : Edge.Covers (3 * C.R) 1 (Edge.unit s3)) (hjb : Pilot.Thr.pin s3 Node.cap jb = true)
    (hwalk : Pilot.Thr.walk LogShort.wheel s3 C.R jb pagesAll 0 Pilot.Thr.regEmpty 0 Pilot.Thr.regEmpty logs = true)
    (h0 : sA 0 = 0) (hlast : sB (K - 1) = P.N + 1) (hstep : ∀ k < K - 1, sB k = sA (k + 1))
    (hsl : ∀ k < K, sg k < P.G ∧ P.st * sg k ≤ sA k ∧ sB k ≤ gEnd P (sg k))
    (hsub : ∀ k < K, ∀ p ∈ sp k, p ∈ pagesAll)
    (hchk : ∀ k < K, Pilot.Thr.groupOk C P.N (tlW (sg k)) (thW (sg k)) (gBase P (sg k)) (sA k) (sB k) (sp k) = true) :
    O2q q P D tlW thW := by
  have cap_pos : 0 < Node.cap := by decide
  have hjbe : LogBin.logBin (3 * C.R) Node.cap = jb := pin_sound (by omega) hs3 cap_pos hjb
  have rec0 : ∀ m, 0 ≤ m → m ≤ 0 → record (3 * C.R) m = Pilot.Thr.regEmpty := by
    intro m _ h2
    obtain rfl : m = 0 := by omega
    rfl
  have walkF : ∀ p ∈ pagesAll, ∀ m, p.a ≤ m → m < p.b →
      Pilot.Thr.derivedOk C.R (LogBin.logBin (3 * C.R) Node.cap) (record (3 * C.R) m) p = true := by
    rw [hjbe]
    exact walk_sound hRpos hs3 pagesAll 0 Pilot.Thr.regEmpty 0 Pilot.Thr.regEmpty logs rfl rec0 (le_refl 0)
      (by norm_num) hwalk
  have leafAt : ∀ ν ≤ P.N, ∃ k < K, ∃ p ∈ sp k, ∃ L ∈ p.leaves, L.s ≤ ν ∧ ν < L.s + L.len ∧
      (ν < P.N → ν < L.s + L.lo) ∧ (1 ≤ ν → L.s + L.hs ≤ ν) ∧
      LeafFacts C (tlW (gOf P ν)) (thW (gOf P ν)) (gBase P (gOf P ν)) p L := by
    intro ν hν
    obtain ⟨k, hk, h1, h2⟩ := cover_aux P.N K sA sB hlast hstep ν hν (K - 1) 0 (by omega) (by omega)
    obtain ⟨hgk, hs1, hs2⟩ := hsl k hk
    have he : gOf P ν = sg k := gOf_eq P hst hgk (le_trans hs1 h1) (lt_of_lt_of_le h2 hs2)
    obtain ⟨ht, hl⟩ := groupOk_sound (hchk k hk)
    obtain ⟨p, hp, L, hL, a1, a2, a3, a4⟩ := tiles_sound P.N _ _ _ ht ν h1 h2
    rw [he]
    refine ⟨k, hk, p, hp, L, hL, a1, a2, a3, a4, leaf_sound hs96 hm ?_ ?_ (hl p hp L hL)⟩
    · intro i hi
      show Edge.ideal C.R (C.J0 + L.s - 1 + i) < 2^48
      have hk : C.J0 + L.s - 1 + i ≤ C.J0 + P.N + 4096 := by omega
      exact lt_of_le_of_lt (Edge.ideal_mono C.R hk) htop
    · omega
  unfold O2q
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk, p, hp, L, _, a1, a2, a3, _, lf⟩ := leafAt i (by omega)
    obtain ⟨t, rfl⟩ : ∃ t, i = L.s + t := ⟨i - L.s, by omega⟩
    have htlo : t < L.lo := by
      have := a3 hi
      omega
    have htlen : t < L.len := by omega
    have hj1 := lf.j1
    rw [hJ0] at hj1
    have hxi : xv C L (t + 1) = node P (L.s + t) := by
      unfold xv node
      rw [hR, hJ0]
      congr 1
      omega
    have hxu : xv C L (t + 2) = node P (L.s + t + 1) := by
      unfold xv node
      rw [hR, hJ0]
      congr 1
      omega
    have hmb := lf.memb t htlen
    rw [hcap] at hmb
    have hd := walkF p (hsub k hk p hp) (xv C L (t + 1) / Node.cap)
      ((Nat.le_div_iff_mul_le cap_pos).mpr hmb.1) ((Nat.div_lt_iff_lt_mul cap_pos).mpr (Nat.lt_of_succ_le hmb.2))
    have hT : polyV (Pilot.Thr.ca0 C p L) (Pilot.Thr.ca1 C p L) (Pilot.Thr.ca2 C p L) (Pilot.Thr.ca3 C p L) t = tlOf P tlW (L.s + t) := by
      have hgb := lf.gb_le
      rw [← lf.tl t htlen]
      unfold tlOf lane96
      rw [show L.s - gBase P (gOf P (L.s + t)) + t = L.s + t - gBase P (gOf P (L.s + t)) by omega]
    have hJm : 3 * (C.J0 + L.s + t + 1) + 1 ≤ Pilot.Thr.jm C L := by
      unfold Pilot.Thr.jm
      omega
    have key := cell_lo_of_leaf hphi hf hH hBF hD hd hJm hT (lf.lo t htlo)
    have hJt : Jt P (L.s + t) = 3 * (C.J0 + L.s + t + 1) + 1 := by
      unfold Jt
      rw [hJ0]
      omega
    have hJ : J P (L.s + t) = C.J0 + L.s + t := by
      unfold J
      rw [hJ0]
      omega
    rw [← hxi, ← hxu, hJt, hJ, ← hR]
    exact key
  · obtain ⟨k, hk, p, hp, L, _, a1, a2, _, a4, lf⟩ := leafAt (i + 1) (by omega)
    obtain ⟨t, ht⟩ : ∃ t, i + 1 = L.s + t := ⟨i + 1 - L.s, by omega⟩
    have hths : L.hs ≤ t := by
      have := a4 (by omega)
      omega
    have htlen : t < L.len := by omega
    have hj1 := lf.j1
    rw [hJ0] at hj1
    have hxl : xv C L t = node P i := by
      unfold xv node
      rw [hR, hJ0]
      congr 1
      omega
    have hxu : xv C L (t + 1) = node P (i + 1) := by
      unfold xv node
      rw [hR, hJ0]
      congr 1
      omega
    have hmb := lf.memb t htlen
    rw [hcap] at hmb
    have hd := walkF p (hsub k hk p hp) (xv C L (t + 1) / Node.cap)
      ((Nat.le_div_iff_mul_le cap_pos).mpr hmb.1) ((Nat.div_lt_iff_lt_mul cap_pos).mpr (Nat.lt_of_succ_le hmb.2))
    have hT : polyV (Pilot.Thr.cb0 C p L) (Pilot.Thr.cb1 C p L) (Pilot.Thr.cb2 C p L) (Pilot.Thr.cb3 C p L) t = thOf P thW i := by
      have hgb := lf.gb_le
      rw [← lf.th t htlen]
      unfold thOf lane96
      rw [show L.s - gBase P (gOf P (i + 1)) + t = i + 1 - gBase P (gOf P (i + 1)) by omega]
    have hJm : 3 * (C.J0 + L.s + t) + 1 ≤ Pilot.Thr.jm C L := by
      unfold Pilot.Thr.jm
      omega
    have key := cell_hi_of_leaf hphi hf hH hBF hD hd hJm hT (lf.hi t hths htlen)
    have hJt : Jt P i = 3 * (C.J0 + L.s + t) + 1 := by
      unfold Jt
      rw [hJ0]
      omega
    have hJ : J P (i + 1) = C.J0 + L.s + t := by
      unfold J
      rw [hJ0]
      omega
    rw [← hxl, ← hxu, hJt, hJ, ← hR]
    exact key
end CutSound.ThrGen
end
end
section
noncomputable section
namespace CutSound.PagesSched
def jIdx (J0 i : ℕ) : ℕ := J0 + i
def node (R J0 i : ℕ) : ℕ := Edge.ideal R (J0 + i)
def jt (J0 i : ℕ) : ℕ := 3 * (J0 + (i + 1)) + 1
theorem node_eq (R J0 i : ℕ) : node R J0 i = Edge.ideal R (jIdx J0 i) := rfl
theorem node_mono (R J0 : ℕ) {i k : ℕ} (h : i ≤ k) : node R J0 i ≤ node R J0 k :=
  Edge.ideal_mono R (Nat.add_le_add_left h J0)
theorem nodes_of_ends {P R N J0 s v0 vN : ℕ} (hs : EdgeG.Covers P R 1 (EdgeG.unit s)) (hj : J0 + N < 2^40)
    (e0 : EdgeG.edgeOk P s J0 v0 = true) (eN : EdgeG.edgeOk P s (J0 + N) vN = true)
    (h0 : v0 ≤ 10^12) (h1 : 10^13 ≤ vN) (h2 : vN ≤ 11000000000000) (h3 : 3 * R + 1 ≤ v0) (h4 : 4 ≤ v0) :
    BridgeCells.Nodes R N (node R J0) (jIdx J0) := by
  have hv0 : v0 = Edge.ideal R J0 := EdgeG.edgeOk_sound hs (by omega) e0
  have hvN : vN = Edge.ideal R (J0 + N) := EdgeG.edgeOk_sound hs hj eN
  have e0' : node R J0 0 = v0 := (show node R J0 0 = Edge.ideal R J0 from rfl).trans hv0.symm
  have eN' : node R J0 N = vN := (show node R J0 N = Edge.ideal R (J0 + N) from rfl).trans hvN.symm
  have lo : ∀ i, v0 ≤ node R J0 i := fun i => e0'.symm.le.trans (node_mono R J0 (Nat.zero_le i))
  have hi : ∀ i ≤ N, node R J0 i ≤ vN := fun i hi => (node_mono R J0 hi).trans eN'.le
  exact ⟨e0'.le.trans h0, h1.trans eN'.symm.le, fun i _ => rfl, fun i _ => h3.trans (lo i),
    fun i _ => h4.trans (lo i), fun i _ => node_mono R J0 (Nat.le_succ i), fun i hi' => (hi (i+1) hi').trans h2⟩
theorem jt_ok (J0 N : ℕ) : ∀ i < N, 3 * jIdx J0 (i + 1) + 1 ≤ jt J0 i := fun _ _ => Nat.le_refl _
theorem nodes9 : BridgeCells.Nodes 283600 653014 (node 283600 7836157) (jIdx 7836157) :=
  nodes_of_ends (v0 := 999997924977) (vN := 10000009843078) EdgeG.unit283600_128 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
theorem jt9 : ∀ i < 653014, 3 * jIdx 7836157 (i + 1) + 1 ≤ jt 7836157 i := jt_ok 7836157 653014
end CutSound.PagesSched
end
end
section
noncomputable section
namespace CutSound.PagesSchedAll
open CutSound.PagesSched
def seed_q15_r197900 : ℕ := 340284086391512771202478953970525032812
theorem unit_q15_r197900 : EdgeG.Covers 128 197900 1 (EdgeG.unit seed_q15_r197900) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q15_r197900 : BridgeCells.Nodes 197900 455682 (node 197900 5468179) (jIdx 5468179) :=
  nodes_of_ends (v0 := 999999601606) (vN := 10000016738479) unit_q15_r197900 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q21_r133900 : ℕ := 340284908247582098106193603913024897778
theorem unit_q21_r133900 : EdgeG.Covers 128 133900 1 (EdgeG.unit seed_q21_r133900) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q21_r133900 : BridgeCells.Nodes 133900 308317 (node 133900 3699793) (jIdx 3699793) :=
  nodes_of_ends (v0 := 999994567432) (vN := 10000009606074) unit_q21_r133900 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q25_r88200 : ℕ := 340286225019532188974807135636460008010
theorem unit_q25_r88200 : EdgeG.Covers 128 88200 1 (EdgeG.unit seed_q25_r88200) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q25_r88200 : BridgeCells.Nodes 88200 203089 (node 88200 2437056) (jIdx 2437056) :=
  nodes_of_ends (v0 := 999999292235) (vN := 10000105711787) unit_q25_r88200 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q27_r98100 : ℕ := 340285835668148367610238068148704124246
theorem unit_q27_r98100 : EdgeG.Covers 128 98100 1 (EdgeG.unit seed_q27_r98100) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q27_r98100 : BridgeCells.Nodes 98100 225884 (node 98100 2710603) (jIdx 2710603) :=
  nodes_of_ends (v0 := 999998252065) (vN := 10000023537714) unit_q27_r98100 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q33_r81700 : ℕ := 340286531969279232870141384743608934675
theorem unit_q33_r81700 : EdgeG.Covers 128 81700 1 (EdgeG.unit seed_q33_r81700) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q33_r81700 : BridgeCells.Nodes 81700 188122 (node 81700 2257454) (jIdx 2257454) :=
  nodes_of_ends (v0 := 999994795958) (vN := 10000045622017) unit_q33_r81700 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q35_r66000 : ℕ := 340287522753435897967786708080365331028
theorem unit_q35_r66000 : EdgeG.Covers 128 66000 1 (EdgeG.unit seed_q35_r66000) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q35_r66000 : BridgeCells.Nodes 66000 151972 (node 66000 1823647) (jIdx 1823647) :=
  nodes_of_ends (v0 := 999994035605) (vN := 10000150033112) unit_q35_r66000 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q39_r67900 : ℕ := 340287378480182858308721795920178182637
theorem unit_q39_r67900 : EdgeG.Covers 128 67900 1 (EdgeG.unit seed_q39_r67900) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q39_r67900 : BridgeCells.Nodes 67900 156346 (node 67900 1876146) (jIdx 1876146) :=
  nodes_of_ends (v0 := 999995084379) (vN := 10000020385022) unit_q39_r67900 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q45_r70600 : ℕ := 340287186818627756578122878378907194210
theorem unit_q45_r70600 : EdgeG.Covers 128 70600 1 (EdgeG.unit seed_q45_r70600) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q45_r70600 : BridgeCells.Nodes 70600 162563 (node 70600 1950750) (jIdx 1950750) :=
  nodes_of_ends (v0 := 999998714101) (vN := 10000056891106) unit_q45_r70600 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q49_r42200 : ℕ := 340290430579676245071373421290194697186
theorem unit_q49_r42200 : EdgeG.Covers 128 42200 1 (EdgeG.unit seed_q49_r42200) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q49_r42200 : BridgeCells.Nodes 42200 97170 (node 42200 1166029) (jIdx 1166029) :=
  nodes_of_ends (v0 := 999997841420) (vN := 10000193836824) unit_q49_r42200 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q51_r52300 : ℕ := 340288873338149155177888698453066632619
theorem unit_q51_r52300 : EdgeG.Covers 128 52300 1 (EdgeG.unit seed_q51_r52300) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q51_r52300 : BridgeCells.Nodes 52300 120426 (node 52300 1445102) (jIdx 1445102) :=
  nodes_of_ends (v0 := 999992268423) (vN := 10000075578364) unit_q51_r52300 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q55_r41900 : ℕ := 340290488315391972124042088867291909762
theorem unit_q55_r41900 : EdgeG.Covers 128 41900 1 (EdgeG.unit seed_q55_r41900) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q55_r41900 : BridgeCells.Nodes 41900 96480 (node 41900 1157739) (jIdx 1157739) :=
  nodes_of_ends (v0 := 999981270882) (vN := 10000214762723) unit_q55_r41900 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q57_r46300 : ℕ := 340289716511472005083883672947734192974
theorem unit_q57_r46300 : EdgeG.Covers 128 46300 1 (EdgeG.unit seed_q57_r46300) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q57_r46300 : BridgeCells.Nodes 46300 106610 (node 46300 1279316) (jIdx 1279316) :=
  nodes_of_ends (v0 := 999994002880) (vN := 10000007025248) unit_q57_r46300 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q63_r46650 : ℕ := 340289661369258550667077931361446846502
theorem unit_q63_r46650 : EdgeG.Covers 128 46650 1 (EdgeG.unit seed_q63_r46650) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q63_r46650 : BridgeCells.Nodes 46650 107416 (node 46650 1288987) (jIdx 1288987) :=
  nodes_of_ends (v0 := 999997104869) (vN := 10000057953815) unit_q63_r46650 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q65_r34000 : ℕ := 340292375373030300341670782221154637807
theorem unit_q65_r34000 : EdgeG.Covers 128 34000 1 (EdgeG.unit seed_q65_r34000) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q65_r34000 : BridgeCells.Nodes 34000 78289 (node 34000 939454) (jIdx 939454) :=
  nodes_of_ends (v0 := 999978884295) (vN := 10000114382017) unit_q65_r34000 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q69_r36800 : ℕ := 340291613850024456448593296101555732017
theorem unit_q69_r36800 : EdgeG.Covers 128 36800 1 (EdgeG.unit seed_q69_r36800) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q69_r36800 : BridgeCells.Nodes 36800 84736 (node 36800 1016821) (jIdx 1016821) :=
  nodes_of_ends (v0 := 999984318978) (vN := 10000079215436) unit_q69_r36800 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q75_r42100 : ℕ := 340290449733487423408988915778699155207
theorem unit_q75_r42100 : EdgeG.Covers 128 42100 1 (EdgeG.unit seed_q75_r42100) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q75_r42100 : BridgeCells.Nodes 42100 96940 (node 42100 1163265) (jIdx 1163265) :=
  nodes_of_ends (v0 := 999976509051) (vN := 10000042423929) unit_q75_r42100 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q77_r26600 : ℕ := 340295159731588320067290640336624988664
theorem unit_q77_r26600 : EdgeG.Covers 128 26600 1 (EdgeG.unit seed_q77_r26600) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q77_r26600 : BridgeCells.Nodes 26600 61249 (node 26600 734985) (jIdx 734985) :=
  nodes_of_ends (v0 := 999993921684) (vN := 10000028136378) unit_q77_r26600 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q81_r33400 : ℕ := 340292555168274367254888898343155556924
theorem unit_q81_r33400 : EdgeG.Covers 128 33400 1 (EdgeG.unit seed_q81_r33400) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q81_r33400 : BridgeCells.Nodes 33400 76907 (node 33400 922876) (jIdx 922876) :=
  nodes_of_ends (v0 := 999996848149) (vN := 10000165457054) unit_q81_r33400 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q85_r25300 : ℕ := 340295817082675914251649178200171077496
theorem unit_q85_r25300 : EdgeG.Covers 128 25300 1 (EdgeG.unit seed_q85_r25300) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q85_r25300 : BridgeCells.Nodes 25300 58257 (node 25300 699064) (jIdx 699064) :=
  nodes_of_ends (v0 := 999967026908) (vN := 10000301551685) unit_q85_r25300 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q87_r29000 : ℕ := 340294100997970385387935491158952786121
theorem unit_q87_r29000 : EdgeG.Covers 128 29000 1 (EdgeG.unit seed_q87_r29000) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q87_r29000 : BridgeCells.Nodes 29000 66776 (node 29000 801299) (jIdx 801299) :=
  nodes_of_ends (v0 := 999978884295) (vN := 10000144808375) unit_q87_r29000 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q91_r21850 : ℕ := 340297940841021831108478532847612676509
theorem unit_q91_r21850 : EdgeG.Covers 128 21850 1 (EdgeG.unit seed_q91_r21850) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q91_r21850 : BridgeCells.Nodes 21850 50313 (node 21850 603737) (jIdx 603737) :=
  nodes_of_ends (v0 := 999962866455) (vN := 10000322355329) unit_q91_r21850 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q93_r27600 : ℕ := 340294696215559152690801302635184595907
theorem unit_q93_r27600 : EdgeG.Covers 128 27600 1 (EdgeG.unit seed_q93_r27600) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q93_r27600 : BridgeCells.Nodes 27600 63552 (node 27600 762616) (jIdx 762616) :=
  nodes_of_ends (v0 := 999993376848) (vN := 10000169796274) unit_q93_r27600 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q95_r22400 : ℕ := 340297558437126968671357658328642735208
theorem unit_q95_r22400 : EdgeG.Covers 128 22400 1 (EdgeG.unit seed_q95_r22400) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q95_r22400 : BridgeCells.Nodes 22400 51579 (node 22400 618934) (jIdx 618934) :=
  nodes_of_ends (v0 := 999961027689) (vN := 10000098625547) unit_q95_r22400 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q99_r27850 : ℕ := 340294585537677879886337516044735042636
theorem unit_q99_r27850 : EdgeG.Covers 128 27850 1 (EdgeG.unit seed_q99_r27850) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q99_r27850 : BridgeCells.Nodes 27850 64128 (node 27850 769523) (jIdx 769523) :=
  nodes_of_ends (v0 := 999966317314) (vN := 10000024086746) unit_q99_r27850 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
def seed_q25_r89100 : ℕ := 340286186048620631898827553915118629385
theorem unit_q25_r89100 : EdgeG.Covers 128 89100 1 (EdgeG.unit seed_q25_r89100) :=
  EdgeG.seed_covers (n := 12) (by norm_num) (by norm_num) (by decide +kernel)
theorem nodes_q25_r89100 : BridgeCells.Nodes 89100 205162 (node 89100 2461923) (jIdx 2461923) :=
  nodes_of_ends (v0 := 999988985143) (vN := 10000077080544) unit_q25_r89100 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
end CutSound.PagesSchedAll
end
end
section
noncomputable section
namespace CutSound.ThrQ95
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨22400, 618934, 51579, 65531, 1⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q95_r22400
theorem chks : ∀ k < 8, Pilot.Thr.groupOk Pilot.Th95.c P.N (Pilot.Th95.tlWf (Pilot.Th95.sg k)) (Pilot.Th95.thWf (Pilot.Th95.sg k))
    (gBase P (Pilot.Th95.sg k)) (Pilot.Th95.sA k) (Pilot.Th95.sB k) (Pilot.Th95.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th95.chk0
  · exact Pilot.Th95.chk1
  · exact Pilot.Th95.chk2
  · exact Pilot.Th95.chk3
  · exact Pilot.Th95.chk4
  · exact Pilot.Th95.chk5
  · exact Pilot.Th95.chk6
  · exact Pilot.Th95.chk7
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q95_r22400 674609 12006547168240 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th95.c.R (Pilot.Th95.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q95_r22400 (by norm_num) topOk
  show Edge.ideal 22400 674609 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th95.c.R) 1 (Edge.unit Pilot.Th95.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th95.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th95.c.R) (n := 12) (s := Pilot.Th95.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th95.c.f = Node.fac 95 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 95 = 72 by decide]
  rfl
theorem o2 : O2q 95 P 237 Pilot.Th95.tlWf Pilot.Th95.thWf :=
  ThrGen.o2_gen 95 P Pilot.Th95.c 237 Pilot.Th95.tlWf Pilot.Th95.thWf 8 Pilot.Th95.sg Pilot.Th95.sA Pilot.Th95.sB Pilot.Th95.sp Pilot.Th95.pagesAll Pilot.Th95.s3 Pilot.Th95.jb Pilot.Th95.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th95.jbOk Pilot.Th95.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 8) (F := Pilot.Th95.sp)) chks
end CutSound.ThrQ95
end
end
section
namespace Pilot.Nd55
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGra : {v : Nat // v = Pilot.NodesPK.reGs 290 270 5 29 96486 17 2 (fldAt 0 55964440 xGa.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrb : {v : Nat // v = Pilot.NodesPK.reGs 290 270 5 29 96486 17 4 xGb.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2v : {v : Nat // v = fldAt 0 26052500 xR1L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45v : {v : Nat // v = fldAt 0 52105000 xR1L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2v : {v : Nat // v = fldAt 0 26052500 xR2L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L45v : {v : Nat // v = fldAt 0 52105000 xR2L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L2v : {v : Nat // v = fldAt 0 26052500 xR3L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L45v : {v : Nat // v = fldAt 0 52105000 xR3L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4rv : {v : Nat // v = fldAt 0 26052500 xC4L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4iv : {v : Nat // v = fldAt 0 26052500 xC4L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5rv : {v : Nat // v = fldAt 0 26052500 xC4L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5iv : {v : Nat // v = fldAt 0 26052500 xC4L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4rv : {v : Nat // v = fldAt 0 26052500 xC5L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4iv : {v : Nat // v = fldAt 0 26052500 xC5L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5rv : {v : Nat // v = fldAt 0 26052500 xC5L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5iv : {v : Nat // v = fldAt 0 26052500 xC5L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 290 5 29 710711 0 true (Pilot.Q55.wr 1).A,
       Pilot.NodesPK.rec1 270 5 27 710711 1 false (Pilot.Q55.wr 7).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 270 5 27 710711 1 false (Pilot.Q55.wr 8).A,
       Pilot.NodesPK.rec1 270 5 27 710711 1 true (Pilot.Q55.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1c : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 270 5 27 710711 1 true (Pilot.Q55.wr 5).A,
       Pilot.NodesPK.rec1 270 5 27 710711 1 false (Pilot.Q55.wr 6).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1d : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 270 5 27 710711 1 true (Pilot.Q55.wr 2).A,
       Pilot.NodesPK.rec1 270 5 27 710711 1 false (Pilot.Q55.wr 3).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGra.val, xGrb.val, xR1L2v.val, xR1L3.val, xR1L45v.val, xR1L67.val, xR2L2v.val, xR2L3.val, xR2L45v.val, xR2L67.val, xR3L2v.val, xR3L3.val, xR3L45v.val, xR3L67.val, xC4L2x.val, xC4L3r.val, xC4L3i.val, xC4L4rv.val, xC4L4iv.val, xC4L5rv.val, xC4L5iv.val, xC4L67.val, xC5L2x.val, xC5L3r.val, xC5L3i.val, xC5L4rv.val, xC5L4iv.val, xC5L5rv.val, xC5L5iv.val, xC5L67.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val, x1c.val, x1d.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 270, S := 96, hs := 5, h := 14, nW := 96486, E1 := 26052500, beta := 67108864, n1 := 710711,
    a0 := 157594, Wb0 := 1157735,
    bs := [315187, 472780, 630373, 787965, 945559, 1103151],
    cs := [842548, 684955, 527362, 369770, 212176, 54584],
    lay := [(0, 29), (135, 27), (135, 27), (135, 27), (135, 27), (135, 27), (135, 27), (135, 27)],
    src := [[(0, 0), (22, 0), (22, 1), (10, 0), (14, 0), (14, 1), (2, 0), (6, 0)], [(0, 1), (23, 0), (24, 0), (11, 0), (15, 0), (16, 0), (3, 0), (7, 0)], [(1, 0), (25, 0), (26, 0), (12, 0), (17, 0), (18, 0), (4, 0), (8, 0)], [(1, 1), (27, 0), (28, 0), (12, 1), (19, 0), (20, 0), (4, 1), (8, 1)], [(1, 2), (29, 0), (29, 1), (13, 0), (21, 0), (21, 1), (5, 0), (9, 0)], [(1, 3), (29, 2), (29, 3), (13, 1), (21, 2), (21, 3), (5, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)] }
end Pilot.Nd55
end
section
noncomputable section
namespace CutSound.ThrQ55
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨41900, 1157739, 96480, 65531, 2⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q55_r41900
theorem chks : ∀ k < 9, Pilot.Thr.groupOk Pilot.Th55.c P.N (Pilot.Th55.tlWf (Pilot.Th55.sg k)) (Pilot.Th55.thWf (Pilot.Th55.sg k))
    (gBase P (Pilot.Th55.sg k)) (Pilot.Th55.sA k) (Pilot.Th55.sB k) (Pilot.Th55.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th55.chk0
  · exact Pilot.Th55.chk1
  · exact Pilot.Th55.chk2
  · exact Pilot.Th55.chk3
  · exact Pilot.Th55.chk4
  · exact Pilot.Th55.chk5
  · exact Pilot.Th55.chk6
  · exact Pilot.Th55.chk7
  · exact Pilot.Th55.chk8
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q55_r41900 1258315 11027179978704 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th55.c.R (Pilot.Th55.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q55_r41900 (by norm_num) topOk
  show Edge.ideal 41900 1258315 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th55.c.R) 1 (Edge.unit Pilot.Th55.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th55.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th55.c.R) (n := 12) (s := Pilot.Th55.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th55.c.f = Node.fac 55 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 55 = 40 by decide]
  rfl
theorem o2 : O2q 55 P 305 Pilot.Th55.tlWf Pilot.Th55.thWf :=
  ThrGen.o2_gen 55 P Pilot.Th55.c 305 Pilot.Th55.tlWf Pilot.Th55.thWf 9 Pilot.Th55.sg Pilot.Th55.sA Pilot.Th55.sB Pilot.Th55.sp Pilot.Th55.pagesAll Pilot.Th55.s3 Pilot.Th55.jb Pilot.Th55.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th55.jbOk Pilot.Th55.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 9) (F := Pilot.Th55.sp)) chks
end CutSound.ThrQ55
end
end
section
noncomputable section
namespace CutSound.ThrQ77
open CutSound.PagesQ9 CutSound.PagesIfaceQ
def P : Plan := ⟨26600, 734985, 61249, 65531, 1⟩
theorem o1 : O1 P := PagesSchedAll.nodes_q77_r26600
theorem chks : ∀ k < 8, Pilot.Thr.groupOk Pilot.Th77.c P.N (Pilot.Th77.tlWf (Pilot.Th77.sg k)) (Pilot.Th77.thWf (Pilot.Th77.sg k))
    (gBase P (Pilot.Th77.sg k)) (Pilot.Th77.sA k) (Pilot.Th77.sB k) (Pilot.Th77.sp k) = true := by
  intro k hk
  interval_cases k
  · exact Pilot.Th77.chk0
  · exact Pilot.Th77.chk1
  · exact Pilot.Th77.chk2
  · exact Pilot.Th77.chk3
  · exact Pilot.Th77.chk4
  · exact Pilot.Th77.chk5
  · exact Pilot.Th77.chk6
  · exact Pilot.Th77.chk7
theorem topOk : EdgeG.edgeOk 128 PagesSchedAll.seed_q77_r26600 800330 11664766277275 = true := by decide +kernel
theorem htop : Edge.ideal Pilot.Th77.c.R (Pilot.Th77.c.J0 + P.N + 4096) < 2^48 := by
  have h := EdgeG.edgeOk_sound PagesSchedAll.unit_q77_r26600 (by norm_num) topOk
  show Edge.ideal 26600 800330 < 2^48
  rw [← h]
  norm_num
theorem hs3 : Edge.Covers (3 * Pilot.Th77.c.R) 1 (Edge.unit Pilot.Th77.s3) :=
  ThrGen.covers160 (p := Edge.unit Pilot.Th77.s3)
    (EdgeG.seed_covers (P := 160) (R := 3 * Pilot.Th77.c.R) (n := 12) (s := Pilot.Th77.s3) (by decide) (by norm_num)
      (by decide +kernel))
theorem hf : Pilot.Th77.c.f = Node.fac 77 := by
  unfold Node.fac Rank.denominator
  rw [show Nat.totient 77 = 60 by decide]
  rfl
theorem o2 : O2q 77 P 209 Pilot.Th77.tlWf Pilot.Th77.thWf :=
  ThrGen.o2_gen 77 P Pilot.Th77.c 209 Pilot.Th77.tlWf Pilot.Th77.thWf 8 Pilot.Th77.sg Pilot.Th77.sA Pilot.Th77.sB Pilot.Th77.sp Pilot.Th77.pagesAll Pilot.Th77.s3 Pilot.Th77.jb Pilot.Th77.logs
    rfl rfl (by decide) hf rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (EdgeG.seed_covers (n := 12) (by decide) (by norm_num) (by decide +kernel)) (by decide +kernel) htop
    (by decide) hs3 Pilot.Th77.jbOk Pilot.Th77.walkOk (by decide) (by decide) (by decide) (by decide)
    (ThrGen.mem_flat (G := 8) (F := Pilot.Th77.sp)) chks
end CutSound.ThrQ77
end
end
