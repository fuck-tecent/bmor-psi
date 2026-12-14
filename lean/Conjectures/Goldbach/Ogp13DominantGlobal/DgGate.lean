import Conjectures.Goldbach.Ogp13DominantGlobal.DgPR
import Conjectures.Goldbach.Ogp13DominantTail.OgCongr

namespace DG
open AP.Q OG OG.Q Polynomial

noncomputable section

def Box (p : Cert) (K : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ m ≤ K, ∃ d ≤ K, ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b : Fin d → Polynomial ℂ)
    (y : Fin d → ℂ), Block K f ρ a w b y ∧ (p.1 ≠ 0 → Tight p K ρ a w b y)

def Query (x : Input) (j : ℕ) (p : Cert) : Prop :=
  let K := width x.1 x.2.2.2.2.1
  ∃ (α : ℝ) (u : ℕ → ℂ), Pre x α u ∧ Box p K (sub u K j)

def bothC (p : Cert) (x : Size × OG.Q.Dats) : Cond :=
  andC (groupC x.1 x.2) (if p.1 = 0 then topC else tightC p x.1 x.2)

def openC (p : Cert) (sz : Size) : Cond :=
  let (K,m,d,r) := sz
  let z := 1+cap K
  let i := z+1
  let t := (cv z).1
  someV (z,1) <| someV (i,m) <| someV (i+m,m) <|
  someV (i+m+m,d*K) <| someV (i+m+m+d*K,d) <|
    bothC p ((K,m,d,r),(t,(vars i m,vars (i+m) m),
      (vars (i+m+m) (d*K), vars (i+m+m+d*K) d)))

def boxC (p : Cert) (x : ℕ × ℕ) : Cond :=
  anyN (x.1+1) fun m => anyN (x.1+1) fun d => openC p (x.1,m,d,x.2)

def queryC (x : Input × ℕ) (p : Cert) : Cond :=
  let K := width x.1.1 x.1.2.2.2.2.1
  someV (0,1) <| someV (1,cap K) <|
    andC (preC x.1) (boxC p (K,x.2))

private theorem sat_both (e : Env) (p : Cert) (K m d r : ℕ) (t : MP) (a w b y : Vec)
    (hp : 4 ≤ p.2.2) :
    Sat e (bothC p ((K,m,d,r),(t,(a,w),(b,y)))) ↔
      Block K (sub (readSeq e) K r) (ev e t) (arr e m a) (arr e m w)
        (unpack d K (arr e (d*K) b)) (arr e d y) ∧
      (p.1 ≠ 0 → Tight p K (ev e t) (arr e m a) (arr e m w)
        (unpack d K (arr e (d*K) b)) (arr e d y)) := by
  rw [bothC, sat_andC, sat_groupC]
  refine and_congr_right fun h => ?_
  by_cases hz : p.1 = 0
  · simp [hz,sat_topC]
  · simpa [hz] using sat_tight e p K m d r t a w b y h.1 hp

private theorem gate_read_one (e : Env) (i : ℕ) (f : Fin 1 → ℂ) :
    readAt (setV e i 1 f) i = f 0 :=
  congrFun (readV_setV e i 1 f) 0

private theorem gate_block_update {K r : ℕ} (hr : r < AP.period K)
    {e : Env} {i l : ℕ} {f : Fin l → ℂ} {m d : ℕ} {ρ : ℝ}
    {a w : Fin m → ℂ} {b : Fin d → ℂ[X]} {y : Fin d → ℂ} (hi : 1+cap K ≤ i) :
    Block K (sub (readSeq (setV e i l f)) K r) ρ a w b y ↔
      Block K (sub (readSeq e) K r) ρ a w b y := by
  have he (n : ℕ) (hn : n < bound K) :
      sub (readSeq (setV e i l f)) K r n = sub (readSeq e) K r n :=
    readAt_before e i l f _ ((Nat.add_lt_add_left (idx_lt hr hn) 1).trans_le hi)
  simp (config := {contextual := true}) only [Block, he]

private theorem gate_iff (e : Env) (p : Cert) (K m d r : ℕ) (hp : 4 ≤ p.2.2) (hr : r < AP.period K) :
    Sat e (openC p (K,m,d,r)) ↔
      ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b : Fin d → ℂ[X]) (y : Fin d → ℂ),
        Block K (sub (readSeq e) K r) ρ a w b y ∧ (p.1 ≠ 0 → Tight p K ρ a w b y) := by
  simp (disch := omega) only [openC, sat_someV, fun e K m d r t a w b y => sat_both e p K m d r t a w b y hp,
    arr_vars, ← ce_re, ce_cv, readV_setV, readV_before, readAt_before, gate_read_one,
    gate_block_update hr]
  constructor
  · rintro ⟨t, a, w, v, y, hb, hc⟩
    exact ⟨(t 0).re, a, w, unpack d K v, y, hb, hc⟩
  · rintro ⟨ρ, a, w, b, y, hb, hc⟩
    obtain ⟨v, hv⟩ := unpack_exists d K b (fun i => (hb.2.2.2.2.2.1 i).2.2.2)
    refine ⟨fun _ => (ρ : ℂ), a, w, v, y, ?_⟩
    rw [hv]
    exact ⟨hb,hc⟩

private theorem sat_box (e : Env) (p : Cert) (K r : ℕ) (hp : 4 ≤ p.2.2) (hr : r < AP.period K) :
    Sat e (boxC p (K,r)) ↔ Box p K (sub (readSeq e) K r) := by
  simp only [boxC, sat_anyN, Nat.lt_succ_iff, Box, fun m d => gate_iff e p K m d r hp hr]

private theorem realize (e : Env) (k : ℕ) (α : ℝ) (u : ℕ → ℂ) :
    ∃ (X : Fin 1 → ℂ) (V : Fin k → ℂ),
      let e' := setV (setV e 0 1 X) 1 k V
      (readAt e' 0).re = α ∧ ∀ n < k, readSeq e' n = u n := by
  let X : Fin 1 → ℂ := fun _ => α
  let V : Fin k → ℂ := fun i => u i.val
  refine ⟨X, V, ?_, ?_⟩
  · rw [readAt_before _ 1 k V 0 (by decide)]
    exact congrArg Complex.re (congrFun (readV_setV e 0 1 X) 0)
  · intro n hn
    exact congrFun (readV_setV _ 1 k V) ⟨n, hn⟩

theorem sat_query (e : Env) (p : Cert) (x : Input) (j : ℕ)
    (hp : 4 ≤ p.2.2) (hj : j < AP.period (width x.1 x.2.2.2.2.1)) :
    Sat e (queryC (x,j) p) ↔ Query x j p := by
  rcases x with ⟨P,l,r,d,c,v⟩
  change j < AP.period (width P c) at hj
  simp only [queryC, Query, sat_someV, sat_andC, sat_preC, fun e => sat_box e p _ j hp hj]
  constructor
  · rintro ⟨X,V,hpre,hmat⟩
    exact ⟨_, _, hpre, hmat⟩
  · rintro ⟨α,u,hpre,hmat⟩
    obtain ⟨X,V,hα,hu⟩ := realize e (cap (width P c)) α u
    refine ⟨X, V, ?_, ?_⟩
    · rw [hα]
      exact (pre_congr hu).mpr hpre
    · have he (n) (hn : n < bound (width P c)) :
          sub (readSeq (setV (setV e 0 1 X) 1 (cap (width P c)) V)) (width P c) j n =
            sub u (width P c) j n := hu _ (idx_lt hj hn)
      simpa (config := { contextual := true }) only [Box,Block,he] using hmat

end
end DG
