import Conjectures.Goldbach.Ogp13DominantTail.OgPack
import Conjectures.Goldbach.Ogp13DominantTail.OgQGroup
import Conjectures.Goldbach.Anon13Eventual.ApGate

/-! Interpret the existential blocks, separating coefficients stored after the
initial sequence from the sequence entries used to check the identities. -/
namespace OG.Q
open AP.Q Polynomial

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

private theorem gate_mode (e : Env) (mode i j m M : ℕ) (h : i+m+m ≤ j) :
    Sat e (if mode = 0 then topC else testC (decide (mode = 1)) (i,j,m,M)) ↔
      Check mode (readV e i m) (readV e (i+m) m) M := by
  by_cases hz : mode = 0
  · simp [hz, Check, sat_topC]
  rw [ite_eq_right hz, sat_testC e _ i j m M h]
  simp [Test, Check, hz]

private theorem gate_iff (e : Env) (mode K m d M r : ℕ) (hr : r < AP.period K) :
    Sat e (OG.Q.gateC mode ((K,m,d,r),M)) ↔
      ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b : Fin d → ℂ[X]) (y : Fin d → ℂ),
        Block K (sub (readSeq e) K r) ρ a w b y ∧ Check mode a w M := by
  simp (disch := omega) only [OG.Q.gateC, sat_someV, sat_andC, sat_groupC, gate_mode,
    arr_vars, ← ce_re, ce_cv, readV_setV, readV_before, readAt_before, gate_read_one,
    gate_block_update hr]
  constructor
  · rintro ⟨t, a, w, v, y, hb, hc⟩
    exact ⟨(t 0).re, a, w, unpack d K v, y, hb, hc⟩
  · rintro ⟨ρ, a, w, b, y, hb, hc⟩
    obtain ⟨v, hv⟩ := unpack_exists d K b (fun i => (hb.2.2.2.2.2.1 i).2.2.2)
    refine ⟨fun _ => (ρ : ℂ), a, w, v, y, ?_, hc⟩
    rw [hv]
    exact hb

theorem sat_chooseC (e : Env) (mode K M r : ℕ) (hr : r < AP.period K) :
    Sat e (chooseC mode (K,M,r)) ↔ Witness mode M K (sub (readSeq e) K r) := by
  simp only [chooseC, sat_anyN, Nat.lt_succ_iff, Witness,
    fun m d => gate_iff e mode K m d M r hr]

end OG.Q
