import Conjectures.Goldbach.Anon13Zeros.Simulation

namespace Anon13Zeros

open AP.Q

def zeros (vals : List ℤ) (start count : ℕ) : List ℕ :=
  (List.range count).flatMap fun idx =>
    if vals.getD (start + idx) 0 = 0 then [start + idx] else []

theorem mem_zeros (vals : List ℤ) (start count idx : ℕ) :
    idx ∈ zeros vals start count ↔ start ≤ idx ∧ idx < start + count ∧ vals.getD idx 0 = 0 := by
  simp only [zeros, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨offset, hoff, hmem⟩
    split at hmem
    · rw [List.mem_singleton] at hmem
      subst idx
      exact ⟨by omega, by omega, by assumption⟩
    · simp at hmem
  · rintro ⟨hlo,hhi,hzero⟩
    refine ⟨idx-start, by omega, ?_⟩
    rw [Nat.add_sub_of_le hlo, ite_eq_left hzero]
    exact List.mem_singleton_self _

theorem pr_zeros : Primrec (fun args : List ℤ × ℕ × ℕ => zeros args.1 args.2.1 args.2.2) := by
  have hidx : Primrec (fun arg : (List ℤ × ℕ × ℕ) × ℕ => arg.1.2.1 + arg.2) :=
    pr_add.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.ite (Primrec.eq.comp ((Primrec.list_getD 0).comp
      (Primrec.fst.comp Primrec.fst) hidx) (.const 0))
      (Primrec.list_cons.comp hidx (.const [])) (.const [])).to₂

def describe (args : List ℤ × ℕ × ℕ) : Output :=
  (zeros args.1 0 args.2.1,
    (zeros args.1 args.2.1 args.2.2).map fun idx => (idx,args.2.2))

theorem pr_describe : Primrec describe :=
  (pr_zeros.comp (Primrec.fst.pair ((Primrec.const 0).pair (Primrec.fst.comp Primrec.snd)))).pair
    (Primrec.list_map pr_zeros
      (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂)

theorem describe_spec (seq : ℕ → ℤ) (vals : List ℤ) (start step : ℕ)
    (hstep : 0 < step)
    (hvals : ∀ idx < start + step, vals.getD idx 0 = seq idx)
    (hperiod : ∀ idx ≥ start, seq idx = 0 ↔ seq (idx+step) = 0) :
    let out := describe (vals,start,step)
    (∀ pair ∈ out.2, 0 < pair.2) ∧ ∀ idx, (seq idx = 0 ↔ idx ∈ out.1 ∨
      ∃ pair ∈ out.2, ∃ mul : ℕ, idx = pair.1 + pair.2*mul) := by
  have shifts (base : ℕ) (hbase : start ≤ base) (mul : ℕ) :
      seq base = 0 ↔ seq (base + step*mul) = 0 := by
    induction mul with
    | zero => simp
    | succ mul ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (hperiod _ (by omega))
  dsimp only [describe]
  constructor
  · intro pair hp
    obtain ⟨base,_,rfl⟩ := List.mem_map.mp hp
    exact hstep
  intro idx
  constructor
  · intro hz
    by_cases hlt : idx < start
    · exact Or.inl ((mem_zeros ..).mpr ⟨Nat.zero_le _, by omega,
        (hvals idx (by omega)).trans hz⟩)
    let base := start + (idx-start) % step
    have hb : start ≤ base := Nat.le_add_right ..
    have hlt' : base < start + step := Nat.add_lt_add_left (Nat.mod_lt _ hstep) _
    have heq : idx = base + step*((idx-start)/step) := by
      unfold base
      rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (by omega)]
    have hzero : seq base = 0 :=
      (shifts base hb ((idx-start)/step)).mpr (by rw [← heq]; exact hz)
    exact Or.inr ⟨(base,step), List.mem_map.mpr ⟨base, (mem_zeros ..).mpr
      ⟨hb,hlt',(hvals _ hlt').trans hzero⟩,rfl⟩, _, heq⟩
  · rintro (hin | ⟨pair,hpair,mul,rfl⟩)
    · obtain ⟨_,hlt,hz⟩ := (mem_zeros ..).mp hin
      exact (hvals idx (by omega)).symm.trans hz
    · obtain ⟨base,hb,rfl⟩ := List.mem_map.mp hpair
      obtain ⟨hlo,hhi,hz⟩ := (mem_zeros ..).mp hb
      exact (shifts base hlo mul).mp ((hvals _ hhi).symm.trans hz)

def startAt (exponent : ℕ → ℕ) (data : Input) :=
  (magnitude data + 1) ^ (exponent data.1.length) + 1

def algorithm (exponent : ℕ → ℕ) (data : Input) : Output :=
  let start := startAt exponent data
  let step := period data.1.length
  describe (simulate data (start + step - data.1.length),start,step)

theorem computable_algorithm {exponent : ℕ → ℕ} (hc : Computable exponent) :
    Computable (algorithm exponent) := by
  have ho : Computable (fun data : Input => data.1.length) :=
    Primrec.list_length.to_comp.comp Computable.fst
  have hm : Primrec magnitude := pr_max.comp (pr_size.comp Primrec.fst) (pr_size.comp Primrec.snd)
  have hs : Computable (startAt exponent) := Primrec.succ.to_comp.comp
    (pr_pow.to_comp.comp (Primrec.succ.comp hm).to_comp (hc.comp ho))
  have hp := pr_period.to_comp.comp ho
  exact pr_describe.to_comp.comp ((pr_simulate.to_comp.comp Computable.id
    (pr_sub.to_comp.comp (pr_add.to_comp.comp hs hp) ho)).pair (hs.pair hp))

end Anon13Zeros
