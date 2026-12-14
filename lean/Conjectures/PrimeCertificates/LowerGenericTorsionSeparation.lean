import Mathlib

namespace TorsionTrace

private def obs (v : List ℤ) :=
  v.map (fun x => v.map (fun y => decide (x = y)))

private def readReg (v : List ℤ) (i : ℕ) := (v[i]?).getD 0

private def nextVal (v : List ℤ) (op : ℕ × ℕ × Bool) :=
  if op.2.2 then readReg v op.1 + readReg v op.2.1
  else readReg v op.1 - readReg v op.2.1

private def run (step : List (List Bool) → ℕ × ℕ × Bool) (m : ℤ) : ℕ → List ℤ
  := Nat.rec [0, 1] (fun _ v => v ++ [nextVal v (step (obs v)) % m])

private theorem run_succ (step) (m : ℤ) (n : ℕ) :
    run step m (n+1) = run step m n ++ [nextVal (run step m n) (step (obs (run step m n))) % m] := rfl

private theorem read_mem {v : List ℤ} (hz : 0 ∈ v) (i : ℕ) : readReg v i ∈ v := by
  cases h : v[i]? with
  | none => simpa [readReg, h] using hz
  | some a => simpa [readReg, h] using List.mem_of_getElem? h

-- Measure the diameter on integer lifts before reducing modulo either order.
private theorem diameter (step) (n : ℕ) : 0 ∈ run step 0 n ∧
    ∀ x ∈ run step 0 n, ∀ y ∈ run step 0 n, x-y ≤ (2:ℤ)^n := by
  induction n with
  | zero => norm_num [run]
  | succ n ih =>
    let v := run step 0 n
    let op := step (obs v)
    let u := nextVal v op
    have hz : 0 ∈ v := ih.1
    have hd : ∀ x ∈ v, ∀ y ∈ v, x-y ≤ (2:ℤ)^n := ih.2
    have hx := read_mem hz op.1
    have hy := read_mem hz op.2.1
    have hab (a : ℤ) (ha : a ∈ v) :
        u-a ≤ 2*(2:ℤ)^n ∧ a-u ≤ 2*(2:ℤ)^n := by
      have := hd (readReg v op.1) hx a ha
      have := hd a ha (readReg v op.1) hx
      have := hd (readReg v op.2.1) hy 0 hz
      have := hd 0 hz (readReg v op.2.1) hy
      dsimp only [u, nextVal]
      split <;> omega
    change 0 ∈ v ++ [u % 0] ∧ ∀ x ∈ v ++ [u % 0], ∀ y ∈ v ++ [u % 0], _
    simp only [Int.emod_zero, List.mem_append, List.mem_singleton, pow_succ]
    refine ⟨Or.inl hz, ?_⟩
    intro x hx' y hy'
    rcases hx' with hx' | rfl <;> rcases hy' with hy' | rfl
    · have := hd x hx' y hy'; have := pow_nonneg (by decide : (0:ℤ) ≤ 2) n; omega
    · have := (hab x hx').2; omega
    · have := (hab y hy').1; omega
    · simp

private theorem obs_mod (step) (n : ℕ) (m : ℤ) (hm : (2:ℤ)^n < m) :
    obs ((run step 0 n).map (· % m)) = obs (run step 0 n) := by
  let v := run step 0 n
  have hd := (diameter step n).2
  have eqv (x : ℤ) (hx : x ∈ v) (y : ℤ) (hy : y ∈ v) :
      x % m = y % m ↔ x = y := by
    refine ⟨fun h => ?_, congrArg (· % m)⟩
    have hxy := hd x hx y hy
    have hyx := hd y hy x hx
    have hdvd : m ∣ y-x := Int.modEq_iff_dvd.mp h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have := Int.le_of_dvd (by omega : 0 < y-x) hdvd
      omega
    · exact heq
    · have hdvd' : m ∣ x-y := Int.modEq_iff_dvd.mp h.symm
      have := Int.le_of_dvd (by omega : 0 < x-y) hdvd'
      omega
  simp only [obs, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro x hx
  apply List.map_congr_left
  intro y hy
  simp [eqv x hx y hy]

private theorem read_mod (v : List ℤ) (i : ℕ) (m : ℤ) :
    readReg (v.map (· % m)) i = readReg v i % m := by
  cases h : v[i]? <;> simp [readReg, h]

private theorem simulate (step) (n : ℕ) (m : ℤ) (hm : (2:ℤ)^n < m) :
    run step m n = (run step 0 n).map (· % m) := by
  induction n with
  | zero =>
    have hm' : 1 < m := by simpa using hm
    simp [run, Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) hm']
  | succ n ih =>
    have hn : (2:ℤ)^n < m := by
      rw [pow_succ] at hm
      have := pow_nonneg (by decide : (0:ℤ) ≤ 2) n
      omega
    simp only [run_succ, ih hn, obs_mod step n m hn, List.map_append, List.map_cons,
      List.map_nil, Int.emod_zero]
    congr 2
    dsimp only [nextVal]
    rw [read_mod, read_mod]
    split <;> simp [Int.add_emod, Int.sub_emod]

end TorsionTrace


theorem Conjectures.PrimeCertificates.LowerGenericTorsionSeparation : (by
  classical
  exact ∀ (q t : ℕ), q.Prime → 2 < q →
    ∀ (c : List Bool)
      (step : List Bool → List (List Bool) → ℕ × ℕ × Bool)
      (accept : List Bool → List (List Bool) → Bool),
      let obs := fun (v : List ℤ) =>
        v.map (fun x => v.map (fun y => decide (x = y)))
      let run := fun (m : ℤ) =>
        Nat.rec (motive := fun _ => List ℤ) [0, 1]
          (fun _ v =>
            let op := step c (obs v)
            let x := (v[op.1]?).getD 0
            let y := (v[op.2.1]?).getD 0
            v ++ [(if op.2.2 then x + y else x - y) % m]) t
      accept c (obs (run (q : ℤ))) = true →
      accept c (obs (run (2 * (q : ℤ)))) = false →
        q ≤ 2^t ∧ q.size ≤ t) := by
  intro q t hq hq2 c step accept
  let select := step c
  change accept c (TorsionTrace.obs (TorsionTrace.run select q t)) = true →
    accept c (TorsionTrace.obs (TorsionTrace.run select (2*(q:ℤ)) t)) = false → _
  intro hyes hno
  have hle : q ≤ 2^t := by
    by_contra! h
    have h1 : (2:ℤ)^t < (q:ℤ) := by exact_mod_cast h
    have h2 : (2:ℤ)^t < 2*(q:ℤ) := by omega
    rw [TorsionTrace.simulate select t q h1, TorsionTrace.obs_mod select t q h1] at hyes
    rw [TorsionTrace.simulate select t (2*(q:ℤ)) h2, TorsionTrace.obs_mod select t _ h2] at hno
    simp_all
  refine ⟨hle, Nat.size_le.mpr (lt_of_le_of_ne hle ?_)⟩
  intro heq
  have hdvd : q ∣ 2 := hq.dvd_of_dvd_pow (dvd_of_eq heq)
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega
