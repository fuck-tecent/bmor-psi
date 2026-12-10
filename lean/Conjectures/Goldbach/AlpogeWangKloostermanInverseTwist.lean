import Mathlib

private lemma inv_residue (a h : ℕ) (ha : a.Coprime h) :
    (a:ZMod h) * ((Int.gcdA (a:ℤ) (h:ℤ):ℤ):ZMod h) = 1 := by
  have hbez := Int.gcd_eq_gcd_ab (a:ℤ) (h:ℤ)
  have hg : Int.gcd (a:ℤ) (h:ℤ) = 1 := ha
  rw [hg] at hbez
  have hb := congrArg (fun j:ℤ => (j:ZMod h)) hbez
  push_cast at hb
  simpa using hb.symm

private lemma phase_period (u v h : ℤ) (hh : h ≠ 0) (hc : h ∣ v-u) :
    Complex.exp (((2*Real.pi*((u:ℝ)/h):ℝ):ℂ)*Complex.I) =
    Complex.exp (((2*Real.pi*((v:ℝ)/h):ℝ):ℂ)*Complex.I) := by
  obtain ⟨k,hk⟩ := hc
  have hkv : (v:ℝ) - (u:ℝ) = (h:ℝ)*(k:ℝ) := by exact_mod_cast hk
  have hr : (v:ℝ)/h = (u:ℝ)/h + k := by
    field_simp
    linarith
  rw [hr]
  push_cast
  rw [show (2:ℂ)*Real.pi*((u:ℂ)/h+k)*Complex.I =
    2*Real.pi*((u:ℂ)/h)*Complex.I + k*(2*Real.pi*Complex.I) by ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem Conjectures.Goldbach.AlpogeWangKloostermanInverseTwist : (by
  classical
  exact
    let realPhase := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let inversePhase (m n R : ℤ) (h : ℕ) : ℂ :=
      realPhase (((m + n * Int.gcdA R h : ℤ) : ℝ) / h)
    let kloostermanTwist (m n : ℤ) (R h : ℕ) : ℂ :=
      ∑ x ∈ (Finset.range h).filter (fun x ↦ Nat.Coprime x h),
        inversePhase (m * x) n ((R : ℤ) * x) h
    ∀ (R h : ℕ), 0 < h → R.Coprime h → ∀ m n : ℤ,
      kloostermanTwist m n R h =
        ∑ x ∈ (Finset.range h).filter (fun x => x.Coprime h),
          realPhase (((m*(x : ℤ)+n*Int.gcdA (R : ℤ) (h : ℤ)*Int.gcdA (x : ℤ) (h : ℤ) : ℤ) : ℝ)/(h : ℝ))) := by
  classical
  intro phase inv twist R h hh hR m n
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  have A := inv_residue R h hR
  have B := inv_residue x h hx'
  have C := inv_residue (R*x) h (hR.mul_left hx')
  push_cast at C
  have hAB : ((R:ZMod h)*x) * (↑(Int.gcdA R h)*↑(Int.gcdA x h)) = 1 := by
    calc
      _ = ((R:ZMod h)*↑(Int.gcdA R h))*((x:ZMod h)*↑(Int.gcdA x h)) := by ring
      _ = 1 := by rw [A,B,mul_one]
  have hc : (↑(Int.gcdA ((R:ℤ)*x) h):ZMod h) = ↑(Int.gcdA R h)*↑(Int.gcdA x h) := by
    calc
      _ = (↑(Int.gcdA ((R:ℤ)*x) h):ZMod h)*(((R:ZMod h)*x)*(↑(Int.gcdA R h)*↑(Int.gcdA x h))) := by rw [hAB,mul_one]
      _ = (((R:ZMod h)*x)*↑(Int.gcdA ((R:ℤ)*x) h))*(↑(Int.gcdA R h)*↑(Int.gcdA x h)) := by ring
      _ = _ := by rw [C,one_mul]
  apply phase_period _ _ _ (by exact_mod_cast hh.ne')
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ h).mp
  push_cast
  rw [hc]
  ring