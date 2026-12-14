import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauKLocal

/-!
The three independent exact gcd conditions determine the bad factors.
The remaining CRT factors recombine into a single unit-argument sum.
-/

noncomputable section
namespace Dwork.Tau.CRT

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem K3_pair (h : m.Coprime n) {z : ZMod m} {w : ZMod n}
    (hz : IsUnit z) (hw : IsUnit w) :
    ∃ t : ZMod (m * n), IsUnit t ∧ ∀ i : ℕ, K3 (z * (i : ZMod m)) *
        K3 (w * (i : ZMod n)) = K3 (t * (i : ZMod (m * n))) := by
  obtain ⟨a,b,ha,hb,hr⟩ := rotation h
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨w,rfl⟩ := hw
  let t := (units h).symm ((a ^ 3)⁻¹ * z,(b ^ 3)⁻¹ * w)
  have ht : units h t = ((a ^ 3)⁻¹ * z,(b ^ 3)⁻¹ * w) := (units h).apply_symm_apply _
  refine ⟨t,t.isUnit,?_⟩
  intro i
  rw [K3_crt hr a.isUnit b.isUnit, map_mul, map_mul, map_natCast, map_natCast,
    L_unit, R_unit, ht, ← mul_assoc, ← mul_assoc]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel_left]

variable {g g' : ℕ}

omit [NeZero m] [NeZero n] in
theorem key_left (h : m.Coprime n) (hg : g ∣ m) (hg' : g' ∣ n)
    {r : ℕ} (hr : (g * g' * r).gcd (m * n) = g * g') : (g * r).gcd m = g := by
  have hu := h.symm.of_dvd_left hg'
  have he := congrArg (fun x => x.gcd m) hr
  rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right m n), mul_right_comm g g' r,
    hu.gcd_mul_right_cancel, hu.gcd_mul_right_cancel, Nat.gcd_eq_left hg] at he
  exact he

omit [NeZero m] [NeZero n] in
theorem key_right (h : m.Coprime n) (hg : g ∣ m) (hg' : g' ∣ n)
    {r : ℕ} (hr : (g * g' * r).gcd (m * n) = g * g') : (g' * r).gcd n = g' := by
  rw [mul_comm g g', mul_comm m n] at hr
  exact key_left h.symm hg' hg hr

omit [NeZero m] [NeZero n] in
theorem key_coprime (h : m.Coprime n) (hg : g ∣ m)
    {r : ℕ} (hr : (g * r).gcd (m * n) = g) : r.Coprime n := by
  apply Nat.eq_one_of_dvd_coprimes (h.of_dvd_left hg) _ (Nat.gcd_dvd_right r n)
  rw [← hr]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left r n) g)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right r n) m)

private theorem crt_coe {h : m.Coprime n} {a : ZMod m} {b : ZMod n}
    (hr : Rotation h a b) (x y z : ZMod (m * n)) (i j k i' j' k' r s t : ℕ) :
    K (x * (↑(i * i' * r) : ZMod (m * n))) (y * (↑(j * j' * s) : ZMod (m * n)))
      (z * (↑(k * k' * t) : ZMod (m * n))) =
    K (a * L h x * (i' : ZMod m) * (↑(i * r) : ZMod m))
      (a * L h y * (j' : ZMod m) * (↑(j * s) : ZMod m))
      (a * L h z * (k' : ZMod m) * (↑(k * t) : ZMod m)) *
    K (b * R h x * (i : ZMod n) * (↑(i' * r) : ZMod n))
      (b * R h y * (j : ZMod n) * (↑(j' * s) : ZMod n))
      (b * R h z * (k : ZMod n) * (↑(k' * t) : ZMod n)) := by
  rw [K_crt hr]
  simp only [map_mul, map_natCast, Nat.cast_mul]
  congr 2 <;> ring

theorem Factor.combine {i j k i' j' k' : ℕ} (h : m.Coprime n)
    (f : Factor m i j k) (g : Factor n i' j' k') :
    Factor (m * n) (i * i') (j * j') (k * k') := by
  obtain ⟨V,M,hM,B,hVm,hV,hi,hj,hk,hB,f⟩ := f
  obtain ⟨W,N,hN,C,hWn,hW,hi',hj',hk',hC,g⟩ := g
  have hv : V ∣ m := ⟨M,hVm.symm⟩
  have hw : W ∣ n := ⟨N,hWn.symm⟩
  have hm : M ∣ m := hVm ▸ dvd_mul_left M V
  have hn : N ∣ n := hWn ▸ dvd_mul_left N W
  have hvw := (hV.mul_right (h.of_dvd hv hn)).mul_left ((h.symm.of_dvd hw hm).mul_right hW)
  refine ⟨V * W, M * N, inferInstance, B * C, ?_, hvw, mul_dvd_mul hi hi', mul_dvd_mul hj hj',
    mul_dvd_mul hk hk', ?_, ?_⟩
  · rw [mul_mul_mul_comm, hVm, hWn]
  · rw [norm_mul, Nat.cast_mul, mul_mul_mul_comm]
    refine (mul_le_mul hB hC (by positivity) (by positivity)).trans_eq ?_
    push_cast
    ring
  intro x y z hx hy hz
  obtain ⟨a,b,ha,hb,hr⟩ := rotation h
  have ul {x : ZMod (m * n)} (hx : IsUnit x) {i : ℕ} (hi : i ∣ W) :
      IsUnit (a * L h x * (i : ZMod m)) := by
    exact (ha.mul (hx.map _)).mul ((ZMod.isUnit_iff_coprime _ _).mpr (h.symm.of_dvd_left (hi.trans hw)))
  have ur {x : ZMod (m * n)} (hx : IsUnit x) {i : ℕ} (hi : i ∣ V) :
      IsUnit (b * R h x * (i : ZMod n)) := by
    exact (hb.mul (hx.map _)).mul ((ZMod.isUnit_iff_coprime _ _).mpr (h.of_dvd_left (hi.trans hv)))
  obtain ⟨z₁,hz₁,e₁⟩ := f _ _ _ (ul hx hi') (ul hy hj') (ul hz hk')
  obtain ⟨z₂,hz₂,e₂⟩ := g _ _ _ (ur hx hi) (ur hy hj) (ur hz hk)
  obtain ⟨z₃,hz₃,e₃⟩ := K3_pair (h.of_dvd hm hn) hz₁ hz₂
  refine ⟨z₃,hz₃,?_⟩
  intro r s t hr' hs ht
  rw [crt_coe hr, e₁ _ _ _ (key_left h (hi.trans hv) (hi'.trans hw) hr')
    (key_left h (hj.trans hv) (hj'.trans hw) hs) (key_left h (hk.trans hv) (hk'.trans hw) ht),
    e₂ _ _ _ (key_right h (hi.trans hv) (hi'.trans hw) hr')
    (key_right h (hj.trans hv) (hj'.trans hw) hs) (key_right h (hk.trans hv) (hk'.trans hw) ht),
    mul_mul_mul_comm B _ C _, e₃]

private theorem gcd_primitive {i j k i' j' k' : ℕ} (hi : i' ∣ i) (hj : j' ∣ j)
    (hk : k' ∣ k) (hg : i.gcd (j.gcd k) = 1) : i'.gcd (j'.gcd k') = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [← hg]
  have h := Nat.gcd_dvd_right i' (j'.gcd k')
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hi)
    (Nat.dvd_gcd (h.trans ((Nat.gcd_dvd_left _ _).trans hj))
      (h.trans ((Nat.gcd_dvd_right _ _).trans hk)))

theorem factor : ∀ (q : ℕ) [NeZero q] {i j k : ℕ}, i ∣ q → j ∣ q → k ∣ q →
    i.gcd (j.gcd k) = 1 → Factor q i j k := by
  intro q
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro h
    exact (h.out rfl).elim
  | one =>
    intro _ i j k hi hj hk _
    rw [Nat.eq_one_of_dvd_one hi, Nat.eq_one_of_dvd_one hj, Nat.eq_one_of_dvd_one hk]
    exact Factor.unit _
  | prime_pow p f hp hf =>
    intro _ i j k hi hj hk hg
    let : Fact p.Prime := ⟨hp⟩
    exact factor_power hf hi hj hk hg
  | coprime m n hm hn h ih jh =>
    intro _ i j k hi hj hk hg
    let : NeZero m := ⟨by omega⟩
    let : NeZero n := ⟨by omega⟩
    have left := ih (Nat.gcd_dvd_right i m) (Nat.gcd_dvd_right j m) (Nat.gcd_dvd_right k m)
      (gcd_primitive (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) hg)
    have right := jh (Nat.gcd_dvd_right i n) (Nat.gcd_dvd_right j n) (Nat.gcd_dvd_right k n)
      (gcd_primitive (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) hg)
    have H := Factor.combine h left right
    rw [← h.gcd_mul, ← h.gcd_mul, ← h.gcd_mul,
      Nat.gcd_eq_left hi, Nat.gcd_eq_left hj, Nat.gcd_eq_left hk] at H
    exact H

end Dwork.Tau.CRT
