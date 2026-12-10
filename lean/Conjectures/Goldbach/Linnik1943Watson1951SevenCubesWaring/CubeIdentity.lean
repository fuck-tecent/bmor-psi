import Conjectures.Goldbach.Linnik1943Watson1951SevenCubesWaring.ThreeSquares

namespace SevenCubesWaring

private theorem cube_mod_six (t : ℕ) : Nat.ModEq 6 (t ^ 3) t := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow]
  exact (show ∀ x : ZMod 6, x ^ 3 = x by decide) _

theorem odd_remainder {N t : ℕ} (ht : t ^ 3 ≤ N) (h : Nat.ModEq 2 t (N + 1)) :
    Odd (N - t ^ 3) := by
  have hc := ((cube_mod_six t).of_dvd (by decide : 2 ∣ 6)).trans h
  change HMod.hMod (t ^ 3) 2 = HMod.hMod (N + 1) 2 at hc
  apply Nat.odd_iff.mpr
  omega

theorem combine_bombieri_congruences {N p u v w : ℕ}
    (huv : u.Coprime v) (huw : u.Coprime w) (hvw : v.Coprime w)
    (hu : Nat.ModEq (u ^ 2) (p ^ 3 * (v ^ 2 * w ^ 2) ^ 3) (4 * N))
    (hv : Nat.ModEq (v ^ 2) (p ^ 3 * (u ^ 2 * w ^ 2) ^ 3) (4 * N))
    (hw : Nat.ModEq (w ^ 2) (p ^ 3 * (u ^ 2 * v ^ 2) ^ 3) (4 * N)) :
    Nat.ModEq ((u * v * w) ^ 2)
      (p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3))
      (4 * N) := by
  have hz (i j : ℕ) : Nat.ModEq (i ^ 2) (p ^ 3 * (i ^ 2 * j ^ 2) ^ 3) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ⟨p ^ 3 * i ^ 4 * j ^ 6, by ring⟩
  have hz' (i j : ℕ) : Nat.ModEq (i ^ 2) (p ^ 3 * (j ^ 2 * i ^ 2) ^ 3) 0 := by
    rw [mul_comm (j ^ 2) (i ^ 2)]
    exact hz i j
  have heq : p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3) =
      p ^ 3 * (u ^ 2 * v ^ 2) ^ 3 + p ^ 3 * (u ^ 2 * w ^ 2) ^ 3 +
        p ^ 3 * (v ^ 2 * w ^ 2) ^ 3 := by ring
  rw [heq, mul_pow, mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((huw.pow 2 2).mul_left (hvw.pow 2 2))).mp
  constructor
  · apply (Nat.modEq_and_modEq_iff_modEq_mul (huv.pow 2 2)).mp
    exact ⟨by simpa using ((hz u v).add (hz u w)).add hu,
      by simpa using ((hz' v u).add hv).add (hz v w)⟩
  · simpa using (hw.add (hz' w u)).add (hz' w v)

theorem bombieri_dvd {N p u v w t : ℕ}
    (hu : Nat.ModEq 6 u 5) (hv : Nat.ModEq 6 v 5) (hw : Nat.ModEq 6 w 5)
    (h3p : Nat.Coprime 3 p) (hP : (3 * p).Coprime (u * v * w))
    (hA : Nat.ModEq ((u * v * w) ^ 2)
      (p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3)) (4 * N))
    (ht : t ^ 3 ≤ N) (ht3 : Nat.ModEq 3 t N) (htp : Nat.ModEq p (t ^ 3) N)
    (htP : u * v * w ∣ t) :
    3 * p * (u * v * w) ^ 2 ∣ 4 * (N - t ^ 3) -
      p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3) := by
  let S := (u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3
  let P := u * v * w
  have hsub {q : ℕ} (h : Nat.ModEq q (t ^ 3) N) : Nat.ModEq q (4 * (N - t ^ 3)) 0 := by
    simpa only [Nat.sub_self, mul_zero] using (Nat.ModEq.rfl.sub ht le_rfl h).mul_left 4
  have hS : Nat.ModEq 3 S 0 := by
    have hmod (i : ℕ) (hi : Nat.ModEq 6 i 5) : Nat.ModEq 3 (i ^ 2) 1 :=
      (((hi.of_dvd (by decide : 3 ∣ 6)).pow 2).trans (by decide))
    have h1 := ((hmod u hu).mul (hmod v hv)).pow 3
    have h2 := ((hmod u hu).mul (hmod w hw)).pow 3
    have h3 := ((hmod v hv).mul (hmod w hw)).pow 3
    exact ((h1.add h2).add h3).trans (by decide)
  have hA3 : Nat.ModEq 3 (p ^ 3 * S) 0 := by simpa using hS.mul_left (p ^ 3)
  have hAp : Nat.ModEq p (p ^ 3 * S) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ⟨p ^ 2 * S, by ring⟩
  have hmod3 : Nat.ModEq 3 (4 * (N - t ^ 3)) (p ^ 3 * S) :=
    (hsub (((cube_mod_six t).of_dvd (by decide : 3 ∣ 6)).trans ht3)).trans hA3.symm
  have hmodp : Nat.ModEq p (4 * (N - t ^ 3)) (p ^ 3 * S) := (hsub htp).trans hAp.symm
  have htpow : P ^ 2 ∣ t ^ 3 :=
    (pow_dvd_pow P (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd htP 3)
  have hmodP : Nat.ModEq (P ^ 2) (4 * (N - t ^ 3)) (p ^ 3 * S) := by
    have hsubP : Nat.ModEq (P ^ 2) (N - t ^ 3) N := by
      simpa only [Nat.sub_zero] using Nat.ModEq.rfl.sub ht (Nat.zero_le N)
        (Nat.modEq_zero_iff_dvd.mpr htpow)
    exact (hsubP.mul_left 4).trans hA.symm
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (hP.pow_right 2)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul h3p).mp ⟨hmod3, hmodp⟩, hmodP⟩).symm.dvd'

private theorem odd_cast_val {n : ℕ} (hn : Odd n) : HMod.hMod (n : ZMod 8).val 2 = 1 := by
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8)]
  exact Nat.odd_iff.mp hn

private theorem odd_square_mod_eight {n : ℕ} (hn : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  have h : ∀ a : ZMod 8, HMod.hMod a.val 2 = 1 → a ^ 2 = 1 := by decide
  exact h _ (odd_cast_val hn)

private theorem three_odd {m x y z : ℕ} (hm : HMod.hMod m 8 = 3)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = m) : Odd x ∧ Odd y ∧ Odd z := by
  have hcast : (m : ZMod 8) = 3 :=
    (ZMod.natCast_eq_natCast_iff' m 3 8).mpr (by simpa using hm)
  have hs : (x : ZMod 8) ^ 2 + (y : ZMod 8) ^ 2 + (z : ZMod 8) ^ 2 = 3 := by
    rw [← hcast]
    simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod 8)) h
  have hfinite : ∀ a b c : ZMod 8, a ^ 2 + b ^ 2 + c ^ 2 = 3 →
      HMod.hMod a.val 2 = 1 ∧ HMod.hMod b.val 2 = 1 ∧ HMod.hMod c.val 2 = 1 := by
    decide
  obtain ⟨hx, hy, hz⟩ := hfinite _ _ _ hs
  simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] at hx hy hz
  exact ⟨Nat.odd_iff.mpr hx, Nat.odd_iff.mpr hy, Nat.odd_iff.mpr hz⟩

private theorem quotient_mod_eight {n p u v w m : ℕ} (hn : Odd n) (hp : Odd p)
    (hu : Odd u) (hv : Odd v) (hw : Odd w)
    (heq : 4 * n = p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 +
      (v ^ 2 * w ^ 2) ^ 3) + 3 * p * (u * v * w) ^ 2 * m) : HMod.hMod m 8 = 3 := by
  have hn4 : (4 : ZMod 8) * (n : ZMod 8) = 4 := by
    have h : ∀ a : ZMod 8, HMod.hMod a.val 2 = 1 → 4 * a = 4 := by decide
    exact h _ (odd_cast_val hn)
  have hcast : (4 : ZMod 8) * (n : ZMod 8) =
      (p : ZMod 8) ^ 3 * (((u : ZMod 8) ^ 2 * (v : ZMod 8) ^ 2) ^ 3 +
        ((u : ZMod 8) ^ 2 * (w : ZMod 8) ^ 2) ^ 3 +
        ((v : ZMod 8) ^ 2 * (w : ZMod 8) ^ 2) ^ 3) +
      3 * (p : ZMod 8) * ((u : ZMod 8) * (v : ZMod 8) * (w : ZMod 8)) ^ 2 * m := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod 8)) heq
  simp only [mul_pow, hn4, odd_square_mod_eight hu, odd_square_mod_eight hv,
    odd_square_mod_eight hw] at hcast
  norm_num at hcast
  have hfinite : ∀ a b : ZMod 8, HMod.hMod a.val 2 = 1 →
      4 = a ^ 3 * 3 + 3 * a * b → b = 3 := by decide
  have hresult := hfinite _ _ (odd_cast_val hp) hcast
  simpa using (ZMod.natCast_eq_natCast_iff' m 3 8).mp hresult

private theorem paired_cubes {b x : ℕ} (hx : x ≤ b) (hb : Odd b) (hodd : Odd x) :
    8 * (((b + x) / 2) ^ 3 + ((b - x) / 2) ^ 3) = 2 * b ^ 3 + 6 * b * x ^ 2 := by
  have hbmod := Nat.odd_iff.mp hb
  have hxmod := Nat.odd_iff.mp hodd
  have hplus : 2 * ((b + x) / 2) = b + x := by omega
  have hminus : 2 * ((b - x) / 2) = b - x := by omega
  have hpair : (b + x) ^ 3 + (b - x) ^ 3 = 2 * b ^ 3 + 6 * b * x ^ 2 := by
    zify [hx]
    ring
  calc
    _ = (2 * ((b + x) / 2)) ^ 3 + (2 * ((b - x) / 2)) ^ 3 := by ring
    _ = _ := by rw [hplus, hminus, hpair]

private theorem weighted_bound {p u v w m : ℕ} (hp : 0 < p) (hu : 0 < u) (hv : 0 < v)
    (h : 3 * p * (u * v * w) ^ 2 * m ≤ 3 * p ^ 3 * (u ^ 2 * v ^ 2) ^ 3) :
    w ^ 2 * m ≤ (p * u ^ 2 * v ^ 2) ^ 2 := by
  apply le_of_mul_le_mul_left (a := 3 * p * (u * v) ^ 2) _ (by positivity)
  calc
    _ = 3 * p * (u * v * w) ^ 2 * m := by ring
    _ ≤ 3 * p ^ 3 * (u ^ 2 * v ^ 2) ^ 3 := h
    _ = _ := by ring

/-- Bombieri's symmetric identity, with all six cube bases divided by two. -/
theorem seven_cubes_of_parameters {N p u v w t : ℕ}
    (hp : Odd p) (hu : Odd u) (hv : Odd v) (hw : Odd w)
    (ht : t ^ 3 ≤ N) (hodd : Odd (N - t ^ 3))
    (hlower : p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 +
      (v ^ 2 * w ^ 2) ^ 3) ≤ 4 * (N - t ^ 3))
    (hdvd : 3 * p * (u * v * w) ^ 2 ∣ 4 * (N - t ^ 3) -
      p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3))
    (hupper1 : 4 * (N - t ^ 3) ≤ p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 +
      (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3) + 3 * p ^ 3 * (u ^ 2 * v ^ 2) ^ 3)
    (hupper2 : 4 * (N - t ^ 3) ≤ p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 +
      (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3) + 3 * p ^ 3 * (u ^ 2 * w ^ 2) ^ 3)
    (hupper3 : 4 * (N - t ^ 3) ≤ p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 +
      (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3) + 3 * p ^ 3 * (v ^ 2 * w ^ 2) ^ 3) :
    ∃ f : Fin 7 → ℕ, Finset.sum Finset.univ (fun i => (f i) ^ 3) = N := by
  obtain ⟨m, hm⟩ := hdvd
  have heq : 4 * (N - t ^ 3) = p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 +
      (v ^ 2 * w ^ 2) ^ 3) + 3 * p * (u * v * w) ^ 2 * m := by omega
  have hresidue := quotient_mod_eight hodd hp hu hv hw heq
  have h4 : HMod.hMod m 4 ≠ 0 := by
    rw [← Nat.mod_mod_of_dvd m (by decide : 4 ∣ 8), hresidue]
    decide
  obtain ⟨x, y, z, hsquares⟩ := three_squares h4 (by rw [hresidue]; decide)
  obtain ⟨hx, hy, hz⟩ := three_odd hresidue hsquares
  have odd_pos {k : ℕ} (hk : Odd k) : 0 < k := by
    have := Nat.odd_iff.mp hk
    omega
  have hp0 := odd_pos hp
  have hu0 := odd_pos hu
  have hv0 := odd_pos hv
  have hw0 := odd_pos hw
  let a := p * u ^ 2 * v ^ 2
  let b := p * u ^ 2 * w ^ 2
  let c := p * v ^ 2 * w ^ 2
  have hbound1 : w ^ 2 * m ≤ a ^ 2 := weighted_bound hp0 hu0 hv0 (by omega)
  have hbound2 : v ^ 2 * m ≤ b ^ 2 := weighted_bound hp0 hu0 hw0 (by
    rw [show u * w * v = u * v * w by ring]
    omega)
  have hbound3 : u ^ 2 * m ≤ c ^ 2 := weighted_bound hp0 hv0 hw0 (by
    rw [show v * w * u = u * v * w by ring]
    omega)
  have hshift {d r s : ℕ} (hr : r ^ 2 ≤ m) (hm' : d ^ 2 * m ≤ s ^ 2) : d * r ≤ s := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le s)
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hr).trans hm'
  have ha : Odd a := (hp.mul hu.pow).mul hv.pow
  have hb : Odd b := (hp.mul hu.pow).mul hw.pow
  have hc : Odd c := (hp.mul hv.pow).mul hw.pow
  have hpair1 := paired_cubes (hshift (show x ^ 2 ≤ m by omega) hbound1) ha (hw.mul hx)
  have hpair2 := paired_cubes (hshift (show y ^ 2 ≤ m by omega) hbound2) hb (hv.mul hy)
  have hpair3 := paired_cubes (hshift (show z ^ 2 ≤ m by omega) hbound3) hc (hu.mul hz)
  let f : Fin 7 → ℕ := ![t, (a + w * x) / 2, (a - w * x) / 2,
    (b + v * y) / 2, (b - v * y) / 2, (c + u * z) / 2, (c - u * z) / 2]
  have hexpand : 2 * a ^ 3 + 6 * a * (w * x) ^ 2 +
      (2 * b ^ 3 + 6 * b * (v * y) ^ 2) + (2 * c ^ 3 + 6 * c * (u * z) ^ 2) =
      2 * (p ^ 3 * ((u ^ 2 * v ^ 2) ^ 3 + (u ^ 2 * w ^ 2) ^ 3 + (v ^ 2 * w ^ 2) ^ 3) +
        3 * p * (u * v * w) ^ 2 * m) := by
    rw [← hsquares]
    dsimp [a, b, c]
    ring
  refine ⟨f, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, f, add_zero]
  omega

end SevenCubesWaring
