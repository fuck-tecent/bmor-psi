import Conjectures.PlanarJacobian.BlueWindowInverseBound.OppositeTransfer
import Conjectures.PlanarJacobian.DegreeWindowReduction

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section SplitTransfer12

private structure SplitTest12 (P : L k) (f : k[X]) (β : k) (r s : ℤ) (p : ℕ) (b : k[X]) : Prop where
  ord : f.rootMultiplicity β = 12
  pos : 0 < r
  later : 2 * r + s < 0
  weight : 0 < p
  line : 12 * (3 * r + s) = p
  row : RowAt r s (shiftMap 2 β P) p b
  deg : b.natDegree = 12

private theorem ramify_one_12 (F : L k) : ramify 1 F = F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => exact ramify_zero 1
  | add U V u v => rw [ramify_add, u, v]
  | single u a => rw [ramify_single]; simp [ramifyIndex]

private theorem shift_two_row {A : L k} {n : ℕ} {g : k[X]} (ha : RowAt 1 (-2) A n g) (β : k) :
    RowAt 1 (-2) (shiftMap 2 β A) n (g.comp (X + C β)) := by
  have h := ha.center (gap := 1) (u := n) (τ := -2) (by decide)
    (by decide) (by decide) (by simp) β
  rw [centerRow, ramify_one_12, show -(-2 : ℤ) = 2 by decide] at h
  exact h

private theorem shifted_mult_12 (g : k[X]) (β : k) :
    (g.comp (X + C β)).rootMultiplicity 0 = g.rootMultiplicity β := by
  simpa using rootMultiplicity_comp_C_mul_X_add_C g 1 β 0 isUnit_one

private theorem split12_strict {P : L k} {f b : k[X]} {β : k} {r s : ℤ} {p n v e m : ℕ}
    (test : SplitTest12 P f β r s p b)
    (le : e ≤ n + 13) (lo : n * p ≤ m * 12) (scale : v * 12 = e * p) :
    (v : ℤ) < (p : ℤ) + m - (r + s) := by
  have h := Nat.mul_le_mul_right p le
  rw [Nat.add_mul] at h
  have := test.line
  have := test.later
  omega

private theorem SplitTest12.transfer {P A : L k} {f g b z : k[X]} {β : k} {r s : ℤ} {p n v e : ℕ}
    (test : SplitTest12 P f β r s p b)
    (hp : RowAt 1 (-2) P 12 f) (ha : RowAt 1 (-2) A n g)
    (hz : RowAt r s (shiftMap 2 β (jac P A)) v z)
    (ord : g.rootMultiplicity β = n) (le : e ≤ n + 13) (scale : v * 12 = e * p) :
    ∃ m : ℕ, ∃ h : k[X], RowAt r s (shiftMap 2 β A) m h ∧
      parallelRow p b m h ∧ m * 12 = n * p := by
  have ac := shift_two_row ha β
  have pc := shift_two_row hp β
  have go : (g.comp (X + C β)).rootMultiplicity 0 = n := (shifted_mult_12 g β).trans ord
  have fo : (f.comp (X + C β)).rootMultiplicity 0 = 12 := (shifted_mult_12 f β).trans test.ord
  have vert := (ac.low_endpoint (by decide) go (i := 3 * (n : ℤ)) (by omega)).1
  have lo : ((0 : ℕ) : ℤ) ≤ wt r s (3 * (n : ℤ), n) := by
    have pos : 0 < 3 * r + s := by have := test.line; have := test.weight; omega
    rw [show wt r s (3 * (n : ℤ), n) = (3 * r + s) * n by unfold wt; ring]
    exact mul_nonneg pos.le (by positivity)
  obtain ⟨m, h, _, ha'⟩ := rowAt_of_vertex test.pos.ne' lo vert
  have bound := row_transfer (by decide) test.pos pc test.row ac ha'
    (natDegree_mem_support_of_ne_zero test.row.nz) (row_ord_mem ac.nz)
    (by rw [test.deg, go, Nat.mul_comm])
  have strict := split12_strict test le bound scale
  rw [← shiftMap_jac] at hz
  have eq := topRow_jac test.row.cap ha'.cap
  rw [topRow_eq_zero_of_lt hz.cap strict, mul_zero, test.row.row, ha'.row,
    Int.cast_natCast, Int.cast_natCast] at eq
  have aligned : parallelRow p b m h := eq.symm
  have hi := row_transfer test.pos (by decide) test.row pc ha' ac (row_ord_mem pc.nz)
    (natDegree_mem_support_of_ne_zero ha'.nz)
    (by rw [fo, homogeneous_degree test.row.nz ha'.nz aligned, test.deg, Nat.mul_comm])
  exact ⟨m, h, ha', aligned, le_antisymm hi bound⟩

private def SplitTrack12 (P : L k) (f : k[X]) (A : L k) (e : ℕ) : Prop :=
  ∀ (β : k) (r s : ℤ) (p : ℕ) (b : k[X]), SplitTest12 P f β r s p b →
    ∃ (v : ℕ) (w : k[X]), RowAt r s (shiftMap 2 β (jac P A)) v w ∧
      parallelRow p b v w ∧ v * 12 = e * p

private theorem shift_two_pow (β : k) (A : L k) (i : ℕ) :
    shiftMap 2 β (A ^ i) = (shiftMap 2 β A) ^ i := by
  induction i with
  | zero =>
    rw [pow_zero, pow_zero]
    exact shiftMap_constant β (1 : k)
  | succ i ih => rw [pow_succ, shiftMap_mul, ih, pow_succ]

private theorem split12_start {P Q : L k} {c : k} (hj : jac P Q = single (0, 0) c) :
    jac P (P * (P * Q)) = single (0, 0) c * P ^ 2 := by
  rw [companion_initial_jac, companion_initial_jac, hj]
  ring

private theorem split12_start_track {P Q : L k} {c : k} (f : k[X]) (hc : c ≠ 0)
    (hj : jac P Q = single (0, 0) c) : SplitTrack12 P f (P * (P * Q)) 24 := by
  intro β r s p b test
  rw [split12_start hj, shiftMap_mul, shiftMap_constant, shift_two_pow]
  have aligned : parallelRow p b p b := by unfold parallelRow; ring
  exact ⟨2 * p, _, (test.row.pow 2).scale hc, (aligned.pow 2).scale c, by omega⟩

private theorem SplitTrack12.update {P A : L k} {f g : k[X]} {e n : ℕ}
    (track : SplitTrack12 P f A e)
    (hp : RowAt 1 (-2) P 12 f) (ha : RowAt 1 (-2) A n g)
    (par : parallelRow 12 f n g) (le : e ≤ n + 13) (a : k) :
    SplitTrack12 P f (A ^ 12 - single (0, 0) a * P ^ n) (11 * n + e) := by
  intro β r s p b test
  obtain ⟨v, w, hz, aligned, scale⟩ := track β r s p b test
  have ord := par.multiplicity (by decide) hp.nz ha.nz β
  rw [test.ord] at ord
  obtain ⟨m, h, ha', par', eq⟩ := test.transfer hp ha hz (by omega) le scale
  have cut := companion_step_jac P A 11 n a
  rw [cut, shiftMap_mul, shiftMap_mul, shiftMap_constant, shift_two_pow]
  refine ⟨11 * m + v, _, ((ha'.pow 11).scale (by norm_num : ((11 + 1 : ℕ) : k) ≠ 0)).mul hz,
    ((par'.pow 11).scale _).mul aligned, ?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 11 m, eq, scale, Nat.mul_assoc 11 n]

private def SplitPair12 (P : L k) (f : k[X]) (n e : ℕ) : Prop :=
  12 ≤ e ∧ ∃ (A : L k) (g z : k[X]), RowAt 1 (-2) A n g ∧
    RowAt 1 (-2) (jac P A) (e + 1) z ∧ parallelRow 12 f (e + 1) z ∧ SplitTrack12 P f A (e + 1)

private theorem split12_bound {P : L k} {f : k[X]} {n e : ℕ} (hp : RowAt 1 (-2) P 12 f)
    (h : SplitPair12 P f n e) : e + 0 ≤ n + 12 := by
  obtain ⟨_, A, g, z, ha, hz, _⟩ := h
  have := hz.le (hp.cap.jac ha.cap)
  omega

private theorem split12_lower {P : L k} {f : k[X]} {n e : ℕ} (hp : RowAt 1 (-2) P 12 f)
    (h : SplitPair12 P f n e) (strict : e + 0 < n + 12) :
    ∃ u < 12 * n, SplitPair12 P f u ((12 - 1) * n + e) := by
  obtain ⟨high, A, g, z, ha, hz, par, track⟩ := h
  have aligned : parallelRow 12 f n g := by
    have eq := topRow_jac hp.cap ha.cap
    rw [topRow_eq_zero_of_lt hz.cap (show ((e + 1 : ℕ) : ℤ) < ((12 : ℕ) : ℤ) + n - (1 + -2) by omega),
      mul_zero, hp.row, ha.row, Int.cast_natCast, Int.cast_natCast] at eq
    exact eq.symm
  obtain ⟨a, cap⟩ := cancel_row (by decide) (by decide) hp ha aligned
  let B := A ^ 12 - single (0, 0) a * P ^ n
  have dz : RowAt 1 (-2) (jac P B) (11 * n + e + 1) (C ((12 : ℕ) : k) * g ^ 11 * z) := by
    unfold B
    rw [companion_step_jac P A 11 n a, Nat.add_assoc]
    exact ((ha.pow 11).scale (by norm_num : ((12 : ℕ) : k) ≠ 0)).mul hz
  obtain ⟨u, t, hu⟩ := below_numerator (E := 1) (by decide) (by decide) hp
    (by omega : 12 ≤ 11 * n + e) dz
  have ub := hu.le cap
  refine ⟨u, by omega, (by omega : 12 ≤ 11 * n + e), B, t, _, hu, dz, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact ((aligned.pow 11).scale ((12 : ℕ) : k)).mul par
  · rw [Nat.add_assoc]
    exact track.update hp ha aligned (by omega) a

private theorem twelve_divides {m n i j p : ℕ} (hp : 0 < p)
    (scale : m * 12 = n * p) (ord : p * i = m * j) : 12 ∣ n * j := by
  refine ⟨i, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    p * (n * j) = (n * p) * j := by ring
    _ = 12 * (p * i) := by rw [ord, ← scale]; ring
    _ = p * (12 * i) := by ring

/-- Split transfer on the `(1, -2)` face of weight `12` when `f` has degree `18`,
every root multiplicity is divisible by `6`, and `f` has two distinct roots:
the unique multiplicity-12 root `β` forces `12 ∣ b.rootMultiplicity u` on every
intervening face of `shiftMap 2 β P` between `(1, -2)` and `(1, -3)`. -/
private theorem negative_next_factor_12 {P Q : L k} {f : k[X]} {x y c : k}
    (hp : RowAt 1 (-2) P 12 f) (hc : c ≠ 0) (hj : jac P Q = single (0, 0) c)
    (hdeg : f.natDegree = 18) (hdiv6 : ∀ z : k, 6 ∣ f.rootMultiplicity z)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (ne : x ≠ y) :
    ∃ β : k, f.rootMultiplicity β = 12 ∧ ∀ (r s : ℤ) (p : ℕ) (b : k[X]),
      0 < r → 2 * r + s < 0 → 0 < p → 12 * (3 * r + s) = p →
      RowAt r s (shiftMap 2 β P) p b → b.natDegree = 12 → ∀ u : k, 12 ∣ b.rootMultiplicity u := by
  classical
  have hz : RowAt 1 (-2) (jac P (P * (P * Q))) (23 + 1) (C c * f ^ 2) := by
    rw [split12_start hj]
    exact (hp.pow 2).scale hc
  obtain ⟨m0, w0, ha0⟩ := below_numerator (E := 1) (by decide) (by decide) hp
    (by decide : 12 ≤ 23) hz
  have par0 : parallelRow 12 f 12 f := by unfold parallelRow; ring
  have init : SplitPair12 P f m0 23 :=
    ⟨by decide, _, _, _, ha0, hz, (par0.pow 2).scale c, split12_start_track f hc hj⟩
  obtain ⟨n, e, ⟨_, A, g, z, ha, az, par, track⟩, he0⟩ :=
    companion_minimum (D := 0) (by decide : 0 < 12) init (split12_bound hp) (split12_lower hp)
  have eq := topRow_jac hp.cap ha.cap
  rw [show ((12 : ℕ) : ℤ) + n - (1 + -2) = ((e + 1 : ℕ) : ℤ) by omega,
    az.row, hp.row, ha.row, Int.cast_natCast, Int.cast_natCast] at eq
  have ode : C ((12 : ℕ) : k) * f * g.derivative - C (n : k) * f.derivative * g =
      C ((1 : ℤ) : k) * z := eq.symm
  have he : n + 12 + 1 = e + 1 := by omega
  have pole : ¬ z ∣ f * g := by
    rintro ⟨w, hw⟩
    have eqw := negative_quotient az.nz he par ode hw
    exact ne (negative_unique hp.nz (Int.cast_ne_zero.mpr (by decide : (1 : ℤ) ≠ 0))
      (by decide) eqw hx hy)
  rw [IsAlgClosed.dvd_iff_roots_le_roots az.nz (mul_ne_zero hp.nz ha.nz), Multiset.le_iff_count] at pole
  push Not at pole
  obtain ⟨β, ord⟩ := pole
  rw [count_roots, count_roots, rootMultiplicity_mul (mul_ne_zero hp.nz ha.nz)] at ord
  have pos : 0 < f.rootMultiplicity β := by
    have hz' := par.multiplicity (by decide) hp.nz az.nz β
    by_contra! h
    rw [show f.rootMultiplicity β = 0 by omega, Nat.mul_zero] at hz'
    omega
  have bal := residue_balance hp.nz ha.nz az.nz ode ord.le
  have h12_dvd_fβ : 12 ∣ f.rootMultiplicity β := by
    have scale := par.multiplicity (by decide) hp.nz az.nz β
    have dvd : 12 ∣ 12 * (g.rootMultiplicity β + f.rootMultiplicity β) + 1 * f.rootMultiplicity β := by
      refine ⟨z.rootMultiplicity β, ?_⟩
      rw [scale, ← he, Nat.add_mul, Nat.add_mul, Nat.mul_add, bal]
    simpa only [one_mul] using (Nat.dvd_add_iff_right (Nat.dvd_mul_right 12 _)).mpr dvd
  have hfβ_lt : f.rootMultiplicity β < 18 := by
    have := root_lt_of_two hp.nz hx hy ne β; omega
  have hfβ_eq : f.rootMultiplicity β = 12 := by
    have hge : 12 ≤ f.rootMultiplicity β := Nat.le_of_dvd pos h12_dvd_fβ
    obtain ⟨t, ht⟩ := h12_dvd_fβ
    omega
  rw [hfβ_eq] at bal
  refine ⟨β, hfβ_eq, ?_⟩
  intro r s p b hr lo pd line row deg u
  have test : SplitTest12 P f β r s p b := ⟨hfβ_eq, hr, lo, pd, line, row, deg⟩
  obtain ⟨v, w, hzw, parz, scale⟩ := track β r s p b test
  obtain ⟨m, h, hm, parm, sc⟩ := test.transfer hp ha hzw (by omega) (by omega) scale
  have dn := twelve_divides pd sc (parm.multiplicity pd row.nz hm.nz u)
  have de := twelve_divides pd scale (parz.multiplicity pd row.nz hzw.nz u)
  rw [← he, Nat.add_mul, Nat.add_mul] at de
  have h13 : 12 ∣ 13 * b.rootMultiplicity u := by
    obtain ⟨k1, hk1⟩ := dn
    obtain ⟨k2, hk2⟩ := de
    refine ⟨k2 - k1, ?_⟩
    omega
  exact (by decide : Nat.Coprime 12 13).dvd_of_dvd_mul_left h13

end SplitTransfer12

section Case6699Helpers

/-- Parallel ratio for `(9, 24)` around `(48, 18)` / `(72, 27)` on slopes `(r, -S)` between
`(1, -n)` (`n ∈ {1, 2}`) and `(3, -8)`. -/
private theorem parallel_ratio_9_24 {F G : L k} {n r S : ℕ} {b : k[X]} {c : k}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (hr : 0 < r) (hlo : n * r < S) (hhi : 3 * S < 8 * r)
    (hb_row : RowAt (r : ℤ) (-(S : ℤ)) F (6 * (8 * r - 3 * S)) b) (hb_deg : b.natDegree = 18)
    (hG_cap : capped 1 (-(n : ℤ)) ((3 * (24 - 9 * n) : ℕ) : ℤ) G)
    (hG_corner : G.coeff (72, 27) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    RowAt (r : ℤ) (-(S : ℤ)) G (9 * (8 * r - 3 * S))
      (topRow (r : ℤ) (-(S : ℤ)) ((9 * (8 * r - 3 * S) : ℕ) : ℤ) G) ∧
    (topRow (r : ℤ) (-(S : ℤ)) ((9 * (8 * r - 3 * S) : ℕ) : ℤ) G).natDegree = 27 ∧
    (∀ z : k, 2 ∣ b.rootMultiplicity z) ∧
    parallelRow 2 b 3 (topRow (r : ℤ) (-(S : ℤ)) ((9 * (8 * r - 3 * S) : ℕ) : ℤ) G) := by
  let w : ℕ := 8 * r - 3 * S
  have hw_pos : 0 < w := by unfold w; omega
  have hwtG : ((9 * w : ℕ) : ℤ) ≤ wt (r : ℤ) (-(S : ℤ)) (72, 27) := by
    simp only [wt]; unfold w; omega
  obtain ⟨M, gQ, hM_ge, hgQ⟩ := rowAt_of_vertex (ρ := (r : ℤ)) (σ := -(S : ℤ)) (d := 9 * w)
    (i := 72) (j := 27) (by omega) hwtG hG_corner
  have hpar := parallel_above (by omega) hb_row hgQ hj
  have hbal := homogeneous_degree hb_row.nz hgQ.nz hpar
  rw [hb_deg] at hbal
  have h3M : 3 * M = w * gQ.natDegree := by
    have hmul : 6 * (3 * M) = 6 * (w * gQ.natDegree) := by
      dsimp only [w] at hbal ⊢; linear_combination hbal.symm
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  have hgQ_top_mem : gQ.natDegree ∈ gQ.support := natDegree_mem_support_of_ne_zero hgQ.nz
  obtain ⟨i_top, hi_top⟩ := hgQ.grid
  have h3i_eq : 3 * i_top = 8 * (gQ.natDegree : ℤ) := by
    have h1 : (r : ℤ) * i_top + -(S : ℤ) * (gQ.natDegree : ℤ) = (M : ℤ) := hi_top
    have h2 : 3 * (M : ℤ) = ((8 : ℤ) * r - 3 * S) * (gQ.natDegree : ℤ) := by
      have : (w : ℤ) = 8 * (r : ℤ) - 3 * S := by unfold w; omega
      rw [← this]; exact_mod_cast h3M
    have h3 : (r : ℤ) * (3 * i_top) = (r : ℤ) * (8 * (gQ.natDegree : ℤ)) := by
      linear_combination 3 * h1 + h2
    exact mul_left_cancel₀ (by omega) h3
  have hsupp_Q : (i_top, gQ.natDegree) ∈ G.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    have hwt_top : wt (r : ℤ) (-(S : ℤ)) (i_top, gQ.natDegree) = (M : ℤ) := hi_top
    rw [← topRow_coeff (show (r : ℤ) ≠ 0 by omega) hwt_top, hgQ.row]
    exact mem_support_iff.mp hgQ_top_mem
  have hcap_top := hG_cap _ hsupp_Q
  simp only [wt] at hcap_top
  have hgQ_deg_le : gQ.natDegree ≤ 27 := by
    have : n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl <;> omega
  have hM_eq : M = 9 * w := by
    have : 3 * M ≤ 3 * (9 * w) := by
      rw [h3M]
      have := Nat.mul_le_mul_left w hgQ_deg_le
      linarith
    omega
  have hgQ_deg : gQ.natDegree = 27 := by
    rw [hM_eq] at h3M
    have : w * 27 = w * gQ.natDegree := by linarith
    exact (Nat.eq_of_mul_eq_mul_left hw_pos this).symm
  subst hM_eq
  have hcomm : C (2 : k) * b * gQ.derivative = C (3 : k) * b.derivative * gQ := by
    have hpar' : C ((6 * w : ℕ) : k) * b * gQ.derivative -
        C ((9 * w : ℕ) : k) * b.derivative * gQ = 0 := hpar
    have h3w_ne : ((3 * w : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : C ((3 * w : ℕ) : k) *
        (C (2 : k) * b * gQ.derivative - C (3 : k) * b.derivative * gQ) = 0 := by
      have hd1 : ((6 * w : ℕ) : k) = ((3 * w : ℕ) : k) * 2 := by push_cast; ring
      have hd2 : ((9 * w : ℕ) : k) = ((3 * w : ℕ) : k) * 3 := by push_cast; ring
      rw [hd1, hd2, map_mul, map_mul] at hpar'
      linear_combination hpar'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (C_ne_zero.mpr h3w_ne))
  obtain ⟨hroot, ca, _, _, hca, _, hb_sq, _⟩ :=
    face_root_pq (by decide : 0 < 2) (by decide : 0 < 3) (by decide) (by decide : 0 < 9)
      hb_deg hgQ_deg hcomm
  refine ⟨hgQ.row ▸ hgQ, hgQ.row ▸ hgQ_deg, ?_, ?_⟩
  · intro z
    have hh_ne : hroot ≠ 0 := by
      intro hz; apply hb_row.nz; rw [hb_sq, hz, zero_pow (by decide), mul_zero]
    rw [hb_sq, rootMultiplicity_C_mul hca, pow_two, rootMultiplicity_mul (mul_ne_zero hh_ne hh_ne)]
    exact ⟨hroot.rootMultiplicity z, by omega⟩
  · rw [hgQ.row]
    unfold parallelRow
    linear_combination hcomm

/-- For `(9, 24)` when the `(2, -5)` face is hit with `b.rootMultiplicity 0 = 6`
(so corner `(18, 6)` on `F` and `(27, 9)` on `G`), there is no intervening face
between `(2, -5)` and `(1, -3)`, hence `capped 1 (-3) 0 F` and `capped 1 (-3) 0 G`. -/
private theorem kill_two_neg_five_lower {F G : L k} {b gQ : k[X]} {c : k}
    (hb_row : RowAt 2 (-5) F 6 b) (hg_row : RowAt 2 (-5) G 9 gQ)
    (hb_ord : b.rootMultiplicity 0 = 6) (hg_ord : gQ.rootMultiplicity 0 = 9)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    capped 1 (-3) 0 F ∧ capped 1 (-3) 0 G := by
  have hlowF := hb_row.low_endpoint (i := 18) (by decide) hb_ord (by decide)
  have hlowG := hg_row.low_endpoint (i := 27) (by decide) hg_ord (by decide)
  have hcapF : capped 1 (-3) 0 F := by
    have hprior : capped 2 (-5) (2 * 18 + -5 * ((6 : ℕ) : ℤ)) F := by simpa using hb_row.cap
    rcases supporting_cut (by decide : (0 : ℤ) < 2) (by decide : (0 : ℤ) < 1)
        (by decide : 2 * (-3) ≤ -5 * 1) (cap_offsets.mp hprior) with
        done | ⟨r0, t0, hr0, hweak, hbound, hcap0, hhit⟩
    · have h1 := cap_offsets.mpr done
      have h0eq : (1 : ℤ) * 18 + -3 * ((6 : ℕ) : ℤ) = 0 := by decide
      rwa [h0eq] at h1
    exfalso
    have hstrict : 2 * t0 < -5 * r0 := by
      refine lt_of_le_of_ne hweak ?_
      intro eq
      obtain ⟨⟨i, j⟩, hm, point⟩ := Finset.mem_image.mp hhit
      change (i - 18, (6 : ℤ) - j) = (t0, r0) at point
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj point
      have hw : wt 2 (-5) (i, j) = ((6 : ℕ) : ℤ) := by
        unfold wt; dsimp only; linear_combination eq
      have lo : 6 ≤ j := hlowF.2 _ hm hw
      omega
    have hcap_r0 : capped r0 t0 (r0 * 18 + t0 * ((6 : ℕ) : ℤ)) F := cap_offsets.mpr hcap0
    have hdeg_r0 : (topRow r0 t0 (r0 * 18 + t0 * ((6 : ℕ) : ℤ)) F).natDegree = 6 :=
      cut_degree (by decide) hr0 hprior (Or.inl hstrict) hlowF.1
    have hlow_r0 : ∃ j ∈ (topRow r0 t0 (r0 * 18 + t0 * ((6 : ℕ) : ℤ)) F).support, j < 6 :=
      offsets_mem hr0 hhit
    -- Reduce (r0, t0) by gcd
    have ht0_neg : t0 < 0 := by omega
    let g0 : ℕ := Nat.gcd r0.toNat (-t0).toNat
    have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left _ (by omega)
    let r : ℕ := r0.toNat / g0
    let S : ℕ := (-t0).toNat / g0
    have hcop_rS : Nat.Coprime r S := Nat.coprime_div_gcd_div_gcd hg0_pos
    have hr_eq : r0 = (g0 : ℤ) * r := by
      have : r0.toNat = g0 * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      omega
    have ht_eq : t0 = -((g0 : ℤ) * S) := by
      have : (-t0).toNat = g0 * S := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      omega
    have hlo_rS : 5 * r < 2 * S := by nlinarith
    have hhi_rS : S < 3 * r := by nlinarith
    have hr_pos : 0 < r := by omega
    let w : ℕ := 3 * r - S
    have hw_pos : 0 < w := by unfold w; omega
    have hwt0 : r0 * 18 + t0 * ((6 : ℕ) : ℤ) = ((g0 * (6 * w) : ℕ) : ℤ) := by
      rw [hr_eq, ht_eq]
      have : (w : ℤ) = 3 * (r : ℤ) - S := by unfold w; omega
      push_cast; rw [this]; ring
    rw [hwt0] at hcap_r0 hdeg_r0 hlow_r0
    have hrow0 : RowAt r0 t0 F (g0 * (6 * w)) (topRow r0 t0 ((g0 * (6 * w) : ℕ) : ℤ) F) :=
      ⟨hcap_r0, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
    have hrow2 : RowAt (r : ℤ) (-(S : ℤ)) F (6 * w) (topRow r0 t0 ((g0 * (6 * w) : ℕ) : ℤ) F) := by
      refine reweight (r := (r : ℤ)) (t := -(S : ℤ)) (e := 6 * w) hr0 (by omega) ?_ ?_ hrow0
      · rw [hr_eq, ht_eq]; ring
      · rw [hr_eq]; push_cast; ring
    let b2 : k[X] := topRow r0 t0 ((g0 * (6 * w) : ℕ) : ℤ) F
    have hb2_row : RowAt (r : ℤ) (-(S : ℤ)) F (6 * w) b2 := hrow2
    have hb2_deg : b2.natDegree = 6 := hdeg_r0
    -- Parallel ratio with G using hg_row : capped 2 (-5) 9 G and (27, 9)
    have hwtG : ((9 * w : ℕ) : ℤ) ≤ wt (r : ℤ) (-(S : ℤ)) (27, 9) := by
      simp only [wt]; unfold w; omega
    obtain ⟨M, g2, hM_ge, hg2⟩ := rowAt_of_vertex (ρ := (r : ℤ)) (σ := -(S : ℤ)) (d := 9 * w)
      (i := 27) (j := 9) (by omega) hwtG hlowG.1
    have hpar := parallel_above (by omega) hb2_row hg2 hj
    have hbal := homogeneous_degree hb2_row.nz hg2.nz hpar
    rw [hb2_deg] at hbal
    have hM_eq_deg : M = w * g2.natDegree := by
      have hmul : 6 * M = 6 * (w * g2.natDegree) := by linear_combination hbal.symm
      exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
    obtain ⟨i_top, hi_top⟩ := hg2.grid
    have hi_eq_3j : i_top = 3 * (g2.natDegree : ℤ) := by
      have h1 : (r : ℤ) * i_top + -(S : ℤ) * (g2.natDegree : ℤ) = (M : ℤ) := hi_top
      have h2 : (M : ℤ) = (3 * (r : ℤ) - S) * (g2.natDegree : ℤ) := by
        have : (w : ℤ) = 3 * (r : ℤ) - S := by unfold w; omega
        rw [← this]; exact_mod_cast hM_eq_deg
      have h3 : (r : ℤ) * i_top = (r : ℤ) * (3 * (g2.natDegree : ℤ)) := by linear_combination h1 + h2
      exact mul_left_cancel₀ (by omega) h3
    have hsupp_G : (i_top, g2.natDegree) ∈ G.coeff.support := by
      apply Finsupp.mem_support_iff.mpr
      have hwt_top : wt (r : ℤ) (-(S : ℤ)) (i_top, g2.natDegree) = (M : ℤ) := hi_top
      rw [← topRow_coeff (show (r : ℤ) ≠ 0 by omega) hwt_top, hg2.row]
      exact mem_support_iff.mp (natDegree_mem_support_of_ne_zero hg2.nz)
    have hcapG_top := hg_row.cap _ hsupp_G
    simp only [wt] at hcapG_top
    have hg2_deg_le : g2.natDegree ≤ 9 := by omega
    have hM_eq : M = 9 * w := by
      have : M ≤ 9 * w := by
        rw [hM_eq_deg]
        have := Nat.mul_le_mul_left w hg2_deg_le
        linarith
      omega
    have hg2_deg : g2.natDegree = 9 := by
      rw [hM_eq] at hM_eq_deg
      have : w * 9 = w * g2.natDegree := by linarith
      exact (Nat.eq_of_mul_eq_mul_left hw_pos this).symm
    have hcomm : C (2 : k) * b2 * g2.derivative = C (3 : k) * b2.derivative * g2 := by
      have hpar' : C ((6 * w : ℕ) : k) * b2 * g2.derivative - C ((M : ℕ) : k) * b2.derivative * g2 = 0 := hpar
      have h3w_ne : ((3 * w : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : C ((3 * w : ℕ) : k) *
          (C (2 : k) * b2 * g2.derivative - C (3 : k) * b2.derivative * g2) = 0 := by
        have hd1 : ((6 * w : ℕ) : k) = ((3 * w : ℕ) : k) * 2 := by push_cast; ring
        have hd2 : ((M : ℕ) : k) = ((3 * w : ℕ) : k) * 3 := by rw [hM_eq]; push_cast; ring
        rw [hd1, hd2, map_mul, map_mul] at hpar'
        linear_combination hpar'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (C_ne_zero.mpr h3w_ne))
    obtain ⟨hroot, ca, _, _, hca, _, hb2_sq, _⟩ :=
      face_root_pq (by decide : 0 < 2) (by decide : 0 < 3) (by decide) (by decide : 0 < 3)
        hb2_deg hg2_deg hcomm
    have hb2_even : ∀ z : k, 2 ∣ b2.rootMultiplicity z := by
      intro z
      have hh_ne : hroot ≠ 0 := by
        intro hz; apply hb2_row.nz; rw [hb2_sq, hz, zero_pow (by decide), mul_zero]
      rw [hb2_sq, rootMultiplicity_C_mul hca, pow_two, rootMultiplicity_mul (mul_ne_zero hh_ne hh_ne)]
      exact ⟨hroot.rootMultiplicity z, by omega⟩
    have hb2_two : ∃ x y : k, b2.IsRoot x ∧ b2.IsRoot y ∧ x ≠ y := by
      by_contra one
      have hline : (r : ℤ) * 18 + -(S : ℤ) * ((6 : ℕ) : ℤ) = ((6 * w : ℕ) : ℤ) := by unfold w; omega
      obtain ⟨m, hm⟩ := single_angle hb2_row hline hb2_deg hlow_r0 one
      have hms : (S : ℤ) = m * r := by linear_combination -hm
      have h1 : 2 * (r : ℤ) < m * r := by omega
      have h2 : m * (r : ℤ) < 3 * r := by omega
      have hm1 : 2 < m := lt_of_mul_lt_mul_right h1 (by omega)
      have hm2 : m < 3 := lt_of_mul_lt_mul_right h2 (by omega)
      omega
    obtain ⟨x1, y1, hx1, hy1, hxy1⟩ := hb2_two
    let E : ℕ := S - r
    have hE_pos : 0 < E := by unfold E; omega
    have hcop_rE : Nat.Coprime r E := by
      have h1 : S = r + E := by unfold E; omega
      rw [h1, Nat.coprime_self_add_right] at hcop_rS
      exact hcop_rS
    obtain ⟨z_res, hz_root, hz_dvd⟩ :=
      negative_resonance (by omega) (show (r : ℤ) + -(S : ℤ) = -(E : ℤ) by unfold E; omega)
        (by omega) hE_pos hb2_row hc hj hx1 hy1 hxy1
    have hmz_pos : 0 < b2.rootMultiplicity z_res := (rootMultiplicity_pos hb2_row.nz).mpr hz_root
    have hmz_lt : b2.rootMultiplicity z_res < 6 := by
      have := root_lt_of_two hb2_row.nz hx1 hy1 hxy1 z_res; omega
    obtain ⟨kz, hkz⟩ := hb2_even z_res
    have hkz_range : kz = 1 ∨ kz = 2 := by omega
    have hb2_low : b2.rootMultiplicity 0 < 6 := by
      obtain ⟨j, hj_s, hlt⟩ := hlow_r0
      rw [rootMultiplicity_eq_natTrailingDegree']
      exact (natTrailingDegree_le_of_mem_supp j hj_s).trans_lt hlt
    have hj0_mem : b2.rootMultiplicity 0 ∈ (topRow (r : ℤ) (-(S : ℤ)) ((6 * w : ℕ) : ℤ) F).support := by
      rw [hb2_row.row]; exact row_ord_mem hb2_row.nz
    obtain ⟨i0, hi0⟩ := topRow_grid (r : ℤ) (-(S : ℤ)) ((6 * w : ℕ) : ℤ) F _ hj0_mem
    have hj0_dvd_r : r ∣ (6 - b2.rootMultiplicity 0) := by
      have hS_eq : (S : ℤ) = (r : ℤ) + E := by unfold E; omega
      have hw_eq : ((6 * w : ℕ) : ℤ) = 6 * (2 * (r : ℤ) - E) := by unfold w E; omega
      rw [hS_eq, hw_eq] at hi0
      have hdvdZ : (r : ℤ) ∣ (E : ℤ) * ((6 - b2.rootMultiplicity 0 : ℕ) : ℤ) := by
        refine ⟨12 + (b2.rootMultiplicity 0 : ℤ) - i0, ?_⟩
        rw [Nat.cast_sub hb2_low.le]
        linear_combination hi0
      have hdvdN : r ∣ E * (6 - b2.rootMultiplicity 0) := by exact_mod_cast hdvdZ
      exact hcop_rE.dvd_of_dvd_mul_left hdvdN
    have hr_le6 : r ≤ 6 := by
      have := Nat.le_of_dvd (by omega) hj0_dvd_r; omega
    obtain ⟨kj0, hkj0⟩ := hb2_even 0
    have h3_dvd : 3 ∣ E * kz := by
      have h6_dvd : 6 * w ∣ E * (2 * kz) := by rwa [hkz] at hz_dvd
      have h3w : 3 * w ∣ E * kz := by
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        have h1 : 2 * (3 * w) = 6 * w := by ring
        have h2 : 2 * (E * kz) = E * (2 * kz) := by ring
        rwa [h1, h2]
      exact (Nat.dvd_mul_right 3 w).trans h3w
    have h3_dvd_E : 3 ∣ E := by
      rcases hkz_range with rfl | rfl
      · simpa using h3_dvd
      · exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_right h3_dvd
    have hE_eq : E = S - r := rfl
    have hj0_vals : b2.rootMultiplicity 0 = 0 ∨ b2.rootMultiplicity 0 = 2 ∨ b2.rootMultiplicity 0 = 4 := by omega
    have hr_dvd6 : r ∣ 6 ∨ r ∣ 4 ∨ r ∣ 2 := by
      rcases hj0_vals with h0 | h2 | h4
      · left; rwa [h0] at hj0_dvd_r
      · right; left; rwa [h2] at hj0_dvd_r
      · right; right; rwa [h4] at hj0_dvd_r
    have hS_lt18 : S < 18 := by omega
    interval_cases r <;> interval_cases S <;> omega
  have hcapG : capped 1 (-3) 0 G :=
    right_zero (i := 18) (j := 6) (by decide) (by decide) hcapF (by decide) hlowF.1 (by decide) hj
  exact ⟨hcapF, hcapG⟩

/-- Kills `(r, -S) = (4, -9)` on `(9, 24)` using `pullback_order` (`b = X^6 * R(X^4)`, `deg R = 3`). -/
private theorem kill_four_neg_nine {F : L k} {b : k[X]}
    (hb_row : RowAt 4 (-9) F 30 b) (hb_deg : b.natDegree = 18)
    (hb_ord : b.rootMultiplicity 0 = 6) (hdiv6 : ∀ z : k, 6 ∣ b.rootMultiplicity z) : False := by
  classical
  have hmod4 : ∀ j ∈ b.support, j = 6 ∨ j = 10 ∨ j = 14 ∨ j = 18 := by
    intro j hj
    have hj_le : j ≤ 18 := hb_deg ▸ le_natDegree_of_mem_supp j hj
    have hj_ge : 6 ≤ j := by
      rw [← hb_ord, rootMultiplicity_eq_natTrailingDegree']
      exact natTrailingDegree_le_of_mem_supp j hj
    have hj_top : j ∈ (topRow 4 (-9) ((30 : ℕ) : ℤ) F).support := by rwa [hb_row.row]
    obtain ⟨ij, hij⟩ := topRow_grid 4 (-9) ((30 : ℕ) : ℤ) F j hj_top
    omega
  let R : k[X] := C (b.coeff 6) + C (b.coeff 10) * X + C (b.coeff 14) * X ^ 2 + C (b.coeff 18) * X ^ 3
  have hb_comp : b = X ^ 6 * R.comp (X ^ 4) := by
    ext j
    rw [coeff_X_pow_mul']
    by_cases hj6 : j < 6
    · simp only [not_le.mpr hj6, ite_false]
      by_contra hne
      have := hmod4 j (mem_support_iff.mpr hne); omega
    · simp only [not_lt.mp hj6, ite_true]
      have hRc : R.comp (X ^ 4) =
          C (b.coeff 6) + C (b.coeff 10) * X ^ 4 + C (b.coeff 14) * X ^ 8 + C (b.coeff 18) * X ^ 12 := by
        dsimp only [R]; simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp]; ring
      rw [hRc]
      by_cases hj_in : j = 6 ∨ j = 10 ∨ j = 14 ∨ j = 18
      · rcases hj_in with rfl | rfl | rfl | rfl <;> simp [coeff_X_pow]
      · have hb0 : b.coeff j = 0 := by
          by_contra hne; exact hj_in (hmod4 j (mem_support_iff.mpr hne))
        rw [hb0]
        simp only [Polynomial.coeff_add, coeff_C, coeff_C_mul_X_pow]
        have h1 : j - 6 ≠ 0 := by omega
        have h2 : j - 6 ≠ 4 := by omega
        have h3 : j - 6 ≠ 8 := by omega
        have h4 : j - 6 ≠ 12 := by omega
        simp [h1, h2, h3, h4]
  have hR_deg : R.natDegree ≤ 3 := by dsimp only [R]; compute_degree!
  have hR_ne : R ≠ 0 := by intro h; apply hb_row.nz; rw [hb_comp, h, zero_comp, mul_zero]
  have hcard : b.roots.card = 18 := (IsAlgClosed.splits b).natDegree_eq_card_roots.symm.trans hb_deg
  have hne_nz : ∃ z : k, z ≠ 0 ∧ b.IsRoot z := by
    by_contra hall
    push Not at hall
    have hrm0 : b.rootMultiplicity 0 = 18 := by
      have : b.roots = Multiset.replicate 18 0 := by
        rw [← hcard]
        apply Multiset.eq_replicate_card.mpr
        intro y hy
        by_contra hy0
        exact hall y hy0 ((mem_roots hb_row.nz).mp hy)
      rw [← count_roots, this]; simp
    omega
  obtain ⟨z, hz0, hz_root⟩ := hne_nz
  have hz_ge6 : 6 ≤ b.rootMultiplicity z := Nat.le_of_dvd ((rootMultiplicity_pos hb_row.nz).mpr hz_root) (hdiv6 z)
  have hrm_eq : b.rootMultiplicity z = R.rootMultiplicity (z ^ 4) := by
    have hRc_ne : R.comp (X ^ 4) ≠ 0 := by intro h; apply hb_row.nz; rw [hb_comp, h, mul_zero]
    rw [hb_comp, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 6 X_ne_zero) hRc_ne),
      rootMultiplicity_eq_zero (by simp [IsRoot, hz0]), zero_add, pullback_order hR_ne hz0 (by decide : 0 < 4)]
  have hrm_le : R.rootMultiplicity (z ^ 4) ≤ R.natDegree := by
    rw [← count_roots]; exact (Multiset.count_le_card _ _).trans (card_roots' R)
  omega

/-- Kills `(r, -S) = (2, -5)` with `j_0 ∈ {0, 12}` via `b = X^j0 * R(X^2)` (`6 ∣ deg R`, impossible
for `deg R ∈ {9, 3}`). -/
private theorem kill_two_neg_five_odd_half {F : L k} {b : k[X]}
    (hb_row : RowAt 2 (-5) F 6 b) (hb_deg : b.natDegree = 18)
    (hdiv6 : ∀ z : k, 6 ∣ b.rootMultiplicity z)
    (hj0_bad : b.rootMultiplicity 0 = 0 ∨ b.rootMultiplicity 0 = 12) : False := by
  classical
  have heven : ∀ j ∈ b.support, 2 ∣ j := by
    intro j hj
    have hj_top : j ∈ (topRow 2 (-5) ((6 : ℕ) : ℤ) F).support := by rwa [hb_row.row]
    obtain ⟨ij, hij⟩ := topRow_grid 2 (-5) ((6 : ℕ) : ℤ) F j hj_top
    omega
  let R : k[X] := ∑ t ∈ Finset.range 10, C (b.coeff (2 * t)) * X ^ t
  have hR_coeff : ∀ t : ℕ, R.coeff t = b.coeff (2 * t) := by
    intro t
    have hsum_c : R.coeff t = ∑ s ∈ Finset.range 10, (C (b.coeff (2 * s)) * X ^ s).coeff t := by
      simpa [R] using map_sum (Polynomial.lcoeff k t) (fun s => C (b.coeff (2 * s)) * X ^ s) (Finset.range 10)
    rw [hsum_c]
    by_cases ht : t < 10
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst; simp [hst.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr ht) hnot
    · rw [Finset.sum_eq_zero]
      · symm; apply coeff_eq_zero_of_natDegree_lt; omega
      · intro s hs; have : s ≠ t := by have := Finset.mem_range.mp hs; omega
        simp [this.symm]
  have hb_comp : b = R.comp (X ^ 2) := by
    rw [← expand_eq_comp_X_pow]
    ext j
    by_cases hj : 2 ∣ j
    · obtain ⟨t, rfl⟩ := hj; rw [coeff_expand_mul' (by decide : 0 < 2), hR_coeff]
    · rw [coeff_expand (by decide : 0 < 2), ite_eq_right hj]
      by_contra hne; exact hj (heven j (mem_support_iff.mpr hne))
  have hR_ne : R ≠ 0 := by intro h; apply hb_row.nz; rw [hb_comp, h, zero_comp]
  have hR_deg : R.natDegree = 9 := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro t ht; rw [hR_coeff]; apply coeff_eq_zero_of_natDegree_lt; omega
    · apply le_natDegree_of_ne_zero; rw [hR_coeff]
      have h18 : b.coeff 18 ≠ 0 := by rw [← hb_deg]; exact leadingCoeff_ne_zero.mpr hb_row.nz
      simpa using h18
  have hR_ord0 : 2 * R.rootMultiplicity 0 = b.rootMultiplicity 0 := by
    have h1 := congrArg natTrailingDegree hb_comp
    rw [← rootMultiplicity_eq_natTrailingDegree', ← rootMultiplicity_eq_natTrailingDegree'] at h1
    -- Direct check via coeff
    rw [rootMultiplicity_eq_natTrailingDegree', rootMultiplicity_eq_natTrailingDegree']
    apply le_antisymm
    · have hm : b.natTrailingDegree ∈ b.support :=
        natTrailingDegree_mem_support_of_ne_zero hb_row.nz
      obtain ⟨t, ht⟩ := heven _ hm
      have ht_mem : t ∈ R.support := by
        rw [mem_support_iff, hR_coeff, ← ht]; exact mem_support_iff.mp hm
      have hle := natTrailingDegree_le_of_mem_supp t ht_mem
      omega
    · have hm : R.natTrailingDegree ∈ R.support := natTrailingDegree_mem_support_of_ne_zero hR_ne
      have h2m : 2 * R.natTrailingDegree ∈ b.support := by
        rw [mem_support_iff, ← hR_coeff]; exact mem_support_iff.mp hm
      exact natTrailingDegree_le_of_mem_supp _ h2m
  have hR_nz_div : ∀ w : k, w ≠ 0 → 6 ∣ R.rootMultiplicity w := by
    intro w hw
    obtain ⟨z, hz⟩ : ∃ z : k, z ^ 2 = w := by
      have hdeg2 : ((X : k[X]) ^ 2 - C w).degree ≠ 0 := by
        rw [degree_X_pow_sub_C (by decide) w]; decide
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((X : k[X]) ^ 2 - C w) hdeg2
      refine ⟨z, ?_⟩
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
      exact hz
    have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; exact hw hz.symm
    have heq : b.rootMultiplicity z = R.rootMultiplicity w := by
      rw [hb_comp, pullback_order hR_ne hz0 (by decide : 0 < 2), hz]
    rw [← heq]; exact hdiv6 z
  have hsum_R : (∑ w ∈ R.roots.toFinset.erase 0, R.rootMultiplicity w) + R.rootMultiplicity 0 = 9 := by
    have hcard : R.roots.card = 9 := (IsAlgClosed.splits R).natDegree_eq_card_roots.symm.trans hR_deg
    have hsum : ∑ w ∈ R.roots.toFinset, R.rootMultiplicity w = 9 := by
      calc ∑ w ∈ R.roots.toFinset, R.rootMultiplicity w
          = ∑ w ∈ R.roots.toFinset, Multiset.count w R.roots :=
              Finset.sum_congr rfl fun x _ => (count_roots R).symm
        _ = R.roots.card := Multiset.toFinset_sum_count_eq R.roots
        _ = 9 := hcard
    by_cases h0 : (0 : k) ∈ R.roots.toFinset
    · have := Finset.sum_erase_add R.roots.toFinset (fun w => R.rootMultiplicity w) h0; omega
    · have hrm0 : R.rootMultiplicity 0 = 0 := by
        rw [Multiset.mem_toFinset, mem_roots hR_ne] at h0; exact rootMultiplicity_eq_zero h0
      rw [Finset.erase_eq_of_notMem h0, hrm0, add_zero, hsum]
  have h6_sum : 6 ∣ ∑ w ∈ R.roots.toFinset.erase 0, R.rootMultiplicity w :=
    Finset.dvd_sum fun w hw => hR_nz_div w (Finset.mem_erase.mp hw).1
  rcases hj0_bad with h0 | h12 <;> omega

private theorem arith_9_24_check :
    ∀ r : Fin 19, ∀ S : Fin 48, ∀ j0 : Fin 3, ∀ kz : Fin 2,
      let rv := r.val
      let Sv := S.val
      let jv := 6 * j0.val
      let kv := kz.val + 1
      0 < rv → rv < Sv → 3 * Sv < 8 * rv → Nat.gcd rv Sv = 1 →
      rv ∣ (18 - jv) → (8 * rv - 3 * Sv) ∣ (Sv - rv) * kv →
      (rv = 1 ∧ Sv = 2) ∨ (rv = 2 ∧ Sv = 5) ∨ (rv = 4 ∧ Sv = 9 ∧ jv = 6) := by
  decide +kernel

/-- Classifies a two-root face `(r, -S)` of `(9, 24)` (`r < S`, `3*S < 8*r`, `gcd(r, S) = 1`)
with `6 ∣ b.rootMultiplicity z`: ONLY `(1, 2)` or `(2, 5)` with `j_0 = 6` can survive! -/
private theorem classify_9_24_two_root {F G : L k} {r S : ℕ} {b : k[X]} {x y c : k}
    (hr : 0 < r) (hlo : r < S) (hhi : 3 * S < 8 * r) (hcop : Nat.Coprime r S)
    (hb_row : RowAt (r : ℤ) (-(S : ℤ)) F (6 * (8 * r - 3 * S)) b)
    (hb_deg : b.natDegree = 18) (hb_low_ex : ∃ j ∈ b.support, j < 18)
    (hdiv6 : ∀ z : k, 6 ∣ b.rootMultiplicity z)
    (hx : b.IsRoot x) (hy : b.IsRoot y) (hxy : x ≠ y)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    (r = 1 ∧ S = 2) ∨ (r = 2 ∧ S = 5 ∧ b.rootMultiplicity 0 = 6) := by
  let E : ℕ := S - r
  let w : ℕ := 8 * r - 3 * S
  have hE_pos : 0 < E := by unfold E; omega
  have hw_pos : 0 < w := by unfold w; omega
  have hcop_rE : Nat.Coprime r E := by
    have h1 : S = r + E := by unfold E; omega
    rw [h1, Nat.coprime_self_add_right] at hcop; exact hcop
  obtain ⟨z_res, hz_root, hz_dvd⟩ :=
    negative_resonance (by omega) (show (r : ℤ) + -(S : ℤ) = -(E : ℤ) by unfold E; omega)
      (by omega) hE_pos hb_row hc hj hx hy hxy
  have hmz_pos : 0 < b.rootMultiplicity z_res := (rootMultiplicity_pos hb_row.nz).mpr hz_root
  have hmz_lt : b.rootMultiplicity z_res < 18 := by
    have := root_lt_of_two hb_row.nz hx hy hxy z_res; omega
  obtain ⟨kz, hkz⟩ := hdiv6 z_res
  have hkz_range : kz = 1 ∨ kz = 2 := by omega
  have hb_low : b.rootMultiplicity 0 < 18 := by
    obtain ⟨j, hj_s, hlt⟩ := hb_low_ex
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact (natTrailingDegree_le_of_mem_supp j hj_s).trans_lt hlt
  have hj0_mem : b.rootMultiplicity 0 ∈ (topRow (r : ℤ) (-(S : ℤ)) ((6 * w : ℕ) : ℤ) F).support := by
    rw [hb_row.row]; exact row_ord_mem hb_row.nz
  obtain ⟨i0, hi0⟩ := topRow_grid (r : ℤ) (-(S : ℤ)) ((6 * w : ℕ) : ℤ) F _ hj0_mem
  have hj0_dvd_r : r ∣ (18 - b.rootMultiplicity 0) := by
    have hS_eq : (S : ℤ) = (r : ℤ) + E := by unfold E; omega
    have hw_eq : ((6 * w : ℕ) : ℤ) = 6 * (5 * (r : ℤ) - 3 * E) := by unfold w E; omega
    rw [hS_eq, hw_eq] at hi0
    have hdvdZ : (r : ℤ) ∣ (E : ℤ) * ((18 - b.rootMultiplicity 0 : ℕ) : ℤ) := by
      refine ⟨30 + (b.rootMultiplicity 0 : ℤ) - i0, ?_⟩
      rw [Nat.cast_sub hb_low.le]
      linear_combination hi0
    have hdvdN : r ∣ E * (18 - b.rootMultiplicity 0) := by exact_mod_cast hdvdZ
    exact hcop_rE.dvd_of_dvd_mul_left hdvdN
  obtain ⟨kj0, hkj0⟩ := hdiv6 0
  have hkj0_lt : kj0 < 3 := by omega
  have hw_dvd : w ∣ E * kz := by
    have h6 : 6 * w ∣ E * (6 * kz) := by rwa [hkz] at hz_dvd
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6)
    have h2 : 6 * (E * kz) = E * (6 * kz) := by ring
    rwa [h2]
  have hr_le18 : r ≤ 18 := by
    have := Nat.le_of_dvd (by omega) hj0_dvd_r; omega
  have hS_lt48 : S < 48 := by omega
  have hcases : (r = 1 ∧ S = 2) ∨ (r = 2 ∧ S = 5) ∨ (r = 4 ∧ S = 9 ∧ b.rootMultiplicity 0 = 6) := by
    have h := arith_9_24_check ⟨r, by omega⟩ ⟨S, hS_lt48⟩ ⟨kj0, hkj0_lt⟩ ⟨kz - 1, by omega⟩
      hr hlo hhi hcop.gcd_eq_one (by simpa [← hkj0] using hj0_dvd_r)
      (by simpa [show kz - 1 + 1 = kz by omega] using hw_dvd)
    simpa [← hkj0] using h
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hj0_6⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · have hj0_vals : b.rootMultiplicity 0 = 0 ∨ b.rootMultiplicity 0 = 6 ∨ b.rootMultiplicity 0 = 12 := by omega
    rcases hj0_vals with h0 | h6 | h12
    · exact False.elim (kill_two_neg_five_odd_half hb_row hb_deg hdiv6 (Or.inl h0))
    · exact Or.inr ⟨rfl, rfl, h6⟩
    · exact False.elim (kill_two_neg_five_odd_half hb_row hb_deg hdiv6 (Or.inr h12))
  · exact False.elim (kill_four_neg_nine hb_row hb_deg hj0_6 hdiv6)

/-- Helper: polynomial of degree `d` with root multiplicity `d` at `α` is `C a * (X - C α)^d`. -/
private theorem poly_eq_C_mul_pow_of_rootMult {R : k[X]} {α : k} {d : ℕ}
    (hR : R ≠ 0) (hdeg : R.natDegree = d) (hrm : R.rootMultiplicity α = d) :
    ∃ a : k, a ≠ 0 ∧ R = C a * (X - C α) ^ d := by
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd R α
  rw [hrm] at hS
  have hS_ne : S ≠ 0 := by intro h; apply hR; rw [hS, h, mul_zero]
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hdeg, natDegree_mul (pow_ne_zero d (X_sub_C_ne_zero α)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  have ha_ne : S.coeff 0 ≠ 0 := by
    intro h; apply hS_ne; rw [hS_C, h, map_zero]
  refine ⟨S.coeff 0, ha_ne, ?_⟩
  rw [hS, mul_comm]
  conv_lhs => rw [hS_C]

/-- Helper: analyze any supporting face `(r0, t0)` strictly between `(1, -n)` and `(3, -8)`
on a `(2, 3), (9, 24)` shifted pair `(F, G)`. -/
private theorem face_step_9_24 {F G : L k} {aP α c : k} {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2) (haP : aP ≠ 0) (hα_ne : α ≠ 0) (hc : c ≠ 0)
    (hjac : jac F G = single (0, 0) c)
    (hmP : RowAt (-1) 3 F 6 (C aP * X ^ 2 * (X - C α) ^ 16))
    (hGcap : capped 1 (-(n : ℤ)) ((3 * (24 - 9 * n) : ℕ) : ℤ) G)
    (hGcorn : G.coeff (72, 27) ≠ 0)
    (hfin : capped 1 (-3) 0 F → capped 1 (-3) 0 G → False)
    (r0 t0 : ℤ) (hr0 : 0 < r0) (hlo : (n : ℤ) * r0 + t0 < 0) (hhi : -8 * r0 < 3 * t0)
    (hcap0 : capped r0 t0 (r0 * 48 + t0 * ((18 : ℕ) : ℤ)) F)
    (hdeg0 : (topRow r0 t0 (r0 * 48 + t0 * ((18 : ℕ) : ℤ)) F).natDegree = 18)
    (hlow0 : ∃ j ∈ (topRow r0 t0 (r0 * 48 + t0 * ((18 : ℕ) : ℤ)) F).support, j < 18) :
    n = 1 ∧ ∃ b : k[X], RowAt 1 (-2) F 12 b ∧
      b.natDegree = 18 ∧ (∀ z : k, 6 ∣ b.rootMultiplicity z) ∧
      RowAt 1 (-2) G 18 (topRow 1 (-2) 18 G) := by
  have ht0_neg : t0 < 0 := by nlinarith
  have hgP_deg : (C aP * X ^ 2 * (X - C α) ^ 16).natDegree = 18 := by
    have h1 : C aP * X ^ 2 ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr haP) (pow_ne_zero 2 X_ne_zero)
    rw [natDegree_mul h1 (pow_ne_zero 16 (X_sub_C_ne_zero α)),
      natDegree_C_mul haP, natDegree_X_pow, natDegree_pow, natDegree_X_sub_C]
  have hgP_r0 : (C aP * X ^ 2 * (X - C α) ^ 16).IsRoot 0 := by simp [IsRoot]
  have hgP_rα : (C aP * X ^ 2 * (X - C α) ^ 16).IsRoot α := by simp [IsRoot]
  obtain ⟨g0, r, S, hg0_pos, hcop_rS, hr_eq, ht_eq⟩ :
      ∃ g0 r S : ℕ, 0 < g0 ∧ Nat.Coprime r S ∧ r0 = (g0 : ℤ) * r ∧ t0 = -((g0 : ℤ) * S) := by
    refine ⟨Nat.gcd r0.toNat (-t0).toNat, r0.toNat / Nat.gcd r0.toNat (-t0).toNat,
      (-t0).toNat / Nat.gcd r0.toNat (-t0).toNat,
      Nat.gcd_pos_of_pos_left _ (by omega),
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega)), ?_, ?_⟩
    · have : r0.toNat = Nat.gcd r0.toNat (-t0).toNat * (r0.toNat / Nat.gcd r0.toNat (-t0).toNat) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      omega
    · have : (-t0).toNat = Nat.gcd r0.toNat (-t0).toNat * ((-t0).toNat / Nat.gcd r0.toNat (-t0).toNat) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      omega
  have hlo_rS : n * r < S := by
    have : (g0 : ℤ) * (n * r) < (g0 : ℤ) * S := by rw [hr_eq, ht_eq] at hlo; linarith
    nlinarith
  have hhi_rS : 3 * S < 8 * r := by
    have : 3 * ((g0 : ℤ) * S) < 8 * ((g0 : ℤ) * r) := by rw [hr_eq, ht_eq] at hhi; linarith
    nlinarith
  have hr_pos : 0 < r := by omega
  have hw_pos : 0 < 8 * r - 3 * S := by omega
  have hwt0 : r0 * 48 + t0 * ((18 : ℕ) : ℤ) = ((g0 * (6 * (8 * r - 3 * S)) : ℕ) : ℤ) := by
    rw [hr_eq, ht_eq]
    have hsub : ((8 * r - 3 * S : ℕ) : ℤ) = 8 * (r : ℤ) - 3 * S := by omega
    push_cast; rw [hsub]; ring
  rw [hwt0] at hcap0 hdeg0 hlow0
  generalize hb_def : topRow r0 t0 ((g0 * (6 * (8 * r - 3 * S)) : ℕ) : ℤ) F = b at hdeg0 hlow0
  have hrow0 : RowAt r0 t0 F (g0 * (6 * (8 * r - 3 * S))) b :=
    ⟨hcap0, hb_def, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have hb_row : RowAt (r : ℤ) (-(S : ℤ)) F (6 * (8 * r - 3 * S)) b := by
    refine reweight (r := (r : ℤ)) (t := -(S : ℤ)) (e := 6 * (8 * r - 3 * S)) hr0 (by omega) ?_ ?_ hrow0
    · rw [hr_eq, ht_eq]; ring
    · rw [hr_eq]; push_cast; ring
  obtain ⟨hGQ_row, _, hdiv2, hpar23⟩ :=
    parallel_ratio_9_24 hn1 hn2 hr_pos hlo_rS hhi_rS hb_row hdeg0 hGcap hGcorn hc hjac
  have hdiv3 : ∀ z : k, 3 ∣ b.rootMultiplicity z := by
    intro z
    have h6 := opposite_face_divisor (A := 1) (B := 3) (d := 6) (u0 := 18) (v0 := 48)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
      hmP hb_row hgP_deg hdeg0 (by decide) (by omega) hgP_rα hgP_r0 hα_ne hc hjac z
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h6
  have hdiv6 : ∀ z : k, 6 ∣ b.rootMultiplicity z := fun z =>
    (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd (hdiv2 z) (hdiv3 z)
  by_cases htwo : ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y
  · obtain ⟨x, y, hx, hy, hxy⟩ := htwo
    rcases classify_9_24_two_root hr_pos (by nlinarith) hhi_rS hcop_rS hb_row hdeg0 hlow0
        hdiv6 hx hy hxy hc hjac with ⟨hr1, hS2⟩ | ⟨hr2, hS5, hj0_6⟩
    · subst hr1; subst hS2
      have hn_eq1 : n = 1 := by omega
      exact ⟨hn_eq1, b, hb_row, hdeg0, hdiv6, hGQ_row⟩
    · subst hr2; subst hS5
      exfalso
      have hg_ord : (topRow 2 (-5) 9 G).rootMultiplicity 0 = 9 := by
        have hbal := hpar23.multiplicity (by decide) hb_row.nz hGQ_row.nz 0
        norm_num at hbal
        omega
      obtain ⟨hP3, hQ3⟩ := kill_two_neg_five_lower hb_row hGQ_row hj0_6 hg_ord hc hjac
      exact hfin hP3 hQ3
  · have hline : (r : ℤ) * 48 + -(S : ℤ) * ((18 : ℕ) : ℤ) = ((6 * (8 * r - 3 * S) : ℕ) : ℤ) := by omega
    obtain ⟨m, hm⟩ := single_angle hb_row hline hdeg0 hlow0 htwo
    have hms : (S : ℤ) = m * r := by linear_combination -hm
    have h1 : (n : ℤ) * r < m * r := by
      have h' : (n : ℤ) * r < (S : ℤ) := by exact_mod_cast hlo_rS
      linarith
    have h2 : 3 * (m * r) < 8 * (r : ℤ) := by
      have : 3 * (S : ℤ) < 8 * r := by exact_mod_cast hhi_rS
      linarith
    have hm_gt : (n : ℤ) < m := lt_of_mul_lt_mul_right h1 (by omega)
    have hm_lt : 3 * m < 8 := lt_of_mul_lt_mul_right (by linarith : (3 * m) * (r : ℤ) < 8 * r) (by omega)
    have hm_eq2 : m = 2 := by omega
    have hn_eq1 : n = 1 := by omega
    have hS_eq : S = 2 * r := by
      have : (S : ℤ) = 2 * r := by rw [hm_eq2] at hms; exact hms
      omega
    have hr_eq1 : r = 1 := by
      have : Nat.gcd r (2 * r) = r := by simp
      rw [← hS_eq, hcop_rS.gcd_eq_one] at this
      exact this.symm
    have hS_eq2 : S = 2 := by omega
    subst hr_eq1; subst hS_eq2
    exact ⟨hn_eq1, b, hb_row, hdeg0, hdiv6, hGQ_row⟩

/-- Main theorem excluding `(2, 3), (9, 24)` (`deg = (66, 99)`) by reaching `BeforeThree`
and invoking the merged `excludeLaurent9` / `lowerLine9` / `BeforeThree.after` pipeline. -/
theorem exclude_9_24_23 {P Q : Plane k} (s0 : StandardPQ P Q 2 3 9 24) : False := by
  obtain ⟨P', Q', s, hcorner1, hQ_cap1, hQ_corner, hQ_supp⟩ := s0.diagonal_center
  obtain ⟨c, hc, hj⟩ := rotated_bracket (P := P') (Q := Q') s.jacobian
  obtain ⟨dx, dy, g, u, v, f, l, step, hg_root, _⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_9_24 step
  change 9 - dx = 1 at hx; change 24 - dy = 0 at hy
  have hdy_le : dy ≤ 24 := l.bound
  have hdx : dx = 8 := by omega
  have hdy : dy = 24 := by omega
  subst hdx; subst hdy; subst hg
  obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by decide)
  have hrowP_emb : RowAt 3 (-1) (embed P') 6 (C u * f ^ 2) :=
    reweight (r := 3) (t := -1) (e := 6) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 3 (-1) (embed Q') 9 (C v * f ^ 3) :=
    reweight (r := 3) (t := -1) (e := 9) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ :=
    rotate_face_general (A := 1) (B := 3) (M := 2) (by decide) (by decide) (by decide) hrowP_emb
  obtain ⟨Rq, hRq_eq, hrowQ_rot⟩ :=
    rotate_face_general (A := 1) (B := 3) (M := 3) (by decide) (by decide) (by decide) hrowQ_emb
  let α : k := u_root ^ 3
  have hα_ne : α ≠ 0 := pow_ne_zero 3 hu_ne
  have hRp_ne : Rp ≠ 0 := by intro h; apply hrowP_emb.nz; rw [hRp_eq, h, zero_comp]
  have hRq_ne : Rq ≠ 0 := by intro h; apply hrowQ_emb.nz; rw [hRq_eq, h, zero_comp]
  have hf_deg : f.natDegree = 24 := l.face.degree
  have hRp_deg : Rp.natDegree = 16 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, hf_deg, natDegree_comp,
      natDegree_X_pow] at h1
    omega
  have hRq_deg : Rq.natDegree = 24 := by
    have h1 := congrArg natDegree hRq_eq
    rw [natDegree_C_mul l.face.scaleQ, natDegree_pow, hf_deg, natDegree_comp,
      natDegree_X_pow] at h1
    omega
  have hRp_rm : Rp.rootMultiplicity α = 16 := by
    have h1 : (C u * f ^ 2).rootMultiplicity u_root = 16 := by
      rw [rootMultiplicity_C_mul l.face.scaleP, pow_two,
        rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root), hu_rm]
    rw [hRp_eq, pullback_order hRp_ne hu_ne (by decide : 0 < 3)] at h1
    exact h1
  have hRq_rm : Rq.rootMultiplicity α = 24 := by
    have h1 : (C v * f ^ 3).rootMultiplicity u_root = 24 := by
      rw [rootMultiplicity_C_mul l.face.scaleQ, pow_succ, pow_two,
        rootMultiplicity_mul (mul_ne_zero (mul_ne_zero l.face.root l.face.root) l.face.root),
        rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root), hu_rm]
    rw [hRq_eq, pullback_order hRq_ne hu_ne (by decide : 0 < 3)] at h1
    exact h1
  obtain ⟨aP, haP_ne, hRp_form⟩ := poly_eq_C_mul_pow_of_rootMult hRp_ne hRp_deg hRp_rm
  obtain ⟨aQ, haQ_ne, hRq_form⟩ := poly_eq_C_mul_pow_of_rootMult hRq_ne hRq_deg hRq_rm
  have hmainP : RowAt (-1) 3 (rotated P') 6 (C aP * X ^ 2 * (X - C α) ^ 16) := by
    have h1 : X ^ 2 * Rp.comp (X ^ 1) = C aP * X ^ 2 * (X - C α) ^ 16 := by
      rw [pow_one, comp_X, hRp_form, ← mul_assoc, mul_comm (X ^ 2)]
    change RowAt (-1) 3 (rotated P') 6 _ at hrowP_rot
    rwa [h1] at hrowP_rot
  have hmainQ : RowAt (-1) 3 (rotated Q') 9 (C aQ * X ^ 3 * (X - C α) ^ 24) := by
    have h1 : X ^ 3 * Rq.comp (X ^ 1) = C aQ * X ^ 3 * (X - C α) ^ 24 := by
      rw [pow_one, comp_X, hRq_form, ← mul_assoc, mul_comm (X ^ 3)]
    change RowAt (-1) 3 (rotated Q') 9 _ at hrowQ_rot
    rwa [h1] at hrowQ_rot
  have hshift0 : ∀ F : L k, shiftMap 2 0 F = F := fun F => by
    apply (shiftMap_spec 0 F).unique
    intro w; obtain ⟨p, line, _⟩ := shiftMap_spec (N := 2) 0 F w
    exact ⟨p, line, by simpa using line⟩
  -- Helper: from capped 1 (-3) 0 on shiftMap 2 β (rotated P') and (rotated Q'), conclude False via excludeLaurent9
  have finish : ∀ β : k, capped 1 (-3) 0 (shiftMap 2 β (rotated P')) →
      capped 1 (-3) 0 (shiftMap 2 β (rotated Q')) → False := by
    intro β hcapP3 hcapQ3
    have hmP := shiftMap_preserves_neg_face (A := 1) (B := 3) (N := 2) (β := β) (by decide) (by decide) hmainP
    have hmQ := shiftMap_preserves_neg_face (A := 1) (B := 3) (N := 2) (β := β) (by decide) (by decide) hmainQ
    have hp_b3 : BeforeThree (shiftMap 2 β (rotated P')) 2 α := by
      refine ⟨fun e he => ⟨?_, ?_⟩, aP, haP_ne, ?_⟩
      · have h := hcapP3 e he; simp only [wt] at h; omega
      · have h := hmP.cap e he; simp only [wt] at h; omega
      · exact line_iff_topRow.mpr hmP.row
    have hq_b3 : BeforeThree (shiftMap 2 β (rotated Q')) 3 α := by
      refine ⟨fun e he => ⟨?_, ?_⟩, aQ, haQ_ne, ?_⟩
      · have h := hcapQ3 e he; simp only [wt] at h; omega
      · have h := hmQ.cap e he; simp only [wt] at h; omega
      · exact line_iff_topRow.mpr hmQ.row
    have hjac_twice : jac (twice P' β α) (twice Q' β α) = single (0, 0) c := by
      unfold twice
      rw [shiftMap_jac, shiftMap_jac, hj, shiftMap_constant, shiftMap_constant]
    have pf : AfterThree (twice P' β α) 2 := hp_b3.after hα_ne (shiftMap_spec α _)
    have qf : AfterThree (twice Q' β α) 3 := hq_b3.after hα_ne (shiftMap_spec α _)
    have hp_h := twice_height (P := P') (n := 18) β α (fun u hu => (s.left u hu).1)
    have hq_h := twice_height (P := Q') (n := 27) β α (fun u hu => (s.right u hu).1)
    have low := lowerLine9 pf.cap qf.cap pf.left qf.left pf.low qf.low hc hjac_twice
    apply excludeLaurent9 hc hjac_twice _ _ pf.right qf.right pf.left
    · intro e he; exact ⟨(pf.strip e he).1, (pf.strip e he).2, hp_h e he, low e he⟩
    · intro e he; exact ⟨(qf.strip e he).1, (qf.strip e he).2, hq_h e he⟩
  -- Helper: from capped 3 (-8) 0 on shiftMap 2 β (rotated P'), get capped 1 (-3) 0 on both and finish
  have finish_3_8 : ∀ β : k, (shiftMap 2 β (rotated P')).coeff (48, 18) ≠ 0 →
      capped 3 (-8) 0 (shiftMap 2 β (rotated P')) → False := by
    intro β hnz48 hcap38
    have hjβ : jac (shiftMap 2 β (rotated P')) (shiftMap 2 β (rotated Q')) = single (0, 0) c := by
      rw [shiftMap_jac, hj, shiftMap_constant]
    have hcapQ38 : capped 3 (-8) 0 (shiftMap 2 β (rotated Q')) :=
      right_zero (i := 48) (j := 18) (by decide) (by decide) hcap38 (by decide) hnz48 (by decide) hjβ
    apply finish β
    · intro e he; have h := hcap38 e he; simp only [wt] at h ⊢; omega
    · intro e he; have h := hcapQ38 e he; simp only [wt] at h ⊢; omega
  -- Run at β = 0, n = 1
  rcases hcorner1.touch (R := 3) (T := -8) (by decide) (by decide) with
    h38 | ⟨r0, t0, hr0, hlo, hhi, hcap0, hdeg0, hlow0⟩
  · change capped 3 (-8) 0 (rotated P') at h38
    have hnz48 : (shiftMap 2 0 (rotated P')).coeff (48, 18) ≠ 0 := by rw [hshift0]; exact hcorner1.nz
    exact finish_3_8 0 hnz48 (by rwa [hshift0])
  have ⟨_, b, hb_row, hb_deg, hdiv6, hGQ_row⟩ :=
    face_step_9_24 (n := 1) (by decide) (by decide) haP_ne hα_ne hc hj hmainP hQ_cap1 hQ_corner
      (fun hP3 hQ3 => finish 0 (by rwa [hshift0]) (by rwa [hshift0]))
      r0 t0 hr0 hlo hhi hcap0 hdeg0 hlow0
  -- Now we have RowAt 1 (-2) (rotated P') 12 b (deg 18, 6 | mult) and RowAt 1 (-2) (rotated Q') 18 ...
  by_cases htwo : ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y
  · -- Split case on (1, -2): use negative_next_factor_12 to pick mult-12 root β!
    obtain ⟨x, y, hx, hy, hxy⟩ := htwo
    obtain ⟨β, hβ_ord, h12_next⟩ := negative_next_factor_12 hb_row hc hj hb_deg hdiv6 hx hy hxy
    have hcorn_split : AtCorner (shiftMap 2 β (rotated P')) 36 12 2 :=
      AtCorner.shift (x := 36) (n := 2) hb_row (by decide) hβ_ord
    have hcapP3 : capped 1 (-3) 0 (shiftMap 2 β (rotated P')) := by
      rcases hcorn_split.touch (R := 1) (T := -3) (by decide) (by decide) with
        done | ⟨r, t, hr, hlo, hhi, hcap, hdeg, hlow⟩
      · have h0eq : (1 : ℤ) * 36 + -3 * ((12 : ℕ) : ℤ) = 0 := by decide
        rwa [h0eq] at done
      exfalso
      have hpos : 0 < 3 * r + t := by omega
      let d : ℕ := (12 * (3 * r + t)).toNat
      have hd_eq : r * 36 + t * ((12 : ℕ) : ℤ) = (d : ℤ) := by unfold d; omega
      have hline : 12 * (3 * r + t) = (d : ℤ) := by unfold d; omega
      rw [hd_eq] at hcap hdeg hlow
      have hrow : RowAt r t (shiftMap 2 β (rotated P')) d
          (topRow r t (d : ℤ) (shiftMap 2 β (rotated P'))) :=
        ⟨hcap, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
      have hdiv12 := h12_next r t d _ hr hlo (by unfold d; omega) hline hrow hdeg
      have hone : ¬ ∃ u v : k, (topRow r t (d : ℤ) (shiftMap 2 β (rotated P'))).IsRoot u ∧
          (topRow r t (d : ℤ) (shiftMap 2 β (rotated P'))).IsRoot v ∧ u ≠ v := by
        rintro ⟨u, v, hu, hv, huv⟩
        have hge := Nat.le_of_dvd ((rootMultiplicity_pos hrow.nz).mpr hu) (hdiv12 u)
        have hlt := root_lt_of_two hrow.nz hu hv huv u
        omega
      obtain ⟨m, hm⟩ := single_angle hrow hd_eq hdeg hlow hone
      rw [hm] at hlo hhi
      have hm1 : 2 < m := lt_of_mul_lt_mul_right (by linarith : 2 * r < m * r) hr.le
      have hm2 : m < 3 := lt_of_mul_lt_mul_right (by linarith : m * r < 3 * r) hr.le
      omega
    have hjβ : jac (shiftMap 2 β (rotated P')) (shiftMap 2 β (rotated Q')) = single (0, 0) c := by
      rw [shiftMap_jac, hj, shiftMap_constant]
    have hcapQ3 : capped 1 (-3) 0 (shiftMap 2 β (rotated Q')) :=
      right_zero (i := 36) (j := 12) (by decide) (by decide) hcapP3 (by decide) hcorn_split.nz
        (by decide) hjβ
    exact finish β hcapP3 hcapQ3
  · -- Single root on (1, -2): shift by shiftMap 2 β to get AtCorner 48 18 2, then touch to (3, -8)!
    obtain ⟨β, hβ_ord⟩ := single_order hb_row.nz hb_deg htwo
    have hcorn2 : AtCorner (shiftMap 2 β (rotated P')) 48 18 2 :=
      AtCorner.shift (x := 48) (n := 2) hb_row (by decide) hβ_ord
    obtain ⟨hGcap2, _, hGcorn2⟩ :=
      shiftMap_preserves_capped_and_corner (m := 2) β hGQ_row.cap hQ_supp hQ_corner
    rcases hcorn2.touch (R := 3) (T := -8) (by decide) (by decide) with
      h38 | ⟨r0, t0, hr0, hlo, hhi, hcap0, hdeg0, hlow0⟩
    · have h0eq : (3 : ℤ) * 48 + -8 * ((18 : ℕ) : ℤ) = 0 := by decide
      rw [h0eq] at h38
      exact finish_3_8 β hcorn2.nz h38
    have hjβ : jac (shiftMap 2 β (rotated P')) (shiftMap 2 β (rotated Q')) = single (0, 0) c := by
      rw [shiftMap_jac, hj, shiftMap_constant]
    have hmPβ := shiftMap_preserves_neg_face (A := 1) (B := 3) (N := 2) (β := β) (by decide) (by decide) hmainP
    have ⟨h12, _⟩ :=
      face_step_9_24 (n := 2) (by decide) (by decide) haP_ne hα_ne hc hjβ hmPβ hGcap2 hGcorn2
        (finish β) r0 t0 hr0 hlo hhi hcap0 hdeg0 hlow0
    omega

end Case6699Helpers

end BlueWindowClass

