import Mathlib
import Conjectures.Goldbach.ChowlaRelativeMomentContraction
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.P3S
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Contr.LatticeStrip

/-!
Appendix C (Karalis-Cleveland Zenodo v4), Sections C.2–C.4:
Store rows, Gram matrix row count setup, frame coordinates, prime-line strip counts,
same-top-prime bound (C.10), same-shared-part bound (C.14), and the common algebraic
setup for different shared parts (Section C.4).
-/

namespace KcThm26.CM.KcShiftSharp

open KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC Classical KcThm16.LatticeStrip

namespace SMP

variable (P : SMP)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-! ## Section 1: Store rows, live store transitions, and Gram pairs -/

/-- All candidate rows `(u, d)` with `u ∈ P.states` and `d ∈ P.cofactors u.2`. -/
def storeRows : Finset (↥P.states × ℕ) :=
  (Finset.univ : Finset P.states).biUnion fun u =>
    (P.cofactors u.val.2).image fun d => (u, d)

theorem mem_storeRows {r : ↥P.states × ℕ} :
    r ∈ P.storeRows ↔ r.2 ∈ P.cofactors r.1.val.2 := by
  simp only [storeRows, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨u, d, hd, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hd
  · intro hd
    exact ⟨r.1, r.2, hd, rfl⟩

/-- Remove the primes dividing `b` from a memory `n`. -/
def nMinus (n : P.Memory) (b : ℕ) : P.Memory :=
  fun q => if q.val ∣ b then none else n q

/-- State attached to a row `r = (u, d)` for terminal memory `n`. -/
def rowState (n : P.Memory) (r : ↥P.states × ℕ) : P.Space :=
  (r.1, P.nMinus n (r.1.val.2 / r.2))

/-- State attached to a column `v` for terminal memory `n`. -/
def colState (n : P.Memory) (v : P.states) : P.Space := (v, n)

/-- Live pure-storage move on the full state space (`I = ∅`, `S = P.Jp`, all stored on-line). -/
def liveStorePair (m : ℕ) (x y : P.Space) : Prop :=
  (P.support x.2).card ≤ m ∧ (P.support y.2).card ≤ m ∧
  P.allowed x.1.val y.1.val ∧ rawDet x.1.val y.1.val ∧
  P.coherent x.1.val x.2 ∧ P.coherent y.1.val y.2 ∧
  P.returnIndices x.1.val x.2 y.1.val = ∅ ∧
  P.returnIndices y.1.val y.2 x.1.val = P.Jp ∧
  (∀ i ∈ P.Jp, P.matchesLine y.1.val y.2 x.1.val i) ∧
  (∀ q : P.primes, ¬ q.val ∣ departing x.1.val y.1.val → x.2 q = y.2 q)

/-- Block-level incidence predicate `U_n(r, v) = 1` for fixed terminal memory `n`. -/
def rowColLive (n : P.Memory) (r : ↥P.states × ℕ) (v : P.states) : Prop :=
  r.2 = divisor r.1.val v.val ∧
  P.allowed r.1.val v.val ∧
  rawDet r.1.val v.val ∧
  P.coherent v.val n ∧
  P.returnIndices v.val n r.1.val = P.Jp ∧
  (∀ i ∈ P.Jp, P.matchesLine v.val n r.1.val i)

/-- The set of pairs `(v, r')` counted by the Gram row sum `G_n(r)`. -/
def gramPairs (n : P.Memory) (r : ↥P.states × ℕ) : Finset (↥P.states × (↥P.states × ℕ)) :=
  ((Finset.univ : Finset P.states) ×ˢ P.storeRows).filter fun cr' =>
    P.rowColLive n r cr'.1 ∧ P.rowColLive n cr'.2 cr'.1

theorem mem_gramPairs {n : P.Memory} {r : ↥P.states × ℕ} {cr' : ↥P.states × (↥P.states × ℕ)} :
    cr' ∈ P.gramPairs n r ↔
      cr'.2 ∈ P.storeRows ∧ P.rowColLive n r cr'.1 ∧ P.rowColLive n cr'.2 cr'.1 := by
  simp [gramPairs]

/-- Structured arithmetic facts extracted from `P.rowColLive n r v`. -/
structure RowColData (P : SMP) (n : P.Memory) (r : ↥P.states × ℕ) (v : P.states) : Prop where
  hd_gcd : r.2 = r.1.val.2.gcd v.val.2
  hu_eq : r.1.val.2 = (r.1.val.2 / r.2) * r.2
  hv_eq : v.val.2 = (v.val.2 / r.2) * r.2
  hb_mem : r.1.val.2 / r.2 ∈ P.active
  ha_mem : v.val.2 / r.2 ∈ P.active
  hd_lo : P.D ≤ r.2
  hd_hi : r.2 < 2 * P.D
  hb_act : IsActiveProd P.lam P.H P.Jp (r.1.val.2 / r.2)
  ha_act : IsActiveProd P.lam P.H P.Jp (v.val.2 / r.2)
  hd_card : IsProdCard P.lam P.H P.Jp P.Jn r.2
  hb_sqf : Squarefree (r.1.val.2 / r.2)
  ha_sqf : Squarefree (v.val.2 / r.2)
  hc'_sqf : Squarefree v.val.2
  hcop_bv : Nat.Coprime (r.1.val.2 / r.2) v.val.2
  hdet : det r.1.val.1 v.val.1 =
    (r.2 : ℤ) * (((v.val.2 / r.2 : ℕ) : ℤ) - ((r.1.val.2 / r.2 : ℕ) : ℤ))
  hlines : ∀ p ∈ (r.1.val.2 / r.2).primeFactors,
    P.atPrime n p = some (line p r.1.val.1) ∧ p ∈ P.stored n

theorem rowColLive_data {n : P.Memory} {r : ↥P.states × ℕ} {v : P.states}
    (hH : 4 ≤ P.H) (hlive : P.rowColLive n r v) : P.RowColData n r v := by
  obtain ⟨hd, ha, hraw, _hcoh, _hret, hmatch⟩ := hlive
  have hd_gcd : r.2 = r.1.val.2.gcd v.val.2 := hd
  have har := P.allowed_arithmetic hH r.1.property v.property ha
  have har_rev := P.allowed_arithmetic hH v.property r.1.property (P.allowed_symm ha)
  have hsq_c' : Squarefree v.val.2 :=
    (prodcard_members hH (Finset.mem_filter.mp (P.state_props v.property).2.2.2.1).2).1
  have hsq_u : Squarefree r.1.val.2 :=
    (prodcard_members hH (Finset.mem_filter.mp (P.state_props r.1.property).2.2.2.1).2).1
  have hbd_eq : r.1.val.2 = (r.1.val.2 / r.2) * r.2 := by
    rw [hd_gcd]; exact har.2.2.2.2
  have had_eq : v.val.2 = (v.val.2 / r.2) * r.2 := by
    rw [hd_gcd]; exact har.2.2.2.1
  have hsq_b : Squarefree (r.1.val.2 / r.2) := by
    rw [hbd_eq] at hsq_u; exact (Nat.squarefree_mul_iff.mp hsq_u).2.1
  have hsq_a : Squarefree (v.val.2 / r.2) := by
    rw [had_eq] at hsq_c'; exact (Nat.squarefree_mul_iff.mp hsq_c').2.1
  have hcop_bv : Nat.Coprime (r.1.val.2 / r.2) v.val.2 := by
    have h : Nat.Coprime (r.1.val.2 / v.val.2.gcd r.1.val.2) v.val.2 := har_rev.2.2.1
    rw [Nat.gcd_comm] at h
    rwa [← hd_gcd] at h
  have hdet : det r.1.val.1 v.val.1 =
      (r.2 : ℤ) * (((v.val.2 / r.2 : ℕ) : ℤ) - ((r.1.val.2 / r.2 : ℕ) : ℤ)) := by
    have h1 : (r.1.val.2 : ℤ) = ((r.1.val.2 / r.2 : ℕ) : ℤ) * (r.2 : ℤ) := by exact_mod_cast hbd_eq
    have h2 : (v.val.2 : ℤ) = ((v.val.2 / r.2 : ℕ) : ℤ) * (r.2 : ℤ) := by exact_mod_cast had_eq
    unfold rawDet at hraw
    rw [hraw, h1, h2]; ring
  have hb_mem : r.1.val.2 / r.2 ∈ P.active := by rw [hd_gcd]; exact ha.1
  have ha_mem : v.val.2 / r.2 ∈ P.active := by rw [hd_gcd]; exact ha.2.1
  have hd_lo : P.D ≤ r.2 := by rw [hd_gcd]; exact ha.2.2.1
  have hd_hi : r.2 < 2 * P.D := by rw [hd_gcd]; exact ha.2.2.2.1
  have hb_act : IsActiveProd P.lam P.H P.Jp (r.1.val.2 / r.2) := (Finset.mem_filter.mp hb_mem).2
  have ha_act : IsActiveProd P.lam P.H P.Jp (v.val.2 / r.2) := (Finset.mem_filter.mp ha_mem).2
  have hd_card : IsProdCard P.lam P.H P.Jp P.Jn r.2 := by rw [hd_gcd]; exact har.2.1
  have hlines : ∀ p ∈ (r.1.val.2 / r.2).primeFactors,
      P.atPrime n p = some (line p r.1.val.1) ∧ p ∈ P.stored n := by
    intro p hp
    have hb_eq_inc : incoming v.val r.1.val = r.1.val.2 / r.2 := by
      simp [incoming, divisor, Nat.gcd_comm, hd_gcd]
    rw [← hb_eq_inc] at hp
    rw [factors_image hH har_rev.1] at hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    have hm := hmatch i hi
    change P.atPrime n (factors P.lam P.H P.Jp (incoming v.val r.1.val) i) =
      some (line (factors P.lam P.H P.Jp (incoming v.val r.1.val) i) r.1.val.1) at hm
    refine ⟨hm, (P.stored_iff n _).mpr ?_⟩
    rw [hm]; exact Option.some_ne_none _
  exact ⟨hd_gcd, hbd_eq, had_eq, hb_mem, ha_mem, hd_lo, hd_hi, hb_act, ha_act, hd_card,
    hsq_b, hsq_a, hsq_c', hcop_bv, hdet, hlines⟩

/-! ## Section 2: Elementary geometry, frame coordinates, and strip count -/

/-- Determinant identity `det(w, z) τ(v) + det(z, v) τ(w) + det(v, w) τ(z) = 0`, yielding (C.9). -/
theorem det_three_bound {w z v : Point} {s r : ℝ} (_hs : 0 < s)
    (hw : s * tau r w ∈ Set.Icc (1 : ℝ) 16)
    (hz : s * tau r z ∈ Set.Icc (1 : ℝ) 16)
    (hv : s * tau r v ∈ Set.Icc (1 : ℝ) 16) :
    |det w z| ≤ 16 * (|det w v| + |det z v|) := by
  have hid : (det w z : ℝ) * (s * tau r v) =
      (det w v : ℝ) * (s * tau r z) - (det z v : ℝ) * (s * tau r w) := by
    unfold det tau; push_cast; ring
  have hposv : 0 ≤ s * tau r v := by linarith [hv.1]
  have hposz : 0 ≤ s * tau r z := by linarith [hz.1]
  have hposw : 0 ≤ s * tau r w := by linarith [hw.1]
  have h1 : |(det w z : ℝ)| * (s * tau r v) ≤
      |(det w v : ℝ)| * (s * tau r z) + |(det z v : ℝ)| * (s * tau r w) := by
    calc |(det w z : ℝ)| * (s * tau r v)
        = |(det w z : ℝ) * (s * tau r v)| := by rw [abs_mul, abs_of_nonneg hposv]
      _ = |(det w v : ℝ) * (s * tau r z) - (det z v : ℝ) * (s * tau r w)| := by rw [hid]
      _ ≤ |(det w v : ℝ) * (s * tau r z)| + |(det z v : ℝ) * (s * tau r w)| := abs_sub _ _
      _ = |(det w v : ℝ)| * (s * tau r z) + |(det z v : ℝ)| * (s * tau r w) := by
          rw [abs_mul (det w v : ℝ), abs_mul (det z v : ℝ),
            abs_of_nonneg hposz, abs_of_nonneg hposw]
  have h2 : |(det w z : ℝ)| ≤ 16 * (|(det w v : ℝ)| + |(det z v : ℝ)|) := by
    nlinarith [hv.1, hz.2, hw.2, abs_nonneg (det w z : ℝ), abs_nonneg (det w v : ℝ),
      abs_nonneg (det z v : ℝ)]
  exact_mod_cast h2

theorem wbox_tau_mem {w : Point} (hw : w ∈ P.wbox) :
    P.s * tau P.r w ∈ Set.Icc (1 : ℝ) 16 :=
  P.wtau w hw

/-- Frame coordinates `(coord w y, det w y / g)` for `g ∣ det w y` are coprime when `y` is primitive. -/
theorem frame_gcd_eq_one {w y : Point} {g : ℕ} (hw : Int.gcd w.1 w.2 = 1)
    (hy : Int.gcd y.1 y.2 = 1) (hdvd : (g : ℤ) ∣ det w y) :
    Int.gcd (coord w y) (det w y / (g : ℤ)) = 1 := by
  obtain ⟨hx, hy'⟩ := COORDS_decomp w y (COORDS_det_wstar w hw)
  set j : ℤ := coord w y
  set u : ℤ := det w y / (g : ℤ)
  have hu : u * (g : ℤ) = det w y := Int.ediv_mul_cancel hdvd
  change y.1 = j * w.1 + det w y * (wstar w).1 at hx
  change y.2 = j * w.2 + det w y * (wstar w).2 at hy'
  rw [← hu] at hx hy'
  set k : ℕ := Int.gcd j u
  have hk1 : (k : ℤ) ∣ j := Int.gcd_dvd_left j u
  have hk2 : (k : ℤ) ∣ u := Int.gcd_dvd_right j u
  have hky1 : (k : ℤ) ∣ y.1 := by
    rw [hx]; exact dvd_add (dvd_mul_of_dvd_left hk1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hk2 _) _)
  have hky2 : (k : ℤ) ∣ y.2 := by
    rw [hy']; exact dvd_add (dvd_mul_of_dvd_left hk1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hk2 _) _)
  have hk_dvd : k ∣ Int.gcd y.1 y.2 := Int.dvd_gcd hky1 hky2
  rw [hy] at hk_dvd
  exact Nat.dvd_one.mp hk_dvd

theorem frame_tau_ratio {w y : Point} {g : ℕ} {s r : ℝ} (hs : 0 < s)
    (hw : Int.gcd w.1 w.2 = 1) (hws : s * tau r w ∈ Set.Icc (1 : ℝ) 16)
    (hys : s * tau r y ∈ Set.Icc (1 : ℝ) 16) (hdvd : (g : ℤ) ∣ det w y) :
    ((coord w y : ℝ) + ((det w y / (g : ℤ) : ℤ) : ℝ) * ((g : ℝ) * rrel r w)) =
      tau r y / tau r w ∧
    ((coord w y : ℝ) + ((det w y / (g : ℤ) : ℤ) : ℝ) * ((g : ℝ) * rrel r w)) ∈
      Set.Icc (1 / 16 : ℝ) 16 := by
  have hu : ((det w y / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (det w y : ℝ) := by
    exact_mod_cast Int.ediv_mul_cancel hdvd
  have hwpos : 0 < tau r w := pos_of_mul_pos_right (by linarith [hws.1]) hs.le
  have hρ : rrel r w = tau r (wstar w) / tau r w := by simp [rrel, tau, wstar]
  have heq : (coord w y : ℝ) + ((det w y / (g : ℤ) : ℤ) : ℝ) * ((g : ℝ) * rrel r w) =
      tau r y / tau r w := by
    rw [← mul_assoc, hu, hρ, tau_decomp (w := w) (z := y) hw]
    field_simp
  refine ⟨heq, ?_⟩
  have hrat := tau_ratio hw hs hws.1 hws.2 hys.1 hys.2
  rwa [← mul_assoc, hu]

theorem frame_det {w y y' : Point} {g : ℕ} (hw : Int.gcd w.1 w.2 = 1)
    (hy : (g : ℤ) ∣ det w y) (hy' : (g : ℤ) ∣ det w y') :
    det y y' = (g : ℤ) * (coord w y * (det w y' / (g : ℤ)) - (det w y / (g : ℤ)) * coord w y') := by
  have h1 := det_in_basis hw y y'
  have hu := Int.ediv_mul_cancel hy
  have hu' := Int.ediv_mul_cancel hy'
  linear_combination h1 - coord w y * hu' + coord w y' * hu

/-- Explicit primitive normal vector `(γ_x, γ_y)` cutting out a projective line `l : Option (ZMod p)`. -/
def lineVec (p : ℕ) (l : Option (ZMod p)) : ℤ × ℤ :=
  match l with
  | none => (1, 0)
  | some m => ((m.val : ℤ), -1)

theorem lineVec_dvd {p : ℕ} [Fact p.Prime] {z : Point} {l : Option (ZMod p)}
    (hl : line p z = l) :
    (p : ℤ) ∣ (lineVec p l).1 * z.1 + (lineVec p l).2 * z.2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  cases l with
  | none =>
    simp only [lineVec, one_mul, zero_mul, add_zero]
    unfold line at hl
    by_cases h1 : (z.1 : ZMod p) = 0
    · exact h1
    · simp [h1] at hl
  | some m =>
    simp only [lineVec, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_neg,
      ZMod.natCast_zmod_val, neg_one_mul]
    unfold line at hl
    by_cases h1 : (z.1 : ZMod p) = 0
    · simp [h1] at hl
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hl
      rw [← hl, mul_assoc, inv_mul_cancel₀ h1, mul_one, add_neg_cancel]

def frameGamma1 (w : Point) (p : ℕ) (l : Option (ZMod p)) : ℤ :=
  (lineVec p l).1 * w.1 + (lineVec p l).2 * w.2

def frameGamma2 (w : Point) (g p : ℕ) (l : Option (ZMod p)) : ℤ :=
  (g : ℤ) * ((lineVec p l).1 * (wstar w).1 + (lineVec p l).2 * (wstar w).2)

theorem frameGamma_dvd {w z : Point} {g p : ℕ} [Fact p.Prime] {l : Option (ZMod p)}
    (hw : Int.gcd w.1 w.2 = 1) (hdvd : (g : ℤ) ∣ det w z) (hl : line p z = l) :
    (p : ℤ) ∣ frameGamma1 w p l * coord w z + frameGamma2 w g p l * (det w z / (g : ℤ)) := by
  obtain ⟨hx, hy⟩ := COORDS_decomp w z (COORDS_det_wstar w hw)
  have hu : (det w z / (g : ℤ)) * (g : ℤ) = det w z := Int.ediv_mul_cancel hdvd
  have heq : frameGamma1 w p l * coord w z + frameGamma2 w g p l * (det w z / (g : ℤ)) =
      (lineVec p l).1 * z.1 + (lineVec p l).2 * z.2 := by
    unfold frameGamma1 frameGamma2 coord det at *
    linear_combination -(lineVec p l).1 * hx - (lineVec p l).2 * hy +
      ((lineVec p l).1 * (wstar w).1 + (lineVec p l).2 * (wstar w).2) * hu
  rw [heq]
  exact lineVec_dvd hl

theorem frameGamma_not_both_dvd {w : Point} {g p : ℕ} (hp : p.Prime)
    (hw : Int.gcd w.1 w.2 = 1) (hpg : ¬ p ∣ g) (l : Option (ZMod p)) :
    ¬ ((p : ℤ) ∣ frameGamma1 w p l ∧ (p : ℤ) ∣ frameGamma2 w g p l) := by
  rintro ⟨h1, h2⟩
  have hpgZ : ¬ ((p : ℤ) ∣ (g : ℤ)) := fun h => hpg (Int.ofNat_dvd.mp h)
  have h2' : (p : ℤ) ∣ (lineVec p l).1 * (wstar w).1 + (lineVec p l).2 * (wstar w).2 :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2).resolve_left hpgZ
  have hdet := COORDS_det_wstar w hw
  have hv1 : (p : ℤ) ∣ (lineVec p l).1 := by
    have heq : (lineVec p l).1 = (wstar w).2 * frameGamma1 w p l -
        w.2 * ((lineVec p l).1 * (wstar w).1 + (lineVec p l).2 * (wstar w).2) := by
      unfold frameGamma1; linear_combination -(lineVec p l).1 * hdet
    rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2' _)
  have hv2 : (p : ℤ) ∣ (lineVec p l).2 := by
    have heq : (lineVec p l).2 = -(wstar w).1 * frameGamma1 w p l +
        w.1 * ((lineVec p l).1 * (wstar w).1 + (lineVec p l).2 * (wstar w).2) := by
      unfold frameGamma1; linear_combination -(lineVec p l).2 * hdet
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2' _)
  cases l with
  | none =>
    simp only [lineVec] at hv1
    exact hp.not_dvd_one (Int.ofNat_dvd.mp hv1)
  | some _ =>
    simp only [lineVec] at hv2
    exact hp.not_dvd_one (Int.ofNat_dvd.mp (dvd_neg.mp hv2))

/-- Lemma C.3 applied to positions `z ∈ S` with prescribed lines at all primes of `b'`,
in the frame `(w, g * wstar w)` with `gcd(b', g) = 1`. -/
theorem strip_count_positions {w : Point} {g b' : ℕ} {U₁ : ℝ}
    (n : P.Memory) (hs : 0 < P.s) (hw : Int.gcd w.1 w.2 = 1)
    (hws : P.s * tau P.r w ∈ Set.Icc (1 : ℝ) 16)
    (hb'_sqf : Squarefree b') (hb'_pos : 1 ≤ b') (hcop : Nat.Coprime b' g) (hU₁ : 0 < U₁)
    (S : Finset Point)
    (hS : ∀ z ∈ S, Int.gcd z.1 z.2 = 1 ∧ P.s * tau P.r z ∈ Set.Icc (1 : ℝ) 16 ∧
      (g : ℤ) ∣ det w z ∧ |((det w z / (g : ℤ) : ℤ) : ℝ)| ≤ U₁ ∧
      ∀ p ∈ b'.primeFactors, P.atPrime n p = some (line p z)) :
    (S.card : ℝ) ≤ 2 + 512 * U₁ / (b' : ℝ) := by
  let γ₁ : ℕ → ℤ := fun p =>
    match P.atPrime n p with
    | some l => frameGamma1 w p l
    | none => 1
  let γ₂ : ℕ → ℤ := fun p =>
    match P.atPrime n p with
    | some l => frameGamma2 w g p l
    | none => 0
  have hγ : ∀ p ∈ b'.primeFactors, ¬ ((p : ℤ) ∣ γ₁ p ∧ (p : ℤ) ∣ γ₂ p) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpg : ¬ p ∣ g := fun hd =>
      hpr.not_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hd)
    dsimp only [γ₁, γ₂]
    cases hl : P.atPrime n p with
    | none =>
      rintro ⟨h1, _⟩
      exact hpr.not_dvd_one (Int.ofNat_dvd.mp h1)
    | some l =>
      exact frameGamma_not_both_dvd hpr hw hpg l
  obtain ⟨b₁, b₂, hdet, hspan⟩ := sublattice_of_prime_lines b' hb'_sqf hb'_pos γ₁ γ₂ hγ
  let coordMap : Point → ℤ × ℤ := fun z => (coord w z, det w z / (g : ℤ))
  have hinj : Set.InjOn coordMap (S : Set Point) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : coord w z₁ = coord w z₂ := congrArg Prod.fst heq
    have h2 : det w z₁ / (g : ℤ) = det w z₂ / (g : ℤ) := congrArg Prod.snd heq
    have hdet_eq : det w z₁ = det w z₂ := by
      rw [← Int.ediv_mul_cancel (hS z₁ hz₁).2.2.1, ← Int.ediv_mul_cancel (hS z₂ hz₂).2.2.1, h2]
    exact coord_injective hw h1 hdet_eq
  rw [← Finset.card_image_of_injOn hinj]
  apply primitive_sublattice_strip_card b' hb'_pos ((g : ℝ) * rrel P.r w) U₁ hU₁
    (primeLinesSubgroup b' γ₁ γ₂) ⟨b₁, b₂, hdet, hspan⟩ (S.image coordMap)
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hzp, hzs, hgdvd, hu_le, hlines⟩ := hS z hz
  refine ⟨?_, frame_gcd_eq_one hw hzp hgdvd, hu_le, ?_⟩
  · intro p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    have hl := hlines p hp
    dsimp only [γ₁, γ₂, coordMap]
    rw [hl]
    exact frameGamma_dvd hw hgdvd rfl
  · have hrat := (frame_tau_ratio hs hw hws hzs hgdvd).2
    rw [abs_le]
    exact ⟨by linarith [hrat.1], hrat.2⟩

/-! ## Section 3: Column count (C.7) and same-top-prime count (C.10) -/

/-- (C.7): For a fixed row `r`, at most `132 * Y` columns `v` satisfy `U_n(r, v) = 1`. -/
theorem row_col_card_le (n : P.Memory) (r : ↥P.states × ℕ) (hH : 4 ≤ P.H)
    (hY : 1 ≤ P.Y) (hs : 0 < P.s) :
    ((Finset.univ.filter fun v : P.states => P.rowColLive n r v).card : ℝ) ≤ 132 * (P.Y : ℝ) := by
  let C := Finset.univ.filter fun v : P.states => P.rowColLive n r v
  let vals := (Finset.Icc P.Y (4 * P.Y)).image (fun a => a * r.2)
  have hmaps : ∀ v ∈ C, v.val.2 ∈ vals := by
    intro v hv
    have hf := P.rowColLive_data hH (Finset.mem_filter.mp hv).2
    exact Finset.mem_image.mpr ⟨v.val.2 / r.2, (Finset.mem_filter.mp hf.ha_mem).1, hf.hv_eq.symm⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
  have hcard : C.card ≤ vals.card * 33 := by
    rw [← hfib]
    calc ∑ c ∈ vals, (C.filter fun v : P.states => v.val.2 = c).card
        ≤ ∑ _c ∈ vals, 33 := by
          refine Finset.sum_le_sum fun c _ => ?_
          let S : Finset Vertex := (C.filter fun v : P.states => v.val.2 = c).image Subtype.val
          have hS_eq : S.card = (C.filter fun v : P.states => v.val.2 = c).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
          rw [← hS_eq]
          refine P.raw_fixed_product (c := c) r.1.property hs S fun w hw => ?_
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨hvC, hvc⟩ := Finset.mem_filter.mp hv
          exact ⟨v.property, hvc, (Finset.mem_filter.mp hvC).2.2.2.1⟩
      _ = vals.card * 33 := by simp
  have hvals : vals.card ≤ 3 * P.Y + 1 := by
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc]; omega
  have htot : C.card ≤ (3 * P.Y + 1) * 33 := hcard.trans (Nat.mul_le_mul_right 33 hvals)
  have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast hY
  have htotR : (C.card : ℝ) ≤ ((3 * (P.Y : ℝ) + 1) * 33) := by exact_mod_cast htot
  linarith

/-- For a state `v ∈ P.states` with `40 ≤ P.firstScale`, `T = 1` is never exceptional for `I = P.Jp`. -/
theorem not_exceptional_full {v : Vertex} (hv : v ∈ P.states) {hJp : P.Jp.Nonempty}
    (h40 : 40 ≤ P.firstScale) (hH : 4 ≤ P.H) :
    ¬ P.exceptional v.2 (rrel P.r v.1) P.Jp (P.Jp.max' hJp) 1 := by
  intro hex
  have hg2 := (P.state_props hv).2.2.2.2.2 P.Jp (Finset.mem_powerset.mpr Finset.Subset.rfl) hJp
  rw [Finset.sdiff_self] at hg2
  have h1mem : 1 ∈ (P.productsOn ∅).filter
      (P.exceptional v.2 (rrel P.r v.1) P.Jp (P.Jp.max' hJp)) := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩, hex⟩
    exact ⟨fun _ => 1, fun _ hi => (Finset.notMem_empty _ hi).elim, by simp⟩
  have hterm : (1 : ℝ) / (((1 : ℕ) : ℝ) * VV P.lam P.H ∅) ≤
      ∑ T ∈ (P.productsOn ∅).filter (P.exceptional v.2 (rrel P.r v.1) P.Jp (P.Jp.max' hJp)),
        (1 : ℝ) / ((T : ℝ) * VV P.lam P.H ∅) :=
    Finset.single_le_sum (f := fun T : ℕ => (1 : ℝ) / ((T : ℝ) * VV P.lam P.H ∅))
      (fun _ _ => by simp [VV]) h1mem
  have h1eq : (1 : ℝ) / (((1 : ℕ) : ℝ) * VV P.lam P.H ∅) = 1 := by simp [VV]
  rw [h1eq] at hterm
  have hlog : 40 ≤ P.logScale (P.Jp.max' hJp) :=
    h40.trans (P.firstScale_le (P.Jp.max'_mem hJp))
  have hexp : Real.exp (-(P.logScale (P.Jp.max' hJp)) / 4) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  linarith

/-- (C.10): Pairs `(v, r') ∈ gramPairs n r` whose departing prime in `i_max` equals that of `r`
contribute at most `132 * Y` to `G_n(r)`. -/
theorem gram_same_top_prime_le (n : P.Memory) (r : ↥P.states × ℕ)
    (hH : 4 ≤ P.H) (hYH : 4 * P.Y ≤ P.H) (hY : 1 ≤ P.Y) (hs : 0 < P.s)
    (h40 : 40 ≤ P.firstScale) (hJp : P.Jp.Nonempty) :
    let i_max := P.Jp.max' hJp
    let p := factors P.lam P.H P.Jp (r.1.val.2 / r.2) i_max
    (((P.gramPairs n r).filter fun cr' =>
        factors P.lam P.H P.Jp (cr'.2.1.val.2 / cr'.2.2) i_max = p).card : ℝ) ≤
      132 * (P.Y : ℝ) := by
  intro i_max p
  set G := (P.gramPairs n r).filter fun cr' =>
    factors P.lam P.H P.Jp (cr'.2.1.val.2 / cr'.2.2) i_max = p
  set C := Finset.univ.filter fun v : P.states => P.rowColLive n r v
  have hmaps : ∀ cr' ∈ G, cr'.1 ∈ C := fun cr' h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.mem_gramPairs.mp (Finset.mem_filter.mp h).1).2.1⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib
  have hle_C : G.card ≤ C.card := by
    rw [← hfib, Finset.card_eq_sum_ones C]
    refine Finset.sum_le_sum fun v _ => ?_
    set F := G.filter fun cr' => cr'.1 = v
    by_cases hFe : F.Nonempty
    · obtain ⟨cr₀, hcr₀⟩ := hFe
      have hcr₀G := (Finset.mem_filter.mp hcr₀).1
      have hlive0 := (P.mem_gramPairs.mp (Finset.mem_filter.mp hcr₀G).1).2.2
      have hp0 : factors P.lam P.H P.Jp (cr₀.2.1.val.2 / cr₀.2.2) i_max = p :=
        (Finset.mem_filter.mp hcr₀G).2
      have hf0 := P.rowColLive_data hH hlive0
      have hpin : inIntP P.lam P.H i_max p := by
        rw [← hp0]; exact (factors_spec hf0.hb_act).1 i_max (P.Jp.max'_mem hJp)
      let : Fact p.Prime := ⟨hpin.1⟩
      have hp16 : 16 ≤ p := by
        have h40' : 40 ≤ P.logScale i_max := h40.trans (P.firstScale_le (P.Jp.max'_mem hJp))
        have he16 : (16 : ℝ) ≤ Real.exp (P.logScale i_max) := by
          linarith [Real.add_one_le_exp (P.logScale i_max)]
        exact_mod_cast (he16.trans hpin.2.2.1.le)
      let S : Finset Vertex := F.image fun cr' => cr'.2.1.val
      have hinj : Set.InjOn (fun cr' : ↥P.states × (↥P.states × ℕ) => cr'.2.1.val) (F : Set _) := by
        intro a ha b hb heq
        have haF := Finset.mem_filter.mp ha
        have hbF := Finset.mem_filter.mp hb
        have ha_live := (P.mem_gramPairs.mp (Finset.mem_filter.mp haF.1).1).2.2
        have hb_live := (P.mem_gramPairs.mp (Finset.mem_filter.mp hbF.1).1).2.2
        have h1 : a.1 = b.1 := haF.2.trans hbF.2.symm
        have h21 : a.2.1 = b.2.1 := Subtype.ext heq
        have h22 : a.2.2 = b.2.2 := by rw [ha_live.1, hb_live.1, h1, h21]
        exact Prod.ext h1 (Prod.ext h21 h22)
      rw [← Finset.card_image_of_injOn hinj]
      refine P.good_return_fiber (z := n) hH hYH v.property hs (P.Jp.max'_mem hJp) Finset.Subset.rfl hp16
        (P.not_exceptional_full v.property h40 hH) S fun u hu => ?_
      obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hcr'G, hcr'v⟩ := Finset.mem_filter.mp hcr'
      obtain ⟨_, _, hlive'⟩ := P.mem_gramPairs.mp (Finset.mem_filter.mp hcr'G).1
      have hp' : factors P.lam P.H P.Jp (cr'.2.1.val.2 / cr'.2.2) i_max = p :=
        (Finset.mem_filter.mp hcr'G).2
      rw [hcr'v] at hlive'
      have hb_eq : incoming v.val cr'.2.1.val = cr'.2.1.val.2 / cr'.2.2 := by
        simp [incoming, divisor, Nat.gcd_comm, hlive'.1]
      have hinc_eq : P.incomingFactor v.val cr'.2.1.val i_max = p := by
        unfold incomingFactor; rwa [hb_eq]
      have hraw_rev : rawDet v.val cr'.2.1.val := by
        have := hlive'.2.2.1; unfold rawDet det at this ⊢; linarith
      have hmatch := hlive'.2.2.2.2.2 i_max (P.Jp.max'_mem hJp)
      unfold matchesLine at hmatch
      rw [hinc_eq] at hmatch
      exact ⟨cr'.2.1.property, P.allowed_symm hlive'.2.1, hraw_rev, hinc_eq, by simp [partProd], hmatch⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]; simp
  exact (by exact_mod_cast hle_C : (G.card : ℝ) ≤ (C.card : ℝ)).trans
    (P.row_col_card_le n r hH hY hs)

/-! ## Section 4: Same shared part `d' = d` (Equation (C.14)) -/

/-- Linear Diophantine line inside a lattice box `[-A', A'] × [-B', B']` has at most `2 * max A' B' + 1` points. -/
theorem linear_eq_box_card {A' B' : ℕ} {m₁ m₂ c : ℤ} (hm : (m₁, m₂) ≠ (0, 0))
    (S : Finset Point)
    (hS : ∀ p ∈ S, |p.1| ≤ (A' : ℤ) ∧ |p.2| ≤ (B' : ℤ) ∧ m₁ * p.2 - m₂ * p.1 = c) :
    S.card ≤ 2 * max A' B' + 1 := by
  by_cases h1 : m₁ ≠ 0
  · have hinj : Set.InjOn Prod.fst (S : Set Point) := by
      intro x hx y hy hxy
      have e1 := (hS x hx).2.2; have e2 := (hS y hy).2.2
      have hmul : m₁ * (x.2 - y.2) = 0 := by linear_combination e1 - e2 + m₂ * hxy
      exact Prod.ext hxy (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1))
    have hmaps : Set.MapsTo Prod.fst (S : Set Point) (Finset.Icc (-(A' : ℤ)) (A' : ℤ) : Set ℤ) :=
      fun x hx => Finset.mem_Icc.mpr (abs_le.mp (hS x hx).1)
    have hcard := Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    rw [Int.card_Icc] at hcard
    have hA : ((A' : ℤ) + 1 - -(A' : ℤ)).toNat = 2 * A' + 1 := by omega
    rw [hA] at hcard; have := le_max_left A' B'; omega
  · push Not at h1
    have h2 : m₂ ≠ 0 := fun h => hm (Prod.ext h1 h)
    have hinj : Set.InjOn Prod.snd (S : Set Point) := by
      intro x hx y hy hxy
      have e1 := (hS x hx).2.2; have e2 := (hS y hy).2.2
      have hmul : m₂ * (x.1 - y.1) = 0 := by linear_combination e2 - e1 + m₁ * hxy
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2)) hxy
    have hmaps : Set.MapsTo Prod.snd (S : Set Point) (Finset.Icc (-(B' : ℤ)) (B' : ℤ) : Set ℤ) :=
      fun x hx => Finset.mem_Icc.mpr (abs_le.mp (hS x hx).2.1)
    have hcard := Finset.card_le_card_of_injOn Prod.snd hmaps hinj
    rw [Int.card_Icc] at hcard
    have hB : ((B' : ℤ) + 1 - -(B' : ℤ)).toNat = 2 * B' + 1 := by omega
    rw [hB] at hcard; have := le_max_right A' B'; omega

/-- Helper: column point `v.val.1` lies in `Wgood ... d ... w` whenever `rowColLive n r v`. -/
theorem rowColLive_col_wgood {n : P.Memory} {r : ↥P.states × ℕ} {v : P.states}
    (hH : 4 ≤ P.H) (hlr : P.rowColLive n r v) :
    v.val.1 ∈ wgS P.wbox P.Y r.2 P.r r.1.val.1 := by
  have hfr := P.rowColLive_data hH hlr
  have ha_div := (P.admissible_divisor v.property (P.allowed_symm hlr.2.1)).1
  have ha_pos : 0 < v.val.2 / r.2 := Nat.pos_of_ne_zero fun h => by
    have := hfr.hv_eq; rw [h, zero_mul] at this; exact (P.state_props v.property).2.1 this
  have hd_eq : v.val.2 / (v.val.2 / r.2) = r.2 := by
    conv_lhs => lhs; rw [hfr.hv_eq]
    exact Nat.mul_div_cancel_left r.2 ha_pos
  have hd_div' : v.val.2 / r.2 ∈ P.divisors v.val.2 := by
    rwa [Nat.gcd_comm, ← hfr.hd_gcd] at ha_div
  have hdet_vw : (r.2 : ℤ) ∣ det v.val.1 r.1.val.1 := by
    rw [show det v.val.1 r.1.val.1 = -det r.1.val.1 v.val.1 by unfold det; ring, hfr.hdet]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hg := P.state_good_block v.property hd_div' (v := r.1.val.1) (by rw [hd_eq]; exact hdet_vw)
  rwa [hd_eq] at hg

/-- Helper: row point `r.1.val.1` lies in `Wgood ... d ... w` whenever `rowColLive n r v`. -/
theorem rowColLive_row_wgood {n : P.Memory} {r : ↥P.states × ℕ} {v : P.states}
    (hH : 4 ≤ P.H) (hlr : P.rowColLive n r v) :
    r.1.val.1 ∈ wgS P.wbox P.Y r.2 P.r r.1.val.1 := by
  have hfr := P.rowColLive_data hH hlr
  have hb_div : r.1.val.2 / r.2 ∈ P.divisors r.1.val.2 := by
    have h1 := (P.admissible_divisor r.1.property hlr.2.1).1
    rwa [← hfr.hd_gcd] at h1
  have hb_pos : 0 < r.1.val.2 / r.2 := Nat.pos_of_ne_zero fun h => by
    have := hfr.hu_eq; rw [h, zero_mul] at this; exact (P.state_props r.1.property).2.1 this
  have hdiv_eq : r.1.val.2 / (r.1.val.2 / r.2) = r.2 := by
    conv_lhs => lhs; rw [hfr.hu_eq]
    exact Nat.mul_div_cancel_left r.2 hb_pos
  have hgb := P.state_good_block r.1.property hb_div (v := r.1.val.1) (by simp [det, mul_comm])
  rwa [hdiv_eq] at hgb

set_option maxHeartbeats 800000 in
/-- (C.14): For fixed `b' ≠ b`, pairs `(v, r') ∈ gramPairs n r` with `r'.2 = r.2` and departing
product `b'` number at most `2 * 10^17 * Y^(4/5)`. -/
theorem gram_same_shared_part_le (n : P.Memory) (r : ↥P.states × ℕ) (b' : ℕ)
    (hH : 4 ≤ P.H) (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hb'_ne : b' ≠ r.1.val.2 / r.2) :
    (((P.gramPairs n r).filter fun cr' =>
        cr'.2.2 = r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b').card : ℝ) ≤
      2 * 10 ^ 17 * (P.Y : ℝ) ^ ((4 : ℝ) / 5) := by
  set G := (P.gramPairs n r).filter fun cr' => cr'.2.2 = r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b'
  by_cases hGe : G.Nonempty
  · obtain ⟨cr₀, hcr₀⟩ := hGe
    obtain ⟨hcr₀_mem, hd'0, hb'0⟩ := Finset.mem_filter.mp hcr₀
    obtain ⟨_, hlive0, hlive0'⟩ := P.mem_gramPairs.mp hcr₀_mem
    have hf0 := P.rowColLive_data hH hlive0
    have hf0' := P.rowColLive_data hH hlive0'
    set w : Point := r.1.val.1
    set d : ℕ := r.2
    set b : ℕ := r.1.val.2 / d
    have hs : 0 < P.s := by linarith [sc.sRange.1]
    have hY1 : (1 : ℝ) ≤ (P.Y : ℝ) := by exact_mod_cast sc.yOne
    have hw_prim : Int.gcd w.1 w.2 = 1 := (P.state_props r.1.property).1
    have hws := P.wbox_tau_mem (P.state_props r.1.property).2.2.1
    have hd_pos : 0 < d := lt_of_lt_of_le sc.dOne hf0.hd_lo
    have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hb'_sqf : Squarefree b' := hb'0 ▸ hf0'.hb_sqf
    have hb'_geY : P.Y ≤ b' := hb'0 ▸ (Finset.mem_Icc.mp (Finset.mem_filter.mp hf0'.hb_mem).1).1
    have hb'_pos : 1 ≤ b' := sc.yOne.trans hb'_geY
    have hcop_b'd : Nat.Coprime b' d := by
      have h1 := hf0'.hcop_bv
      rw [hf0'.hv_eq] at h1
      have h2 := (Nat.coprime_mul_iff_right.mp h1).2
      rwa [hb'0, hd'0] at h2
    -- Step 1: Bound Zset via strip_count_positions
    let Zset : Finset Point := G.image fun cr' => cr'.2.1.val.1
    have hZ_card : (Zset.card : ℝ) ≤ 49154 := by
      have hstrip := P.strip_count_positions (w := w) (g := d) (b' := b') (U₁ := 96 * (P.Y : ℝ))
        n hs hw_prim hws hb'_sqf hb'_pos hcop_b'd (by positivity) Zset ?_
      · have hle : (P.Y : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'_geY
        have hdiv : 512 * (96 * (P.Y : ℝ)) / (b' : ℝ) ≤ 49152 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith
      · intro z hz
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hcr'_m, hd'_eq, hb'_eq⟩ := Finset.mem_filter.mp hcr'
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'_m
        have hfr := P.rowColLive_data hH hlr
        have hfr' := P.rowColLive_data hH hlr'
        have hz_prim := (P.state_props cr'.2.1.property).1
        have hzs := P.wbox_tau_mem (P.state_props cr'.2.1.property).2.2.1
        have hv_prim := (P.state_props cr'.1.property).1
        have hvs := P.wbox_tau_mem (P.state_props cr'.1.property).2.2.1
        have hd_wv : (d : ℤ) ∣ det w cr'.1.val.1 := by rw [hfr.hdet]; exact dvd_mul_right _ _
        have hd_zv : (d : ℤ) ∣ det cr'.2.1.val.1 cr'.1.val.1 := by
          rw [hfr'.hdet, hd'_eq]; exact dvd_mul_right _ _
        have hd_wz : (d : ℤ) ∣ det w cr'.2.1.val.1 := dvd_det_of_primitive hv_prim hd_wv hd_zv
        have hab_bd : |((cr'.1.val.2 / d : ℕ) : ℤ) - (b : ℤ)| ≤ 3 * (P.Y : ℤ) := by
          have haI : P.Y ≤ cr'.1.val.2 / d ∧ cr'.1.val.2 / d ≤ 4 * P.Y :=
            Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.ha_mem).1
          have hbI : P.Y ≤ b ∧ b ≤ 4 * P.Y :=
            Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.hb_mem).1
          rw [abs_le]; constructor <;> omega
        have hab'_bd : |((cr'.1.val.2 / cr'.2.2 : ℕ) : ℤ) - ((cr'.2.1.val.2 / cr'.2.2 : ℕ) : ℤ)| ≤
            3 * (P.Y : ℤ) := by
          have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr'.ha_mem).1
          have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr'.hb_mem).1
          rw [abs_le]; constructor <;> omega
        have hdet_wv_le : |det w cr'.1.val.1| ≤ (d : ℤ) * (3 * (P.Y : ℤ)) := by
          rw [hfr.hdet, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_left hab_bd (Int.natCast_nonneg d)
        have hdet_zv_le : |det cr'.2.1.val.1 cr'.1.val.1| ≤ (d : ℤ) * (3 * (P.Y : ℤ)) := by
          rw [hfr'.hdet, hd'_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          rw [hd'_eq] at hab'_bd
          exact mul_le_mul_of_nonneg_left hab'_bd (Int.natCast_nonneg d)
        have hdet_wz_le : |det w cr'.2.1.val.1| ≤ (d : ℤ) * (96 * (P.Y : ℤ)) := by
          have h3 := det_three_bound hs hws hzs hvs; linarith
        have hu_le : |((det w cr'.2.1.val.1 / (d : ℤ) : ℤ) : ℝ)| ≤ 96 * (P.Y : ℝ) := by
          have hu_int : |det w cr'.2.1.val.1 / (d : ℤ)| ≤ 96 * (P.Y : ℤ) := by
            have hmul : |det w cr'.2.1.val.1 / (d : ℤ)| * (d : ℤ) ≤ (96 * (P.Y : ℤ)) * (d : ℤ) := by
              calc |det w cr'.2.1.val.1 / (d : ℤ)| * (d : ℤ)
                  = |det w cr'.2.1.val.1 / (d : ℤ)| * |(d : ℤ)| := by
                    rw [abs_of_nonneg (Int.natCast_nonneg d)]
                _ = |det w cr'.2.1.val.1 / (d : ℤ) * (d : ℤ)| := (abs_mul _ _).symm
                _ = |det w cr'.2.1.val.1| := by rw [Int.ediv_mul_cancel hd_wz]
                _ ≤ (96 * (P.Y : ℤ)) * (d : ℤ) := by linarith
            exact le_of_mul_le_mul_right hmul (by exact_mod_cast hd_pos)
          exact_mod_cast hu_int
        exact ⟨hz_prim, hzs, hd_wz, hu_le, fun p hp => (hfr'.hlines p (hb'_eq.symm ▸ hp)).1⟩
    -- Step 2: Lattice box at w
    have hw_good := P.rowColLive_row_wgood hH hlive0
    set Ucol : Finset Point := G.image (fun cr' => cr'.1.val.1) with hUcol_def
    have hUcol : ∀ x ∈ Ucol, x ∈ P.wbox ∧ (d : ℤ) ∣ det w x ∧ |det w x / (d : ℤ)| ≤ 17280 * (P.Y : ℤ) := by
      intro x hx
      obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hcr'm, -, -⟩ := Finset.mem_filter.mp hcr'
      obtain ⟨-, hlr, -⟩ := P.mem_gramPairs.mp hcr'm
      have hfr := P.rowColLive_data hH hlr
      have hd_wv : (d : ℤ) ∣ det w cr'.1.val.1 := by rw [hfr.hdet]; exact dvd_mul_right _ _
      have hdiv : det w cr'.1.val.1 / (d : ℤ) = ((cr'.1.val.2 / d : ℕ) : ℤ) - (b : ℤ) := by
        rw [hfr.hdet, Int.mul_ediv_cancel_left _ hd_ne]
      have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.ha_mem).1
      have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.hb_mem).1
      refine ⟨(P.state_props cr'.1.property).2.2.1, hd_wv, ?_⟩
      rw [hdiv, abs_le]; dsimp only [d, b]; constructor <;> omega
    have hWok : PosOK P.wbox P.s P.r := fun z hz => ⟨P.wprim z hz, P.wtau z hz⟩
    obtain ⟨hdio, hinj_kap, hreg_kap⟩ :=
      wbox_kap_coords hWok sc.yOne sc.dOne hf0.hd_lo sc.sRange hw_good Ucol hUcol
    obtain ⟨am, bm, cm, em, hmat, A', B', hA', hB', _hAB', hrect⟩ :=
      lattice_box P.Y sc.yOne ((d : ℝ) * rrel P.r w) hdio
    let f₀ : Point → Point := fun p => (am * p.1 + bm * p.2, cm * p.1 + em * p.2)
    have hf₀_inj : Function.Injective f₀ := LATOP_unimod_injective hmat
    have hf₀_det : ∀ x y : Point, det (f₀ x) (f₀ y) = det x y := by
      intro x y; unfold f₀ det; dsimp only
      linear_combination (x.1 * y.2 - x.2 * y.1) * hmat
    have hfib_le : ∀ z ∈ Zset, (G.filter fun cr' => cr'.2.1.val.1 = z).card ≤ 2 * max A' B' + 1 := by
      intro z _
      set F := G.filter fun cr' => cr'.2.1.val.1 = z
      by_cases hFe : F.Nonempty
      · obtain ⟨cr₁, hcr₁⟩ := hFe
        obtain ⟨hcr₁G, hcr₁z⟩ := Finset.mem_filter.mp hcr₁
        obtain ⟨hcr₁m, hd₁, hb₁⟩ := Finset.mem_filter.mp hcr₁G
        obtain ⟨_, hlr₁, hlr₁'⟩ := P.mem_gramPairs.mp hcr₁m
        have hfr₁ := P.rowColLive_data hH hlr₁
        have hfr₁' := P.rowColLive_data hH hlr₁'
        have hd_wz : (d : ℤ) ∣ det w z := by
          rw [← hcr₁z]
          have hdwv : (d : ℤ) ∣ det w cr₁.1.val.1 := by rw [hfr₁.hdet]; exact dvd_mul_right _ _
          have hdzv : (d : ℤ) ∣ det cr₁.2.1.val.1 cr₁.1.val.1 := by
            rw [hfr₁'.hdet, hd₁]; exact dvd_mul_right _ _
          exact dvd_det_of_primitive (P.state_props cr₁.1.property).1 hdwv hdzv
        have hne_wz : w ≠ z := by
          intro heq
          have e1 : det w cr₁.1.val.1 = (d : ℤ) * (((cr₁.1.val.2 / d : ℕ) : ℤ) - (b : ℤ)) := hfr₁.hdet
          have e2 := hfr₁'.hdet
          rw [hcr₁z, ← heq, hb₁, hd₁] at e2
          have : (b : ℤ) = (b' : ℤ) := by
            have := mul_left_cancel₀ hd_ne (e1.symm.trans e2); linarith
          exact hb'_ne (by exact_mod_cast this.symm)
        let boxMap : ↥P.states × (↥P.states × ℕ) → Point := fun cr' => f₀ (kap w d cr'.1.val.1)
        have hbox_inj : Set.InjOn boxMap (F : Set _) := by
          intro x hx y hy hxy
          have hkap_eq : kap w d x.1.val.1 = kap w d y.1.val.1 := hf₀_inj hxy
          have hxF := Finset.mem_filter.mp hx; have hyF := Finset.mem_filter.mp hy
          obtain ⟨hxG, hxd, hxb⟩ := Finset.mem_filter.mp hxF.1
          obtain ⟨hyG, hyd, hyb⟩ := Finset.mem_filter.mp hyF.1
          obtain ⟨_, hxl, hxl'⟩ := P.mem_gramPairs.mp hxG
          obtain ⟨_, hyl, hyl'⟩ := P.mem_gramPairs.mp hyG
          have hv1 : x.1.val.1 = y.1.val.1 :=
            hinj_kap (Finset.mem_image_of_mem _ hxF.1) (Finset.mem_image_of_mem _ hyF.1) hkap_eq
          have hv2 : x.1.val.2 = y.1.val.2 := by
            have e1 := hxl.2.2.1; have e2 := hyl.2.2.1
            unfold rawDet at e1 e2; rw [hv1] at e1
            exact_mod_cast (show (x.1.val.2 : ℤ) = (y.1.val.2 : ℤ) by linarith)
          have hu2 : x.2.1.val.2 = y.2.1.val.2 := by
            rw [(P.rowColLive_data hH hxl').hu_eq, (P.rowColLive_data hH hyl').hu_eq,
              hxb, hyb, hxd, hyd]
          exact Prod.ext (Subtype.ext (Prod.ext hv1 hv2))
            (Prod.ext (Subtype.ext (Prod.ext (hxF.2.trans hyF.2.symm) hu2)) (hxd.trans hyd.symm))
        set m : Point := ((f₀ (kap w d w)).1 - (f₀ (kap w d z)).1,
                          (f₀ (kap w d w)).2 - (f₀ (kap w d z)).2)
        have hm_ne : m ≠ (0, 0) := by
          intro hm0
          have hfeq : f₀ (kap w d w) = f₀ (kap w d z) := by
            have h1 : (f₀ (kap w d w)).1 - (f₀ (kap w d z)).1 = 0 := congrArg Prod.fst hm0
            have h2 : (f₀ (kap w d w)).2 - (f₀ (kap w d z)).2 = 0 := congrArg Prod.snd hm0
            exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
          have hkeq := hf₀_inj hfeq
          have hdwz0 : det w z = 0 := by
            have hk1 : (kap w d w).1 = (kap w d z).1 := congrArg Prod.fst hkeq
            have h0 : (kap w d w).1 = 0 := by simp [kap, mul_comm]
            rw [h0] at hk1
            have hz0 : det w z / (d : ℤ) = 0 := hk1.symm
            rw [← Int.ediv_mul_cancel hd_wz, hz0, zero_mul]
          exact hne_wz (coord_injective hw_prim (congrArg Prod.snd hkeq)
            (by rw [hdwz0]; simp [det, mul_comm]))
        rw [← Finset.card_image_of_injOn hbox_inj]
        refine linear_eq_box_card (m₁ := m.1) (m₂ := m.2) (c := (b : ℤ) - (b' : ℤ)) hm_ne
          (F.image boxMap) fun pt hpt => ?_
        obtain ⟨cr', hcr', rfl⟩ := Finset.mem_image.mp hpt
        obtain ⟨hcr'G, hcr'z⟩ := Finset.mem_filter.mp hcr'
        obtain ⟨hcr'm, hd'e, hb'e⟩ := Finset.mem_filter.mp hcr'G
        obtain ⟨_, hlr, hlr'⟩ := P.mem_gramPairs.mp hcr'm
        have hfr := P.rowColLive_data hH hlr
        have hfr' := P.rowColLive_data hH hlr'
        obtain ⟨h1, h2, h3⟩ := hreg_kap cr'.1.val.1 (Finset.mem_image_of_mem _ hcr'G)
        obtain ⟨hb1, hb2⟩ := hrect (kap w d cr'.1.val.1).1 (kap w d cr'.1.val.1).2 h1 h2 h3
        refine ⟨hb1, hb2, ?_⟩
        have hdet_m : m.1 * (boxMap cr').2 - m.2 * (boxMap cr').1 =
            det (kap w d w) (kap w d cr'.1.val.1) - det (kap w d z) (kap w d cr'.1.val.1) := by
          have hlin : m.1 * (boxMap cr').2 - m.2 * (boxMap cr').1 =
              det (f₀ (kap w d w)) (f₀ (kap w d cr'.1.val.1)) -
                det (f₀ (kap w d z)) (f₀ (kap w d cr'.1.val.1)) := by
            dsimp only [m, boxMap, det]; ring
          rw [hlin, hf₀_det, hf₀_det]
        rw [hdet_m]
        have hkap_det : ∀ x : Point, (d : ℤ) ∣ det w x →
            (d : ℤ) * det (kap w d x) (kap w d cr'.1.val.1) = -det x cr'.1.val.1 := by
          intro x hdx
          have hdv : (d : ℤ) ∣ det w cr'.1.val.1 := by rw [hfr.hdet]; exact dvd_mul_right _ _
          have hfx' := frame_det (w := w) (y := x) (y' := cr'.1.val.1) (g := d) hw_prim hdx hdv
          change (d : ℤ) * (det w x / (d : ℤ) * coord w cr'.1.val.1 -
            coord w x * (det w cr'.1.val.1 / (d : ℤ))) = -det x cr'.1.val.1
          linear_combination hfx'
        have hmul_eq : (d : ℤ) * (det (kap w d w) (kap w d cr'.1.val.1) -
            det (kap w d z) (kap w d cr'.1.val.1)) = (d : ℤ) * ((b : ℤ) - (b' : ℤ)) := by
          rw [mul_sub, hkap_det w (by simp [det, mul_comm]), hkap_det z hd_wz]
          have e1 := hfr.hdet; have e2 := hfr'.hdet
          rw [hcr'z, hb'e, hd'e] at e2
          linear_combination -e1 + e2
        exact mul_left_cancel₀ hd_ne hmul_eq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]; simp
    have hfib_sum := Finset.sum_fiberwise_of_maps_to
      (g := fun cr' : ↥P.states × (↥P.states × ℕ) => cr'.2.1.val.1)
      (s := G) (t := Zset) (fun cr' h => Finset.mem_image_of_mem _ h) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfib_sum
    have hG_le : G.card ≤ Zset.card * (2 * max A' B' + 1) := by
      rw [← hfib_sum]
      calc ∑ z ∈ Zset, (G.filter fun cr' => cr'.2.1.val.1 = z).card
          ≤ ∑ _z ∈ Zset, (2 * max A' B' + 1) := Finset.sum_le_sum hfib_le
        _ = Zset.card * (2 * max A' B' + 1) := by simp
    have hmax_le : (2 * (max A' B' : ℝ) + 1) ≤ 3 * 10 ^ 12 * (P.Y : ℝ) ^ ((4 : ℝ) / 5) := by
      have hB'_45 : (B' : ℝ) ≤ 10 ^ 12 * (P.Y : ℝ) ^ ((4 : ℝ) / 5) :=
        hB'.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)) (by positivity))
      have hm : (max A' B' : ℝ) ≤ 10 ^ 12 * (P.Y : ℝ) ^ ((4 : ℝ) / 5) := by
        push_cast [Nat.cast_max]; exact max_le hA' hB'_45
      have hY45 : (1 : ℝ) ≤ (P.Y : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hY1 (by norm_num)
      linarith
    have hG_R : (G.card : ℝ) ≤ (Zset.card : ℝ) * (2 * (max A' B' : ℝ) + 1) := by exact_mod_cast hG_le
    calc (G.card : ℝ) ≤ 49154 * (3 * 10 ^ 12 * (P.Y : ℝ) ^ ((4 : ℝ) / 5)) :=
          hG_R.trans (mul_le_mul hZ_card hmax_le (by positivity) (by positivity))
      _ ≤ 2 * 10 ^ 17 * (P.Y : ℝ) ^ ((4 : ℝ) / 5) := by
          have hY45 : (0 : ℝ) ≤ (P.Y : ℝ) ^ ((4 : ℝ) / 5) := by positivity
          have hc : (49154 : ℝ) * (3 * 10 ^ 12) ≤ 2 * 10 ^ 17 := by norm_num
          nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hGe, Finset.card_empty, Nat.cast_zero]; positivity

/-! ## Section 5: Different shared parts — structured algebraic & coordinate data (Section C.4) -/

/-- Structured arithmetic and coordinate data for a pair `(v, r')` with `r'.2 ≠ r.2`. -/
structure DiffSharedData (P : SMP) (r r' : ↥P.states × ℕ) (v : P.states) : Prop where
  hd_eq : r.2 = r.2.gcd r'.2 * (r.2 / r.2.gcd r'.2)
  hd'_eq : r'.2 = r.2.gcd r'.2 * (r'.2 / r.2.gcd r'.2)
  ha_eq : v.val.2 / r.2 = (r'.2 / r.2.gcd r'.2) * ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  ha'_eq : v.val.2 / r'.2 = (r.2 / r.2.gcd r'.2) * ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  hc'_eq : v.val.2 = r.2.gcd r'.2 * (r.2 / r.2.gcd r'.2) *
    (r'.2 / r.2.gcd r'.2) * ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  he_gt1 : 1 < r.2 / r.2.gcd r'.2
  he_lt_2e' : r.2 / r.2.gcd r'.2 < 2 * (r'.2 / r.2.gcd r'.2)
  he'_lt_2e : r'.2 / r.2.gcd r'.2 < 2 * (r.2 / r.2.gcd r'.2)
  hes_le : (r.2 / r.2.gcd r'.2) * ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2)) ≤ 4 * P.Y
  hcop_ee' : Nat.Coprime (r.2 / r.2.gcd r'.2) (r'.2 / r.2.gcd r'.2)
  hcop_es : Nat.Coprime (r.2 / r.2.gcd r'.2) ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  hcop_e's : Nat.Coprime (r'.2 / r.2.gcd r'.2) ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  hcop_ge : Nat.Coprime (r.2.gcd r'.2) (r.2 / r.2.gcd r'.2)
  hcop_ge' : Nat.Coprime (r.2.gcd r'.2) (r'.2 / r.2.gcd r'.2)
  hcop_gs : Nat.Coprime (r.2.gcd r'.2) ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  hcop_eb : Nat.Coprime (r.2 / r.2.gcd r'.2) (r.1.val.2 / r.2)
  hcop_eb' : Nat.Coprime (r.2 / r.2.gcd r'.2) (r'.1.val.2 / r'.2)
  hcop_e'b : Nat.Coprime (r'.2 / r.2.gcd r'.2) (r.1.val.2 / r.2)
  hcop_e'b' : Nat.Coprime (r'.2 / r.2.gcd r'.2) (r'.1.val.2 / r'.2)
  hsq_g : Squarefree (r.2.gcd r'.2)
  hsq_e : Squarefree (r.2 / r.2.gcd r'.2)
  hsq_e' : Squarefree (r'.2 / r.2.gcd r'.2)
  hsq_s : Squarefree ((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2))
  he_dvd_d : r.2 / r.2.gcd r'.2 ∣ r.2
  he_dvd_a' : r.2 / r.2.gcd r'.2 ∣ v.val.2 / r'.2
  he_one_per_int : ∀ i ∈ P.Jp,
    ((r.2 / r.2.gcd r'.2).primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1
  hgd_wv : (r.2.gcd r'.2 : ℤ) ∣ det r.1.val.1 v.val.1
  hgd_wz : (r.2.gcd r'.2 : ℤ) ∣ det r.1.val.1 r'.1.val.1
  hy_eq : det r.1.val.1 v.val.1 / (r.2.gcd r'.2 : ℤ) =
    ((r.2 / r.2.gcd r'.2 : ℕ) : ℤ) * (((r'.2 / r.2.gcd r'.2 : ℕ) : ℤ) *
      (((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2) : ℕ) : ℤ) - ((r.1.val.2 / r.2 : ℕ) : ℤ))
  hgcd_ju : Int.gcd (coord r.1.val.1 r'.1.val.1) (det r.1.val.1 r'.1.val.1 / (r.2.gcd r'.2 : ℤ)) = 1
  hcop_xe : Nat.Coprime (coord r.1.val.1 v.val.1).natAbs (r.2 / r.2.gcd r'.2)
  hC19 : coord r.1.val.1 r'.1.val.1 * ((r.2 / r.2.gcd r'.2 : ℕ) : ℤ) *
      (((r'.2 / r.2.gcd r'.2 : ℕ) : ℤ) * (((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2) : ℕ) : ℤ) -
        ((r.1.val.2 / r.2 : ℕ) : ℤ)) -
      (det r.1.val.1 r'.1.val.1 / (r.2.gcd r'.2 : ℤ)) * coord r.1.val.1 v.val.1 =
    ((r'.2 / r.2.gcd r'.2 : ℕ) : ℤ) * (((r.2 / r.2.gcd r'.2 : ℕ) : ℤ) *
      (((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2) : ℕ) : ℤ) - ((r'.1.val.2 / r'.2 : ℕ) : ℤ))
  hC20 : (det r.1.val.1 r'.1.val.1 / (r.2.gcd r'.2 : ℤ)) * coord r.1.val.1 v.val.1 =
    (coord r.1.val.1 r'.1.val.1 - 1) * ((r.2 / r.2.gcd r'.2 : ℕ) : ℤ) *
      ((r'.2 / r.2.gcd r'.2 : ℕ) : ℤ) * (((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2) : ℕ) : ℤ) -
      coord r.1.val.1 r'.1.val.1 * ((r.2 / r.2.gcd r'.2 : ℕ) : ℤ) * ((r.1.val.2 / r.2 : ℕ) : ℤ) +
      ((r'.2 / r.2.gcd r'.2 : ℕ) : ℤ) * ((r'.1.val.2 / r'.2 : ℕ) : ℤ)
  hC21 : ((det r.1.val.1 r'.1.val.1 / (r.2.gcd r'.2 : ℤ) : ℤ) : ℝ) *
      (tau P.r v.val.1 / tau P.r r.1.val.1) =
    (tau P.r r'.1.val.1 / tau P.r r.1.val.1 - 1) * ((r.2 / r.2.gcd r'.2 : ℕ) : ℝ) *
      ((r'.2 / r.2.gcd r'.2 : ℕ) : ℝ) * (((v.val.2 / r'.2) / (r.2 / r.2.gcd r'.2) : ℕ) : ℝ) -
      (tau P.r r'.1.val.1 / tau P.r r.1.val.1) * ((r.2 / r.2.gcd r'.2 : ℕ) : ℝ) *
        ((r.1.val.2 / r.2 : ℕ) : ℝ) +
      ((r'.2 / r.2.gcd r'.2 : ℕ) : ℝ) * ((r'.1.val.2 / r'.2 : ℕ) : ℝ)
  hu_ne : det r.1.val.1 r'.1.val.1 / (r.2.gcd r'.2 : ℤ) ≠ 0
  hu_lt : |det r.1.val.1 r'.1.val.1 / (r.2.gcd r'.2 : ℤ)| <
    144 * ((r.2 / r.2.gcd r'.2 : ℕ) : ℤ) * (P.Y : ℤ)

set_option maxHeartbeats 2000000 in
theorem diff_shared_data {n : P.Memory} {r r' : ↥P.states × ℕ} {v : P.states}
    (hH : 4 ≤ P.H) (hs : 0 < P.s) (hlr : P.rowColLive n r v) (hlr' : P.rowColLive n r' v)
    (hne : r'.2 ≠ r.2) : P.DiffSharedData r r' v := by
  have hfr := P.rowColLive_data hH hlr
  have hfr' := P.rowColLive_data hH hlr'
  set w := r.1.val.1
  set z := r'.1.val.1
  set d := r.2
  set d' := r'.2
  set b := r.1.val.2 / d
  set b' := r'.1.val.2 / d'
  set a := v.val.2 / d
  set a' := v.val.2 / d'
  set g := d.gcd d'
  set e := d / g
  set e' := d' / g
  set s := a' / e
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h => by
    have hv : v.val.2 = a * d := hfr.hv_eq
    rw [h, mul_zero] at hv; exact (P.state_props v.property).2.1 hv
  have hd'_pos : 0 < d' := Nat.pos_of_ne_zero fun h => by
    have hv : v.val.2 = a' * d' := hfr'.hv_eq
    rw [h, mul_zero] at hv; exact (P.state_props v.property).2.1 hv
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d' hd_pos
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hd_eq : d = g * e := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d d')).symm
  have hd'_eq : d' = g * e' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d d')).symm
  have hcop_ee' : Nat.Coprime e e' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul_eq : a * e = a' * e' := by
    have h1 : a * (g * e) = a' * (g * e') := by
      rw [← hd_eq, ← hd'_eq, ← hfr.hv_eq, ← hfr'.hv_eq]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  have he_dvd_a' : e ∣ a' := hcop_ee'.dvd_of_dvd_mul_right ⟨a, by linarith⟩
  have ha'_eq : a' = e * s := (Nat.mul_div_cancel' he_dvd_a').symm
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd_eq; omega
  have ha_eq : a = e' * s := Nat.eq_of_mul_eq_mul_right he_pos (by rw [hmul_eq, ha'_eq]; ring)
  have hc'_eq : v.val.2 = g * e * e' * s := by
    calc v.val.2 = a * d := hfr.hv_eq
      _ = (e' * s) * (g * e) := by rw [ha_eq, hd_eq]
      _ = g * e * e' * s := by ring
  have hsq_c' : Squarefree (g * e * e' * s) := hc'_eq ▸ hfr.hc'_sqf
  have hsq1 := Nat.squarefree_mul_iff.mp hsq_c'
  have hsq2 := Nat.squarefree_mul_iff.mp hsq1.2.1
  have hsq3 := Nat.squarefree_mul_iff.mp hsq2.2.1
  have hcop_gs : Nat.Coprime g s := (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hsq1.1).1).1
  have hcop_es : Nat.Coprime e s := (Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hsq1.1).1).2
  have hcop_e's : Nat.Coprime e' s := (Nat.coprime_mul_iff_left.mp hsq1.1).2
  have hcop_ge' : Nat.Coprime g e' := (Nat.coprime_mul_iff_left.mp hsq2.1).1
  have hcop_ge : Nat.Coprime g e := hsq3.1
  have he_gt1 : 1 < e := by
    by_contra hle
    have he1 : e = 1 := by omega
    have hd_dvd_d' : d ∣ d' := by rw [hd_eq, he1, mul_one]; exact Nat.gcd_dvd_right d d'
    have hcard_of : ∀ x, IsProdCard P.lam P.H P.Jp P.Jn x → x.primeFactors.card = P.Jp.card * P.Jn := by
      intro x hx
      obtain ⟨_, hmx, hpx⟩ := prodcard_members hH hx
      have hdis : Set.PairwiseDisjoint (P.Jp : Set ℕ) (members P.lam P.H x) := by
        intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun p hpi hpj =>
          ADPARAMS_inInt_disjoint hH hij (Finset.mem_filter.mp hpi).2.2.2
            (Finset.mem_filter.mp hpj).2.2.2
      have hpf : x.primeFactors = P.Jp.biUnion (members P.lam P.H x) := by
        have heq : x = ∏ p ∈ P.Jp.biUnion (members P.lam P.H x), p := by
          rw [Finset.prod_biUnion hdis]; exact hpx
        have hpr : ∀ p ∈ P.Jp.biUnion (members P.lam P.H x), p.Prime := fun p hp => by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp hj).2.1
        have hpf_eq' := (ADPARAMS_sqfree_prod _ id hpr (Set.injOn_id _)).2.1
        simp only [id_eq, Finset.image_id] at hpf_eq'
        rw [← heq] at hpf_eq'
        exact hpf_eq'
      rw [hpf, Finset.card_biUnion hdis]
      calc ∑ j ∈ P.Jp, (members P.lam P.H x j).card
          = ∑ _j ∈ P.Jp, P.Jn := Finset.sum_congr rfl fun j hj =>
              (Finset.mem_powersetCard.mp (hmx j hj)).2
        _ = P.Jp.card * P.Jn := by simp
    have hcard_eq : d.primeFactors.card = d'.primeFactors.card := by
      rw [hcard_of d hfr.hd_card, hcard_of d' hfr'.hd_card]
    have hpf_eq : d.primeFactors = d'.primeFactors :=
      Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono hd_dvd_d' hd'_pos.ne') hcard_eq.ge
    have hsq_d : Squarefree d := (prodcard_members hH hfr.hd_card).1
    have hsq_d' : Squarefree d' := (prodcard_members hH hfr'.hd_card).1
    have hd_eq' : d = d' := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq_d,
          ← Nat.prod_primeFactors_of_squarefree hsq_d', hpf_eq]
    exact hne hd_eq'.symm
  have he_lt_2e' : e < 2 * e' := by
    have h1 : g * e < g * (2 * e') := by
      have hhi : d < 2 * P.D := hfr.hd_hi
      have hlo : P.D ≤ d' := hfr'.hd_lo
      rw [hd_eq] at hhi; rw [hd'_eq] at hlo; nlinarith
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le g)
  have he'_lt_2e : e' < 2 * e := by
    have h1 : g * e' < g * (2 * e) := by
      have hhi : d' < 2 * P.D := hfr'.hd_hi
      have hlo : P.D ≤ d := hfr.hd_lo
      rw [hd'_eq] at hhi; rw [hd_eq] at hlo; nlinarith
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le g)
  have hes_le : e * s ≤ 4 * P.Y := by
    rw [← ha'_eq]; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hfr'.ha_mem).1).2
  have he_dvd_v : e ∣ v.val.2 := by rw [hc'_eq]; exact ⟨g * e' * s, by ring⟩
  have he'_dvd_v : e' ∣ v.val.2 := by rw [hc'_eq]; exact ⟨g * e * s, by ring⟩
  have hcop_eb : Nat.Coprime e b := (hfr.hcop_bv.coprime_dvd_right he_dvd_v).symm
  have hcop_eb' : Nat.Coprime e b' := (hfr'.hcop_bv.coprime_dvd_right he_dvd_v).symm
  have hcop_e'b : Nat.Coprime e' b := (hfr.hcop_bv.coprime_dvd_right he'_dvd_v).symm
  have hcop_e'b' : Nat.Coprime e' b' := (hfr'.hcop_bv.coprime_dvd_right he'_dvd_v).symm
  have ha'_ne0 : a' ≠ 0 := fun h => by
    have hv : v.val.2 = a' * d' := hfr'.hv_eq
    rw [h, zero_mul] at hv
    exact (P.state_props v.property).2.1 hv
  have he_one_per_int : ∀ i ∈ P.Jp, (e.primeFactors.filter (inIntP P.lam P.H i)).card ≤ 1 := by
    intro i hi
    have hsub : e.primeFactors.filter (inIntP P.lam P.H i) ⊆ {factors P.lam P.H P.Jp a' i} := by
      intro p hp
      obtain ⟨hpe, hpi⟩ := Finset.mem_filter.mp hp
      have hpa' : p ∈ a'.primeFactors := Nat.primeFactors_mono he_dvd_a' ha'_ne0 hpe
      rw [factors_image hH hfr'.ha_act] at hpa'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hpa'
      have hij : j = i := by
        by_contra hne'
        exact ADPARAMS_inInt_disjoint hH hne' ((factors_spec hfr'.ha_act).1 j hj).2.2 hpi.2.2
      rw [hij]; exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Coordinate equations
  have hw_prim := (P.state_props r.1.property).1
  have hz_prim := (P.state_props r'.1.property).1
  have hv_prim := (P.state_props v.property).1
  have hws := P.wbox_tau_mem (P.state_props r.1.property).2.2.1
  have hzs := P.wbox_tau_mem (P.state_props r'.1.property).2.2.1
  have hvs := P.wbox_tau_mem (P.state_props v.property).2.2.1
  have hdet_wv : det w v.val.1 = (g : ℤ) * ((e : ℤ) * ((e' : ℤ) * (s : ℤ) - (b : ℤ))) := by
    have h1 : det w v.val.1 = (d : ℤ) * ((a : ℤ) - (b : ℤ)) := hfr.hdet
    have hd_z : (d : ℤ) = (g : ℤ) * (e : ℤ) := by exact_mod_cast hd_eq
    have ha_z : (a : ℤ) = (e' : ℤ) * (s : ℤ) := by exact_mod_cast ha_eq
    rw [h1, hd_z, ha_z]; ring
  have hdet_zv : det z v.val.1 = (g : ℤ) * ((e' : ℤ) * ((e : ℤ) * (s : ℤ) - (b' : ℤ))) := by
    have h1 : det z v.val.1 = (d' : ℤ) * ((a' : ℤ) - (b' : ℤ)) := hfr'.hdet
    have hd'_z : (d' : ℤ) = (g : ℤ) * (e' : ℤ) := by exact_mod_cast hd'_eq
    have ha'_z : (a' : ℤ) = (e : ℤ) * (s : ℤ) := by exact_mod_cast ha'_eq
    rw [h1, hd'_z, ha'_z]; ring
  have hgd_wv : (g : ℤ) ∣ det w v.val.1 := ⟨_, hdet_wv⟩
  have hgd_zv : (g : ℤ) ∣ det z v.val.1 := ⟨_, hdet_zv⟩
  have hgd_wz : (g : ℤ) ∣ det w z := dvd_det_of_primitive hv_prim hgd_wv hgd_zv
  have hy_eq : det w v.val.1 / (g : ℤ) = (e : ℤ) * ((e' : ℤ) * (s : ℤ) - (b : ℤ)) := by
    rw [hdet_wv, Int.mul_ediv_cancel_left _ hg_ne]
  have hgcd_ju : Int.gcd (coord w z) (det w z / (g : ℤ)) = 1 := frame_gcd_eq_one hw_prim hz_prim hgd_wz
  have hcop_xe : Nat.Coprime (coord w v.val.1).natAbs e := by
    have hgcd_xy := frame_gcd_eq_one hw_prim hv_prim hgd_wv
    rw [hy_eq] at hgcd_xy
    have h1 : Nat.Coprime (coord w v.val.1).natAbs ((e : ℤ) * ((e' : ℤ) * (s : ℤ) - (b : ℤ))).natAbs :=
      hgcd_xy
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact (Nat.coprime_mul_iff_right.mp h1).1
  have hC19 : coord w z * (e : ℤ) * ((e' : ℤ) * (s : ℤ) - (b : ℤ)) -
      (det w z / (g : ℤ)) * coord w v.val.1 = (e' : ℤ) * ((e : ℤ) * (s : ℤ) - (b' : ℤ)) := by
    have hfd := frame_det hw_prim hgd_wz hgd_wv
    rw [hy_eq] at hfd
    have := mul_left_cancel₀ hg_ne (hfd.symm.trans hdet_zv)
    linear_combination this
  have hC20 : (det w z / (g : ℤ)) * coord w v.val.1 =
      (coord w z - 1) * (e : ℤ) * (e' : ℤ) * (s : ℤ) - coord w z * (e : ℤ) * (b : ℤ) +
        (e' : ℤ) * (b' : ℤ) := by linear_combination -hC19
  have hC21 : ((det w z / (g : ℤ) : ℤ) : ℝ) * (tau P.r v.val.1 / tau P.r w) =
      (tau P.r z / tau P.r w - 1) * (e : ℝ) * (e' : ℝ) * (s : ℝ) -
        (tau P.r z / tau P.r w) * (e : ℝ) * (b : ℝ) + (e' : ℝ) * (b' : ℝ) := by
    have htv := (frame_tau_ratio hs hw_prim hws hvs hgd_wv).1
    have htz := (frame_tau_ratio hs hw_prim hws hzs hgd_wz).1
    rw [hy_eq] at htv
    have hC20R : ((det w z / (g : ℤ) : ℤ) : ℝ) * (coord w v.val.1 : ℝ) =
        ((coord w z : ℝ) - 1) * (e : ℝ) * (e' : ℝ) * (s : ℝ) -
          (coord w z : ℝ) * (e : ℝ) * (b : ℝ) + (e' : ℝ) * (b' : ℝ) := by exact_mod_cast hC20
    have htv' : tau P.r v.val.1 / tau P.r w =
        (coord w v.val.1 : ℝ) + (e : ℝ) * ((e' : ℝ) * (s : ℝ) - (b : ℝ)) * ((g : ℝ) * rrel P.r w) := by
      simpa [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using htv.symm
    have htz' : ((det w z / (g : ℤ) : ℤ) : ℝ) * ((g : ℝ) * rrel P.r w) =
        tau P.r z / tau P.r w - (coord w z : ℝ) := by linarith [htz]
    rw [htv']
    linear_combination hC20R + ((e : ℝ) * ((e' : ℝ) * (s : ℝ) - (b : ℝ))) * htz'
  have hu_ne : det w z / (g : ℤ) ≠ 0 := by
    intro hu0
    have htz := (frame_tau_ratio hs hw_prim hws hzs hgd_wz).2
    rw [hu0, Int.cast_zero, zero_mul, add_zero] at htz
    have hj_pos : 0 < coord w z := by exact_mod_cast (show (0 : ℝ) < (coord w z : ℝ) by linarith [htz.1])
    have hj1 : coord w z = 1 := by
      have hg1 : Int.gcd (coord w z) 0 = 1 := hu0 ▸ hgcd_ju
      simp only [Int.gcd_zero_right] at hg1; omega
    rw [hu0, hj1] at hC20
    have heq_nat : e * b = e' * b' := by
      exact_mod_cast (show (e : ℤ) * (b : ℤ) = (e' : ℤ) * (b' : ℤ) by linarith)
    have hdvd1 : e ∣ 1 :=
      (hcop_ee'.mul_right hcop_eb').gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ⟨b, heq_nat.symm⟩
    have := Nat.le_of_dvd Nat.zero_lt_one hdvd1; omega
  have hu_lt : |det w z / (g : ℤ)| < 144 * (e : ℤ) * (P.Y : ℤ) := by
    have hab_le : |(a : ℤ) - (b : ℤ)| ≤ 3 * (P.Y : ℤ) := by
      have haI : P.Y ≤ a ∧ a ≤ 4 * P.Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.ha_mem).1
      have hbI : P.Y ≤ b ∧ b ≤ 4 * P.Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.hb_mem).1
      rw [abs_le]; constructor <;> omega
    have hab'_le : |(a' : ℤ) - (b' : ℤ)| ≤ 3 * (P.Y : ℤ) := by
      have haI : P.Y ≤ a' ∧ a' ≤ 4 * P.Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr'.ha_mem).1
      have hbI : P.Y ≤ b' ∧ b' ≤ 4 * P.Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr'.hb_mem).1
      rw [abs_le]; constructor <;> omega
    have h1 : |det w v.val.1| ≤ (d : ℤ) * (3 * (P.Y : ℤ)) := by
      rw [hfr.hdet, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
      exact mul_le_mul_of_nonneg_left hab_le (Int.natCast_nonneg d)
    have h2 : |det z v.val.1| ≤ (d' : ℤ) * (3 * (P.Y : ℤ)) := by
      rw [hfr'.hdet, abs_mul, abs_of_nonneg (Int.natCast_nonneg d')]
      exact mul_le_mul_of_nonneg_left hab'_le (Int.natCast_nonneg d')
    have h3 : |det w z| ≤ 16 * (|det w v.val.1| + |det z v.val.1|) :=
      det_three_bound hs hws hzs hvs
    have h4 : |det w z / (g : ℤ)| * (g : ℤ) ≤ 48 * (P.Y : ℤ) * ((g : ℤ) * (e : ℤ) + (g : ℤ) * (e' : ℤ)) := by
      have habs_mul : |det w z / (g : ℤ)| * (g : ℤ) = |det w z| := by
        calc |det w z / (g : ℤ)| * (g : ℤ)
            = |det w z / (g : ℤ)| * |(g : ℤ)| := by rw [abs_of_nonneg (Int.natCast_nonneg g)]
          _ = |(det w z / (g : ℤ)) * (g : ℤ)| := (abs_mul _ _).symm
          _ = |det w z| := by rw [Int.ediv_mul_cancel hgd_wz]
      rw [habs_mul]
      have hd1 : (d : ℤ) = (g : ℤ) * (e : ℤ) := by exact_mod_cast hd_eq
      have hd2 : (d' : ℤ) = (g : ℤ) * (e' : ℤ) := by exact_mod_cast hd'_eq
      rw [hd1] at h1; rw [hd2] at h2
      nlinarith only [h1, h2, h3]
    have h5 : |det w z / (g : ℤ)| ≤ 48 * (P.Y : ℤ) * ((e : ℤ) + (e' : ℤ)) :=
      le_of_mul_le_mul_right (by linarith only [h4]) (by exact_mod_cast hg_pos : (0 : ℤ) < (g : ℤ))
    have he'_lt' : (e' : ℤ) < 2 * (e : ℤ) := by exact_mod_cast he'_lt_2e
    have hYposZ : (0 : ℤ) < (P.Y : ℤ) := by
      have hbI : P.Y ≤ b ∧ b ≤ 4 * P.Y := Finset.mem_Icc.mp (Finset.mem_filter.mp hfr.hb_mem).1
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by
        have hu : r.1.val.2 = b * d := hfr.hu_eq
        rw [h, zero_mul] at hu; exact (P.state_props r.1.property).2.1 hu
      omega
    have hgap := mul_lt_mul_of_pos_left he'_lt' (show 0 < 48 * (P.Y : ℤ) by positivity)
    linarith only [h5, hgap]
  exact ⟨hd_eq, hd'_eq, ha_eq, ha'_eq, hc'_eq, he_gt1, he_lt_2e', he'_lt_2e, hes_le,
    hcop_ee', hcop_es, hcop_e's, hcop_ge, hcop_ge', hcop_gs,
    hcop_eb, hcop_eb', hcop_e'b, hcop_e'b',
    hsq3.2.1, hsq3.2.2, hsq2.2.2, hsq1.2.2, ⟨g, by rw [mul_comm]; exact hd_eq⟩, he_dvd_a', he_one_per_int,
    hgd_wv, hgd_wz, hy_eq, hgcd_ju, hcop_xe, hC19, hC20, hC21, hu_ne, hu_lt⟩

/-- Injectivity of `cr' ↦ (z, e', s)` on pairs with fixed `b'` and `e` (Section C.4). -/
theorem diff_shared_inj_zes {n : P.Memory} {r : ↥P.states × ℕ} {b' e : ℕ}
    (hH : 4 ≤ P.H) (hs : 0 < P.s) :
    Set.InjOn
      (fun cr' : ↥P.states × (↥P.states × ℕ) =>
        (cr'.2.1.val.1, cr'.2.2 / (r.2.gcd cr'.2.2), (cr'.1.val.2 / cr'.2.2) / e))
      (((P.gramPairs n r).filter fun cr' =>
        cr'.2.2 ≠ r.2 ∧ cr'.2.1.val.2 / cr'.2.2 = b' ∧ r.2 / (r.2.gcd cr'.2.2) = e : Finset _) :
        Set _) := by
  intro a ha b_pt hb heq
  obtain ⟨haG, hane, hab', hae⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbG, hbne, hbb', hbe⟩ := Finset.mem_filter.mp hb
  obtain ⟨_, halr, halr'⟩ := P.mem_gramPairs.mp haG
  obtain ⟨_, hblr, hblr'⟩ := P.mem_gramPairs.mp hbG
  have hza : a.2.1.val.1 = b_pt.2.1.val.1 := congrArg (fun t : Point × ℕ × ℕ => t.1) heq
  have he'eq : a.2.2 / (r.2.gcd a.2.2) = b_pt.2.2 / (r.2.gcd b_pt.2.2) :=
    congrArg (fun t : Point × ℕ × ℕ => t.2.1) heq
  have hseq : (a.1.val.2 / a.2.2) / e = (b_pt.1.val.2 / b_pt.2.2) / e :=
    congrArg (fun t : Point × ℕ × ℕ => t.2.2) heq
  have da := P.diff_shared_data hH hs halr halr' hane
  have db := P.diff_shared_data hH hs hblr hblr' hbne
  have he_pos : 0 < e := by have := da.he_gt1; rw [hae] at this; omega
  have hg_eq : r.2.gcd a.2.2 = r.2.gcd b_pt.2.2 := by
    have h1 : r.2.gcd a.2.2 * e = r.2 := by rw [← hae]; exact da.hd_eq.symm
    have h2 : r.2.gcd b_pt.2.2 * e = r.2 := by rw [← hbe]; exact db.hd_eq.symm
    exact Nat.eq_of_mul_eq_mul_right he_pos (h1.trans h2.symm)
  have hd'_eq : a.2.2 = b_pt.2.2 := by rw [da.hd'_eq, db.hd'_eq, he'eq, hg_eq]
  have hc'_eq : a.1.val.2 = b_pt.1.val.2 := by
    have h1 := da.hc'_eq; have h2 := db.hc'_eq
    rw [hae] at h1; rw [hbe] at h2
    rw [h1, h2, he'eq, hg_eq, hseq]
  have hu'_2 : a.2.1.val.2 = b_pt.2.1.val.2 := by
    rw [(P.rowColLive_data hH halr').hu_eq, (P.rowColLive_data hH hblr').hu_eq, hab', hbb', hd'_eq]
  have hx_eq : coord r.1.val.1 a.1.val.1 = coord r.1.val.1 b_pt.1.val.1 := by
    have e1 := da.hC20; have e2 := db.hC20
    rw [hae, hab'] at e1
    rw [hbe, hbb', ← hza, ← he'eq, ← hg_eq, ← hseq] at e2
    exact mul_left_cancel₀ da.hu_ne (e1.trans e2.symm)
  have hdet_v_eq : det r.1.val.1 a.1.val.1 = det r.1.val.1 b_pt.1.val.1 := by
    have e1 := halr.2.2.1; have e2 := hblr.2.2.1; unfold rawDet at e1 e2; rw [e1, e2, hc'_eq]
  have hv1 := coord_injective (P.state_props r.1.property).1 hx_eq hdet_v_eq
  exact Prod.ext (Subtype.ext (Prod.ext hv1 hc'_eq))
    (Prod.ext (Subtype.ext (Prod.ext hza hu'_2)) hd'_eq)

/-! ## Section 6: Interval & `distInt` helpers shared by Cases A and B -/

/-- Number of integers in `[a, b]` lying in a fixed residue class modulo `q ≥ 1` is at most
`1 + max 0 (b - a) / q`. -/
theorem card_Icc_cong_le {a b : ℤ} {q : ℕ} (hq : 1 ≤ q) (S : Finset ℤ)
    (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) (hcong : ∀ x ∈ S, ∀ y ∈ S, (q : ℤ) ∣ x - y) :
    (S.card : ℝ) ≤ 1 + max 0 ((b : ℝ) - (a : ℝ)) / (q : ℝ) := by
  by_cases hSe : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hSe
    have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hab : a ≤ b := (hS x₀ hx₀).1.trans (hS x₀ hx₀).2
    let f : ℤ → ℤ := fun x => (x - a) / (q : ℤ)
    have hinj : Set.InjOn f (S : Set ℤ) := by
      intro x hx y hy hxy
      obtain ⟨t, ht⟩ := hcong x hx y hy
      have hrem : (x - a) % (q : ℤ) = (y - a) % (q : ℤ) := by
        rw [show x - a = (y - a) + (q : ℤ) * t by linarith, Int.add_mul_emod_self_left]
      have : x - a = y - a := by
        change (x - a) / (q : ℤ) = (y - a) / (q : ℤ) at hxy
        rw [← Int.emod_add_mul_ediv (x - a) q, ← Int.emod_add_mul_ediv (y - a) q, hrem, hxy]
      omega
    have hmaps : Set.MapsTo f (S : Set ℤ) (Finset.Icc 0 ((b - a) / (q : ℤ)) : Set ℤ) :=
      fun x hx => Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by linarith [(hS x hx).1]) hqpos.le,
        Int.ediv_le_ediv hqpos (by linarith [(hS x hx).2])⟩
    have hcard := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Int.card_Icc] at hcard
    have hnn : 0 ≤ (b - a) / (q : ℤ) := Int.ediv_nonneg (by omega) hqpos.le
    have htoNat : (((b - a) / (q : ℤ) + 1 - 0).toNat : ℝ) = (((b - a) / (q : ℤ) : ℤ) : ℝ) + 1 := by
      have : ((b - a) / (q : ℤ) + 1 - 0).toNat = ((b - a) / (q : ℤ)).toNat + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one]
      have h2 : (((b - a) / (q : ℤ)).toNat : ℤ) = (b - a) / (q : ℤ) := Int.toNat_of_nonneg hnn
      exact_mod_cast congrArg (· + 1) h2
    have hcardR : (S.card : ℝ) ≤ (((b - a) / (q : ℤ) : ℤ) : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ (((b - a) / (q : ℤ) + 1 - 0).toNat : ℝ) := by exact_mod_cast hcard
      linarith
    have hdiv : (((b - a) / (q : ℤ) : ℤ) : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (q : ℝ) := by
      rw [le_div_iff₀ hqposR]
      have : ((b - a) / (q : ℤ)) * (q : ℤ) ≤ b - a := by
        have := Int.emod_add_mul_ediv (b - a) q
        have hrem : 0 ≤ (b - a) % (q : ℤ) := Int.emod_nonneg _ hqpos.ne'
        linarith
      exact_mod_cast this
    rw [max_eq_right (by exact_mod_cast sub_nonneg.mpr hab : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ))]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSe, Finset.card_empty, Nat.cast_zero]; positivity

/-- Number of integers in a real interval `[L, U]` is at most `1 + max 0 (U - L)`. -/
theorem card_real_interval_le {L U : ℝ} (S : Finset ℤ)
    (hS : ∀ x ∈ S, L ≤ (x : ℝ) ∧ (x : ℝ) ≤ U) :
    (S.card : ℝ) ≤ 1 + max 0 (U - L) := by
  by_cases hSe : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hSe
    have hLU : L ≤ U := (hS x₀ hx₀).1.trans (hS x₀ hx₀).2
    let a := ⌈L⌉; let b := ⌊U⌋
    have hsub : S ⊆ Finset.Icc a b := fun x hx =>
      Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (hS x hx).1, Int.le_floor.mpr (hS x hx).2⟩
    have hle := card_Icc_cong_le (a := a) (b := b) (q := 1) le_rfl S
      (fun x hx => Finset.mem_Icc.mp (hsub hx)) (fun _ _ _ _ => one_dvd _)
    have ha : L ≤ (a : ℝ) := Int.le_ceil L
    have hb : (b : ℝ) ≤ U := Int.floor_le U
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ U - L)]
    have hba : max 0 ((b : ℝ) - (a : ℝ)) ≤ U - L := max_le (by linarith) (by linarith)
    simp only [Nat.cast_one, div_one] at hle; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSe, Finset.card_empty, Nat.cast_zero]; positivity

theorem distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases hkr : k = round x
  · rw [hkr]
  · have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkr)
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      have : (k : ℝ) - (round x : ℝ) = -(x - (k : ℝ)) + (x - (round x : ℝ)) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

theorem distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have hle : ∀ y : ℝ, distInt (-y) ≤ distInt y := fun y => by
    have h := distInt_le_abs_sub_int (-y) (-(round y))
    push_cast at h
    rw [show -y - -(round y : ℝ) = -(y - (round y : ℝ)) by ring, abs_neg] at h
    exact h
  exact le_antisymm (hle x) (by simpa using hle (-x))

theorem distInt_add_int (x : ℝ) (n : ℤ) : distInt (x + (n : ℝ)) = distInt x := by
  have hle : ∀ (y : ℝ) (m : ℤ), distInt (y + (m : ℝ)) ≤ distInt y := fun y m => by
    have h := distInt_le_abs_sub_int (y + (m : ℝ)) (round y + m)
    push_cast at h
    rw [show y + (m : ℝ) - ((round y : ℝ) + (m : ℝ)) = y - (round y : ℝ) by ring] at h
    exact h
  exact le_antisymm (hle x n) (by simpa [add_assoc] using hle (x + n) (-n))

end SMP

end

end KcThm26.CM.KcShiftSharp
