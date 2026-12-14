import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RawDefs

/- Exact indexing of a truncated convolution by pairs of reduced residues. -/

namespace GBDiag.Row

noncomputable section
open Finset GreenTao

def time (w : ℕ) (z : ℕ × ℕ) (n : ℕ) : ℤ :=
  ((n : ℤ) - ((z.1 + z.2 : ℕ) : ℤ)) / gtW w

def term (w b : ℕ) (x : ℤ) : ℕ := gtW w * x.toNat + b

def slots (w m n : ℕ) :=
  (unitPairs w n ×ˢ seg (H w m)).filter (fun u => time w u.1 n - u.2 ∈ seg (H w m))

theorem time_spec {w n : ℕ} {z : ℕ × ℕ} (hz : z ∈ unitPairs w n) :
    (gtW w : ℤ) * time w z n + ((z.1 + z.2 : ℕ) : ℤ) = n := by
  have he : (z.1 + z.2) ≡ n [MOD gtW w] := (mem_filter.mp hz).2
  unfold time
  rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr he)), sub_add_cancel]

theorem time_inj {w s : ℕ} {z : ℕ × ℕ} (hz : z ∈ unitPairs w s)
    {n m : ℕ} (hn : n % gtW w = s % gtW w) (hm : m % gtW w = s % gtW w)
    (he : time w z n = time w z m) : n = m := by
  have hn' : z ∈ unitPairs w n := by simpa only [unitPairs, hn] using hz
  have hm' : z ∈ unitPairs w m := by simpa only [unitPairs, hm] using hz
  have h := time_spec hn'
  rw [he, time_spec hm'] at h
  exact_mod_cast h.symm

theorem term_eq {w b : ℕ} {x : ℤ} (hx : 0 ≤ x) :
    (term w b x : ℤ) = gtW w * x + b := by
  unfold term
  simp only [Nat.cast_add, Nat.cast_mul, Int.ofNat_toNat, max_eq_left hx]

theorem units_lt {W b : ℕ} (hb : b ∈ unitsOf W) : b < W :=
  mem_range.mp (mem_filter.mp hb).1

theorem terms_add {w m n : ℕ} {z : ℕ × ℕ} {x : ℤ} (h : (z, x) ∈ slots w m n) :
    term w z.1 x + term w z.2 (time w z n - x) = n := by
  obtain ⟨h', hy⟩ := mem_filter.mp h
  obtain ⟨hz, hx⟩ := mem_product.mp h'
  have hx' := (mem_Icc.mp hx).1
  have hy' : 1 ≤ time w z n - x := (mem_Icc.mp hy).1
  apply (Nat.cast_injective (R := ℤ))
  rw [Nat.cast_add, term_eq (by omega : 0 ≤ x), term_eq (by omega : 0 ≤ time w z n - x)]
  have ht := time_spec hz
  push_cast at ht
  linarith

theorem recover {w m n : ℕ} {z : ℕ × ℕ} {x : ℤ} (h : (z, x) ∈ slots w m n) :
    ((term w z.1 x % gtW w, (n - term w z.1 x) % gtW w),
      ((term w z.1 x / gtW w : ℕ) : ℤ)) = (z, x) := by
  have hp := terms_add h
  obtain ⟨h', _⟩ := mem_filter.mp h
  obtain ⟨hz, hx⟩ := mem_product.mp h'
  obtain ⟨hb, hc⟩ := mem_product.mp (mem_filter.mp hz).1
  have hw : 0 < gtW w := TZPS.primorial_pos w
  have hx' := (mem_Icc.mp hx).1
  have eq : n - term w z.1 x = term w z.2 (time w z n - x) := by omega
  rw [eq]
  simp only [term, Nat.mul_add_mod, Nat.mod_eq_of_lt (units_lt hb),
    Nat.mod_eq_of_lt (units_lt hc), Nat.mul_add_div hw, Nat.div_eq_of_lt (units_lt hb),
    Nat.add_zero, Int.ofNat_toNat, max_eq_left (by omega : 0 ≤ x)]

theorem member_of_trunc {w m p : ℕ} (hw : gtW w ≤ m) (hp : p ≤ 2 * X m)
    (h : truncTheta m p ≠ 0) : p % gtW w ∈ unitsOf (gtW w) ∧
    ((p / gtW w : ℕ) : ℤ) ∈ seg (H w m) := by
  have hm : m < p := by
    by_contra hj
    exact h (by simp [truncTheta, hj])
  have hprime : p.Prime := by
    by_contra hj
    exact h (by simp [truncTheta, theta, hj])
  have hw' : 0 < gtW w := TZPS.primorial_pos w
  have hpw : gtW w < p := hw.trans_lt hm
  have hcop : p.Coprime (gtW w) :=
    hprime.coprime_iff_not_dvd.mpr (fun hpd => hpw.not_ge (Nat.le_of_dvd hw' hpd))
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hw'), ?_⟩, mem_Icc.mpr ⟨?_, ?_⟩⟩
  · unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact hcop.symm
  · exact_mod_cast Nat.div_pos hpw.le hw'
  · exact_mod_cast (Nat.div_le_div_right hp : p / gtW w ≤ 2 * X m / gtW w)

theorem slots_of_trunc {w m n p : ℕ} (hw : gtW w ≤ m) (hn : n ≤ 2 * X m)
    (hpn : p ≤ n) (hp : truncTheta m p ≠ 0) (hq : truncTheta m (n - p) ≠ 0) :
    ((p % gtW w, (n - p) % gtW w), ((p / gtW w : ℕ) : ℤ)) ∈ slots w m n := by
  obtain ⟨hb, hx⟩ := member_of_trunc hw (hpn.trans hn) hp
  obtain ⟨hc, hy⟩ := member_of_trunc hw ((Nat.sub_le _ _).trans hn) hq
  have hz : (p % gtW w, (n - p) % gtW w) ∈ unitPairs w n := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb, hc⟩, ?_⟩
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_sub_of_le hpn]
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hz, hx⟩, ?_⟩
  have hu : (gtW w : ℤ) * ((p / gtW w : ℕ) : ℤ) + ((p % gtW w : ℕ) : ℤ) = p := by
    exact_mod_cast Nat.div_add_mod p (gtW w)
  have hv : (gtW w : ℤ) * (((n - p) / gtW w : ℕ) : ℤ) +
      (((n - p) % gtW w : ℕ) : ℤ) = ((n - p : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_add_mod (n - p) (gtW w)
  rw [Nat.cast_sub hpn] at hv
  have ht := time_spec hz
  rw [Nat.cast_add] at ht
  have eq : time w (p % gtW w, (n - p) % gtW w) n - ((p / gtW w : ℕ) : ℤ) =
      (((n - p) / gtW w : ℕ) : ℤ) := by
    have hW : 0 < gtW w := TZPS.primorial_pos w
    apply mul_left_cancel₀ (show (gtW w : ℤ) ≠ 0 by positivity)
    dsimp only at ht
    linarith
  exact eq.symm ▸ hy


theorem slots_sum {w m n : ℕ} (hw : gtW w ≤ m) (hn : n ≤ 2 * X m)
    (F : ℕ → ℕ → ℝ) (hF : ∀ p q, truncTheta m p = 0 ∨ truncTheta m q = 0 → F p q = 0) :
    (∑ p ∈ range (n + 1), F p (n - p)) =
      ∑ z ∈ unitPairs w n, ∑ x ∈ seg (H w m),
        if time w z n - x ∈ seg (H w m) then
          F (term w z.1 x) (term w z.2 (time w z n - x)) else 0 := by
  let g : (ℕ × ℕ) × ℤ → ℕ := fun u => term w u.1.1 u.2
  let f : (ℕ × ℕ) × ℤ → ℝ := fun u => F (g u) (term w u.1.2 (time w u.1 n - u.2))
  have hi : Set.InjOn g ↑(slots w m n) := by
    rintro ⟨z, x⟩ hx ⟨v, y⟩ hy hxy
    change term w z.1 x = term w v.1 y at hxy
    have eq := recover (z := z) (x := x) hx
    rw [hxy, recover (z := v) (x := y) hy] at eq
    exact eq.symm
  have hm : Set.MapsTo g ↑(slots w m n) ↑(range (n + 1)) := by
    rintro ⟨z, x⟩ hx
    have h := terms_add (z := z) (x := x) hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le.intro h))
  have he : ∑ u ∈ slots w m n, f u = ∑ p ∈ range (n + 1), F p (n - p) := by
    refine sum_of_injOn g hi hm ?_ ?_
    · intro p hp hp'
      apply hF
      by_contra! h
      exact hp' ⟨_, slots_of_trunc hw hn (Nat.le_of_lt_succ (mem_range.mp hp)) h.1 h.2,
        Nat.div_add_mod _ _⟩
    · rintro ⟨z, x⟩ hx
      have h := terms_add (z := z) (x := x) hx
      have hh : n - term w z.1 x = term w z.2 (time w z n - x) := by omega
      dsimp only [f, g]
      rw [hh]
  rw [← he, slots, sum_filter, sum_product]

end
end GBDiag.Row
