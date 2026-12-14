import Mathlib
import Conjectures.LonelyRunner.PinnedFaceBranchCertificate

namespace TFace

/-- The integral numerator property is closed under taking gcds by Bézout.
Adapted from PinnedBranch.time_num to a list containing only pinned speeds. -/
private lemma numerator (a e : Fin 9 → ℕ) (t : ℝ) (ht : 0 < t)
    (hf : ∀ i, Int.fract ((a i : ℝ) * t) = (e i : ℝ) / 20) :
    ∃ K : ℕ, (20 * (((List.ofFn a).foldl Nat.gcd 0 : ℕ) : ℝ)) * t = (K : ℝ) := by
  let P (n : ℕ) := ∃ z : ℤ, (20 * (n : ℝ)) * t = (z : ℝ)
  have h : P ((List.ofFn a).foldl Nat.gcd 0) := by
    refine PinnedBranch.gcd_closed P ?_ _ _ ⟨0, by simp⟩ ?_
    · rintro x y ⟨z,hz⟩ ⟨q,hq⟩
      refine ⟨z * Nat.gcdA x y + q * Nat.gcdB x y, ?_⟩
      have he : ((x.gcd y : ℕ) : ℝ) =
          x * (Nat.gcdA x y : ℝ) + y * (Nat.gcdB x y : ℝ) := by
        exact_mod_cast Nat.gcd_eq_gcd_ab x y
      rw [he]
      push_cast
      rw [← hz, ← hq]
      ring
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      refine ⟨(e i : ℤ) + 20 * ⌊(a i : ℝ) * t⌋, ?_⟩
      have hs := hf i
      unfold Int.fract at hs
      push_cast
      linarith
  obtain ⟨z,hz⟩ := h
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by rw [← hz]; positivity
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast,
    Int.toNat_of_nonneg (by exact_mod_cast hz0 : 0 ≤ z)]⟩

private lemma freeEquiv (w g c j : ℕ) :
    let y := Int.fract ((c : ℚ) * w / (20 * g) + (j : ℚ) * w / g)
    let x := Int.fract ((w : ℝ) * (((c + 20 * j : ℕ) : ℝ) / (20 * g)))
    (1 / 20 < y ∧ y < 19 / 20) ↔ (1 / 20 < x ∧ x < 19 / 20) := by
  intro y x
  have eq : (y : ℝ) = x := by
    unfold y x
    rw [Rat.cast_fract]
    push_cast
    congr 1
    ring
  rw [← eq]
  have e : (1 / 20 < y ∧ y < 19 / 20) ↔
      (((1/20 : ℚ) : ℝ) < (y:ℝ) ∧ (y:ℝ) < ((19/20:ℚ):ℝ)) := by
    rw [Rat.cast_lt, Rat.cast_lt]
  push_cast at e
  exact e

private lemma fixedEquiv {w g c j b : ℕ} (hg : 0 < g) (hd : g ∣ w) :
    Int.fract ((w : ℝ) * (((c + 20 * j : ℕ) : ℝ) / (20 * g))) = (b:ℝ) / 20 ↔
      (c * (w / g)) % 20 = b := by
  have eq : (w : ℝ) * (((c + 20 * j : ℕ) : ℝ) / (20 * g)) =
      (((c + 20 * j)*w : ℕ) : ℝ) / ((20 * g : ℕ) : ℝ) := by
    push_cast
    ring
  rw [eq, Int.fract_div_natCast_eq_div_natCast_mod]
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact PinnedBranch.grid_fixed hg hd

theorem pinned : (by
  classical
  exact
    ∀ (pinned eps : Fin 9 → ℕ) (v : Fin 10 → ℕ),
    (∀ i, 0 < pinned i ∧ (eps i = 1 ∨ eps i = 19)) → (∀ i, 0 < v i) →
    let g := (List.ofFn pinned).foldl Nat.gcd 0
    let valid : ℕ → Prop := fun c => 0 < c ∧ c < 20 ∧
      ∀ i, (c * (pinned i / g)) % 20 = eps i
    let time : ℕ → ℕ → ℝ := fun c j =>
      (((c + 20 * j : ℕ) : ℝ) / (20 * (g : ℝ)))
    let target : ℝ → Prop := fun t =>
      0 < t ∧ t < 1 ∧
      (∀ i, Int.fract ((pinned i : ℝ) * t) = (eps i : ℝ) / 20) ∧
      ∀ i, (1 : ℝ) / 20 < Int.fract ((v i : ℝ) * t) ∧
        Int.fract ((v i : ℝ) * t) < (19 : ℝ) / 20
    let phase : ℕ → Fin 10 → ℚ := fun c i =>
      (c : ℚ) * (v i : ℚ) / (20 * (g : ℚ))
    let h := g
    let a := v
    let onGrid : ℕ → ℕ → Prop := fun c j => j < h ∧
      ∀ i, let y := Int.fract (phase c i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
           (1 : ℚ) / 20 < y ∧ y < (19 : ℚ) / 20
    0 < h ∧
    ((∃ t : ℝ, target t) ↔ ∃ c j, valid c ∧ onGrid c j) ∧
    (∀ c j, valid c → onGrid c j → target (time c j))) := by
  intro a e v ha _ g valid time target phase h speeds onGrid
  have hd (i : Fin 9) : g ∣ a i :=
    PinnedBranch.gcd_dvd _ _ _ (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (hd 0) (ha 0).1
  have ht : (0 : ℝ) < 20 * g := by positivity
  have back (c j : ℕ) (hc : valid c) (hj : onGrid c j) : target (time c j) := by
    obtain ⟨cp, cm, hv⟩ := hc
    obtain ⟨jp, hj⟩ := hj
    change j < g at jp
    refine ⟨?_, ?_, fun i => (fixedEquiv hg (hd i)).mpr (hv i),
      fun i => (freeEquiv (v i) g c j).mp (hj i)⟩
    · unfold time
      positivity
    · apply (div_lt_one ht).mpr
      exact_mod_cast (show c + 20 * j < 20 * g by omega)
  refine ⟨hg, ⟨?_, ?_⟩, back⟩
  · rintro ⟨t, ht0, ht1, hf, ho⟩
    obtain ⟨K, hK⟩ := numerator a e t ht0 hf
    change 20 * (g : ℝ) * t = K at hK
    have hk : K < 20 * g := by
      have hr : (K : ℝ) < 20 * g := by rw [← hK]; exact mul_lt_of_lt_one_right ht ht1
      exact_mod_cast hr
    have eq : t = time (K % 20) (K / 20) := by
      unfold time
      rw [Nat.mod_add_div, ← hK, mul_comm _ t, mul_div_cancel_right₀ _ ht.ne']
    rw [eq] at hf ho
    have validEq (i : Fin 9) : (K % 20 * (a i / g)) % 20 = e i :=
      (fixedEquiv (j := K / 20) hg (hd i)).mp (hf i)
    have hcp : 0 < K % 20 := by
      by_contra! hz
      have h0 := validEq 0
      rw [show K % 20 = 0 by omega, zero_mul, Nat.zero_mod] at h0
      have := (ha 0).2
      omega
    exact ⟨K % 20, K / 20, ⟨hcp, Nat.mod_lt _ (by decide), validEq⟩,
      show K / 20 < g by omega, fun i => (freeEquiv (v i) g _ _).mpr (ho i)⟩
  · rintro ⟨c,j,hc,hj⟩
    exact ⟨_, back c j hc hj⟩

end TFace
