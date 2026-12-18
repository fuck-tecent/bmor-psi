import Mathlib

/-!
Indices in one congruence class of the wheel give the sequence
x = 120125 + 6u + 30030i. Each leaf certifies a divisor of x or
of its complement, using precomputed offsets and a common slope.
The checks only need soundness of the bits actually set.
-/

namespace GoldbachBoard

def count (n r s w : ℕ) : ℕ :=
  ((Finset.range w).filter (fun i =>
    (6 * (s + i) + r).Prime ∧ (n - (6 * (s + i) + r)).Prime)).card

def value (u i : ℕ) : ℕ := 30030 * i + 120125 + 6 * u

def lit (u i : ℕ) : Prop := (value u i).Prime ∧ (13679709952 - value u i).Prime

inductive Screen where
  | leaf (p a b c e : ℕ)
  | high (p b c : ℕ)
  | join (l r : Screen)

namespace Screen

def quality (p b c : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p ≤ 116960) && decide (5005 * c ≤ b) &&
    (30030 * c % p == 6 % p) && ((30030 * b + 120125) % p == 13679709952 % p)

def valid : Screen → Bool
  | leaf p a b c _ => quality p b c && decide (5005 * c ≤ a) &&
      ((30030 * a + 120125) % p == 0)
  | high p b c => quality p b c
  | join l h => valid l && valid h

def offset (p a c u : ℕ) : ℕ := Nat.mod (Nat.sub a (Nat.mul c u)) p

def repeatBits (p e x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) x
    (fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft p i))) e

theorem repeat_more (p e x : ℕ) : repeatBits p (e + 1) x =
    repeatBits p e x ||| (repeatBits p e x <<< (p <<< e)) := rfl

/- This gcd test can only suppress bits. Its efficiency does not
affect the validity of the resulting upper bound. -/
def probe (u i : ℕ) : ℕ :=
  let x := Nat.add (Nat.mul 30030 i) (Nat.add 120125 (Nat.mul 6 u))
  cond (Nat.beq (Nat.gcd (Nat.mul x (Nat.sub 13679709952 x)) 3265056774166513905210418033034396841020662065098228037313767554828111052729978443641991941464913720266038259852572669858198254954202544454715380498475441503893788565400669656523668493043565605826578580626199453612040568344519752704610188855865414808164985815359531384779982812522906586556483994682484258291731067851005639431110113923200168605986316673317415844200549958257164332189111635800886412346763534648520985) 1)
    (Nat.shiftLeft 1 i) 0

def pair (u p b c : ℕ) : ℕ :=
  let i := offset p b c u
  Nat.lor (probe u i) (probe u (Nat.add p i))

noncomputable def mask (u : ℕ) : Screen → ℕ :=
  Screen.rec (motive := fun _ => ℕ)
    (fun p a b c e => repeatBits p e (Nat.lor
      (Nat.shiftLeft 1 (offset p a c u)) (Nat.shiftLeft 1 (offset p b c u))))
    (pair u)
    (fun _ _ x y => Nat.lor x y)

theorem mask_leaf (u p a b c e : ℕ) : mask u (leaf p a b c e) =
    repeatBits p e ((1 <<< offset p a c u) ||| (1 <<< offset p b c u)) := rfl

theorem mask_join (u : ℕ) (l h : Screen) : mask u (join l h) =
    mask u l ||| mask u h := rfl

theorem mask_high (u p b c : ℕ) : mask u (high p b c) = pair u p b c := rfl

theorem probe_at {u j i : ℕ} (h : (probe u j).testBit i = true) : i = j := by
  unfold probe at h
  dsimp only at h
  generalize Nat.beq _ 1 = v at h
  cases v
  · simp at h
  · change ((1 : ℕ) <<< j).testBit i = true at h
    simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using h

theorem repeated {p e x i : ℕ} (h : (repeatBits p e x).testBit i = true) :
    ∃ j ≤ i, x.testBit j = true ∧ i ≡ j [MOD p] := by
  induction e generalizing i with
  | zero => exact ⟨i, le_rfl, h, Nat.ModEq.refl _⟩
  | succ e ih =>
    rw [repeat_more, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hi, h⟩
    · exact ih h
    obtain ⟨j, hj, hx, hmod⟩ := ih h
    refine ⟨j, hj.trans (Nat.sub_le _ _), hx, Nat.ModEq.trans ?_ hmod⟩
    symm
    apply (Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
    rw [Nat.sub_sub_self hi, Nat.shiftLeft_eq]
    exact dvd_mul_right _ _

theorem align {p a c u i : ℕ} (hu : u < 5005) (ha : 5005 * c ≤ a)
    (hc : 30030 * c ≡ 6 [MOD p]) (hi : i ≡ offset p a c u [MOD p]) :
    value u i ≡ 30030 * a + 120125 [MOD p] := by
  have hcu : c * u ≤ a := by
    rw [Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right c hu.le) ha
  have h1 : i ≡ a - c * u [MOD p] := hi.trans (Nat.mod_modEq _ _)
  have h2 := (h1.mul_left 30030).add (hc.mul_right u).symm
  rw [Nat.mul_assoc, ← Nat.mul_add, Nat.sub_add_cancel hcu] at h2
  unfold value
  rw [Nat.add_right_comm]
  exact h2.add_right _

theorem sound {t : Screen} (hv : t.valid = true) {u i : ℕ}
    (hu : u < 5005) (hi : i < 143010) (hl : lit u i) :
    (t.mask u).testBit i = false := by
  have hx : 116960 < value u i := by unfold value; omega
  have hy : 116960 < 13679709952 - value u i := by unfold value; omega
  have hright {p b c : ℕ} (h : quality p b c = true)
      (hb : i ≡ offset p b c u [MOD p]) : False := by
    simp only [quality, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp, hm⟩, hbc⟩, hc⟩, hn⟩ := h
    have hd := (align hu hbc hc hb).trans (show 30030 * b + 120125 ≡ 13679709952 [MOD p] from hn)
    exact (ne_of_lt (lt_of_le_of_lt hm hy)) ((Nat.dvd_prime_two_le hl.2 hp).mp hd.dvd')
  induction t with
  | join l h il ih =>
    rw [valid, Bool.and_eq_true] at hv
    rw [mask_join, Nat.testBit_or, il hv.1, ih hv.2]
    rfl
  | high p b c =>
    rw [mask_high]
    by_contra! h
    replace h := Bool.eq_true_of_not_eq_false h
    change (probe u (offset p b c u) ||| probe u (p + offset p b c u)).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    apply hright (p := p) (b := b) (c := c) hv
    rcases h with h | h
    · rw [probe_at h]
    · rw [probe_at h, Nat.add_comm p]
      exact Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  | leaf p a b c e =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    obtain ⟨⟨hqual, ha⟩, hz⟩ := hv
    rw [mask_leaf]
    by_contra! h
    replace h := Bool.eq_true_of_not_eq_false h
    obtain ⟨j, _, hj, hmod⟩ := repeated h
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with h | h
    · subst j
      simp only [quality, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqual
      obtain ⟨⟨⟨⟨hp, hm⟩, _⟩, hc⟩, _⟩ := hqual
      have hd := (align hu ha hc hmod).trans
        (show 30030 * a + 120125 ≡ 0 [MOD p] by rw [Nat.ModEq, Nat.zero_mod, hz])
      exact (ne_of_lt (lt_of_le_of_lt hm hx))
        ((Nat.dvd_prime_two_le hl.1 hp).mp (Nat.modEq_zero_iff_dvd.mp hd))
    · subst j
      exact hright hqual hmod

end Screen

end GoldbachBoard
