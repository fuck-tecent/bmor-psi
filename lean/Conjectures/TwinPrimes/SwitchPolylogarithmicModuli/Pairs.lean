import Conjectures.TwinPrimes.SwitchPolylogarithmicModuli.Fibers

open Finset Real

namespace ChenSwitch

def pairs (X : ℕ) := ((Icc 2 X).product (Icc 2 X)).filter fun v =>
  v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ X < 2*(v.1*v.2) ∧ v.1*v.2 ≤ X ∧
  X^47 ≤ v.1^100 ∧ v.1^100 ≤ X^49

private def rows (X : ℕ) := (Icc 2 X).filter fun r =>
  r.Prime ∧ X^47 ≤ r^100 ∧ r^100 ≤ X^49

private theorem belongs {X r q : ℕ} (hr : r ∈ rows X) :
    (r,q) ∈ pairs X ↔ q ∈ interval X r := by
  obtain ⟨hrI,hrp,hrlo,hrhi⟩ := mem_filter.mp hr
  have hr2 := (mem_Icc.mp hrI).1
  have hr0 : 0 < r := by omega
  have h2r : 0 < 2*r := by positivity
  simp only [pairs, interval, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨_,_,hp,hlt,hlo,hhi,_⟩
    exact ⟨⟨max_lt hlt ((Nat.div_lt_iff_lt_mul h2r).mpr (by simpa [mul_comm, mul_assoc,
      mul_left_comm] using hlo)), (Nat.le_div_iff_mul_le hr0).mpr (by simpa [mul_comm] using hhi)⟩,hp⟩
  · rintro ⟨⟨hlo,hhi⟩,hp⟩
    obtain ⟨hrq,hXq⟩ := max_lt_iff.mp hlo
    exact ⟨mem_product.mpr ⟨hrI,mem_Icc.mpr ⟨hp.two_le, hhi.trans (Nat.div_le_self _ _)⟩⟩,
      hrp,hp,hrq, by simpa [mul_comm, mul_assoc, mul_left_comm] using (Nat.div_lt_iff_lt_mul h2r).mp hXq,
      by simpa [mul_comm] using (Nat.le_div_iff_mul_le hr0).mp hhi,hrlo,hrhi⟩

private theorem by_row (X : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (((pairs X).filter (fun v => P v.1 v.2)).card : ℝ) =
      ∑ r ∈ rows X, (((interval X r).filter (P r)).card : ℝ) := by
  classical
  let S := (pairs X).filter (fun v => P v.1 v.2)
  have hmap : Set.MapsTo (fun v : ℕ × ℕ => v.1) (↑S : Set (ℕ × ℕ)) (↑(rows X) : Set ℕ) := by
    intro v hv
    obtain ⟨hm,hp,hr⟩ := mem_filter.mp (mem_filter.mp hv).1
    exact mem_filter.mpr ⟨(mem_product.mp hm).1,hp,hr.2.2.2.2⟩
  have hh (r : ℕ) (hr : r ∈ rows X) :
      (S.filter fun v => v.1 = r).card = ((interval X r).filter (P r)).card := by
    refine card_bij' (fun v _ => v.2) (fun q _ => (r,q)) ?_ ?_ ?_ ?_
    · rintro ⟨u,q⟩ hv
      obtain ⟨h,he⟩ := mem_filter.mp hv
      change u = r at he
      subst u
      obtain ⟨hv,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(belongs hr).mp hv,hp⟩
    · intro q hq
      obtain ⟨h,hp⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(belongs hr).mpr h,hp⟩,rfl⟩
    · rintro ⟨u,q⟩ hv
      have he : u = r := (mem_filter.mp hv).2
      simp [he]
    · intros; rfl
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  exact sum_congr rfl fun r hr => by rw [hh r hr]

private theorem rows_bound (X : ℕ) (hX : 1 ≤ X) : ((rows X).card : ℝ) ≤ Real.sqrt X := by
  have hs : rows X ⊆ Icc 1 X.sqrt := by
    intro r hr
    obtain ⟨hI,_,_,hhi⟩ := mem_filter.mp hr
    have h : (r^2)^50 ≤ X^50 := calc
      (r^2)^50 = r^100 := by rw [← pow_mul]
      _ ≤ X^49 := hhi
      _ ≤ X^50 := Nat.pow_le_pow_right (by omega) (by decide)
    exact mem_Icc.mpr ⟨by have := (mem_Icc.mp hI).1; omega, Nat.le_sqrt.mpr
      (by simpa [pow_two] using (Nat.pow_le_pow_iff_left (by decide : 50 ≠ 0)).mp h)⟩
  have hc : (rows X).card ≤ X.sqrt := by simpa [Nat.card_Icc] using card_le_card hs
  apply (Nat.cast_le.mpr hc).trans
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le X : X.sqrt^2 ≤ X)

-- The lower bound on r gives (X/r)^4 ≤ X^3, hence a square-root error of at most X^(3/8).
private theorem cutoff_bound {X r : ℕ} (hX : 1 ≤ X) (hr : r ∈ rows X) :
    Real.sqrt (X/r : ℕ) ≤ (X:ℝ) ^ (3/8 : ℝ) := by
  obtain ⟨_,_,hlo,_⟩ := mem_filter.mp hr
  have hl : X^25 ≤ (r^4)^25 := calc
    X^25 ≤ X^47 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ r^100 := hlo
    _ = (r^4)^25 := by rw [← pow_mul]
  have hxr := (Nat.pow_le_pow_iff_left (by decide : 25 ≠ 0)).mp hl
  have hq : (X/r)^4 ≤ X^3 := by
    apply Nat.le_of_mul_le_mul_right (c := X) _ (by omega)
    calc
      (X/r)^4 * X ≤ (X/r)^4 * r^4 := Nat.mul_le_mul_left _ hxr
      _ = (X/r*r)^4 := (mul_pow _ _ _).symm
      _ ≤ X^4 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
      _ = X^3 * X := by ring
  have hx : 0 ≤ (X:ℝ) := by positivity
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (Real.rpow_nonneg hx _)
  calc
    Real.sqrt (X/r : ℕ) ^ 8 = (Real.sqrt (X/r : ℕ)^2)^4 := by ring
    _ = ((X/r : ℕ):ℝ)^4 := by rw [Real.sq_sqrt (by positivity)]
    _ ≤ (X:ℝ)^3 := by exact_mod_cast hq
    _ = ((X:ℝ)^(3/8 : ℝ))^8 := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hx]
      norm_num

theorem modulus_discrepancy :
    ∃ K : ℝ, 0 < K ∧ ∀ X d : ℕ, 1 ≤ X → 0 < d → d ≤ X → Odd d →
    |(((pairs X).filter (fun v => (v.1*v.2) % d = 2 % d)).card : ℝ) -
      (((pairs X).filter (fun v => Nat.Coprime (v.1*v.2) d)).card : ℝ) / d.totient| ≤
      K * (X:ℝ)^(7/8 : ℝ) * (1 + Real.log (2*(X:ℝ)*X)^2) := by
  obtain ⟨K,hK,h⟩ := row_discrepancy
  refine ⟨K,hK,?_⟩
  intro X d hX hd hdX hodd
  rw [by_row X (fun r q => (r*q) % d = 2 % d), by_row X (fun r q => (r*q).Coprime d), sum_div,
    ← sum_sub_distrib]
  let L := 1 + Real.log (2*(X:ℝ)*X)^2
  apply (abs_sum_le_sum_abs _ _).trans
  have h1 : ∀ r ∈ rows X, |((target X r d).card : ℝ) - (reduced X r d).card / d.totient| ≤
      K * (X:ℝ)^(3/8:ℝ) * L := by
    intro r hr
    exact (h X r d hd hdX hodd).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cutoff_bound hX hr) hK.le) (by positivity))
  apply (sum_le_sum h1).trans
  rw [sum_const, nsmul_eq_mul]
  have he : Real.sqrt X * (X:ℝ)^(3/8:ℝ) = (X:ℝ)^(7/8:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by exact_mod_cast (show 0 < X by omega))]
    norm_num
  calc
    _ ≤ Real.sqrt X * (K * (X:ℝ)^(3/8:ℝ) * L) := by
      apply mul_le_mul_of_nonneg_right (rows_bound X hX)
      dsimp [L]; positivity
    _ = _ := by dsimp [L]; rw [← he]; ring

end ChenSwitch
