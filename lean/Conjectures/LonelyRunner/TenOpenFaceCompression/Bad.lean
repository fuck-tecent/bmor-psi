import Conjectures.LonelyRunner.TenOpenFaceCompression.Defs
open Finset
namespace TFace

theorem badOne (y : ℚ) :
    bad 1 y = if (1:ℚ)/20 < Int.fract y ∧ Int.fract y < 19/20 then 0 else 1 := by
  have h := Int.fract_nonneg y
  have g := Int.fract_lt_one y
  unfold Int.fract at h g ⊢
  simp only [bad, Nat.cast_one, one_mul]
  have a : ⌊y + 1 / 20⌋ = if y - ⌊y⌋ < 19/20 then ⌊y⌋ else ⌊y⌋ + 1 := by
    split <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith
  have b : ⌊1 / 20 - y⌋ = if 1/20 < y - ⌊y⌋ then -⌊y⌋ - 1 else -⌊y⌋ := by
    split <;> apply Int.floor_eq_iff.mpr <;> push_cast <;> constructor <;> linarith
  rw [a,b]
  split_ifs <;> first | omega | linarith | grind

private lemma exactBlock (y : ℚ) {p : ℕ} (hp : 0 < p) :
    (∑ i ∈ range p, bad 1 (y + (i:ℚ)/p)) = bad p y := by
  have hpq : (0:ℚ)<p := by exact_mod_cast hp
  have first : (∑ i ∈ range p, ⌊y + (i:ℚ)/p + 1/20⌋) =
      ⌊(p:ℚ) * (y + 1/20)⌋ := by
    rw [← Int.sum_floor_add_div]
    exact sum_congr rfl fun i _ => by rw [add_right_comm]
  have second : (∑ i ∈ range p, ⌊1/20 - (y + (i:ℚ)/p)⌋) =
      ⌊(p:ℚ) * (1/20-y)⌋ + 1 - p := by
    rw [← sum_range_reflect (fun i => ⌊1/20 - (y + (i:ℚ)/p)⌋)]
    calc
      _ = ∑ i ∈ range p, ⌊(1/20-y + 1/(p:ℚ) - 1) + (i:ℚ)/p⌋ := by
        refine sum_congr rfl fun i hi => ?_
        have lt := mem_range.mp hi
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        congr 1
        field_simp
        ring
      _ = _ := by
        rw [Int.sum_floor_add_div, show (p:ℚ)*(1/20-y+1/p-1) = p*(1/20-y)+1-p by
          field_simp, Int.floor_sub_natCast, Int.floor_add_one]
  simp only [bad, Nat.cast_one, one_mul, sum_add_distrib, first, second, sum_const,
    card_range, nsmul_eq_mul, mul_one]
  ring

private lemma blocks (p b : ℕ) (hp : 0<p) (hc : Nat.Coprime p b) (y : ℚ) (m : ℕ) :
    (∑ k ∈ range (m*p), bad 1 (y + (k:ℚ)*b/p)) = (m:ℤ)*bad p y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    rw [← exactBlock y hp]
    refine Finset.sum_bij (fun k _ => k*b % p) ?_ ?_ ?_ ?_
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
    · intro i hi j hj e
      have he := Nat.ModEq.cancel_right_of_coprime hc (show i*b ≡ j*b [MOD p] from e)
      exact he.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
    · intro j hj
      obtain ⟨i,hi,e⟩ := Nat.exists_mul_mod_eq_of_coprime j hc.symm hp.ne'
      rw [Nat.mul_comm, Nat.mod_eq_of_lt (mem_range.mp hj)] at e
      exact ⟨i, mem_range.mpr hi,e⟩
    · intro i _
      have he : ((i*b % p:ℕ):ℚ) + p*((i*b/p:ℕ):ℚ) = i*(b:ℚ) := by
        exact_mod_cast Nat.mod_add_div (i*b) p
      have hq : 0 < (p:ℚ) := by exact_mod_cast hp
      have e : y + ((m*p+i:ℕ):ℚ)*b/p =
          y + ((i*b % p:ℕ):ℚ)/p + ((m*b+i*b/p:ℕ):ℚ) := by
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
        field_simp
        linear_combination -he
      rw [badOne, badOne, e, Int.fract_add_natCast]

theorem badSum (h a : ℕ) (y : ℚ) (hh : 0<h) :
    let p := h / Nat.gcd h a
    (∑ k ∈ range h, bad 1 (y + (k:ℚ)*a/h)) = ((h / p:ℕ):ℤ) * bad p y := by
  intro p
  let g := Nat.gcd h a
  let b := a / g
  have hg : 0<g := Nat.gcd_pos_of_pos_left a hh
  have he : p*g=h := Nat.div_mul_cancel (Nat.gcd_dvd_left h a)
  have hb : b*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_right h a)
  have hp : 0<p := Nat.pos_of_ne_zero (by intro hz;rw [hz,zero_mul] at he;omega)
  have hc : Nat.Coprime p b := Nat.coprime_div_gcd_div_gcd hg
  have e (k : ℕ) : (k:ℚ)*a/h = (k:ℚ)*b/p := by
    rw [← he, ← hb, Nat.cast_mul, Nat.cast_mul]
    field_simp
  simp_rw [e]
  rw [← he,Nat.mul_div_cancel_left _ hp, Nat.mul_comm p g]
  exact blocks p b hp hc y g

theorem badBound (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (i : Fin 10) (hh : 0<h) :
    10 * (∑ k ∈ range h, bad 1 (x h a φ i k)) ≤ (h:ℤ) + 10 * ((h / d h a i : ℕ) : ℤ) := by
  unfold x
  rw [badSum h (a i) (φ i) hh]
  let p := d h a i
  have bound : 10 * bad p (φ i) ≤ (p:ℤ)+10 := by
    unfold bad
    apply (Int.cast_le (R := ℚ)).mp
    push_cast
    linarith [Int.floor_le ((p:ℚ)*(φ i+1/20)), Int.floor_le ((p:ℚ)*(1/20-φ i))]
  have hv := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg (h/p))
  have hm : ((h/p:ℕ):ℤ)*p ≤ h := by exact_mod_cast Nat.div_mul_le_self h p
  change 10 * (((h/p:ℕ):ℤ)*bad p (φ i)) ≤ h + 10*((h/p:ℕ):ℤ)
  linarith only [hv,hm]

end TFace
