import Mathlib

namespace RunnerShiftLocal

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K]

private theorem near (x r : K) :
    min (Int.fract x) (1 - Int.fract x) ≤ r ↔
      ∃ z : ℤ, |x - z| ≤ r := by
  constructor
  · intro h
    rcases min_le_iff.mp h with h | h
    · exact ⟨⌊x⌋, by rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]; exact h⟩
    · refine ⟨⌊x⌋+1, ?_⟩
      rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one x))]
      unfold Int.fract at h
      linarith
  · rintro ⟨z, hz⟩
    rcases abs_le.mp hz with ⟨h₁,h₂⟩
    rcases le_or_gt z ⌊x⌋ with h|h
    · apply min_le_of_left_le
      have h' : (z : K) ≤ ⌊x⌋ := by exact_mod_cast h
      unfold Int.fract
      linarith
    · apply min_le_of_right_le
      have h' : (⌊x⌋ : K) + 1 ≤ z := by exact_mod_cast (show ⌊x⌋ + 1 ≤ z by omega)
      unfold Int.fract
      linarith

private theorem grid {p v w a b : ℕ} {e l : ℤ} (hp : p.Prime) (hw : ¬ p ∣ w)
    (hv : (a : ℤ) * v - e * b * w = (p : ℤ) * l) (j : ℤ) :
    ∃ x : Fin p, ∃ y z : ℤ,
      (w : ℤ)*x.val - (a : ℤ)*j = (p : ℤ)*y ∧
      (v : ℤ)*x.val - e*b*j = (p : ℤ)*z := by
  have hc := Nat.gcd_eq_gcd_ab w p
  rw [(hp.coprime_iff_not_dvd.mpr hw).symm.gcd_eq_one, Nat.cast_one] at hc
  let H := w.gcdA p * j
  let d := ((a : ℤ) * H) / p
  have pp : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  let x : Fin p := ⟨((a : ℤ) * H % p).toNat, by
    have := Int.emod_lt_of_pos ((a : ℤ)*H) pp
    omega⟩
  have hx : (x.val : ℤ) = (a : ℤ)*H - p*d := by
    dsimp [x,d]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pp.ne')]
    linear_combination Int.emod_add_mul_ediv ((a : ℤ)*H) p
  refine ⟨x, -((a : ℤ)*w.gcdB p*j) - w*d, l*H - e*b*w.gcdB p*j - v*d, ?_, ?_⟩
  · rw [hx]
    unfold H
    linear_combination - (a : ℤ)*j * hc
  · rw [hx]
    unfold H
    linear_combination (w.gcdA p*j) * hv - (e*b*j) * hc

private theorem interval {N p a : ℕ} (hn : 0 < N) (hp : 0 < p) (ha : 0 < a)
    (z : K) :
    ∃ J : ℤ, ∀ i : ℕ, i < 2*p/(N*a) →
      |((a : K) * ((J : K) + i) + z) / p| ≤ 1/(N : K) := by
  let c := (-(p:K)/N-z)/a
  refine ⟨⌈c⌉, ?_⟩
  intro i hi
  have pa : 0 < (a : K) := by positivity
  have pn : 0 < (N : K) := by positivity
  have pp : 0 < (p : K) := by positivity
  have hc : c * a = -(p:K)/N-z := div_mul_cancel₀ _ pa.ne'
  have low := mul_le_mul_of_nonneg_right (Int.le_ceil c) pa.le
  have up := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one c) pa
  have ih : (i+1)*(N*a) ≤ 2*p :=
    (Nat.mul_le_mul_right _ hi).trans (Nat.div_mul_le_self _ _)
  have ih' : ((i : K)+1)*((N : K)*a) ≤ 2*p := by exact_mod_cast ih
  have ih'' : ((i : K)+1)*a ≤ 2*p/(N:K) := by
    apply (le_div_iff₀ pn).mpr
    linarith
  rw [neg_div] at hc
  rw [mul_div_assoc] at ih''
  have he : 1 / (N:K) * p = (p:K)/N := by ring
  rw [abs_le, le_div_iff₀ pp, div_le_iff₀ pp]
  constructor
  · rw [neg_mul, he]
    have hia : 0 ≤ (i : K)*a := by positivity
    linarith
  · rw [he]
    linarith

private theorem center {a b : ℕ} {e : ℤ} (hab : a.Coprime b)
    (he : e = 1 ∨ e = -1) (z : ℤ) : ∃ r t : ℤ, (a : ℤ)*r - e*b*t = z := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  refine ⟨a.gcdA b*z, -e*a.gcdB b*z, ?_⟩
  rcases he with rfl|rfl <;> linear_combination -z * h

private theorem uniqueIndex {N p a w : ℕ} (hn : 20 ≤ N) (hp : p.Prime)
    (ha : 0 < a) (hap : a < p) (J : ℤ)
    (x : ℕ → Fin p) (y : ℕ → ℤ)
    (hy : ∀ i, (w : ℤ)*(x i).val - (a : ℤ)*(J+i) = (p : ℤ)* y i) :
    Set.InjOn x (↑(Finset.range (2*p/(N*a))) : Set ℕ) := by
  intro i hi j hj hij
  have h := hy i
  rw [hij] at h
  have heq : (a : ℤ)*j - (a : ℤ)*i = (p : ℤ)*(y i - y j) := by
    linear_combination h - hy j
  have hm : a*i ≡ a*j [MOD p] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    push_cast
    exact ⟨_, heq⟩
  have hpa := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hap)
  have hbound : 2*p/(N*a) ≤ p := by
    have hn' : 2 ≤ N*a := by nlinarith
    have hle := Nat.div_mul_le_self (2*p) (N*a)
    exact Nat.le_of_mul_le_mul_right (hle.trans (by nlinarith : 2*p ≤ p*(N*a))) (by omega)
  exact (Nat.ModEq.cancel_left_of_coprime hpa.gcd_eq_one hm).eq_of_lt_of_lt
    ((Finset.mem_range.mp hi).trans_le hbound) ((Finset.mem_range.mp hj).trans_le hbound)

end RunnerShiftLocal

open RunnerShiftLocal in
theorem Conjectures.LonelyRunner.CommonBadShiftsAtCoprimeRatios : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ N p : ℕ, 20 ≤ N → p.Prime → N ^ 2 < p →
    ∀ s : ℝ,
    let rel := fun (v w a b : ℕ) =>
      0 < b ∧ b ≤ a ∧ a < p ∧ Nat.Coprime a b ∧
      ∃ ε l : ℤ, (ε = 1 ∨ ε = -1) ∧
        (a : ℤ) * v - ε * b * w = (p : ℤ) * l ∧
        ρ ((l : ℝ) * s) ≤ ((a : ℝ) - b) / N
    let bad := fun (v : ℕ) (x : Fin p) =>
      ρ ((v : ℝ) * ((x.val : ℝ) + s) / p) ≤ 1 / (N : ℝ)
    ∀ v w a b : ℕ, ¬ p ∣ v → ¬ p ∣ w → rel v w a b →
      2 * p / (N * a) ≤ (Finset.univ.filter (fun x => bad v x ∧ bad w x)).card) := by
  classical
  intro ρ N p hn hp _ s rel bad v w a b _ hw h
  rcases h with ⟨hb,hba,hap,hab,e,l,he,hl,hr⟩
  have ha : 0 < a := hb.trans_le hba
  have hn' : 0 < N := by omega
  obtain ⟨z,hz⟩ := (near _ _).mp hr
  obtain ⟨r,t,ht⟩ := center hab he z
  obtain ⟨J,hJ⟩ := interval hn' hp.pos ha ((w:ℝ)*s - p*(t:ℝ))
  choose x y q hx hq using fun i : ℕ => grid hp hw hl (J+i)
  rw [← Finset.card_range (2*p/(N*a))]
  apply Finset.card_le_card_of_injOn x _ (uniqueIndex hn hp ha hap J x y hx)
  intro i hi
  have hA : 0 < (a : ℝ) := by positivity
  have hP : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hN : 0 < (N : ℝ) := by positivity
  have hW : (w:ℝ)*(x i).val - (a:ℝ)*((J:ℝ)+i) = (p:ℝ)*(y i) := by
    exact_mod_cast hx i
  have hV : (v:ℝ)*(x i).val - (e:ℝ)*b*((J:ℝ)+i) = (p:ℝ)*(q i) := by
    exact_mod_cast hq i
  have hL : (a:ℝ)*v - (e:ℝ)*b*w = (p:ℝ)*l := by exact_mod_cast hl
  have hT : (a:ℝ)*r - (e:ℝ)*b*t = z := by exact_mod_cast ht
  let d := ((a:ℝ)*((J:ℝ)+i) + ((w:ℝ)*s-p*(t:ℝ)))/p
  have hd : |d| ≤ 1/(N:ℝ) := hJ i (Finset.mem_range.mp hi)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · apply (near _ _).mpr
    refine ⟨q i+r, ?_⟩
    have key : (a:ℝ)*((v:ℝ)*((x i).val+s)/p - ((q i+r : ℤ):ℝ)) =
        (e:ℝ)*b*d + ((l:ℝ)*s-z) := by
      rw [Int.cast_add]
      unfold d
      field_simp
      linear_combination (a:ℝ) * hV + s * hL - (p:ℝ) * hT
    apply (mul_le_mul_iff_right₀ hA).mp
    rw [← abs_of_pos hA, ← abs_mul, key, abs_of_pos hA]
    refine (abs_add_le _ _).trans ?_
    have ae : |(e:ℝ)| = 1 := by rcases he with rfl|rfl <;> simp
    rw [abs_mul, abs_mul, ae, one_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg b)) hz).trans ?_
    exact le_of_eq (by ring)
  · apply (near _ _).mpr
    refine ⟨y i+t, ?_⟩
    have key : (w:ℝ)*((x i).val+s)/p - ((y i+t : ℤ):ℝ) = d := by
      rw [Int.cast_add]
      unfold d
      field_simp
      linear_combination hW
    rw [key]
    exact hd
