import Mathlib
open Finset
namespace LichtmanTruncation
private lemma telescope (m n:ℕ) (hm:0 < m) (hn:m ≤ n) :
    (∑ j ∈ Ico m n,1/(j:ℝ)^2) ≤ 2/(m:ℝ)-2/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast (hm.trans_le hj)
    have hpos : (0:ℝ) < j := by linarith
    have hjp : 0 < (j:ℝ)+1 := by positivity
    have term : 1/(j:ℝ)^2 ≤ 2/(j:ℝ)-2/((j:ℝ)+1) := calc
      _ ≤ 2/((j:ℝ)*(j+1)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith only [mul_nonneg hpos.le (sub_nonneg.mpr h1)]
      _ = _ := by field_simp; ring
    rw [sum_Ico_succ_top hj,Nat.cast_succ]
    linarith only [ih,term]
private lemma absSum (m:ℕ) (hm:0 < m) (Z:ℝ) (hZ:0 ≤ Z) (s:Finset ℤ) :
    (∑ i ∈ s, if m ≤ i.natAbs then Z/(i.natAbs:ℝ)^2 else 0) ≤ 4*Z/m := by
  classical
  let b (n:ℕ) : ℝ := if m ≤ n then Z/(n:ℝ)^2 else 0
  have half (t:Finset ℤ) (hinj:Set.InjOn Int.natAbs (t:Set ℤ)) :
      (∑ i ∈ t,b i.natAbs) ≤ 2*Z/m := by
    let u := t.image Int.natAbs
    let R := u.sup id + m
    have hsub : u.filter (m ≤ ·) ⊆ Ico m R := by
      intro n hn
      obtain ⟨hu,hl⟩ := mem_filter.mp hn
      have hb : n ≤ u.sup id := le_sup (f:=id) hu
      exact mem_Ico.mpr ⟨hl, by dsimp only [R]; omega⟩
    calc
      _ = ∑ n ∈ u,b n := (sum_image hinj).symm
      _ = ∑ n ∈ u.filter (m ≤ ·),Z/(n:ℝ)^2 := by rw [sum_filter]
      _ ≤ ∑ n ∈ Ico m R,Z/(n:ℝ)^2 := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by positivity
      _ = Z*(∑ n ∈ Ico m R,1/(n:ℝ)^2) := by rw [mul_sum]; apply sum_congr rfl; intro n _; ring
      _ ≤ Z*(2/(m:ℝ)) := mul_le_mul_of_nonneg_left ((telescope m R hm (by dsimp only [R]; omega)).trans (sub_le_self _ (by positivity))) hZ
      _ = _ := by ring
  have hp := half (s.filter (fun i => 0 ≤ i)) (by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    rcases Int.natAbs_eq_natAbs_iff.mp h with h|h <;> omega)
  have hn := half (s.filter (fun i => ¬0 ≤ i)) (by
    intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    rcases Int.natAbs_eq_natAbs_iff.mp h with h|h <;> omega)
  change (∑ i ∈ s,b i.natAbs) ≤ _
  rw [←sum_filter_add_sum_filter_not s (fun i => 0 ≤ i) (fun i => b i.natAbs)]
  refine (add_le_add hp hn).trans_eq ?_
  ring
end LichtmanTruncation
open LichtmanTruncation
theorem Conjectures.Goldbach.AlpogeWangLichtmanUniformPoissonModeTruncation : (by
  classical
  exact
    ∀ (κ ω B : ℝ), 0 ≤ ω → ω < κ → 0 < B →
      ∀ C : ℕ → ℝ, (∀ k, 0 ≤ C k) →
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ (X p : ℝ) (F : ℝ → ℂ), 2 ≤ X → 0 < p →
          (∀ (k : ℕ) (t : ℝ), t ≠ 0 → ‖F t‖ ≤ C k * (X^ω/|t|)^k) →
          let tail := fun j : ℤ => if X^κ < |(j : ℝ)*p| then ‖F ((j : ℝ)*p)‖ else 0
          Summable tail ∧ p*(∑' j : ℤ, tail j) ≤ K*X^(-B)) := by
  intro κ ω B hω hκ hB C hC
  have hgap : 0 < κ-ω := sub_pos.mpr hκ
  obtain ⟨k,hk⟩ := exists_nat_gt ((B+2*ω)/(κ-ω))
  have hex := (div_lt_iff₀ hgap).mp hk
  have hCk := hC (k+2)
  refine ⟨4*C (k+2),by positivity,?_⟩
  intro X p F hX hp hF tail
  have hx : 0 < X := by linarith
  let A := X^κ
  let S := X^ω
  have hA : 0 < A := Real.rpow_pos_of_pos hx _
  have hS : 0 < S := Real.rpow_pos_of_pos hx _
  let m := ⌊A/p⌋₊+1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmA : A < (m:ℝ)*p := (div_lt_iff₀ hp).mp (by simpa [m] using Nat.lt_floor_add_one (A/p))
  let Z := C (k+2)*(S/A)^k*(S/p)^2
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hn (i:ℤ) : 0 ≤ tail i := by dsimp only [tail]; split_ifs <;> positivity
  have hb (i:ℤ) : tail i ≤ (if m ≤ i.natAbs then Z/(i.natAbs:ℝ)^2 else 0) := by
    have hab : |(i:ℝ)*p| = (i.natAbs:ℝ)*p := by rw [abs_mul,abs_of_pos hp, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    by_cases hit:A < |(i:ℝ)*p|
    · have hmle : m ≤ i.natAbs := (Nat.floor_lt (div_nonneg hA.le hp.le)).mpr ((div_lt_iff₀ hp).mpr (hab ▸ hit))
      have hpos : 0 < (i.natAbs:ℝ) := by exact_mod_cast hm.trans_le hmle
      rw [if_pos hmle,show tail i = ‖F ((i:ℝ)*p)‖ by dsimp only [tail]; rw [if_pos hit]]
      calc
        _ ≤ C (k+2)*(S/|(i:ℝ)*p|)^(k+2) := hF _ _ (abs_pos.mp (hA.trans hit))
        _ ≤ C (k+2)*((S/A)^k*(S/|(i:ℝ)*p|)^2) := by rw [pow_add]; gcongr
        _ = _ := by rw [hab]; dsimp only [Z]; ring
    · dsimp only [tail]
      rw [if_neg hit]
      split_ifs <;> positivity
  have bound (s:Finset ℤ) : (∑ i ∈ s,tail i) ≤ 4*Z/(m:ℝ) :=
    (sum_le_sum (fun i _ => hb i)).trans (absSum m hm Z hZ s)
  have ht := summable_of_sum_le hn bound
  refine ⟨ht,?_⟩
  calc
    _ ≤ p*(4*Z/m) := mul_le_mul_of_nonneg_left (ht.tsum_le_of_sum_le bound) hp.le
    _ = (4*C (k+2)*(S/A)^k*S^2)/((m:ℝ)*p) := by dsimp only [Z]; field_simp <;> ring
    _ ≤ (4*C (k+2)*(S/A)^k*S^2)/A := div_le_div_of_nonneg_left (by positivity) hA hmA.le
    _ = 4*C (k+2)*X^((ω-κ)*(k:ℝ)+ω*2-κ) := by
      dsimp only [S,A]
      rw [Real.rpow_sub hx,Real.rpow_add hx,Real.rpow_mul_natCast hx.le,Real.rpow_sub hx,show X^(ω*2:ℝ)=(X^ω)^2 by rw [Real.rpow_mul hx.le]; norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith only [hex,hω,hκ])) (by positivity)
