import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.GroupSizes
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.LabelSieve
import Conjectures.Goldbach.WorstNumeratorQuadraticMean.Goldbach19.SampleRat

/-! Finite orbit bounds for (4)-(6) of FareyMax.md. Here `Q` is the set
of rows, `X` is the scale sqrt N, `D` bounds X/q, and `F` includes the
loss X^(2v) in the folded estimate. No shift or rank selection is used. -/

namespace Worst23.Orbit
open Finset AddCircle WnqmGoldbach19.Collision WnqmGoldbach19.Multiplier WnqmGoldbach19.Sample

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def Folded (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (X F : ℝ) : Prop :=
  ∀ (h : ℕ) (r : ℝ), 0 < h → (h:ℝ) ≤ 4*X^2 → 0 ≤ r →
    ((Q.filter fun j => ‖h • θ j‖ ≤ r).card:ℝ) ≤ F*X*(r + (h:ℝ)/X^2)

variable {Q S : Finset ℕ} {θ : ℕ → (AddCircle (1:ℝ))} {x : (AddCircle (1:ℝ))} {q L : ℕ} {X D F M R U A H Z : ℝ}

/-- Below the order every positive multiple has norm at least `1/q`.
At and above the order the multiplier alone pays for the height. -/
theorem height (ho : addOrderOf x = q) (hq : (q:ℝ) ≤ X) {h : ℕ} (hh : 0 < h) :
    (q:ℝ) ≤ (h:ℝ) + X^2 * ‖h • x‖ := by
  rcases le_or_gt q h with hge | hlt
  · exact (Nat.cast_le.mpr hge).trans (le_add_of_nonneg_right (by positivity))
  have hpos := hh.trans hlt
  have hne := ((addOrderOf_eq_iff hpos).mp ho).2 h hlt hh
  have hd : addOrderOf (h • x) ∣ q := ho ▸ addOrderOf_smul_dvd h
  have hf := addOrderOf_pos_iff.mp (Nat.pos_of_dvd_of_pos hd hpos)
  have hg := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hne
  rw [nsmul_eq_mul] at hg
  have hgap : 1 ≤ (q:ℝ) * ‖h • x‖ := hg.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hpos hd)) (norm_nonneg _))
  calc
    (q:ℝ) ≤ (q:ℝ) * ((q:ℝ) * ‖h • x‖) := le_mul_of_one_le_right (Nat.cast_nonneg _) hgap
    _ = (q:ℝ)^2 * ‖h • x‖ := by rw [sq, mul_assoc]
    _ ≤ X^2 * ‖h • x‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2) (norm_nonneg _)
    _ ≤ _ := le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- (5), also when `U < 1`: there is no additive constant. -/
theorem vertical (hx : 0 < X) (hd : 0 < D) (ho : addOrderOf x = q)
    (hlo : X/D ≤ (q:ℝ)) (hhi : (q:ℝ) ≤ X)
    (hm : 0 < M) (hr : 0 < R) (hu : 0 < U) (hm' : M ≤ X*U) (hr' : R ≤ U/X) :
    ((hits x M R).card:ℝ) ≤ 10*(U^2 + D*U) := by
  apply (count_hits x hm hr (sq_nonneg X) (div_pos hx hd)
    (fun h hh => hlo.trans (height ho hhi ((mem_hits hm h).mp hh).1))).trans
  calc
    _ ≤ 10*(X*U)*(U/X) + 4*(X*U + X^2*(U/X))/(X/D) := by gcongr
    _ = 10*U^2 + 8*D*U := by field_simp; ring
    _ ≤ _ := by linarith only [mul_pos hd hu]

/-- Interchange the partner row and the positive multiplier, counting
rows with their original labels even if their phases coincide. -/
theorem sum_returns (Q : Finset ℕ) (θ : ℕ → (AddCircle (1:ℝ))) (x : (AddCircle (1:ℝ))) (hm : 0 < M) (R : ℝ) :
    (∑ j ∈ Q, ((returns x (θ j) M R).card:ℝ)) =
      ∑ h ∈ hits x M R, ((Q.filter fun j => ‖h • θ j‖ ≤ R).card:ℝ) := by
  have he (j : ℕ) : returns x (θ j) M R =
      (hits x M R).filter (fun h => ‖h • θ j‖ ≤ R) := by
    ext h
    rw [mem_returns hm.le, mem_filter, mem_hits hm]
    tauto
  simp only [he, natCast_card_filter]
  exact sum_comm

/-- The two terms are the area contribution and the short progression
contribution, each multiplied by the folded partner bound `2*F*U`. -/
theorem return_row (hx : 0 < X) (hd : 0 < D) (hf : 0 ≤ F) (fold : Folded Q θ X F)
    (ho : addOrderOf x = q) (hlo : X/D ≤ (q:ℝ)) (hhi : (q:ℝ) ≤ X)
    (hm : 0 < M) (hr : 0 < R) (hu : 0 < U) (hm' : M ≤ X*U) (hr' : R ≤ U/X)
    (hmax : M ≤ 4*X^2) :
    (∑ j ∈ Q, ((returns x (θ j) M R).card:ℝ)) ≤ 20*F*(U^3 + D*U^2) := by
  rw [sum_returns Q θ x hm]
  calc
    _ ≤ ∑ _h ∈ hits x M R, 2*F*U := by
      refine sum_le_sum fun h hh => ?_
      obtain ⟨hpos,hle,_⟩ := (mem_hits hm h).mp hh
      apply (fold h R hpos (hle.trans hmax) hr.le).trans
      have hh' := hle.trans hm'
      calc
        _ ≤ F*X*(U/X + X*U/X^2) := by gcongr
        _ = _ := by field_simp; ring
    _ = ((hits x M R).card:ℝ) * (2*F*U) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 10*(U^2 + D*U) * (2*F*U) := mul_le_mul_of_nonneg_right
      (vertical hx hd ho hlo hhi hm hr hu hm' hr') (by positivity)
    _ = _ := by ring

/-- Sum `pair_count` at one common amplification length. The term `Q.card`
inside the parentheses retains coincident orbit indices for every pair.
`A` can be the lower product of the short box, `H` its label ceiling:
only `A*Z`, not `H*Z`, needs to be bounded by `4*X^2`. -/
theorem energy_bound (hx : 0 < X) (hd : 0 < D) (hf : 0 ≤ F) (fold : Folded Q θ X F)
    (hrows : ∀ q ∈ Q, addOrderOf (θ q) = q ∧ X/D ≤ (q:ℝ) ∧ (q:ℝ) ≤ X)
    (ha : 1 ≤ A) (hh : A ≤ H) (hz : 0 < Z) (hl : 0 < L) (haz : A*Z ≤ 4*X^2)
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ H) :
    let U := X/(A*L)
    closePairs (Q ×ˢ S) (fun p => p.2 • θ p.1) Z * Z ≤ (Q.card:ℝ) *
      (8192*(H*L)^2 * ((Q.card:ℝ) + 320*F*(U^3 + D*U^2))) := by
  intro U
  have ha' := zero_lt_one.trans_le ha
  have hh' := ha'.trans_le hh
  have hu : 0 < U := by unfold U; positivity
  have hm : Z/(2*L) ≤ X*(2*U) := by
    unfold U
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right haz (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  have hr : 1/(8*(H*L)) ≤ 2*U/X := by
    calc
      _ ≤ 1/(A*L) := one_div_le_one_div_of_le (by positivity) (by
        linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg L : (0:ℝ) ≤ L),
          show 0 ≤ H*L by positivity])
      _ = U/X := by unfold U; rw [div_right_comm X,div_self hx.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hu]) hx.le
  have h1 : 1 ≤ A*L := one_le_mul_of_one_le_of_one_le ha
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl.ne')
  have huX : U ≤ X := div_le_self hx.le h1
  have hmax : Z/(2*L) ≤ 4*X^2 := hm.trans (by
    linarith only [mul_le_mul_of_nonneg_left huX hx.le, sq_nonneg X])
  rw [closePairs, relation_sum Q S θ Z, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ho,hlo,hhi⟩ := hrows i hi
  have hret := return_row hx hd hf fold ho hlo hhi (by positivity) (by positivity)
    (by positivity : 0 < 2*U) hm hr hmax
  rw [sum_mul]
  calc
    _ ≤ ∑ j ∈ Q, 8192*(H*L)^2 * (1 + 2 *
        ((returns (θ i) (θ j) (Z/(2*L)) (1/(8*(H*L)))).card:ℝ)) :=
      sum_le_sum fun j _ => pair_count S (θ i) (θ j) (ha.trans hh) hz hl hs
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hret, show 0 ≤ F*D*U^2 by positivity]

/-- Exact prime denominators in the band `[X/2,X]`; `ratPoint id a q` is
the class of `(a q : ℝ) / q` in the unit additive circle. -/
theorem prime_band {a : ℕ → ℕ} (hx : 0 < X) (hf : 0 ≤ F)
    (fold : Folded Q (ratPoint id a) X F)
    (hrows : ∀ q ∈ Q, q.Prime ∧ 0 < a q ∧ a q < q ∧ X/2 ≤ (q:ℝ) ∧ (q:ℝ) ≤ X)
    (ha : 1 ≤ A) (hh : A ≤ H) (hz : 0 < Z) (hl : 0 < L) (haz : A*Z ≤ 4*X^2)
    (hs : ∀ s ∈ S, 0 < s ∧ (s:ℝ) ≤ H) :
    let U := X/(A*L)
    closePairs (Q ×ˢ S) (fun p => p.2 • ratPoint id a p.1) Z * Z ≤ (Q.card:ℝ) *
      (8192*(H*L)^2 * ((Q.card:ℝ) + 320*F*(U^3 + 2*U^2))) := by
  refine energy_bound hx (by norm_num : (0:ℝ) < 2) hf fold ?_ ha hh hz hl haz hs
  intro q hq
  obtain ⟨hp,h0,h1,hlo,hhi⟩ := hrows q hq
  exact ⟨ratPoint_order hp.pos (Nat.coprime_of_lt_prime h0.ne' h1 hp).symm,hlo,hhi⟩

/-- Insert (6) and absorb the constant term when its cost is at most
half the squared height. `C` carries the losses in the lower estimate. -/
theorem absorb {E C V : ℝ} (hr : 0 < R) (hc : 0 ≤ C) (hz : 0 < Z)
    (he : E*Z ≤ R * (8192*(H*L)^2 * (R + 320*F*(U^3 + D*U^2))))
    (h6 : (R*V)^2 ≤ C*Z^2*E) (hdiag : 2*(8192*C*Z*(H*L)^2) ≤ V^2) :
    R*V^2 ≤ 5242880*C*Z*(H*L)^2*F*(U^3 + D*U^2) := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [h6, mul_le_mul_of_nonneg_left he (mul_nonneg hc hz.le),
    mul_le_mul_of_nonneg_left hdiag (sq_nonneg R)]

open WnqmGoldbach19.Boxes in
/-- The hard box version with exactly the labels and the ordered pairs of
`HardBox.Selected.grouped_energy`. The short ceiling is `2^80 * mass`. -/
theorem grouped_orbit {N j : ℕ} {s : Shape (4*N) j} {C V : ℝ} (T : Finset (Part j))
    (hx : 0 < X) (hn : X^2 = (N:ℝ)) (hd : 0 < D) (hf : 0 ≤ F) (fold : Folded Q θ X F)
    (hrows : ∀ q ∈ Q, addOrderOf (θ q) = q ∧ X/D ≤ (q:ℝ) ∧ (q:ℝ) ≤ X)
    (hne : Q.Nonempty) (hupper : length s < N) (hl : 0 < L) (hc : 0 ≤ C)
    (h6 : ((Q.card:ℝ)*V)^2 ≤ C * (groupEnd N s T:ℝ)^2 *
      closePairs (Q ×ˢ groupShort N s T) (fun p => p.2 • θ p.1) (groupEnd N s T))
    (hdiag : 2*(8192*C*(groupEnd N s T:ℝ)*(groupHeight s T*L)^2) ≤ V^2) :
    let U := X/((mass s T:ℝ)*L)
    (Q.card:ℝ)*V^2 ≤ 5242880*C*(groupEnd N s T:ℝ)*(groupHeight s T*L)^2*F*(U^3 + D*U^2) := by
  obtain ⟨hz,_,haz,_⟩ := group_limits T (show length s < 4*N by omega)
  have hz' : 0 < (groupEnd N s T:ℝ) := Nat.cast_pos.mpr hz
  have ha : 1 ≤ (mass s T:ℝ) := by exact_mod_cast mass_pos s T
  have hh : (mass s T:ℝ) ≤ groupHeight s T :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
  have haz' : (mass s T:ℝ)*(groupEnd N s T:ℝ) ≤ 4*X^2 := by
    rw [hn,mul_comm]
    exact_mod_cast haz
  have hs (k : ℕ) (hk : k ∈ groupShort N s T) : 0 < k ∧ (k:ℝ) ≤ groupHeight s T := by
    obtain ⟨hk0,hk1⟩ := mem_Icc.mp hk
    refine ⟨(mass_pos s T).trans_le hk0,?_⟩
    unfold groupHeight
    exact_mod_cast hk1.trans (min_le_right _ _)
  exact absorb (Nat.cast_pos.mpr (card_pos.mpr hne)) hc hz'
    (energy_bound hx hd hf fold hrows ha hh hz' hl haz' hs) h6 hdiag


end Worst23.Orbit
