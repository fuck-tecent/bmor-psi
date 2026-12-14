import Conjectures.Goldbach.Anon13Zeros.OrbitIndex
import Conjectures.Erdos.SkolemInputCertificate
import Conjectures.Erdos.SkolemEvalHeight

namespace Anon13Zeros

open Conjectures.Erdos Height NumberField Finset

theorem eval_bound {field : Type} [Field field] [NumberField field]
    {order : ℕ} (hp : Polynomial field) (hdeg : hp.natDegree < order) (idx : ℕ)
    {bound : ℝ} (hcoeff : logHeight (fun pos : Option (Fin order) =>
      pos.elim (1 : field) (fun item => hp.coeff item.val)) ≤ bound) :
    logHeight₁ (hp.eval (idx : field)) ≤ bound + (Module.finrank ℚ field : ℝ) *
      (order + order * Real.log (idx+2)) := by
  cases order with
  | zero => omega
  | succ deg =>
    apply (SkolemEvalHeight field deg idx hp (by omega)).trans
    apply add_le_add hcoeff
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Nat.cast_succ]
    exact add_le_add (Real.log_le_self (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) idx)])))

def growthFactor (order input orbit : ℕ) : ℕ :=
  2 * (orbit * (1 + input + order * (2 * input + order))) + 4 * (orbit * order * order)^2 + 2

theorem absorb_log {idx weight slope intercept : ℝ} (hx : 0 ≤ idx) (hw : 1 ≤ weight)
    (hs : 0 ≤ slope) (hi : idx ≤ intercept * weight + slope * Real.log (idx + 2)) :
    idx ≤ (2 * intercept + 4 * slope^2 + 2) * weight := by
  have hsq := Real.sq_sqrt (show 0 ≤ idx + 2 by linarith)
  have hpos : 0 < Real.sqrt (idx+2) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (idx+2) ≤ 2 * Real.sqrt (idx+2) := by
    calc
      _ = 2 * Real.log (Real.sqrt (idx+2)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_self hpos.le) zero_le_two
  have hquad := sq_nonneg (Real.sqrt (idx+2) - 2 * slope)
  nlinarith only [hi, hsq, hquad, mul_le_mul_of_nonneg_left hlog hs,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 4 * slope^2 + 2 by positivity)]

set_option maxHeartbeats 600000 in
theorem index_arithmetic {idx order input orbit arity : ℕ} {weight disc total rank : ℝ}
    (hw : 1 ≤ weight) (hr : 0 < rank) (ha : arity ≤ order)
    (hd : disc ≤ rank * (input * weight))
    (ht : total ≤ arity * (2 * (rank * (input * weight)) +
      rank * (order + order * Real.log (idx+2))))
    (hi : (idx : ℝ) ≤ orbit * (1 + (disc + total) / rank)) :
    (idx : ℝ) ≤ (growthFactor order input orbit : ℝ) * weight := by
  have hw0 : 0 ≤ weight := by linarith
  have hlog : 0 ≤ Real.log (idx+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) idx)])
  have ht' := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity))
  let slope : ℝ := orbit * (order : ℝ) * order
  let start : ℝ := orbit * (1 + (input : ℝ) + order * (2 * (input : ℝ) + order))
  have hh : (disc + total) / rank ≤ input * weight +
      (order : ℝ) * (2 * (input * weight) + (order + order * Real.log (idx+2))) := by
    rw [div_le_iff₀ hr]
    exact (add_le_add hd ht').trans_eq (by ring)
  have hfinal : (idx : ℝ) ≤ start * weight + slope * Real.log (idx+2) := by
    refine hi.trans ((mul_le_mul_of_nonneg_left (add_le_add hw hh) (Nat.cast_nonneg orbit)).trans ?_)
    dsimp [start,slope]
    nlinarith only [mul_nonneg (show 0 ≤ (orbit : ℝ) * order * order by positivity)
      (sub_nonneg.mpr hw)]
  unfold growthFactor
  push_cast
  exact absorb_log (Nat.cast_nonneg _) hw (by positivity) hfinal

def ActiveEstimate : Prop :=
  ∃ C : ℕ → ℕ, Computable C ∧
    ∀ (k : ℕ), 1 ≤ k →
    let L := (Finset.Icc 1 (2 * (Nat.factorial k)^2)).lcm id
    ∀ (c : Fin k → ℤ) (u : ℕ → ℤ),
    (∀ n : ℕ, u (n+k) = ∑ i : Fin k, c i * u (n+i.val)) →
    ∀ M : ℕ, 2 ≤ M → (∀ i, (c i).natAbs ≤ M) → (∀ i < k, (u i).natAbs ≤ M) →
    ∀ r : ℕ, r < L → ∀ s : ℕ, 1 ≤ s → s ≤ k →
    ∀ (α : Fin s → ℂ) (P : Fin s → Polynomial ℂ),
    ((∀ i, α i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ q : ℕ, 1 ≤ q → (α i)^q ≠ (α j)^q) ∧
      (∀ i, P i ≠ 0 ∧ (P i).natDegree < k) ∧
      ∀ n : ℕ, (u (k+r+L*n) : ℂ) = ∑ i : Fin s, (P i).eval (n : ℂ) * (α i)^n) →
    ∀ n : ℕ, u (k+r+L*n) = 0 → (∃ i, (P i).eval (n : ℂ) ≠ 0) →
      ((k+r+L*n : ℕ) : ℝ) ≤ (C k : ℝ) * (1 + Real.log (M : ℝ))

set_option maxHeartbeats 1500000 in
theorem activeIndex (orbit : OrbitEstimate) : ActiveEstimate := by
  obtain ⟨input,hinput,hcert⟩ := SkolemInputCertificate
  obtain ⟨rate,hrate,horbit⟩ := orbit
  obtain ⟨cap,hcap,hmajor⟩ := majorize hrate
  let factor := fun order => growthFactor order (input order) (cap (order,order.factorial))
  refine ⟨fun order => order + SIC.limit order + SIC.limit order * factor order, ?_, ?_⟩
  · have hcap' := hcap.comp (Computable.id.pair SIC.fac.to_comp)
    unfold factor growthFactor SIC.limit
    simp only [sq]
    repeat' first | exact Computable.id | exact Computable.const _ | exact hinput | exact hcap'
                  | apply Primrec.nat_add.to_comp.comp | apply Primrec.nat_mul.to_comp.comp
                  | apply SIC.fac.to_comp.comp
  intro order ho step coeffs seq hrec height hh hc hu offset hoff arity ha hle roots polys
    hexp idx hz hactive
  obtain ⟨field,instField,instNF,emb,hdegree,base,poly,hmap,hdisc,hbound⟩ :=
    hcert order ho coeffs seq hrec height hh hc hu offset hoff arity ha hle roots polys hexp
  let weight := 1 + Real.log (height : ℝ)
  let rank : ℝ := Module.finrank ℚ field
  let ev := fun pos => (poly pos).eval (idx : field)
  have hr : 0 < rank := by unfold rank; exact_mod_cast Module.finrank_pos
  have hw : 1 ≤ weight := le_add_of_nonneg_right (Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ height by omega)))
  have heval (pos) : emb (ev pos) = (polys pos).eval (idx : ℂ) := by
    rw [← (hmap pos).2, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    rfl
  have hnz (pos) : base pos ≠ 0 := by
    intro he
    exact hexp.1 pos (by rw [← (hmap pos).1, he, map_zero])
  have hsep (left right) (hne : left ≠ right) (power : ℕ) (hp : 1 ≤ power) :
      base left ^ power ≠ base right ^ power := by
    intro he
    apply hexp.2.1 left right hne power hp
    rw [← (hmap left).1, ← (hmap right).1, ← map_pow, ← map_pow, he]
  have hsum : (∑ pos, ev pos * (base pos)^idx) = 0 := by
    apply emb.injective
    rw [map_sum, map_zero]
    refine Eq.trans (Finset.sum_congr rfl ?_) ((hexp.2.2.2 idx).symm.trans (by rw [hz, Int.cast_zero]))
    intro pos _
    rw [map_mul, map_pow]
    exact congrArg₂ (· * ·) (heval pos) (congrArg (· ^ idx) (hmap pos).1)
  have hsome : ∃ pos, ev pos ≠ 0 := by
    obtain ⟨pos,hpos⟩ := hactive
    exact ⟨pos,fun he => hpos (by rw [← heval, he, map_zero])⟩
  have hest := horbit order.factorial (Nat.factorial_pos _) field hdegree arity idx
    base ev hnz hsep hsum hsome
  let total := ∑ pos, (logHeight₁ (base pos) + logHeight₁ (ev pos))
  have ht : total ≤ arity * (2 * (rank * (input order * weight)) +
      rank * (order + order * Real.log (idx+2))) := by
    unfold total
    rw [← nsmul_eq_mul]
    have hcard : (univ : Finset (Fin arity)).card = arity := by simp
    conv_rhs => lhs; rw [← hcard]
    apply sum_le_card_nsmul
    intro pos _
    have hdeg : (poly pos).natDegree < order := by
      have hpoly := (hexp.2.2.1 pos).2
      rw [← (hmap pos).2, Polynomial.natDegree_map_eq_of_injective (f := (emb : field →+* ℂ))
        emb.injective] at hpoly
      exact hpoly
    exact (add_le_add (hbound pos).1 (eval_bound _ hdeg idx (hbound pos).2)).trans_eq
      (by dsimp [rank,weight]; ring)
  have htotal : 0 ≤ total :=
    sum_nonneg fun _ _ => add_nonneg (zero_le_logHeight₁ _) (zero_le_logHeight₁ _)
  have hidx : (idx : ℝ) ≤ (factor order : ℝ) * weight :=
    index_arithmetic hw hr hle hdisc ht (hest.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hmajor order order.factorial arity hle))
      (add_nonneg zero_le_one (div_nonneg (add_nonneg (log_discr_nonneg field) htotal) hr.le))))
  have hlimit : step ≤ SIC.limit order := SIC.limitBound order
  have hoff' : offset ≤ SIC.limit order := hoff.le.trans hlimit
  push_cast
  rw [add_mul, mul_assoc]
  exact add_le_add ((add_le_add le_rfl (Nat.cast_le.mpr hoff')).trans
    (le_mul_of_one_le_right (by positivity) hw))
    (mul_le_mul (Nat.cast_le.mpr hlimit) hidx (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Anon13Zeros
