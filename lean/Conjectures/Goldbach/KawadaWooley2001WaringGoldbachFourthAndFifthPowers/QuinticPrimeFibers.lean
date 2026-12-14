import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticPrimeRows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticRationalMean
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear

section
namespace KawadaWooley.QuinticRationalMean
noncomputable section
open Finset KawadaGauss
open scoped ComplexConjugate Classical

theorem prime_orthogonality {q : ℕ} [NeZero q] (Q β : ℝ) :
    (∑ a : ZMod q, ‖KawadaQuinticMoments.fifth (primeDyadic Q) ((a.val:ℝ)/q+β)‖^2) ≤
      (q:ℝ) * ∑ p ∈ primeDyadic Q,
        (((primeDyadic Q).filter fun r : ℕ => (r : ZMod q)^5=(p : ZMod q)^5).card:ℝ) := by
  have he (a : ZMod q) (p : ℕ) : oscillation 4 ((a.val:ℝ)/q+β) p =
      oscillation 4 β p * ZMod.stdAddChar (a*(p:ZMod q)^5) := by
    have ha := stdAddChar_eq_phase (q := q) ((a.val:ℤ)*(p:ℤ)^5)
    push_cast at ha
    rw [ZMod.natCast_zmod_val] at ha
    rw [ha]
    unfold oscillation phase
    norm_num only [Nat.reduceAdd]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [KawadaQuinticRows.fifth_eq,he]
  apply QuarticRationalMean.orthogonality_bound (primeDyadic Q) (fun p : ℕ => (p:ZMod q)^5) (fun p : ℕ => oscillation 4 β p)
  intro p _
  exact (show ∀ y : ℝ, ‖phase y‖ = 1 from fun y => by simp [phase,Complex.norm_exp]) _ |>.le

end
end KawadaWooley.QuinticRationalMean
end

section
namespace KawadaWooley.QuinticRationalMean
open Finset QuinticRootFiber
open scoped Classical
noncomputable section

private theorem prime_unit {q p : ℕ} [NeZero q] {Q : ℝ} (hq : (q:ℝ)≤Q)
    (hp : p∈primeDyadic Q) : p.Coprime q := by
  obtain ⟨hi,hp'⟩ := mem_filter.mp hp
  have hlt := (Nat.floor_lt ((Nat.cast_nonneg q).trans hq)).mp (mem_Ioc.mp hi).1
  have hl : q < p := by exact_mod_cast hq.trans_lt hlt
  exact hp'.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h).not_gt hl

private def residue (q n : ℕ) : (ZMod q)ˣ :=
  if h : n.Coprime q then ZMod.unitOfCoprime n h else 1

private theorem residue_val {q n : ℕ} (hn : n.Coprime q) : (residue q n : ZMod q)=n := by
  unfold residue
  split
  · exact ZMod.coe_unitOfCoprime _ _
  · contradiction

/-- Record the residue and the quotient separately on a dyadic prime block. -/
theorem prime_fiber_card {q p : ℕ} [NeZero q] {Q : ℝ} (hq : (q:ℝ)≤Q) (hp : p∈primeDyadic Q) :
    ((primeDyadic Q).filter fun r : ℕ => (r : ZMod q)^5=(p : ZMod q)^5).card ≤
      (⌊2*Q⌋₊/q+1)*(univ.filter (fun r : (ZMod q)ˣ => r^5=(residue q p)^5)).card := by
  let B := primeDyadic Q
  let F := B.filter fun r : ℕ => (r : ZMod q)^5=(p : ZMod q)^5
  let S := univ.filter fun r : (ZMod q)ˣ => r^5=(residue q p)^5
  change F.card ≤ _*S.card
  rw [← card_range (⌊2*Q⌋₊/q+1),← card_product]
  apply card_le_card_of_injOn (fun n : ℕ => (n/q,residue q n))
  · intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Ioc.mp (mem_filter.mp hx).1).2)),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,residue_val (prime_unit hq hx),residue_val (prime_unit hq hp)] using he
  · intro x hx y hy he
    have hd : x/q=y/q := congrArg Prod.fst he
    have hr := congrArg (fun z : ℕ×(ZMod q)ˣ => (z.2:ZMod q)) he
    change (residue q x : ZMod q)=(residue q y : ZMod q) at hr
    rw [residue_val (prime_unit hq (mem_filter.mp hx).1),residue_val (prime_unit hq (mem_filter.mp hy).1)] at hr
    have hh := (ZMod.natCast_eq_natCast_iff' x y q).mp hr
    change Nat.mod x q = Nat.mod y q at hh
    calc
      x = x % q + q * (x/q) := (Nat.mod_add_div x q).symm
      _ = y % q + q * (y/q) := congrArg₂ Nat.add hh (congrArg (fun n => q*n) hd)
      _ = y := Nat.mod_add_div y q

/-- The translated rational-point estimate in Lemma 2.5, uniform in the translate. -/
theorem translated_prime_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (Q β : ℝ), (q:ℝ)≤Q →
      (∑ a : ZMod q, ‖KawadaQuinticMoments.fifth (primeDyadic Q) ((a.val:ℝ)/q+β)‖^2) ≤
        C*(q:ℝ)^ε*Q^2 := by
  obtain ⟨C,hC,h⟩ := unit_fiber_bound hε
  refine ⟨6*C,by positivity,?_⟩
  intro q hq Q β hqQ
  have hQ : 0 ≤ Q := (Nat.cast_nonneg q).trans hqQ
  have hsize : ((primeDyadic Q).card:ℝ) ≤ 2*Q := by
    apply le_trans (b := (⌊2*Q⌋₊:ℝ)) _ (Nat.floor_le (by positivity))
    exact_mod_cast (card_filter_le (p := Nat.Prime) _).trans (show (Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).card ≤ ⌊2*Q⌋₊ by rw [Nat.card_Ioc]; omega)
  have hquot : (q:ℝ)*(⌊2*Q⌋₊/q+1:ℕ) ≤ 3*Q := by
    have hq' : q*(⌊2*Q⌋₊/q+1) ≤ ⌊2*Q⌋₊+q := by
      rw [Nat.mul_add,Nat.mul_one,mul_comm q]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have hr : (q:ℝ)*(⌊2*Q⌋₊/q+1:ℕ) ≤ (⌊2*Q⌋₊:ℝ)+q := by exact_mod_cast hq'
    linarith only [hr,Nat.floor_le (show 0 ≤ 2*Q by positivity),hqQ]
  apply (prime_orthogonality Q β).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _p ∈ primeDyadic Q, 3*Q*(C*(q:ℝ)^ε) := by
      refine sum_le_sum fun p hp => ?_
      have hb := prime_fiber_card hqQ hp
      have hb' : (((primeDyadic Q).filter fun r : ℕ => (r:ZMod q)^5=(p:ZMod q)^5).card:ℝ) ≤
        (⌊2*Q⌋₊/q+1:ℕ)*((univ.filter fun r : (ZMod q)ˣ => r^5=(residue q p)^5).card:ℝ) := by exact_mod_cast hb
      apply (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg q)).trans
      rw [← mul_assoc]
      exact mul_le_mul hquot (h q (residue q p)) (Nat.cast_nonneg _) (by positivity)
    _ = (primeDyadic Q).card*(3*Q*(C*(q:ℝ)^ε)) := by simp
    _ ≤ (2*Q)*(3*Q*(C*(q:ℝ)^ε)) := by gcongr
    _ = _ := by ring

end
end KawadaWooley.QuinticRationalMean
end
