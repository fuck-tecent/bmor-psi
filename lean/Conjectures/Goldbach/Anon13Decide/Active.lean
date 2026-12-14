import Conjectures.Goldbach.Anon13Decide.Orbit
import Conjectures.Goldbach.Anon13Decide.Period
import Conjectures.Erdos.SkolemInputCertificate
import Conjectures.Erdos.SkolemEvalHeight
import Conjectures.Erdos.SkolemKroneckerHeightStoppingThreshold

namespace SkBound
open Height

lemma eval_bound {K : Type} [Field K] [NumberField K] (k n : ℕ) (Q : Polynomial K)
    (hd : Q.natDegree < k) (B : ℝ)
    (hc : logHeight (fun j : Option (Fin k) =>
      j.elim (1 : K) (fun l => Q.coeff l.val)) ≤ (Module.finrank ℚ K : ℝ) * B) :
    logHeight₁ (Q.eval (n : K)) ≤ (Module.finrank ℚ K : ℝ) *
      (B + k + k * Real.log ((n : ℝ)+2)) := by
  cases k with
  | zero => omega
  | succ k =>
    have he := Conjectures.Erdos.SkolemEvalHeight K k n Q (Nat.le_of_lt_succ hd)
    have hl : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hk := Real.log_le_self (show 0 ≤ (k : ℝ)+1 by positivity)
    rw [add_assoc B, mul_add]
    refine he.trans (add_le_add hc (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    push_cast
    linarith

def factor (k C F : ℕ) := 2 * (F * (C + k)) + (F * k)^2 + 2

lemma stop (k C F M n : ℕ) (hM : 2 ≤ M)
    (h : (n : ℝ) ≤ F * (((C : ℝ)+k)*(1 + Real.log M) + k*Real.log ((n : ℝ)+2))) :
    (n : ℝ) ≤ factor k C F * (1 + Real.log M) := by
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hm' := Real.log_nonneg (show (1:ℝ) ≤ M by linarith)
  have ht := Conjectures.Erdos.SkolemKroneckerHeightStoppingThreshold.2.2.2
    1 ((F:ℝ)*(C+k)) ((F:ℝ)*k) M n (by norm_num) (by positivity) (by positivity) hm
    (by rw [one_mul]; exact h.trans_eq (by ring))
  simp only [div_one, one_pow] at ht
  unfold factor
  push_cast
  linarith only [ht, hm', mul_nonneg (sq_nonneg ((F:ℝ)*k)) hm']

def bound (C F : ℕ → ℕ) (k : ℕ) :=
  k + SIC.limit k + SIC.limit k * factor k (C k) (F k)

lemma bound_comp {C F : ℕ → ℕ} (hc : Computable C) (hf : Computable F) :
    Computable (bound C F) := by
  have hl : Computable SIC.limit := by
    apply Primrec.to_comp
    unfold SIC.limit
    simp only [sq]
    repeat' first | exact Primrec.id | exact Primrec.const _ | apply Primrec.nat_mul.comp
                  | apply SIC.fac.comp
  unfold bound factor
  simp only [sq]
  repeat' first | exact Computable.id | exact Computable.const _ | exact hl | exact hc | exact hf
                | apply Primrec.nat_add.to_comp.comp | apply Primrec.nat_mul.to_comp.comp

lemma index_bound (C F : ℕ → ℕ) (k L r n M : ℕ) (hM : 2 ≤ M) (hr : r < L)
    (hL : L ≤ SIC.limit k) (hn : (n : ℝ) ≤ factor k (C k) (F k) * (1 + Real.log M)) :
    ((k+r+L*n : ℕ) : ℝ) ≤ bound C F k * (1 + Real.log M) := by
  have hm := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega))
  unfold bound
  push_cast
  rw [add_mul, mul_assoc (SIC.limit k : ℝ)]
  apply add_le_add
  · exact (add_le_add le_rfl (by exact_mod_cast hr.le.trans hL : (r : ℝ) ≤ SIC.limit k)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  · exact mul_le_mul (by exact_mod_cast hL) hn (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
theorem active (hr : Radical) : SkolemPeriod.Active := by
  obtain ⟨F,hf,horb⟩ := orbit hr SIC.fac.to_comp
  obtain ⟨C,hc,hcert⟩ := Conjectures.Erdos.SkolemInputCertificate
  refine ⟨bound C F, bound_comp hc hf, ?_⟩
  intro k hk L c u hu M hM hcm hum r hrL s hs hsk α P rep n hz hab
  obtain ⟨K,inst,nf,σ,hd,a,Q,hmap,hdsc,hbd⟩ :=
    hcert k hk c u hu M hM hcm hum r hrL s hs hsk α P rep
  let b : Fin s → K := fun i => (Q i).eval (n : K)
  have ha (i : Fin s) : a i ≠ 0 := by
    intro he
    exact rep.1 i (by rw [← (hmap i).1, he, map_zero])
  have hsep (i j : Fin s) (hij : i ≠ j) (q : ℕ) (hq : 1 ≤ q) : a i ^ q ≠ a j ^ q := by
    intro he
    apply rep.2.1 i j hij q hq
    rw [← (hmap i).1, ← (hmap j).1, ← map_pow, ← map_pow, he]
  have hb (i : Fin s) : σ (b i) = (P i).eval (n : ℂ) := by
    change σ.toRingHom ((Q i).eval (n : K)) = _
    have hi : (Q i).map σ.toRingHom = P i := (hmap i).2
    rw [← Polynomial.eval_map_apply, hi, map_natCast]
  have hsum : ∑ i, b i * a i ^ n = 0 := by
    apply σ.injective
    change σ (∑ i, b i * a i ^ n) = σ 0
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, hb, fun i => (hmap i).1]
    rw [← rep.2.2.2 n, hz, Int.cast_zero]
  have hnb : ∃ i, b i ≠ 0 := by
    obtain ⟨i,hi⟩ := hab
    exact ⟨i, fun he => hi (by rw [← hb i, he, map_zero])⟩
  let e := (Module.finrank ℚ K : ℝ)
  let B := (C k : ℝ) * (1 + Real.log M)
  let X := ((C k : ℝ)+k)*(1 + Real.log M) + k*Real.log ((n : ℝ)+2)
  have hm := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast (show 1 ≤ M by omega))
  have hn := Real.log_nonneg (show (1:ℝ) ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hx : B + k + k*Real.log ((n:ℝ)+2) ≤ X := by
    dsimp [B,X]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hm]
  have hbx : B + k ≤ X := (le_add_of_nonneg_right (by positivity)).trans hx
  have hB : e*B ≤ e*X := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (Nat.cast_nonneg k)).trans hbx) (by unfold e; positivity)
  have hX : 1 ≤ X := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact hk'.trans ((le_add_of_nonneg_left (by unfold B; positivity)).trans hbx)
  apply index_bound C F k L r n M hM hrL (SIC.limitBound k)
  apply stop k (C k) (F k) M n hM
  apply horb k K hd s n hsk a b ha hsep hsum hnb X hX (hdsc.trans hB)
  intro i
  refine ⟨(hbd i).1.trans hB, ?_⟩
  have hdeg : (Q i).natDegree < k := by
    have hi : (Q i).map σ.toRingHom = P i := (hmap i).2
    rw [← Polynomial.natDegree_map_eq_of_injective (f := σ.toRingHom) σ.injective, hi]
    exact (rep.2.2.1 i).2
  exact (eval_bound k n (Q i) hdeg B (hbd i).2).trans
    (mul_le_mul_of_nonneg_left hx (by positivity))

end SkBound
