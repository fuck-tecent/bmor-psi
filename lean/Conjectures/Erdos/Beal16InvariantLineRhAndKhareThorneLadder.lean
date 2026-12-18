import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

private lemma orbit_size {α : Type} [Fintype α] {q : ℕ} (hq : Nat.Prime q)
    (U : Equiv.Perm α) (hu : U ^ q = 1) (x : α) (hx : U x ≠ x) :
    q ≤ Fintype.card α := by
  let : Fact q.Prime := ⟨hq⟩
  have hp : Function.IsPeriodicPt U q x := by
    change (⇑U)^[q] x = x
    rw [← Equiv.Perm.coe_pow,hu]
    rfl
  have he : Function.minimalPeriod U x = q := Function.minimalPeriod_eq_prime hp hx
  exact he ▸ Function.minimalPeriod_le_card (f := (⇑U)) (x := x)

private lemma cycle_bound (c k n p a t : ℕ) (ht : t ≤ p) (ha : a ≤ k)
    (hkn : k ≤ n) (hc : c*p ≤ n + (p-1)*a) (hp : 1 ≤ p) :
    c*t + k ≤ n + t*k := by
  have ha' := hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (p-1) ha) n)
  by_cases h : c ≤ k
  · have := Nat.mul_le_mul_right t h
    rw [mul_comm t k]
    omega
  have h1 := Nat.mul_le_mul_left (c-k) ht
  rw [Nat.sub_mul,Nat.sub_mul] at h1
  have := Nat.mul_le_mul_right p (show k ≤ c by omega)
  have := Nat.mul_le_mul_right t (show k ≤ c by omega)
  rw [Nat.sub_mul,one_mul] at ha'
  rw [mul_comm t k]
  rw [mul_comm p k] at ha'
  have := Nat.mul_le_mul_right k hp
  rw [one_mul,mul_comm p k] at this
  omega

theorem Conjectures.Erdos.Beal16InvariantLineRhAndKhareThorneLadder : (
∀ (α : Type) [Fintype α] [DecidableEq α]
  (r q : ℕ) (hr : Nat.Prime r) (hq : Nat.Prime q) (hr5 : 5 ≤ r) (hrq : r < q)
  (U V : Equiv.Perm α)
  (hUq : U ^ q = 1) (hVq : V ^ q = 1) (hUVr : (U * V) ^ r = 1)
  (hU_fix : (Finset.univ.filter (fun x : α => U x = x)).card ≤ 1)
  (hV_fix : (Finset.univ.filter (fun x : α => V x = x)).card ≤ 1)
  (hUV_fix : (Finset.univ.filter (fun x : α => (U * V) x = x)).card ≤ 2)
  (hno_common : ∀ x : α, ¬ (U x = x ∧ V x = x))
  (hnonempty : Nonempty α)
  (cU cV cUV : ℕ)
  (hcU : cU * q ≤ Fintype.card α + (q - 1) * (Finset.univ.filter (fun x : α => U x = x)).card)
  (hcV : cV * q ≤ Fintype.card α + (q - 1) * (Finset.univ.filter (fun x : α => V x = x)).card)
  (hcUV : cUV * r ≤ Fintype.card α + (r - 1) * (Finset.univ.filter (fun x : α => (U * V) x = x)).card)
  (isModularMinusFamily : ℕ → ℕ → ℚ → Prop)
  (hKT_step : ∀ r' q' : ℕ, Nat.Prime r' → Nat.Prime q' → 5 ≤ r' → r' < q' →
    ((2 : ℚ) / 7 ≤ (q' : ℚ) - 6 - ((q' : ℚ) - 2) / (r' : ℚ) + 2 / (q' : ℚ)) →
    ∃ E : Finset ℚ, ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularMinusFamily r' q' t),
  (q ≤ Fintype.card α ∧
    (2 : ℚ) / 7 ≤ (Fintype.card α : ℚ) - (cU : ℚ) - (cV : ℚ) - (cUV : ℚ)) ∧
  (∀ r' q' : ℕ, Nat.Prime r' → Nat.Prime q' → 5 ≤ r' → r' < q' →
    (∀ h : ℕ, q' ≤ h →
      (2 : ℚ) / 7 ≤
        (h : ℚ) * (1 - 2 / (q' : ℚ) - 1 / (r' : ℚ))
          - 2 * (1 - 1 / (q' : ℚ)) - 2 * (1 - 1 / (r' : ℚ))) →
    ∃ E : Finset ℚ, ∀ t : ℚ, t ≠ 0 → t ≠ 1 → t ∉ E → isModularMinusFamily r' q' t)) := by
  intro α _ _ r q _ hq hr5 hrq U V hu hv _ fu fv fuv hn hne a b c ha hb hc family step
  have h7 : 7 ≤ q := by
    have h6 : q ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hq)
    omega
  have hqα : q ≤ Fintype.card α := by
    obtain ⟨x⟩ := hne
    by_cases hx : U x = x
    · exact orbit_size hq V hv x (fun e => hn x ⟨hx,e⟩)
    · exact orbit_size hq U hu x hx
  refine ⟨⟨hqα,?_⟩,?_⟩
  · have a1 := cycle_bound a 1 _ q _ 7 h7 fu (by omega) ha (by omega)
    have b1 := cycle_bound b 1 _ q _ 7 h7 fv (by omega) hb (by omega)
    have c1 := cycle_bound c 2 _ r _ 5 hr5 fuv (by omega) hc (by omega)
    have hn' : a + b + c + 1 ≤ Fintype.card α := by omega
    have he : (a:ℚ) + b + c + 1 ≤ (Fintype.card α:ℚ) := by exact_mod_cast hn'
    linarith
  · intro R Q hR hQ h5 hlt bound
    apply step R Q hR hQ h5 hlt
    refine (bound Q le_rfl).trans (le_of_eq ?_)
    have hr' : (R:ℚ) ≠ 0 := by exact_mod_cast hR.ne_zero
    have hq' : (Q:ℚ) ≠ 0 := by exact_mod_cast hQ.ne_zero
    field_simp
    ring
