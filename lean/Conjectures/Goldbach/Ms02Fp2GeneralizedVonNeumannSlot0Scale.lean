import Mathlib

namespace Mx06Aux

open Finset

noncomputable def dl {V : Type*} [Add V] (a : V) (G : V → ℂ) : V → ℂ :=
  fun u => G u * star (G (u + a))

section general
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

theorem cs1 (G b : V → ℂ) (e : V) (hb : ∀ u, ‖b u‖ ≤ 1)
    (hinv : ∀ (u : V) (t : ZMod p), b (u + t • e) = b u) :
    ‖∑ u, G u * b u‖ ^ 2 ≤
      (Fintype.card V : ℝ) / (p : ℝ) * (∑ s : ZMod p, ∑ u, dl (s • e) G u).re := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ u, G u * b u := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : V → ℂ, A = fun u => ∑ t : ZMod p, G (u + t • e) := ⟨_, rfl⟩
  rw [← hS]
  have ha : ∑ u, A u * b u = (p : ℂ) * S := by
    have h1 : ∀ t : ZMod p, ∑ u, G (u + t • e) * b u = S := by
      intro t
      rw [hS]
      exact Fintype.sum_equiv (Equiv.addRight (t • e)) _ _ (fun u => by simp [hinv])
    calc ∑ u, A u * b u = ∑ u, ∑ t : ZMod p, G (u + t • e) * b u := by
          simp only [hA, Finset.sum_mul]
      _ = ∑ t : ZMod p, ∑ u, G (u + t • e) * b u := Finset.sum_comm
      _ = (p : ℂ) * S := by simp [h1, ZMod.card]
  have hc : ∑ u, A u * star (A u) = (p : ℂ) * ∑ s : ZMod p, ∑ u, dl (s • e) G u := by
    have h1 : ∀ t t' : ZMod p, ∑ u, G (u + t • e) * star (G (u + t' • e))
        = ∑ u, dl ((t' - t) • e) G u := by
      intro t t'
      refine Fintype.sum_equiv (Equiv.addRight (t • e)) _ _ (fun u => ?_)
      have e1 : u + t • e + (t' • e - t • e) = u + t' • e := by abel
      simp only [dl, Equiv.coe_addRight, sub_smul, e1]
    have h2 : ∀ t : ZMod p, ∑ t' : ZMod p, ∑ u, dl ((t' - t) • e) G u
        = ∑ s : ZMod p, ∑ u, dl (s • e) G u := by
      intro t
      exact Fintype.sum_equiv (Equiv.subRight t) _ _ (fun t' => by simp)
    calc ∑ u, A u * star (A u)
        = ∑ u, ∑ t : ZMod p, ∑ t' : ZMod p, G (u + t • e) * star (G (u + t' • e)) := by
          simp only [hA, star_sum, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ t : ZMod p, ∑ u, ∑ t' : ZMod p, G (u + t • e) * star (G (u + t' • e)) :=
          Finset.sum_comm
      _ = ∑ t : ZMod p, ∑ t' : ZMod p, ∑ u, G (u + t • e) * star (G (u + t' • e)) :=
          Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
      _ = ∑ t : ZMod p, ∑ s : ZMod p, ∑ u, dl (s • e) G u := by simp only [h1, h2]
      _ = _ := by simp [ZMod.card]
  have hd : (∑ u, A u * star (A u)).re = ∑ u, ‖A u‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Complex.star_def, Complex.mul_conj']
    norm_cast
  have hb1 : ‖∑ u, A u * b u‖ ^ 2 ≤ (∑ u, ‖A u‖ ^ 2) * (Fintype.card V : ℝ) := by
    have h1 : ‖∑ u, A u * b u‖ ≤ ∑ u, ‖A u‖ * ‖b u‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun u _ => norm_mul _ _)
    have h2 : (∑ u, ‖A u‖ * ‖b u‖) ^ 2 ≤ (∑ u, ‖A u‖ ^ 2) * ∑ u, ‖b u‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ∑ u : V, ‖b u‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
      calc ∑ u : V, ‖b u‖ ^ 2 ≤ ∑ u : V, (1 : ℝ) := Finset.sum_le_sum (fun u _ => by
            have := hb u; have := norm_nonneg (b u); nlinarith)
        _ = _ := by simp
    calc ‖∑ u, A u * b u‖ ^ 2 ≤ (∑ u, ‖A u‖ * ‖b u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg (fun u _ => by positivity))
  rw [ha, norm_mul, mul_pow, Complex.norm_natCast, ← hd, hc] at hb1
  have hre : ((p : ℂ) * ∑ s : ZMod p, ∑ u, dl (s • e) G u).re
      = (p : ℝ) * (∑ s : ZMod p, ∑ u, dl (s • e) G u).re := by simp
  rw [hre] at hb1
  rw [div_mul_eq_mul_div, le_div_iff₀ hp0]
  have key : (p : ℝ) * (‖S‖ ^ 2 * p) ≤
      (p : ℝ) * ((Fintype.card V : ℝ) * (∑ s : ZMod p, ∑ u, dl (s • e) G u).re) := by
    nlinarith [hb1]
  exact le_of_mul_le_mul_left key hp0

end general

noncomputable def Wn (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Fintype V] (es : ℕ → V) : ℕ → (V → ℂ) → ℝ
  | 0, F => (∑ u, F u).re
  | (m + 1), F => ∑ s : ZMod p, Wn p es m (dl (s • es m) F)

noncomputable def Gn (p : ℕ) [Fact p.Prime] : ℕ → (ZMod p → ℂ) → ℝ
  | 0, g => (∑ n, g n).re
  | (m + 1), g => ∑ s : ZMod p, Gn p m (dl s g)

section general2
variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

theorem Wn_succ (es : ℕ → V) (m : ℕ) (F : V → ℂ) :
    Wn p es (m + 1) F = ∑ s : ZMod p, Wn p es m (dl (s • es m) F) := rfl

theorem Gn_succ (m : ℕ) (g : ZMod p → ℂ) :
    Gn p (m + 1) g = ∑ s : ZMod p, Gn p m (dl s g) := rfl

omit [Fintype V] in
theorem dl_mul_prod (a : V) (F : V → ℂ) (bs : ℕ → V → ℂ) (m : ℕ) (u : V) :
    dl a (fun u => F u * ∏ r ∈ range m, bs r u) u
      = dl a F u * ∏ r ∈ range m, dl a (bs r) u := by
  simp only [dl, star_mul', star_prod, Finset.prod_mul_distrib]
  ring

theorem gvn (es : ℕ → V) (m : ℕ) : ∀ (F : V → ℂ) (bs : ℕ → V → ℂ),
    (∀ r u, ‖bs r u‖ ≤ 1) → (∀ r (u : V) (t : ZMod p), bs r (u + t • es r) = bs r u) →
    ‖∑ u, F u * ∏ r ∈ range (m + 1), bs r u‖ ^ (2 ^ (m + 1)) ≤
      ((Fintype.card V : ℝ) ^ (2 ^ (m + 1) - 1) / (p : ℝ) ^ (m + 1)) * Wn p es (m + 1) F := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction m with
  | zero =>
    intro F bs hb hinv
    have h := cs1 F (bs 0) (es 0) (hb 0) (hinv 0)
    simpa [Wn, Complex.re_sum] using h
  | succ m ih =>
    intro F bs hb hinv
    obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (m + 1) = n' + 1 :=
      ⟨2 ^ (m + 1) - 1, by have := Nat.one_le_two_pow (n := m + 1); omega⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card V : ℝ) := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    rw [← hM]
    rw [← hM] at ih
    have h1 := cs1 (fun u => F u * ∏ r ∈ range (m + 1), bs r u) (bs (m + 1)) (es (m + 1))
      (hb (m + 1)) (hinv (m + 1))
    rw [← hM] at h1
    have hS : ∑ u, F u * ∏ r ∈ range (m + 1 + 1), bs r u
        = ∑ u, (F u * ∏ r ∈ range (m + 1), bs r u) * bs (m + 1) u := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.prod_range_succ, mul_assoc]
    obtain ⟨z, hz⟩ : ∃ z : ZMod p → ℂ, z = fun s => ∑ u, dl (s • es (m + 1)) F u *
        ∏ r ∈ range (m + 1), dl (s • es (m + 1)) (bs r) u := ⟨_, rfl⟩
    have h2 : (∑ s : ZMod p, ∑ u,
        dl (s • es (m + 1)) (fun u => F u * ∏ r ∈ range (m + 1), bs r u) u).re
        ≤ ∑ s : ZMod p, ‖z s‖ := by
      simp only [dl_mul_prod]
      rw [hz]
      exact (Complex.re_le_norm _).trans (norm_sum_le _ _)
    have h3 : ∀ s : ZMod p, ‖z s‖ ^ (n' + 1) ≤
        (M ^ n' / (p : ℝ) ^ (m + 1)) * Wn p es (m + 1) (dl (s • es (m + 1)) F) := by
      intro s
      have := ih (dl (s • es (m + 1)) F) (fun r => dl (s • es (m + 1)) (bs r)) ?_ ?_
      · rw [hn'] at this
        rw [hz]
        simpa using this
      · intro r u
        simp only [dl, norm_mul, norm_star]
        have a1 := hb r u
        have a2 := hb r (u + s • es (m + 1))
        have a3 := norm_nonneg (bs r u)
        have a4 := norm_nonneg (bs r (u + s • es (m + 1)))
        nlinarith
      · intro r u t
        simp only [dl]
        rw [add_right_comm, hinv, hinv]
    have h4 : (∑ s : ZMod p, ‖z s‖) ^ (n' + 1) ≤
        (p : ℝ) ^ n' * ∑ s : ZMod p, ‖z s‖ ^ (n' + 1) := by
      have := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (ZMod p)))
        (f := fun s => ‖z s‖) (fun s _ => norm_nonneg _) n'
      rw [Finset.card_univ, ZMod.card, div_le_iff₀ (by positivity)] at this
      linarith
    have h5 : ‖∑ u, F u * ∏ r ∈ range (m + 1 + 1), bs r u‖ ^ 2 ≤
        M / p * ∑ s : ZMod p, ‖z s‖ := by
      rw [hS]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hz0 : 0 ≤ ∑ s : ZMod p, ‖z s‖ := Finset.sum_nonneg (fun s _ => norm_nonneg _)
    calc ‖∑ u, F u * ∏ r ∈ range (m + 1 + 1), bs r u‖ ^ (2 ^ (m + 1 + 1))
        = (‖∑ u, F u * ∏ r ∈ range (m + 1 + 1), bs r u‖ ^ 2) ^ (n' + 1) := by
          rw [← pow_mul, ← hn', ← pow_succ']
      _ ≤ (M / p * ∑ s : ZMod p, ‖z s‖) ^ (n' + 1) :=
          pow_le_pow_left₀ (by positivity) h5 _
      _ = (M / p) ^ (n' + 1) * (∑ s : ZMod p, ‖z s‖) ^ (n' + 1) := mul_pow _ _ _
      _ ≤ (M / p) ^ (n' + 1) * ((p : ℝ) ^ n' * ∑ s : ZMod p, ‖z s‖ ^ (n' + 1)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ (M / p) ^ (n' + 1) * ((p : ℝ) ^ n' * ∑ s : ZMod p,
            (M ^ n' / (p : ℝ) ^ (m + 1)) * Wn p es (m + 1) (dl (s • es (m + 1)) F)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum (fun s _ => h3 s)
      _ = _ := by
          have e1 : 2 ^ (m + 1 + 1) - 1 = n' + 1 + n' := by
            rw [pow_succ, hn']; omega
          have hp1 : (p : ℝ) ≠ 0 := hp0.ne'
          rw [e1, ← Finset.mul_sum, Wn_succ es (m + 1) F, div_pow, pow_succ (p : ℝ) n',
            pow_succ (p : ℝ) (m + 1), pow_add M (n' + 1) n']
          field_simp

theorem Wn_comp (L : V →ₗ[ZMod p] ZMod p) (c : ℝ)
    (hL : ∀ G : ZMod p → ℂ, ∑ u, G (L u) = (c : ℂ) * ∑ n, G n) (es : ℕ → V) (m : ℕ) :
    (∀ r < m, L (es r) ≠ 0) → ∀ g : ZMod p → ℂ,
      Wn p es m (fun u => g (L u)) = c * Gn p m g := by
  induction m with
  | zero => intro _ g; simp [Wn, Gn, hL]
  | succ m ih =>
    intro hes g
    have hd : ∀ s : ZMod p, dl (s • es m) (fun u => g (L u))
        = fun u => dl (s * L (es m)) g (L u) := by
      intro s; funext u; simp [dl]
    rw [Wn_succ, Gn_succ, Finset.mul_sum]
    simp only [hd]
    refine Fintype.sum_equiv (Equiv.mulRight₀ (L (es m)) (hes m (Nat.lt_succ_self m))) _ _
      (fun s => ?_)
    rw [ih (fun r hr => hes r (Nat.lt_succ_of_lt hr))]
    rfl

end general2

noncomputable def cube (p : ℕ) (m : ℕ) (g : ZMod p → ℂ) (n : ZMod p) (h : Fin m → ZMod p) : ℂ :=
  ∏ eps : Fin m → Bool,
    bif Nat.bodd (∑ r : Fin m, bif eps r then 1 else 0)
      then star (g (n + ∑ r : Fin m, bif eps r then h r else 0))
      else g (n + ∑ r : Fin m, bif eps r then h r else 0)

theorem cube_dl (p m : ℕ) (g : ZMod p → ℂ) (s n : ZMod p) (h : Fin m → ZMod p) :
    cube p m (dl s g) n h = cube p m g n h * star (cube p m g (n + s) h) := by
  unfold cube
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun eps _ => ?_)
  have e : ∀ x : ZMod p, n + s + x = n + x + s := fun x => add_right_comm n s x
  generalize Nat.bodd (∑ r : Fin m, bif eps r then 1 else 0) = bb
  cases bb <;> simp [dl, e]

theorem prod_cons_bool {M : Type*} [CommMonoid M] (m : ℕ) [Fintype (Fin (m + 1) → Bool)]
    [Fintype (Fin m → Bool)] (φ : (Fin (m + 1) → Bool) → M) :
    ∏ eps, φ eps = (∏ eps', φ (Fin.cons true eps')) * ∏ eps', φ (Fin.cons false eps') := by
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool]
  rfl

theorem cube_succ (p m : ℕ) (g : ZMod p → ℂ) (n : ZMod p) (h : Fin (m + 1) → ZMod p) :
    cube p (m + 1) g n h
      = cube p m g n (Fin.tail h) * star (cube p m g (n + h 0) (Fin.tail h)) := by
  unfold cube
  rw [prod_cons_bool (M := ℂ) m]
  refine (mul_comm _ _).trans ?_
  rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun eps _ => ?_)
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, Bool.cond_true, Bool.cond_false,
    zero_add, Nat.bodd_add, Nat.bodd_one, Bool.true_xor, add_assoc]
  generalize Nat.bodd (∑ r : Fin m, bif eps r then 1 else 0) = bb
  cases bb <;> simp

theorem odd_iff_bodd (c : ℕ) : Odd c ↔ c.bodd = true := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.odd_add_one, ih, Nat.bodd_succ]
    cases c.bodd <;> simp

theorem ite_odd {α : Type*} (c : ℕ) [Decidable (Odd c)] (x y : α) :
    (if Odd c then x else y) = bif c.bodd then x else y := by
  by_cases h : Odd c
  · simp [h, (odd_iff_bodd c).mp h]
  · have h' : c.bodd = false := by
      rw [odd_iff_bodd] at h
      simpa using h
    simp [h, h']

theorem ite_bool {α : Type*} (b : Bool) [Decidable (b = true)] (x y : α) :
    (if b = true then x else y) = bif b then x else y := by
  cases b <;> simp

theorem cube_bridge (p m : ℕ) (g : ZMod p → ℂ) (n : ZMod p) (h : Fin m → ZMod p)
    (D : ∀ P : Prop, Decidable P) :
    (letI := D;
      ∏ eps : Fin m → Bool,
        if Odd ((Finset.univ.filter (fun r : Fin m => eps r)).card)
          then star (g (n + ∑ r : Fin m, if eps r then h r else 0))
          else g (n + ∑ r : Fin m, if eps r then h r else 0)) = cube p m g n h := by
  unfold cube
  simp only [Finset.card_filter, ite_bool, ite_odd]
  congr 1
  ext eps
  simp

theorem Gn_eq (p : ℕ) [Fact p.Prime] (m : ℕ) : ∀ g : ZMod p → ℂ,
    Gn p m g = ∑ h : Fin m → ZMod p, ∑ n : ZMod p, (cube p m g n h).re := by
  induction m with
  | zero => intro g; simp [Gn, cube, Complex.re_sum]
  | succ m ih =>
    intro g
    rw [Gn_succ, ← (Fin.consEquiv (fun _ : Fin (m + 1) => ZMod p)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [ih]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [cube_dl, cube_succ]
    simp [Fin.consEquiv_apply]

noncomputable def gfun (p H : ℕ) (vi : ℕ → ℂ) : ZMod p → ℂ :=
  fun a => if 1 ≤ a.val ∧ a.val ≤ H then vi a.val else 0

theorem sumval (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : N < p) (ψ : ℕ → ℂ) :
    (∑ x : ZMod p, if 1 ≤ x.val ∧ x.val ≤ N then ψ x.val else 0)
      = ∑ n ∈ Finset.Icc 1 N, ψ n := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => x.val) (fun n => (n : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using hx
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt (by omega)]
    exact hn
  · intro x _
    simp
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    exact ZMod.val_natCast_of_lt (by omega)
  · intro x _
    rfl

theorem val_add_mul (p : ℕ) [Fact p.Prime] (x d : ZMod p) (r : ℕ)
    (h : x.val + r * d.val < p) : (x + (r : ZMod p) * d).val = x.val + r * d.val := by
  have e : x + (r : ZMod p) * d = ((x.val + r * d.val : ℕ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt h]

theorem core (p : ℕ) [Fact p.Prime] (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) (hp : k * N < p)
    (w : ℕ → ℂ) (v : Fin k → ℕ → ℂ) (i : Fin k) (H : ℕ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (hv : ∀ j n, ‖v j n‖ ≤ 1)
    (hH0 : i.val = 0 → H = N) (hH1 : i.val ≠ 0 → H = k * N) :
    ‖∑ x ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, w d * ∏ j : Fin k, v j (x + j.val * d)‖
        ^ (2 ^ k)
      ≤ (p : ℝ) ^ (2 ^ (k + 1)) / (p : ℝ) ^ (k + 1) *
        ∑ h : Fin k → ZMod p, ∑ n : ZMod p, (cube p k (gfun p H (v i)) n h).re := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hNp : N < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left N (by omega)) hp
  have hmp : m + 1 < p := lt_of_le_of_lt (Nat.le_mul_of_pos_right (m + 1) (by omega)) hp
  obtain ⟨L, hLapp⟩ : ∃ L : ZMod p × ZMod p →ₗ[ZMod p] ZMod p,
      ∀ x d : ZMod p, L (x, d) = x + (i.val : ZMod p) * d :=
    ⟨LinearMap.fst _ _ _ + (i.val : ZMod p) • LinearMap.snd _ _ _, fun x d => by simp⟩
  have hL : ∀ G : ZMod p → ℂ, ∑ u, G (L u) = ((p : ℝ) : ℂ) * ∑ n, G n := by
    intro G
    rw [Fintype.sum_prod_type_right]
    have h1 : ∀ d : ZMod p, ∑ x : ZMod p, G (L (x, d)) = ∑ n, G n := by
      intro d
      exact Fintype.sum_equiv (Equiv.addRight ((i.val : ZMod p) * d)) _ _
        (fun x => by simp [hLapp])
    simp [h1, ZMod.card]
  obtain ⟨vv, hvvdef⟩ : ∃ vv : ℕ → ℕ → ℂ,
      vv = fun r n => if hr : r < m + 1 then v ⟨r, hr⟩ n else 0 := ⟨_, rfl⟩
  have hvv : ∀ r n, ‖vv r n‖ ≤ 1 := by
    intro r n
    rw [hvvdef]
    dsimp only
    split_ifs
    · exact hv _ _
    · simp
  have hvvj : ∀ (j : Fin (m + 1)) n, vv j.val n = v j n := by
    intro j n
    rw [hvvdef]
    simp [j.2]
  obtain ⟨es, hes_def⟩ : ∃ es : ℕ → ZMod p × ZMod p,
      es = fun r => if r = i.val then (1, 0) else ((r : ZMod p), -1) := ⟨_, rfl⟩
  obtain ⟨bs, hbs_def⟩ : ∃ bs : ℕ → ZMod p × ZMod p → ℂ, bs = fun r u =>
      if r = i.val then (if 1 ≤ u.2.val ∧ u.2.val ≤ N then w u.2.val else 0)
      else (if r = 0 then (if 1 ≤ u.1.val ∧ u.1.val ≤ N then 1 else 0) else 1) *
        vv r (u.1 + (r : ZMod p) * u.2).val := ⟨_, rfl⟩
  have hbi : ∀ u : ZMod p × ZMod p,
      bs i.val u = if 1 ≤ u.2.val ∧ u.2.val ≤ N then w u.2.val else 0 := by
    intro u
    rw [hbs_def]
    simp
  have hbr : ∀ r, r ≠ i.val → ∀ u : ZMod p × ZMod p,
      bs r u = (if r = 0 then (if 1 ≤ u.1.val ∧ u.1.val ≤ N then 1 else 0) else 1) *
        vv r (u.1 + (r : ZMod p) * u.2).val := by
    intro r hr u
    rw [hbs_def]
    simp [hr]
  have hb : ∀ r u, ‖bs r u‖ ≤ 1 := by
    intro r u
    by_cases hr : r = i.val
    · rw [hr, hbi]
      split_ifs
      · exact hw _
      · simp
    · rw [hbr r hr, norm_mul]
      have h1 : ‖(if r = 0 then (if 1 ≤ u.1.val ∧ u.1.val ≤ N then (1 : ℂ) else 0) else 1)‖
          ≤ 1 := by
        split_ifs <;> simp
      have h2 := hvv r (u.1 + (r : ZMod p) * u.2).val
      have h3 := norm_nonneg (vv r (u.1 + (r : ZMod p) * u.2).val)
      have h4 := norm_nonneg
        (if r = 0 then (if 1 ≤ u.1.val ∧ u.1.val ≤ N then (1 : ℂ) else 0) else 1)
      nlinarith
  have hinv : ∀ r (u : ZMod p × ZMod p) (t : ZMod p), bs r (u + t • es r) = bs r u := by
    intro r u t
    obtain ⟨x, d⟩ := u
    by_cases hr : r = i.val
    · have e1 : (x, d) + t • es r = (x + t, d) := by
        rw [hes_def]
        simp [hr]
      rw [e1, hr, hbi, hbi]
    · have e1 : (x, d) + t • es r = (x + t * (r : ZMod p), d - t) := by
        rw [hes_def]
        simp [hr, sub_eq_add_neg]
      rw [e1, hbr r hr, hbr r hr]
      have e2 : x + t * (r : ZMod p) + (r : ZMod p) * (d - t) = x + (r : ZMod p) * d := by ring
      dsimp only
      rw [e2]
      by_cases h0 : r = 0
      · subst h0
        simp
      · simp only [ite_eq_right h0]
  have hval : ∀ (x d : ZMod p) (r : ℕ), x.val ≤ N → d.val ≤ N → r < m + 1 →
      (x + (r : ZMod p) * d).val = x.val + r * d.val := by
    intro x d r hx hd hr
    apply val_add_mul
    have h1 : r * d.val ≤ m * N := Nat.mul_le_mul (Nat.lt_succ_iff.mp hr) hd
    have h2 : (m + 1) * N = m * N + N := Nat.succ_mul m N
    omega
  have hid : ∑ x ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
        w d * ∏ j : Fin (m + 1), v j (x + j.val * d)
      = ∑ u : ZMod p × ZMod p,
        gfun p H (v i) (L u) * ∏ r ∈ Finset.range (m + 1), bs r u := by
    rw [Fintype.sum_prod_type, ← sumval p N hNp]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases cx : 1 ≤ x.val ∧ x.val ≤ N
    · rw [ite_eq_left cx, ← sumval p N hNp]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      by_cases cd : 1 ≤ d.val ∧ d.val ≤ N
      · rw [ite_eq_left cd]
        have hg : gfun p H (v i) (L (x, d)) = v i (x.val + i.val * d.val) := by
          rw [hLapp, gfun]
          rw [hval x d i.val cx.2 cd.2 i.2]
          have hle : x.val + i.val * d.val ≤ H := by
            by_cases hi : i.val = 0
            · rw [hH0 hi, hi]
              omega
            · rw [hH1 hi]
              have h1 : i.val * d.val ≤ m * N :=
                Nat.mul_le_mul (Nat.lt_succ_iff.mp i.2) cd.2
              have h2 : (m + 1) * N = m * N + N := Nat.succ_mul m N
              omega
          rw [ite_eq_left ⟨by omega, hle⟩]
        have hprod : ∏ r ∈ Finset.range (m + 1), bs r (x, d)
            = w d.val * ∏ r ∈ (Finset.range (m + 1)).erase i.val,
                vv r (x.val + r * d.val) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr i.2), hbi]
          dsimp only
          rw [ite_eq_left cd]
          congr 1
          refine Finset.prod_congr rfl (fun r hr => ?_)
          rw [Finset.mem_erase, Finset.mem_range] at hr
          rw [hbr r hr.1]
          dsimp only
          rw [hval x d r cx.2 cd.2 hr.2, ite_eq_left cx]
          split_ifs <;> simp
        have hprod2 : ∏ j : Fin (m + 1), v j (x.val + j.val * d.val)
            = v i (x.val + i.val * d.val) * ∏ r ∈ (Finset.range (m + 1)).erase i.val,
                vv r (x.val + r * d.val) := by
          rw [← hvvj i, Finset.mul_prod_erase _ (fun r => vv r (x.val + r * d.val))
            (Finset.mem_range.mpr i.2), ← Fin.prod_univ_eq_prod_range]
          exact Finset.prod_congr rfl (fun j _ => (hvvj j _).symm)
        rw [hg, hprod, hprod2]
        ring
      · rw [ite_eq_right cd]
        have h0 : ∏ r ∈ Finset.range (m + 1), bs r (x, d) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr i.2) ?_
          rw [hbi]
          dsimp only
          rw [ite_eq_right cd]
        rw [h0, mul_zero]
    · rw [ite_eq_right cx]
      symm
      refine Finset.sum_eq_zero (fun d _ => ?_)
      by_cases hi : i.val = 0
      · have h0 : gfun p H (v i) (L (x, d)) = 0 := by
          rw [hLapp, hi]
          simp only [Nat.cast_zero, zero_mul, add_zero]
          rw [gfun]
          rw [hH0 hi, ite_eq_right cx]
        rw [h0, zero_mul]
      · have h0 : ∏ r ∈ Finset.range (m + 1), bs r (x, d) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) ?_
          rw [hbr 0 (fun h => hi h.symm)]
          dsimp only
          simp [cx]
        rw [h0, mul_zero]
  have hes : ∀ r < m + 1, L (es r) ≠ 0 := by
    intro r hr
    by_cases h : r = i.val
    · have e1 : es r = (1, 0) := by
        rw [hes_def]
        simp [h]
      rw [e1, hLapp]
      simp
    · have e1 : es r = ((r : ZMod p), -1) := by
        rw [hes_def]
        simp [h]
      rw [e1, hLapp]
      intro h0
      have h1 : (r : ZMod p) = (i.val : ZMod p) := by linear_combination h0
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at h1
      exact h h1
  have h1 := gvn (p := p) es m (fun u => gfun p H (v i) (L u)) bs hb hinv
  rw [Wn_comp L (p : ℝ) hL es (m + 1) hes, Gn_eq] at h1
  rw [hid]
  refine h1.trans (le_of_eq ?_)
  obtain ⟨n', hn'⟩ : ∃ n', 2 ^ (m + 1) = n' + 1 :=
    ⟨2 ^ (m + 1) - 1, by have := Nat.one_le_two_pow (n := m + 1); omega⟩
  have e1 : 2 ^ (m + 1) - 1 = n' := by omega
  have e2 : 2 ^ (m + 1 + 1) = (n' + n' + 1) + 1 := by
    rw [pow_succ, hn']
    omega
  have hp1 : (p : ℝ) ≠ 0 := hp0.ne'
  rw [e1, e2, Fintype.card_prod, ZMod.card]
  push_cast
  rw [mul_pow, pow_succ (p : ℝ) (n' + n' + 1), pow_succ (p : ℝ) (n' + n'),
    pow_add (p : ℝ) n' n', pow_succ (p : ℝ) (m + 1)]
  field_simp

theorem int_cast_inj (p : ℕ) (z z' : ℤ) (h : (z : ZMod p) = (z' : ZMod p))
    (hlt : |z - z'| < (p : ℤ)) : z = z' := by
  have h0 : ((z - z' : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [h]
    ring
  have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0) hlt
  omega

theorem vertex_lift (p : ℕ) [Fact p.Prime] (k H : ℕ) (h2 : 2 * H ≤ p) (a : ZMod p)
    (b : Fin k → ZMod p)
    (hv : ∀ S : Finset (Fin k), 1 ≤ (a + ∑ r ∈ S, b r).val ∧ (a + ∑ r ∈ S, b r).val ≤ H) :
    ∀ S : Finset (Fin k),
      (a.val : ℤ) + ∑ r ∈ S, (((a + b r).val : ℤ) - (a.val : ℤ))
        = ((a + ∑ r ∈ S, b r).val : ℤ) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    have h1 := hv {r}
    rw [Finset.sum_singleton] at h1
    have h0 := hv ∅
    rw [Finset.sum_empty, add_zero] at h0
    have hS := hv S
    have hI := hv (insert r S)
    rw [Finset.sum_insert hr] at hI
    apply int_cast_inj p
    · push_cast
      simp
    · rw [abs_lt]
      constructor <;> omega

theorem vertex_val (p : ℕ) [Fact p.Prime] (k H : ℕ) (vi : ℕ → ℂ)
    (n : ℤ) (h : Fin k → ℤ) (eps : Fin k → Bool) (hH : H < p)
    (h1 : 1 ≤ n + ∑ r : Fin k, (bif eps r then h r else 0))
    (h2 : n + ∑ r : Fin k, (bif eps r then h r else 0) ≤ (H : ℤ)) :
    gfun p H vi ((n : ZMod p) + ∑ r : Fin k, bif eps r then ((h r : ℤ) : ZMod p) else 0)
      = vi (n + ∑ r : Fin k, bif eps r then h r else 0).toNat := by
  obtain ⟨pt, hpt⟩ : ∃ pt : ℤ, pt = n + ∑ r : Fin k, (bif eps r then h r else 0) := ⟨_, rfl⟩
  rw [← hpt] at h1 h2 ⊢
  have e : (n : ZMod p) + ∑ r : Fin k, (bif eps r then ((h r : ℤ) : ZMod p) else 0)
      = ((pt.toNat : ℕ) : ZMod p) := by
    have e0 : ((pt.toNat : ℕ) : ZMod p) = ((pt : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e0, hpt, Int.cast_add, Int.cast_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    cases eps r <;> simp
  rw [e, gfun]
  rw [ZMod.val_natCast_of_lt (by omega), ite_eq_left ⟨by omega, by omega⟩]

theorem cube_bij (p : ℕ) [Fact p.Prime] (k H : ℕ) (vi : ℕ → ℂ) (h2 : 2 * H ≤ p) (h1 : 1 ≤ H) :
    (∑ h : Fin k → ZMod p, ∑ n : ZMod p, (cube p k (gfun p H vi) n h).re) =
    (letI := Classical.propDecidable;
      (((Finset.Icc 1 (H : ℤ) ×ˢ
          (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((H : ℤ) - 1)) ((H : ℤ) - 1)))).filter
          (fun nh => ∀ eps ∈ (Finset.univ : Finset (Fin k → Bool)),
            let pt : ℤ := nh.1 + Finset.univ.sum (fun r : Fin k => if eps r then nh.2 r else 0)
            1 ≤ pt ∧ pt ≤ (H : ℤ))).sum (fun nh =>
            ((Finset.univ : Finset (Fin k → Bool)).prod (fun eps =>
              let pt : ℕ :=
                (nh.1 + Finset.univ.sum (fun r : Fin k => if eps r then nh.2 r else 0)).toNat
              let val : ℂ := vi pt
              if Odd ((Finset.univ.filter (fun r : Fin k => eps r)).card)
                then star val else val)).re))) := by
  have hHp : H < p := by omega
  rw [← Fintype.sum_prod_type'
    (fun (h : Fin k → ZMod p) (n : ZMod p) => (cube p k (gfun p H vi) n h).re)]
  symm
  refine Finset.sum_of_injOn
    (fun nh => ((fun r => ((nh.2 r : ℤ) : ZMod p)), ((nh.1 : ℤ) : ZMod p))) ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Fintype.mem_piFinset] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hh, hn⟩ := hxy
    refine Prod.ext ?_ ?_
    · apply int_cast_inj p _ _ hn
      rw [abs_lt]
      constructor <;> omega
    · funext r
      have h3 := congrFun hh r
      apply int_cast_inj p _ _ h3
      have a1 := hx.1.2 r
      have a2 := hy.1.2 r
      rw [abs_lt]
      constructor <;> omega
  · intro x _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  · intro y _ hy
    obtain ⟨b, a⟩ := y
    dsimp only
    by_contra hne
    apply hy
    have hcube : cube p k (gfun p H vi) a b ≠ 0 := by
      intro h0
      apply hne
      rw [h0]
      simp
    unfold cube at hcube
    have hvert : ∀ eps : Fin k → Bool,
        1 ≤ (a + ∑ r, bif eps r then b r else 0).val ∧
          (a + ∑ r, bif eps r then b r else 0).val ≤ H := by
      intro eps
      have h3 := Finset.prod_ne_zero_iff.mp hcube eps (Finset.mem_univ _)
      by_contra hc
      apply h3
      have h4 : gfun p H vi (a + ∑ r, bif eps r then b r else 0) = 0 := by
        rw [gfun]
        rw [ite_eq_right hc]
      rw [h4]
      simp
    have hvS : ∀ S : Finset (Fin k),
        1 ≤ (a + ∑ r ∈ S, b r).val ∧ (a + ∑ r ∈ S, b r).val ≤ H := by
      intro S
      have h3 := hvert (fun r => if r ∈ S then true else false)
      simpa [Finset.sum_ite_mem] using h3
    have hlift := vertex_lift p k H h2 a b hvS
    have h0 := hvS ∅
    rw [Finset.sum_empty, add_zero] at h0
    have esum : ∀ (eps : Fin k → Bool) (f : Fin k → ℤ),
        (∑ r : Fin k, bif eps r then f r else 0)
          = ∑ r ∈ Finset.univ.filter (fun r => eps r = true), f r := by
      intro eps f
      rw [Finset.sum_filter]
      simp only [ite_bool]
    refine ⟨((a.val : ℤ), fun r => ((a + b r).val : ℤ) - (a.val : ℤ)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Fintype.mem_piFinset]
      refine ⟨⟨⟨by omega, by omega⟩, fun r => ?_⟩, fun eps _ => ?_⟩
      · have hr := hvS {r}
        rw [Finset.sum_singleton] at hr
        constructor <;> omega
      · simp only [ite_bool]
        rw [esum eps (fun r => ((a + b r).val : ℤ) - (a.val : ℤ)), hlift]
        have h5 := hvS (Finset.univ.filter (fun r => eps r = true))
        constructor <;> omega
    · refine Prod.ext ?_ ?_
      · funext r
        simp
      · simp
  · intro x hx
    obtain ⟨n, h⟩ := x
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Fintype.mem_piFinset] at hx
    obtain ⟨_, hpt⟩ := hx
    dsimp only
    rw [← cube_bridge p k _ _ _ Classical.propDecidable]
    congr 1
    refine Finset.prod_congr rfl (fun eps _ => ?_)
    have hp' := hpt eps (by simp)
    simp only [ite_bool] at hp'
    have hv := vertex_val p k H vi n h eps hHp hp'.1 hp'.2
    simp only [ite_bool]
    rw [hv]

end Mx06Aux

theorem Conjectures.Goldbach.Ms02Fp2GeneralizedVonNeumannSlot0Scale : (letI := Classical.propDecidable;
∀ k : ℕ, 2 ≤ k →
  ∃ C_k : ℝ, 0 < C_k ∧
    ∀ (N : ℕ) (w : ℕ → ℂ) (v : Fin k → ℕ → ℂ) (i : Fin k),
      1 ≤ N →
      (∀ n : ℕ, ‖w n‖ ≤ 1) →
      (∀ (j : Fin k) (n : ℕ), ‖v j n‖ ≤ 1) →
      let H_i : ℕ := if i.val = 0 then N else k * N
      let B : Finset (Fin k → Bool) := Finset.univ
      let Q_i : Finset (ℤ × (Fin k → ℤ)) :=
        (Finset.Icc 1 (H_i : ℤ) ×ˢ
          (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-((H_i : ℤ) - 1)) ((H_i : ℤ) - 1)))).filter
          (fun nh => ∀ eps ∈ B,
            let pt : ℤ := nh.1 + Finset.univ.sum (fun r : Fin k => if eps r then nh.2 r else 0)
            1 ≤ pt ∧ pt ≤ (H_i : ℤ))
      let U_pow : ℝ :=
        ((1 / (Q_i.card : ℝ)) *
          (Q_i.sum (fun nh =>
            (B.prod (fun eps =>
              let pt : ℕ := (nh.1 + Finset.univ.sum (fun r : Fin k => if eps r then nh.2 r else 0)).toNat
              let val : ℂ := v i pt
              if Odd ((Finset.univ.filter (fun r : Fin k => eps r)).card) then star val else val)).re)))
      let A_kor : ℂ :=
        (1 / (((N : ℝ) ^ 2 : ℝ) : ℂ)) *
          (Finset.Icc 1 N).sum (fun x =>
            (Finset.Icc 1 N).sum (fun d =>
              w d * Finset.univ.prod (fun j : Fin k => v j (x + j.val * d))))
      ‖A_kor‖ ^ (2 ^ k) ≤ C_k * U_pow) := by
  intro k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨(4 * (k : ℝ)) ^ (2 ^ (k + 1)), by positivity, ?_⟩
  intro N w v i hN hw hv H_i B Q_i U_pow A_kor
  have hkN : 0 < k * N := Nat.mul_pos (by omega) (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * (k * N)) (by omega)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hH0 : i.val = 0 → H_i = N := fun h => ite_eq_left h
  have hH1 : i.val ≠ 0 → H_i = k * N := fun h => ite_eq_right h
  have hHle : H_i ≤ k * N := by
    by_cases h : i.val = 0
    · rw [hH0 h]
      exact Nat.le_mul_of_pos_left N (by omega)
    · rw [hH1 h]
  have hHge : 1 ≤ H_i := by
    by_cases h : i.val = 0
    · rw [hH0 h]
      exact hN
    · rw [hH1 h]
      omega
  have hH2 : 2 * H_i ≤ p := by omega
  have hcore := Mx06Aux.core p k N (by omega) hN (by omega) w v i H_i hw hv hH0 hH1
  have hbij := Mx06Aux.cube_bij p k H_i (v i) hH2 hHge
  obtain ⟨Gs, hGs⟩ : ∃ Gs : ℝ, Gs = ∑ h : Fin k → ZMod p, ∑ n : ZMod p,
      (Mx06Aux.cube p k (Mx06Aux.gfun p H_i (v i)) n h).re := ⟨_, rfl⟩
  rw [← hGs] at hcore hbij
  have hU : U_pow = 1 / (Q_i.card : ℝ) * Gs := by
    rw [hbij]
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ x ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
      w d * ∏ j : Fin k, v j (x + j.val * d) := ⟨_, rfl⟩
  rw [← hS] at hcore
  have hA : ‖A_kor‖ = 1 / (N : ℝ) ^ 2 * ‖S‖ := by
    have hA0 : A_kor = (1 / (((N : ℝ) ^ 2 : ℝ) : ℂ)) * S := by rw [hS]
    rw [hA0, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcpos : (0 : ℝ) < (p : ℝ) ^ (2 ^ (k + 1)) / (p : ℝ) ^ (k + 1) := by positivity
  have hG0 : 0 ≤ Gs := by
    by_contra hneg
    have h3 : (p : ℝ) ^ (2 ^ (k + 1)) / (p : ℝ) ^ (k + 1) * Gs < 0 :=
      mul_neg_of_pos_of_neg hcpos (not_le.mp hneg)
    have h4 : (0 : ℝ) ≤ ‖S‖ ^ (2 ^ k) := by positivity
    linarith
  have hcard : (Q_i.card : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
    have h3 : Q_i.card ≤ p ^ (k + 1) := by
      refine (@Finset.card_filter_le _ _ _ (fun _ => Classical.propDecidable _)).trans ?_
      rw [Finset.card_product, Int.card_Icc,
        @Fintype.card_piFinset _ _ (fun a b => Classical.propDecidable (a = b)) _ _,
        Finset.prod_const,
        Int.card_Icc, Finset.card_univ, Fintype.card_fin]
      have a1 : ((H_i : ℤ) + 1 - 1).toNat ≤ p := by omega
      have a2 : ((H_i : ℤ) - 1 + 1 - -((H_i : ℤ) - 1)).toNat ≤ p := by omega
      calc ((H_i : ℤ) + 1 - 1).toNat * ((H_i : ℤ) - 1 + 1 - -((H_i : ℤ) - 1)).toNat ^ k
          ≤ p * p ^ k := Nat.mul_le_mul a1 (Nat.pow_le_pow_left a2 k)
        _ = p ^ (k + 1) := by ring
    exact_mod_cast h3
  have hX : (1 / (N : ℝ) ^ 2) ^ (2 ^ k) * (p : ℝ) ^ (2 ^ (k + 1))
      ≤ (4 * (k : ℝ)) ^ (2 ^ (k + 1)) := by
    have hpN : (p : ℝ) ≤ 4 * k * N := by
      have : p ≤ 4 * k * N := by linarith
      exact_mod_cast this
    have e1 : (1 / (N : ℝ) ^ 2) ^ (2 ^ k) = (1 / (N : ℝ)) ^ (2 ^ (k + 1)) := by
      rw [one_div_pow, ← pow_mul, ← pow_succ', one_div_pow]
    rw [e1, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [one_div, inv_mul_le_iff₀ hN0]
    linarith
  have hY : Gs / (p : ℝ) ^ (k + 1) ≤ 1 / (Q_i.card : ℝ) * Gs := by
    by_cases hQ : Q_i.card = 0
    · have hG : Gs = 0 := by
        rw [hbij]
        have hQe : Q_i = ∅ := Finset.card_eq_zero.mp hQ
        exact (congrArg (fun Q : Finset (ℤ × (Fin k → ℤ)) => Q.sum _) hQe).trans
          Finset.sum_empty
      rw [hG]
      simp
    · have hpos : (0 : ℝ) < Q_i.card := by exact_mod_cast Nat.pos_of_ne_zero hQ
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos hcard) hG0
  calc ‖A_kor‖ ^ (2 ^ k) = (1 / (N : ℝ) ^ 2) ^ (2 ^ k) * ‖S‖ ^ (2 ^ k) := by
        rw [hA, mul_pow]
    _ ≤ (1 / (N : ℝ) ^ 2) ^ (2 ^ k) *
          ((p : ℝ) ^ (2 ^ (k + 1)) / (p : ℝ) ^ (k + 1) * Gs) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
    _ = ((1 / (N : ℝ) ^ 2) ^ (2 ^ k) * (p : ℝ) ^ (2 ^ (k + 1))) *
          (Gs / (p : ℝ) ^ (k + 1)) := by ring
    _ ≤ (4 * (k : ℝ)) ^ (2 ^ (k + 1)) * (1 / (Q_i.card : ℝ) * Gs) :=
        mul_le_mul hX hY (div_nonneg hG0 (by positivity)) (by positivity)
    _ = (4 * (k : ℝ)) ^ (2 ^ (k + 1)) * U_pow := by rw [hU]
