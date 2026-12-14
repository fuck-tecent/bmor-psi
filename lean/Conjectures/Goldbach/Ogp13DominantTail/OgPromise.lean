import Conjectures.Goldbach.Ogp13DominantTail.OgUnique

/-! Transport the condition on dominant terms along two compatible arithmetic progressions. -/
noncomputable section
namespace OG
open Polynomial Finset Filter

private def along (a d : ℕ) (z : ℂ) (p : ℂ[X]) : ℂ[X] :=
  C (z ^ a) * p.comp (C (d : ℂ) * X + C (a : ℂ))

private theorem along_degree {a d : ℕ} {z : ℂ} {p : ℂ[X]} (hz : z ≠ 0) (hd : 0 < d) :
    (along a d z p).natDegree = p.natDegree := by
  rw [along, natDegree_C_mul (pow_ne_zero a hz), natDegree_comp, natDegree_add_C,
    natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr hd.ne'), mul_one]

private theorem along_ne {a d : ℕ} {z : ℂ} {p : ℂ[X]} (hz : z ≠ 0) (hp : p ≠ 0)
    (hd : 0 < d) : along a d z p ≠ 0 := by
  have he : (C (d : ℂ) * X + C (a : ℂ)).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X _ (Nat.cast_ne_zero.mpr hd.ne')]
  refine mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ hz)) ?_
  intro h
  have hh := ((comp_eq_zero_iff.mp h).resolve_left hp).2
  exact one_ne_zero (he.symm.trans ((congrArg natDegree hh).trans (natDegree_C _)))

private theorem along_expSum {ι : Type} [Fintype ι] (z : ι → ℂ) (q : ι → ℂ[X])
    (a d n : ℕ) :
    expSum (fun i => z i ^ d) (fun i => along a d (z i) (q i)) n =
      expSum z q (a + d*n) := by
  unfold expSum
  apply sum_congr rfl
  intro i _
  dsimp only [along]
  rw [eval_mul, eval_C, eval_comp, eval_add, eval_C, eval_mul, eval_C, eval_X,
    Nat.cast_add, Nat.cast_mul, add_comm ((d : ℂ) * n), pow_add, pow_mul]
  ring

/-- The promise guarantees simplicity of every largest-modulus term, even when
the canonical expansion and the promised expansion have different periods. -/
theorem simple_top
    {u : ℕ → ℝ} {K r s : ℕ} {z : Fin s → ℂ} {Q : Fin s → Polynomial ℂ}
    (hp : Promise u) (h : Canon u K r z Q) : SimpleTop z Q := by
  classical
  obtain ⟨_, hz, _, hQ, hcanon⟩ := h
  obtain ⟨m, hm, hp⟩ := hp
  obtain ⟨S, R, hr, hsep, htop, N, he⟩ :=
    hp ((K+r) % m) (Nat.mod_lt _ hm)
  let L := AP.period K
  have hL : 0 < L := Nat.factorial_pos _
  let a := (K+r) / m
  let y : ↥S → ℂ := fun x => x.val
  let b : ↥S → ℂ[X] := fun x => R x.val
  have hy (x : ↥S) : y x ≠ 0 := (hr x.val x.property).1
  have hb (x : ↥S) : b x ≠ 0 := (hr x.val x.property).2
  have hi : Function.Injective (fun i => z i ^ m) := by
    intro i j hij
    exact of_not_not fun hne => hz.2 i j hne m hm hij
  have hj : Function.Injective (fun x => y x ^ L) := by
    intro x t heq
    exact of_not_not fun hn =>
      hsep x.val x.property t.val t.property (Subtype.coe_ne_coe.mpr hn) L hL heq
  -- Compare both expansions on the common progression with step L*m.
  have halign (n : ℕ) : K+r+L*(m*n) = m*(a+L*n) + (K+r) % m := by
    calc
      _ = m*a + (K+r) % m + L*(m*n) := by rw [show m*a + (K+r) % m = K+r from
        Nat.div_add_mod (K+r) m]
      _ = _ := by ring
  have hsame : ∀ᶠ n : ℕ in atTop,
      expSum (fun i => z i ^ m) (fun i => along 0 m (z i) (Q i)) n =
        expSum (fun x => y x ^ L) (fun x => along a L (y x) (b x)) n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN : N ≤ a + L*n := (hn.trans (Nat.le_mul_of_pos_left n hL)).trans
      (Nat.le_add_left _ _)
    rw [along_expSum z Q, along_expSum y b, zero_add, ← hcanon]
    change (u (K+r+L*(m*n)) : ℂ) = _
    rw [halign, he _ hN]
    exact (sum_coe_sort S (fun x => (R x).eval ((a+L*n : ℕ) : ℂ) * x ^ (a+L*n))).symm
  have hzy := exp_unique hi (fun i => pow_ne_zero _ (hz.1 i))
    (fun i => along_ne (hz.1 i) (hQ i).1 hm) hj hsame
  -- The reverse comparison ensures no larger promised root was missed.
  have hyz := exp_unique hj (fun x => pow_ne_zero _ (hy x))
    (fun x => along_ne (hy x) (hb x) hL) hi (hsame.mono fun _ h' => h'.symm)
  intro i hi'
  obtain ⟨x, hx, hpoly⟩ := hzy i
  have hdom (t : ℂ) (ht : t ∈ S) : ‖t‖ ≤ ‖x.val‖ := by
    obtain ⟨j, hj', _⟩ := hyz ⟨t, ht⟩
    apply (pow_le_pow_iff_left₀ (norm_nonneg (y ⟨t,ht⟩)) (norm_nonneg (y x)) hL.ne').mp
    rw [← norm_pow, ← norm_pow, hj', ← hx, norm_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hi' j) m
  have hd := congrArg natDegree hpoly
  rw [along_degree (hz.1 i) hm, along_degree (hy x) hL] at hd
  exact hd.trans (htop x.val x.property hdom)

end OG
