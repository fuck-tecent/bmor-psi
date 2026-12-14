import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part009
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part010
import Mathlib
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/- AffineGeomBlock.  -/
section
open Finset

namespace PrimeHalfGap.PhaseTransfer

theorem affine_geom_block (r l h t : ℕ) (ht : 0 < t) (η : ℝ) :
    ‖(∑ n ∈ Ioc (r+t*l) (r+t*(l+h)), cis ((η/t)*(n:ℝ))) -
      cis ((η/t)*r) * (t:ℂ) * (∑ u ∈ Ioc l (l+h), cis (η*(u:ℝ)))‖ ≤
        (t:ℝ) * (h:ℝ) * |η| := by
  have htr : 0 < (t:ℝ) := by exact_mod_cast ht
  let f (n:ℕ) := cis ((η/t)*(n:ℝ))
  let g (u:ℕ) := cis (η*(u:ℝ))
  let v := cis ((η/t)*r)
  have one (a : ℕ) :
      ‖(∑ n ∈ Ioc a (a+t), f n) - (t:ℂ)*f (a+t)‖ ≤ (t:ℝ)*|η| := by
    have hconst : (t:ℂ)*f (a+t) = ∑ _n ∈ Ioc a (a+t), f (a+t) := by simp
    rw [hconst, ← sum_sub_distrib]
    calc
      _ ≤ ∑ n ∈ Ioc a (a+t), ‖f n - f (a+t)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Ioc a (a+t), |η| := by
        apply sum_le_sum
        intro n hn
        have ha : (a:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
        have hb : (n:ℝ) ≤ a+t := by exact_mod_cast (mem_Ioc.mp hn).2
        apply (cis_lipschitz _ _).trans
        rw [← mul_sub, abs_mul, abs_div, abs_of_pos htr, abs_of_nonpos (by
          push_cast; linarith : (n:ℝ) - ((a+t:ℕ):ℝ) ≤ 0)]
        push_cast
        calc
          _ ≤ (|η|/t)*t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = |η| := by field_simp
      _ = _ := by simp
  have hval (u:ℕ) : f (r+t*u) = v * g u := by
    dsimp [f,v,g]
    rw [← cis_add]
    congr 1
    push_cast
    field_simp
  change ‖(∑ n ∈ Ioc (r+t*l) (r+t*(l+h)), f n) -
      v*(t:ℂ)*(∑ u ∈ Ioc l (l+h), g u)‖ ≤ _
  induction h with
  | zero => simp [Finset.Ioc_self]
  | succ h ih =>
    let n := r+t*(l+h)
    have hend : r+t*(l+(h+1)) = n+t := by dsimp [n]; ring
    have hsplit := sum_Ioc_consecutive f
      (show r+t*l ≤ n by dsimp [n]; gcongr; omega) (Nat.le_add_right n t)
    have hcell := one n
    rw [← hend, hval] at hcell
    rw [hend, ← hsplit, Nat.add_succ, sum_Ioc_succ_top (by omega : l ≤ l+h), mul_add]
    rw [show (∑ x ∈ Ioc (r+t*l) n, f x)+(∑ x ∈ Ioc n (n+t), f x) -
          (v * (t:ℂ) * (∑ x ∈ Ioc l (l+h), g x) + v * (t:ℂ) * g (l+h+1)) =
        ((∑ x ∈ Ioc (r+t*l) n, f x) - v * (t:ℂ) * (∑ x ∈ Ioc l (l+h), g x)) +
        ((∑ x ∈ Ioc n (n+t), f x) - (t:ℂ) * (v*g (l+(h+1)))) by
          rw [← Nat.add_assoc l h 1]; ring]
    apply (norm_add_le ..).trans
    rw [hend] at hcell
    exact (add_le_add ih hcell).trans_eq (by push_cast; ring)

end PrimeHalfGap.PhaseTransfer
end

/- CompressedPrimeWindow.  -/
section
open Finset GoldbachDensity PrimeHalfGap.PhaseTransfer
open scoped Classical
namespace PrimeHalfGap.TruePrimeWindow

theorem affine_prime_reindex (r t q l h : ℕ) [NeZero t] [NeZero (t*q)]
    (g : ZMod (t*q) → ℂ) (f : ℕ → ℂ) (η : ℝ)
    (hout : ∀ z : ZMod (t*q), z.val % t ≠ r % t → g z = 0)
    (hon : ∀ u : ℕ, g ((r+t*u : ℕ) : ZMod (t*q)) = f u) :
    (∑ p ∈ (Ioc (r+t*l) (r+t*(l+h))).filter Nat.Prime,
      g (p:ZMod (t*q))*(Real.log p:ℂ)*cis ((η/t)*p)) =
      cis ((η/t)*r) * ∑ u ∈ Ioc l (l+h), f u*(PrimeHalfGap.weight (r+t*u):ℂ)*cis (η*u) := by
  let F (p:ℕ) := g (p:ZMod (t*q))*(PrimeHalfGap.weight p:ℂ)*cis ((η/t)*p)
  have ht := NeZero.pos t
  have h₁ : (∑ p ∈ (Ioc (r+t*l) (r+t*(l+h))).filter Nat.Prime,
      g (p:ZMod (t*q))*(Real.log p:ℂ)*cis ((η/t)*p)) =
      ∑ p ∈ Ioc (r+t*l) (r+t*(l+h)), F p := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime <;> simp [F,PrimeHalfGap.weight,hp]
  have h₂ : (∑ p ∈ Ioc (r+t*l) (r+t*(l+h)), F p) =
      ∑ p ∈ (Ioc (r+t*l) (r+t*(l+h))).filter (fun p => p ≡ r [MOD t]), F p := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p ≡ r [MOD t]
    · simp [hp]
    · have he : (p:ZMod (t*q)).val % t ≠ r % t := by
        simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right t q), Nat.ModEq] using hp
      simp [hp,F,hout _ he]
  rw [h₁,h₂,Wheel.Rough.affine_reindex r t l h ht,Finset.mul_sum]
  apply sum_congr rfl
  intro u _
  have hc : cis ((η/t)*((r+t*u:ℕ):ℝ)) = cis ((η/t)*r)*cis (η*u) := by
    rw [← cis_add]
    congr 1
    push_cast
    field_simp [show (t:ℝ) ≠ 0 by exact_mod_cast ht.ne']
  dsimp only [F]
  rw [hon,hc]
  ring

theorem compressed_weighted_window :
    ∃ C : ℝ, 0<C ∧ ∀ (X r t q l h : ℕ) [NeZero t] [NeZero (t*q)]
      (g : ZMod (t*q) → ℂ) (f : ℕ → ℂ) (η : ℝ),
      2 ≤ X → 1 ≤ r+t*l → r+t*(l+h) ≤ 4*X → t*q ≤ X → t*q ≤ r+t*l →
      (∀ v : (ZMod (t*q))ˣ, ‖g (v:ZMod (t*q))‖ ≤ 1) →
      (∀ z : ZMod (t*q), z.val % t ≠ r % t → g z = 0) →
      (∀ u, g ((r+t*u:ℕ):ZMod (t*q)) = f u) →
      let c := charCoefficient (fun v : (ZMod (t*q))ˣ => g v) 1
      ‖(∑ u ∈ Ioc l (l+h), f u*(PrimeHalfGap.weight (r+t*u):ℂ)*cis (η*u)) -
          (t:ℂ)*c*(∑ u ∈ Ioc l (l+h), cis (η*u))‖ ≤
        errorBound C (Real.sqrt q) X (r+t*l:ℕ) (t*h:ℕ) (η/t) c +
          ‖c‖*((t:ℝ)*(h:ℝ)*|η|) := by
  obtain ⟨C,hC,h₀⟩ := true_prime_fiber_all_real
  refine ⟨C,hC,?_⟩
  intro X r t q l h _ _ g f η hX hl hu hq hql hg hout hon
  let c := charCoefficient (fun v : (ZMod (t*q))ˣ => g v) 1
  let rot := cis ((η/t)*r)
  let S := ∑ u ∈ Ioc l (l+h), f u*(PrimeHalfGap.weight (r+t*u):ℂ)*cis (η*u)
  let U := ∑ u ∈ Ioc l (l+h), cis (η*u)
  let N := ∑ n ∈ Ioc (r+t*l) (r+t*(l+h)), cis ((η/t)*n)
  have hend : r+t*l+t*h = r+t*(l+h) := by ring
  have htrue := h₀ X (r+t*l) (t*h) t q r g (η / (t:ℝ)) hX hl (hend ▸ hu) hq hql hg
    (fun v hv => hout _ hv)
  dsimp only at htrue
  rw [hend,affine_prime_reindex _ _ _ _ _ g f η hout hon] at htrue
  have hgrid := affine_geom_block r l h t (NeZero.pos t) η
  change ‖N - rot*(t:ℂ)*U‖ ≤ _ at hgrid
  change ‖S-(t:ℂ)*c*U‖ ≤ errorBound C (Real.sqrt q) X (r+t*l:ℕ) (t*h:ℕ) (η/t) c + _
  calc
    _ = ‖rot*(S-(t:ℂ)*c*U)‖ := by rw [norm_mul,show ‖rot‖ = 1 from norm_cis _,one_mul]
    _ = ‖(rot*S-c*N) + c*(N-rot*(t:ℂ)*U)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le ..).trans (add_le_add htrue
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hgrid (norm_nonneg _)))

end PrimeHalfGap.TruePrimeWindow
end

/- FiberRamanujan.  -/
section
open Finset ArithmeticFunction
open scoped Classical

namespace PrimeHalfGap.Fiber

private noncomputable def mu (d : ℕ) : ℂ := (ArithmeticFunction.moebius d : ℤ)

private theorem mobius_indicator (n q : ℕ) (hq : 0 < q) :
    (if n.Coprime q then (1:ℂ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ n then mu d else 0 := by
  have hg : 0 < n.gcd q := Nat.gcd_pos_of_pos_right _ hq
  have he : q.divisors.filter (fun d => d ∣ n) = (n.gcd q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hq0 : q ≠ 0 := hq.ne'
    have hg0 : n.gcd q ≠ 0 := hg.ne'
    tauto
  rw [← Finset.sum_filter, he]
  change (if n.gcd q = 1 then (1:ℂ) else 0) =
    ∑ d ∈ (n.gcd q).divisors, (ArithmeticFunction.moebius d:ℂ)
  rw [← ArithmeticFunction.one_apply (R := ℂ)]
  rw [← ArithmeticFunction.coe_moebius_mul_coe_zeta]
  exact ArithmeticFunction.coe_mul_zeta_apply

private noncomputable def layer {q : ℕ} [NeZero q] (a r t d : ℕ) : ℂ :=
  ∑ x : ZMod q, if d ∣ r+t*x.val then ZMod.stdAddChar ((a : ZMod q)*x) else 0

private theorem layer_vanish {q a d : ℕ} [NeZero q] (ha : a.Coprime q)
    (hdq : d ∣ q) (hdlt : d < q) (hd : 0 < d) (r t : ℕ) : layer (q := q) a r t d = 0 := by
  let ψ := fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q)*x)
  let F := fun x : ZMod q => if d ∣ r+t*x.val then ψ x else 0
  have hinv (x : ZMod q) : (d ∣ r+t*(x+d).val) ↔ d ∣ r+t*x.val := by
    have h : (x+(d : ZMod q)).val ≡ x.val+d [MOD q] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp)
    have hh := (h.mul_left t).add_left r
    rw [hh.dvd_iff hdq]
    rw [mul_add, ← add_assoc, Nat.dvd_add_left (dvd_mul_left d t)]
  have hf (x : ZMod q) : F (x+d) = F x * ψ d := by
    unfold F ψ
    rw [mul_add, AddChar.map_add_eq_mul]
    simp only [hinv, ite_mul, zero_mul]
  have hshift : (∑ x, F x) = (∑ x, F x) * ψ d := by
    calc
      _ = ∑ x : ZMod q, F (x+d) := (Equiv.sum_comp (Equiv.addRight (d : ZMod q)) F).symm
      _ = _ := by simp only [hf, sum_mul]
  have hne : ψ d ≠ 1 := by
    intro hh
    have hz : (a:ZMod q)*(d:ZMod q) = 0 := ZMod.injective_stdAddChar
      (hh.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have hcu := (ZMod.isUnit_iff_coprime a q).2 ha
    have dz : (d:ZMod q) = 0 := hcu.mul_left_cancel (hz.trans (mul_zero _).symm)
    exact (Nat.not_dvd_of_pos_of_lt hd hdlt) ((ZMod.natCast_eq_zero_iff d q).1 dz)
  change (∑ x, F x) = 0
  by_contra hn
  apply hne
  apply mul_left_cancel₀ hn
  rw [mul_one]
  exact hshift.symm

private theorem fiber_bound {q : ℕ} [NeZero q] (a r t : ℕ) (hrt : r.Coprime t) :
    ‖layer (q := q) a r t q‖ ≤ 1 := by
  let T := univ.filter (fun x : ZMod q => q ∣ r+t*x.val)
  have ht : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have ex := (Finset.mem_filter.mp hx).2
    have ey := (Finset.mem_filter.mp hy).2
    have hunit : t.Coprime q := by
      by_contra! h
      obtain ⟨p,hp,hpt,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hpr := (Nat.dvd_add_left (hpt.trans (dvd_mul_right t x.val))).mp (hpq.trans ex)
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hrt hpr hpt)
    have he (k : ZMod q) (h : q ∣ r+t*k.val) : (r : ZMod q)+t*k = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff (r+t*k.val) q).mpr h
    apply ((ZMod.isUnit_iff_coprime t q).2 hunit).mul_left_cancel
    exact add_left_cancel ((he x ex).trans (he y ey).symm)
  unfold layer
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ x ∈ T, ‖ZMod.stdAddChar ((a : ZMod q)*x)‖ := norm_sum_le _ _
    _ = (T.card:ℝ) := by simp [ZMod.stdAddChar_apply]
    _ ≤ 1 := by exact_mod_cast ht

private theorem affine_factor {q : ℕ} [NeZero q] (a r t : ℕ) (ha : a.Coprime q) :
    (∑ x : ZMod q, (if (r+t*x.val).Coprime q then (1:ℂ) else 0) *
        ZMod.stdAddChar ((a:ZMod q)*x)) = mu q * layer (q := q) a r t q := by
  simp_rw [mobius_indicator _ q (NeZero.pos q), Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ d ∈ q.divisors, mu d * layer (q := q) a r t d := by
      apply sum_congr rfl
      intro d hd
      unfold layer
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by
      apply Finset.sum_eq_single q
      · intro d hd hne
        have hdq := Nat.dvd_of_mem_divisors hd
        rw [layer_vanish ha hdq (lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos q) hdq) hne)
          (Nat.pos_of_mem_divisors hd), mul_zero]
      · intro h
        exact (h (Nat.mem_divisors.mpr ⟨dvd_rfl,NeZero.ne q⟩)).elim

theorem zmod_affine_ramanujan {q : ℕ} [NeZero q] (a r t : ℕ) (ha : a.Coprime q)
    (hrt : r.Coprime t) :
    ‖∑ x : ZMod q, (if (r+t*x.val).Coprime q then (1:ℂ) else 0) *
        ZMod.stdAddChar ((a:ZMod q)*x)‖ ≤ 1 := by
  rw [affine_factor a r t ha, norm_mul]
  have hmu : ‖mu q‖ ≤ 1 := by
    rw [mu, Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  exact (mul_le_mul hmu (fiber_bound a r t hrt) (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem affine_range_eq_zmod {q : ℕ} [NeZero q] (a r t : ℕ) :
    (∑ k ∈ (range q).filter (fun k => (r+t*k).Coprime q),
      Complex.exp (((2*Real.pi*a*k/q : ℝ):ℂ)*Complex.I)) =
    ∑ x : ZMod q, (if (r+t*x.val).Coprime q then (1:ℂ) else 0) *
        ZMod.stdAddChar ((a:ZMod q)*x) := by
  rw [Finset.sum_filter]
  apply Finset.sum_bij (s := range q) (t := (univ : Finset (ZMod q))) (fun (k : ℕ) _ => (k : ZMod q))
  · simp
  · intro k hk j hj h
    exact ((ZMod.natCast_eq_natCast_iff k j q).mp h).eq_of_lt_of_lt (mem_range.mp hk) (mem_range.mp hj)
  · intro x _
    exact ⟨x.val,mem_range.mpr x.val_lt, ZMod.natCast_zmod_val _⟩
  · intro k hk
    rw [ZMod.val_natCast_of_lt (mem_range.mp hk)]
    split_ifs
    · rw [one_mul]
      have hz := ZMod.stdAddChar_coe (N := q) (a*k : ℕ)
      push_cast at hz
      rw [hz]
      push_cast
      congr 1
      ring
    · simp

theorem norm_affine_ramanujan {q : ℕ} (hq : 0 < q) (a r t : ℕ) (ha : a.Coprime q)
    (hrt : r.Coprime t) :
    ‖∑ k ∈ (range q).filter (fun k => (r+t*k).Coprime q),
      Complex.exp (((2*Real.pi*a*k/q : ℝ):ℂ)*Complex.I)‖ ≤ 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [affine_range_eq_zmod]
  exact zmod_affine_ramanujan a r t ha hrt

theorem affine_ramanujan_value {q : ℕ} [NeZero q] (a r t : ℕ) (ha : a.Coprime q)
    (hrt : r.Coprime t) :
    (∑ x : ZMod q, (if (r+t*x.val).Coprime q then (1:ℂ) else 0) *
        ZMod.stdAddChar ((a:ZMod q)*x)) =
      if t.Coprime q then (ArithmeticFunction.moebius q : ℂ) *
        ZMod.stdAddChar ((a:ZMod q)*(-(r:ZMod q)*(t:ZMod q)⁻¹)) else 0 := by
  rw [affine_factor a r t ha]
  by_cases ht : t.Coprime q
  · rw [ite_eq_left ht]
    have hu := (ZMod.isUnit_iff_coprime t q).2 ht
    let x₀ := -(r : ZMod q) * (t : ZMod q)⁻¹
    have he : (t:ZMod q) * x₀ = -r := by
      dsimp [x₀]
      calc
        _ = -(r:ZMod q) * ((t : ZMod q)*(t:ZMod q)⁻¹) := by ring
        _ = _ := by rw [ZMod.mul_inv_of_unit _ hu, mul_one]
    have iff0 (x : ZMod q) : q ∣ r+t*x.val ↔ x=x₀ := by
      have hx : q ∣ r+t*x.val ↔ (r:ZMod q)+(t:ZMod q)*x=0 := by
        simpa using (ZMod.natCast_eq_zero_iff (r+t*x.val) q).symm
      rw [hx]
      constructor
      · intro h
        apply hu.mul_left_cancel
        rw [he]
        linear_combination h
      · rintro rfl
        rw [he,add_neg_cancel]
    congr 1
    unfold layer
    simp only [iff0, Finset.sum_ite_eq', Finset.mem_univ, ite_true, x₀]
  · rw [ite_eq_right ht]
    have no (x : ZMod q) : ¬q ∣ r+t*x.val := by
      intro ex
      obtain ⟨p,hp,hpt,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp ht
      have hpr := (Nat.dvd_add_left (hpt.trans (dvd_mul_right t x.val))).mp (hpq.trans ex)
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hrt hpr hpt)
    simp [layer, no]

theorem affine_range_value {q : ℕ} [NeZero q] (a r t : ℕ) (ha : a.Coprime q)
    (hrt : r.Coprime t) :
    (∑ k ∈ (range q).filter (fun k => (r+t*k).Coprime q),
      Complex.exp (((2*Real.pi*a*k/q : ℝ):ℂ)*Complex.I)) =
      if t.Coprime q then (ArithmeticFunction.moebius q : ℂ) *
        ZMod.stdAddChar ((a:ZMod q)*(-(r:ZMod q)*(t:ZMod q)⁻¹)) else 0 := by
  rw [affine_range_eq_zmod, affine_ramanujan_value a r t ha hrt]

end PrimeHalfGap.Fiber
end

/- SieveResonance.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough
open ArithmeticFunction

private noncomputable def inverseNat : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

private theorem inverseNat_multiplicative : inverseNat.IsMultiplicative := by
  constructor
  · change ((1 : ℕ) : ℝ)⁻¹ = 1
    norm_num
  · intro m n _
    change ((m*n : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (n : ℝ)⁻¹
    simp [mul_comm]

theorem moebius_divisor_sum (t : ℕ) (ht : 0 < t) :
    (∑ d ∈ t.divisors, (ArithmeticFunction.moebius d : ℝ) / d) =
    (∏ p ∈ t.primeFactors, (1 - 1/(p:ℝ))) := by
  simpa only [inverseNat, ArithmeticFunction.coe_mk, one_div, div_eq_mul_inv, one_mul] using
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub inverseNat inverseNat_multiplicative ht.ne').symm

theorem multiple_divisor_sum (q t : ℕ) (hq : 0 < q) (ht : 0 < t) (hqt : q.Coprime t) :
    (∑ s ∈ (q*t).divisors.filter (fun s => q ∣ s), (ArithmeticFunction.moebius s : ℝ) / s) =
      (ArithmeticFunction.moebius q : ℝ) / q * ∏ p ∈ t.primeFactors, (1 - 1/(p:ℝ)) := by
  rw [← moebius_divisor_sum t ht, Finset.mul_sum]
  apply Finset.sum_nbij' (fun d => d/q) (q*·)
  · intro d hd
    obtain ⟨hds,hqd⟩ := mem_filter.mp hd
    obtain ⟨u,rfl⟩ := hqd
    rw [Nat.mul_div_cancel_left _ hq]
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hq (Nat.dvd_of_mem_divisors hds),ht.ne'⟩
  · intro u hu
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,(Nat.mul_pos hq ht).ne'⟩, dvd_mul_right q u⟩
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hu)
  · intro d hd
    exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro d _
    exact Nat.mul_div_cancel_left _ hq
  · intro d hd
    obtain ⟨hds, hqd⟩ := mem_filter.mp hd
    obtain ⟨u,rfl⟩ := hqd
    rw [Nat.mul_div_cancel_left _ hq]
    have hut := Nat.dvd_of_mul_dvd_mul_left hq (Nat.dvd_of_mem_divisors hds)
    rw [ArithmeticFunction.isMultiplicative_moebius.2 (hqt.coprime_dvd_right hut), Int.cast_mul,
      Nat.cast_mul, mul_div_mul_comm]

theorem sieve_resonance (z q : ℕ) :
    normalizer z * (∑ s ∈ (wheelModulus z).divisors.filter (fun s => q ∣ s),
      (ArithmeticFunction.moebius s : ℝ) / s) =
      if q ∣ wheelModulus z then (ArithmeticFunction.moebius q : ℝ) / q.totient else 0 := by
  classical
  let W := wheelModulus z
  have hW : 0 < W := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have hP : W.primeFactors = primes z := Nat.primeFactors_prod (fun p hp => (mem_filter.mp hp).2)
  have hsq : Squarefree W := by
    have h := Nat.squarefree_prod_primeFactors W
    rw [hP] at h
    change Squarefree (∏ p ∈ primes z, p)
    exact h
  by_cases hd : q ∣ W
  · rw [ite_eq_left hd]
    have hq : 0 < q := Nat.pos_of_dvd_of_pos hd hW
    let t := W/q
    have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hW hd) hq
    have hwqt : q*t = W := Nat.mul_div_cancel' hd
    have hg : W.gcd q = q := Nat.gcd_eq_right hd
    have hc : q.Coprime t := by
      simpa only [hg] using (Nat.coprime_div_gcd_of_squarefree (n:=q) hsq).symm
    have htf : t.primeFactors = activePrimes z q := by
      have h := Nat.primeFactors_div_gcd (n:=q) hsq hq.ne'
      rw [hg,hP] at h
      rw [show t = W/q by rfl,h]
      ext p
      simp only [mem_sdiff, activePrimes, mem_filter]
      apply and_congr_right
      intro hpp
      simp [Nat.mem_primeFactors_of_ne_zero hq.ne',(mem_filter.mp hpp).2]
    have hqb : q.primeFactors ⊆ primes z := hP ▸ Nat.primeFactors_mono hd hW.ne'
    have hsum := multiple_divisor_sum q t hq ht hc
    rw [hwqt,htf] at hsum
    rw [hsum]
    have hdens := active_density z q hq hqb
    calc
      _ = (ArithmeticFunction.moebius q : ℝ) * (normalizer z / (q:ℝ) *
          (∏ p ∈ activePrimes z q, (1 - 1/(p:ℝ)))) := by ring
      _ = _ := by rw [hdens, mul_one_div]
  · rw [ite_eq_right hd]
    have e : (wheelModulus z).divisors.filter (fun s => q ∣ s) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d h
      obtain ⟨hn,hqd⟩ := mem_filter.mp h
      exact hd (hqd.trans (Nat.dvd_of_mem_divisors hn))
    rw [e,sum_empty,mul_zero]

private theorem surviving_density (n : ℕ) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors,(1 - 1/(p:ℝ))) = (n.totient : ℝ)/n := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  have h' : (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1-1/(p:ℝ)) := by
    simpa [Rat.cast_prod,one_div] using h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hn.ne'),h',mul_comm]

theorem squarefree_resonance (n q : ℕ) (hn : Squarefree n) (hd : q ∣ n) :
    (∑ s ∈ n.divisors.filter (fun s => q ∣ s), (ArithmeticFunction.moebius s : ℝ) / s) =
      (∏ p ∈ n.primeFactors,(1-1/(p:ℝ))) * ((ArithmeticFunction.moebius q : ℝ)/q.totient) := by
  have hn' := hn.ne_zero.bot_lt
  have hq := Nat.pos_of_dvd_of_pos hd hn'
  let k := n/q
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn' hd) hq
  have hqk : q*k = n := Nat.mul_div_cancel' hd
  have hcop : q.Coprime k := by
    have hg := Nat.gcd_eq_right hd
    simpa only [hg] using (Nat.coprime_div_gcd_of_squarefree (n:=q) hn).symm
  rw [surviving_density n hn', ← hqk, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul,
    multiple_divisor_sum q k hq hk hcop, surviving_density k hk]
  have hφ : (q.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

theorem sieve_resonance_omitting (z q t : ℕ) (ht : 0 < t) (hcover : t.primeFactors ⊆ primes z) :
    let N := ∏ p ∈ activePrimes z t,p
    normalizer z * (∑ s ∈ N.divisors.filter (fun s => q ∣ s), (ArithmeticFunction.moebius s : ℝ)/s) =
      if q ∣ N then ((t:ℝ)/t.totient) * ((ArithmeticFunction.moebius q:ℝ)/q.totient) else 0 := by
  classical
  let N := ∏ p ∈ activePrimes z t,p
  have hN : N.primeFactors = activePrimes z t :=
    Nat.primeFactors_prod fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hsf : Squarefree N := by
    have hs := Nat.squarefree_prod_primeFactors N
    rw [hN] at hs
    exact hs
  change normalizer z * (∑ s ∈ N.divisors.filter (fun s => q ∣ s), (ArithmeticFunction.moebius s:ℝ)/s) = _
  by_cases hq : q ∣ N
  · rw [ite_eq_left hq, squarefree_resonance N q hsf hq,hN,← mul_assoc]
    have ha := active_density z t ht hcover
    have ht' : (t:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    congr 1
    calc
      _ = (t:ℝ) * (normalizer z / (t:ℝ) * (∏ p ∈ activePrimes z t,(1-1/(p:ℝ)))) := by field_simp
      _ = _ := by rw [ha,mul_one_div]
  · rw [ite_eq_right hq]
    have e : N.divisors.filter (fun s => q ∣ s) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      have pair := mem_filter.mp hs
      exact hq (pair.2.trans (Nat.dvd_of_mem_divisors pair.1))
    rw [e,sum_empty,mul_zero]

end PrimeHalfGap.Wheel.Rough
end

/- PrimeSieveCoefficientGap.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough

def activeProduct (z t : ℕ) : ℕ := ∏ p ∈ activePrimes z t, p

theorem coprime_activeProduct (z t : ℕ) : t.Coprime (activeProduct z t) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  have h := mem_filter.mp hp
  exact ((mem_filter.mp h.1).2.coprime_iff_not_dvd.mpr h.2).symm

theorem large_prime_of_nonresonance {z t q : ℕ} (hc : t.Coprime q)
    (hmu : ArithmeticFunction.moebius q ≠ 0) (hmiss : ¬ q ∣ activeProduct z t) :
    ∃ p ∈ q.primeFactors, z < p := by
  by_contra h
  push_neg at h
  have hs : q.primeFactors ⊆ activePrimes z t := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.two_le, h p hp⟩, hprime⟩, ?_⟩
    exact fun hpt => hprime.ne_one (Nat.eq_one_of_dvd_coprimes hc hpt (Nat.dvd_of_mem_primeFactors hp))
  have hd := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs
  rw [Nat.prod_primeFactors_of_squarefree (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu)] at hd
  exact hmiss hd

theorem totient_ge_cutoff_of_nonresonance {z t q : ℕ} (hc : t.Coprime q)
    (hmu : ArithmeticFunction.moebius q ≠ 0) (hmiss : ¬ q ∣ activeProduct z t) :
    z ≤ q.totient := by
  obtain ⟨p, hp, hzp⟩ := large_prime_of_nonresonance hc hmu hmiss
  have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2))
    (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at hφ
  omega

noncomputable def rootPhase (q a r t : ℕ) [NeZero q] : ℂ :=
  ZMod.stdAddChar ((a : ZMod q) * (-(r : ZMod q) * (t : ZMod q)⁻¹))

noncomputable def primeFiberCoefficient (q a r t : ℕ) : ℂ :=
  (∑ x ∈ (range q).filter (fun x => (r+t*x).Coprime q),
    Complex.exp (((2*Real.pi*a*x/q : ℝ) : ℂ)*Complex.I)) / ((t*q).totient : ℂ)

noncomputable def sieveFiberCoefficient (z q a r t : ℕ) [NeZero q] : ℂ :=
  rootPhase q a r t *
    ((normalizer z * (∑ s ∈ (activeProduct z t).divisors.filter (fun s => q ∣ s),
      (ArithmeticFunction.moebius s : ℝ) / s) / t : ℝ) : ℂ)

theorem primeFiber_value {q : ℕ} [NeZero q] (a r t : ℕ)
    (ha : a.Coprime q) (hr : r.Coprime t) :
    primeFiberCoefficient q a r t = if t.Coprime q then
      rootPhase q a r t * (ArithmeticFunction.moebius q : ℂ) /
        ((t.totient : ℂ) * (q.totient : ℂ)) else 0 := by
  unfold primeFiberCoefficient rootPhase
  rw [PrimeHalfGap.Fiber.affine_range_value a r t ha hr]
  split_ifs with h
  · rw [Nat.totient_mul h, Nat.cast_mul, mul_comm (ArithmeticFunction.moebius q : ℂ)]
  · simp

theorem sieveFiber_value {q : ℕ} [NeZero q] (z a r t : ℕ) (ht : 0 < t)
    (hcover : t.primeFactors ⊆ primes z) :
    sieveFiberCoefficient z q a r t = if q ∣ activeProduct z t then
      rootPhase q a r t * (ArithmeticFunction.moebius q : ℂ) /
        ((t.totient : ℂ) * (q.totient : ℂ)) else 0 := by
  unfold sieveFiberCoefficient activeProduct
  rw [sieve_resonance_omitting z q t ht hcover]
  split_ifs with hd
  · have ht' : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    push_cast
    field_simp
  · simp

theorem prime_sieve_coefficient_gap {q : ℕ} [NeZero q] (z a r t : ℕ) (hz : 0 < z)
    (ht : 0 < t) (hcover : t.primeFactors ⊆ primes z) (ha : a.Coprime q) (hr : r.Coprime t) :
    ‖primeFiberCoefficient q a r t - sieveFiberCoefficient z q a r t‖ ≤
      1 / ((t.totient : ℝ) * z) := by
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  have hφt : 0 < (t.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht
  rw [sieveFiber_value z a r t ht hcover]
  by_cases hd : q ∣ activeProduct z t
  · rw [ite_eq_left hd, primeFiber_value a r t ha hr,
      ite_eq_left ((coprime_activeProduct z t).of_dvd_right hd), sub_self, norm_zero]
    positivity
  rw [ite_eq_right hd, sub_zero]
  by_cases hc : t.Coprime q
  · by_cases hmu : ArithmeticFunction.moebius q = 0
    · rw [primeFiber_value a r t ha hr, ite_eq_left hc, hmu]
      simp
      positivity
    have hlarge := totient_ge_cutoff_of_nonresonance hc hmu hd
    have hφq : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    have hbound := PrimeHalfGap.Fiber.norm_affine_ramanujan (NeZero.pos q) a r t ha hr
    unfold primeFiberCoefficient
    rw [norm_div, Nat.totient_mul hc, Nat.cast_mul, norm_mul]
    simp only [Complex.norm_natCast]
    exact div_le_div₀ zero_le_one hbound (mul_pos hφt hz')
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hlarge) hφt.le)
  · rw [primeFiber_value a r t ha hr, ite_eq_right hc, norm_zero]
    positivity

theorem compressed_prime_sieve_coefficient_gap {q : ℕ} [NeZero q] (z a r t : ℕ) (hz : 0 < z)
    (ht : 0 < t) (hcover : t.primeFactors ⊆ primes z) (ha : a.Coprime q) (hr : r.Coprime t) :
    ‖(t : ℂ) * primeFiberCoefficient q a r t - (t : ℂ) * sieveFiberCoefficient z q a r t‖ ≤
      (t : ℝ) / ((t.totient : ℝ) * z) := by
  rw [← mul_sub, norm_mul, Complex.norm_natCast]
  simpa only [mul_one_div] using
    mul_le_mul_of_nonneg_left (prime_sieve_coefficient_gap z a r t hz ht hcover ha hr) (Nat.cast_nonneg t)

end PrimeHalfGap.Wheel.Rough
end

/- UnitFiberCoefficient.  -/
section
open Finset GoldbachDensity
open scoped Classical
namespace PrimeHalfGap.Wheel.Rough

noncomputable def compressedFiberPhase (t q r a : ℕ) [NeZero q] (v : ZMod (t*q)) : ℂ :=
  if v.val % t = r % t then ZMod.stdAddChar ((a : ZMod q) * ((v.val / t : ℕ) : ZMod q)) else 0

theorem outside_fiber (t q r a : ℕ) [NeZero q] (v : ZMod (t*q))
    (hv : v.val % t ≠ r % t) : compressedFiberPhase t q r a v = 0 := by
  simp [compressedFiberPhase, hv]

theorem norm_compressedFiberPhase_le (t q r a : ℕ) [NeZero q] (v : ZMod (t*q)) :
    ‖compressedFiberPhase t q r a v‖ ≤ 1 := by
  unfold compressedFiberPhase
  split_ifs <;> simp [ZMod.stdAddChar_apply]

private theorem affine_lt {r t k q : ℕ} (hr : r < t) (hk : k < q) :
    r+t*k < t*q := by
  calc
    _ < t + t*k := Nat.add_lt_add_right hr _
    _ = t*(k+1) := by ring
    _ ≤ t*q := Nat.mul_le_mul_left _ hk

theorem g_natCast_recovered (t q r a n : ℕ) [NeZero q] (hr : r < t) :
    compressedFiberPhase t q r a ((r+t*n : ℕ) : ZMod (t*q)) =
      ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)) := by
  have ht : 0 < t := by omega
  have hrep : (r+t*n) % (t*q) = r+t*(n % q) := by
    calc
      _ = (r+t*(n % q) + (t*q)*(n/q)) % (t*q) := by
        congr 1
        conv_lhs => rw [← Nat.mod_add_div n q]
        ring
      _ = r+t*(n % q) := by simp [Nat.mod_eq_of_lt (affine_lt hr (Nat.mod_lt n (NeZero.pos q)))]
  have hd : (r+t*(n % q))/t = n % q := by
    rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hr, Nat.zero_add]
  rw [compressedFiberPhase, ZMod.val_natCast, hrep, hd]
  simp

theorem unit_fiber_sum {V : Type*} [AddCommMonoid V] (t q r : ℕ) [NeZero (t*q)]
    (hr : r < t) (hrt : r.Coprime t) (f : ℕ → V) :
    (∑ u ∈ (univ : Finset (ZMod (t*q))ˣ).filter (fun u : (ZMod (t*q))ˣ => (u : ZMod (t*q)).val % t = r % t),
      f ((u : ZMod (t*q)).val / t)) =
      ∑ k ∈ (range q).filter (fun k => (r+t*k).Coprime q), f k := by
  have ht : 0 < t := by omega
  have rep (u : (ZMod (t*q))ˣ) (hu : (u : ZMod (t*q)).val % t = r % t) :
      r+t*((u : ZMod (t*q)).val/t) = (u : ZMod (t*q)).val := by
    rw [Nat.mod_eq_of_lt hr] at hu
    conv_lhs => rw [← hu, Nat.mod_add_div]
  apply sum_bij (fun (u : (ZMod (t*q))ˣ) _ => (u : ZMod (t*q)).val/t)
  · intro u hu
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul ht).mpr ?_), ?_⟩
    · simpa [Nat.mul_comm] using (u : ZMod (t*q)).val_lt
    · rw [rep u (mem_filter.mp hu).2]
      exact (ZMod.val_coe_unit_coprime u).of_dvd_right (dvd_mul_left q t)
  · intro u hu v hv he
    apply Units.ext
    apply ZMod.val_injective (t*q)
    rw [← rep u (mem_filter.mp hu).2, ← rep v (mem_filter.mp hv).2, he]
  · intro k hk
    obtain ⟨hk, hc⟩ := mem_filter.mp hk
    have hlt := affine_lt hr (mem_range.mp hk)
    have hc' : (r+t*k).Coprime (t*q) :=
      Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_add_mul_left_left r t k).mpr hrt, hc⟩
    let u := ZMod.unitOfCoprime (r+t*k) hc'
    have hv : (u : ZMod (t*q)).val = r+t*k := by
      rw [show (u : ZMod (t*q)) = ((r+t*k:ℕ) : ZMod (t*q)) from ZMod.coe_unitOfCoprime _ _,
        ZMod.val_natCast_of_lt hlt]
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp [hv]
    · rw [hv, Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt hr, Nat.zero_add]
  · intros; rfl

theorem unit_fiber_average (t q r a : ℕ) [NeZero q] [NeZero (t*q)] (hr : r < t)
    (hrt : r.Coprime t) :
    (∑ u : (ZMod (t*q))ˣ, compressedFiberPhase t q r a u) / ((t*q).totient : ℂ) =
      primeFiberCoefficient q a r t := by
  unfold primeFiberCoefficient compressedFiberPhase
  congr 1
  rw [← sum_filter, unit_fiber_sum t q r hr hrt (fun k : ℕ => ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)))]
  apply sum_congr rfl
  intro k hk
  have hz := ZMod.stdAddChar_coe (N := q) (a*k : ℕ)
  push_cast at hz
  rw [hz]
  push_cast
  congr 1
  ring

theorem g_full_coeff (t q r a : ℕ) [NeZero q] [NeZero (t*q)] (hr : r < t)
    (hrt : r.Coprime t) :
    charCoefficient (fun v : (ZMod (t*q))ˣ => compressedFiberPhase t q r a v) 1 =
      primeFiberCoefficient q a r t := by
  rw [← unit_fiber_average t q r a hr hrt]
  unfold charCoefficient
  congr 1
  apply sum_congr rfl
  intro u _
  simp [MulChar.one_apply u.isUnit]

end PrimeHalfGap.Wheel.Rough
end

/- CompressedPrimeFrequency.  -/
section
open Finset GoldbachDensity PrimeHalfGap.PhaseTransfer
open PrimeHalfGap.Wheel.Rough
open scoped Classical

namespace PrimeHalfGap.TruePrimeWindow

theorem compressed_prime_frequency :
    ∃ C : ℝ, 0<C ∧ ∀ (X r t q a l h : ℕ) [NeZero t] [NeZero q] [NeZero (t*q)] (η : ℝ),
      2 ≤ X → 1 ≤ r+t*l → r+t*(l+h) ≤ 4*X → t*q ≤ X → t*q ≤ r+t*l →
      r<t → r.Coprime t →
      let c := primeFiberCoefficient q a r t
      ‖(∑ u ∈ Ioc l (l+h), ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q)) *
        (PrimeHalfGap.weight (r+t*u):ℂ)*cis (η*u)) -
          (t:ℂ)*c*(∑ u ∈ Ioc l (l+h), cis (η*u))‖ ≤
        errorBound C (Real.sqrt q) X (r+t*l:ℕ) (t*h:ℕ) (η/t) c +
            ‖c‖*((t:ℝ)*(h:ℝ)*|η|) := by
  obtain ⟨C,hC,h₀⟩ := compressed_weighted_window
  refine ⟨C,hC,?_⟩
  intro X r t q a l h _ _ _ η hX hl hu hq hql hr hrt
  have h₁ := h₀ X r t q l h (compressedFiberPhase t q r a)
    (fun u => ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q))) η hX hl hu hq hql
    (fun v => norm_compressedFiberPhase_le t q r a v) (outside_fiber t q r a)
    (fun n => g_natCast_recovered t q r a n hr)
  simpa only [g_full_coeff t q r a hr hrt] using h₁

theorem harmonic_mul_cis (q a u : ℕ) [NeZero q] (η : ℝ) :
    ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q))*cis (η*u) =
      cis ((2*Real.pi*a/q + η)*u) := by
  have he := ZMod.stdAddChar_coe (N:=q) (a*u:ℕ)
  push_cast at he
  have he' : ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q)) =
      cis ((2*Real.pi*a/q)*u) := by
    rw [he]
    unfold cis
    push_cast
    congr 1
    ring
  rw [he', ← cis_add, add_mul]

theorem compressed_prime_additive :
    ∃ C : ℝ, 0<C ∧ ∀ (X r t q a l h : ℕ) [NeZero t] [NeZero q] [NeZero (t*q)] (η : ℝ),
      2 ≤ X → 1 ≤ r+t*l → r+t*(l+h) ≤ 4*X → t*q ≤ X → t*q ≤ r+t*l →
      r<t → r.Coprime t →
      let c := primeFiberCoefficient q a r t
      ‖(∑ u ∈ Ioc l (l+h), (PrimeHalfGap.weight (r+t*u):ℂ) * cis ((2*Real.pi*a/q+η)*u)) -
          (t:ℂ)*c*(∑ u ∈ Ioc l (l+h), cis (η*u))‖ ≤
        errorBound C (Real.sqrt q) X (r+t*l:ℕ) (t*h:ℕ) (η/t) c +
            ‖c‖*((t:ℝ)*(h:ℝ)*|η|) := by
  obtain ⟨C,hC,h₀⟩ := compressed_prime_frequency
  refine ⟨C,hC,?_⟩
  intro X r t q a l h _ _ _ η hX hl hu hq hql hr hrt
  have he (u : ℕ) : ZMod.stdAddChar ((a:ZMod q)*(u:ZMod q)) *
        (PrimeHalfGap.weight (r+t*u):ℂ)*cis (η*u) =
        (PrimeHalfGap.weight (r+t*u):ℂ) * cis ((2*Real.pi*a/q+η)*u) := by
    rw [mul_comm (ZMod.stdAddChar _) _,mul_assoc,harmonic_mul_cis]
  simpa only [he] using h₀ X r t q a l h η hX hl hu hq hql hr hrt

end PrimeHalfGap.TruePrimeWindow
end

/- Scale.  -/
section
open Filter Finset
namespace PrimeHalfGap.PhaseTransfer

lemma rational_scale {q Q H X L β : ℝ} (hq : 1 ≤ q) (hQ : q ≤ Q) (hX : 0 < X)
    (hL : 0 ≤ L) (hβ : |β| ≤ L / (q * Q)) (hH : H^2 / X ≤ Q * Real.sqrt Q) :
    Real.sqrt q * (1 + |β| * H^2 / X) ≤ (1+L) * Real.sqrt Q := by
  have hq0 : 0 < q := by linarith
  have hQ0 : 0 < Q := by linarith
  have h1 : Real.sqrt q ≤ q := Real.sqrt_le_self_iff.mpr (Or.inr hq)
  have h2 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg _
  have h3 : 0 ≤ H^2 / X := by positivity
  have ht : Real.sqrt q * (|β| * (H^2 / X)) ≤ L * Real.sqrt Q := by
    calc
      _ ≤ q * ((L / (q*Q)) * (Q * Real.sqrt Q)) := by gcongr
      _ = _ := by field_simp
  have hroot := Real.sqrt_le_sqrt hQ
  calc
    _ = Real.sqrt q + Real.sqrt q * (|β| * (H^2/X)) := by ring
    _ ≤ Real.sqrt Q + L * Real.sqrt Q := add_le_add hroot ht
    _ = _ := by ring

theorem width_parameters {X : ℝ} (hX : 0 < X) :
    (X ^ (11/20 : ℝ))^2 / X = X ^ (1/15 : ℝ) * Real.sqrt (X ^ (1/15 : ℝ)) ∧
    Real.sqrt X * Real.sqrt (X ^ (1/15 : ℝ)) / X ^ (11/20 : ℝ) = X ^ (-(1/60) : ℝ) := by
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  constructor
  · calc
      _ = X ^ ((11/20 : ℝ)*2-1) := by rw [Real.rpow_sub hX, Real.rpow_one,
          Real.rpow_mul hX.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ = _ := by norm_num
  · rw [← Real.rpow_sub hX]
    norm_num

end PrimeHalfGap.PhaseTransfer
end
