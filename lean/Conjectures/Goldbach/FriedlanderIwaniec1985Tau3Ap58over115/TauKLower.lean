import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauKFactor

/-!
Common divisor reduction and the simultaneous formula for each bucket.
The three gcd keys of the original frequencies determine all auxiliary
moduli and the bound for the common coefficient.
-/

noncomputable section
open Finset

namespace Dwork.Tau.CRT

variable {q m n : ℕ} [NeZero q] [NeZero m] [NeZero n]

/-- Reduction of a unit sum from modulus m n to modulus m. -/
theorem sum_units_reduce (m n : ℕ) [NeZero m] [NeZero n] :
    ∃ A : ℕ, A ≤ n ∧ ∀ F : (ZMod m)ˣ → ℂ,
      (∑ x : (ZMod (m * n))ˣ, F (ZMod.unitsMap (dvd_mul_right m n) x)) =
      (A : ℂ) * ∑ y : (ZMod m)ˣ, F y := by
  let π := ZMod.unitsMap (dvd_mul_right m n)
  let ker := univ.filter (fun x => π x = 1)
  have hf (y : (ZMod m)ˣ) : (univ.filter fun x => π x = y).card = ker.card := by
    obtain ⟨u,rfl⟩ := ZMod.unitsMap_surjective (dvd_mul_right m n) y
    apply card_equiv (Equiv.mulLeft u⁻¹)
    intro x
    simp only [ker, mem_filter, mem_univ, true_and, Equiv.coe_mulLeft, map_mul, map_inv,
      inv_mul_eq_one]
    exact eq_comm
  refine ⟨ker.card,?_,?_⟩
  · conv_rhs => rw [← card_range n]
    refine card_le_card_of_injOn (fun x => x.val.val / m) ?_ ?_
    · intro x _
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos m), mul_comm n]
      exact ZMod.val_lt _
    intro x hx y hy he
    change x.val.val / m = y.val.val / m at he
    have hu : π x = π y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hu' : ZMod.castHom (dvd_mul_right m n) (ZMod m) x.val =
        ZMod.castHom (dvd_mul_right m n) (ZMod m) y.val := congrArg Units.val hu
    have hmod : x.val.val % m = y.val.val % m := by
      have e : (x.val.val : ZMod m) = (y.val.val : ZMod m) := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)),
          ← map_natCast (ZMod.castHom (dvd_mul_right m n) (ZMod m)),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hu'
      simpa only [ZMod.val_natCast] using congrArg ZMod.val e
    apply Units.ext
    apply ZMod.val_injective
    exact (Nat.mod_add_div _ m).symm.trans (by rw [hmod,he,Nat.mod_add_div])
  intro F
  rw [← sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := π)
    (fun _ _ => mem_univ _) F, mul_sum]
  exact sum_congr rfl fun y _ => by rw [sum_const, nsmul_eq_mul, hf]

theorem K_lower (h : m * n = q) :
    ∃ A : ℕ, A ≤ n ∧
      ∀ a b c : ZMod q, IsUnit a → IsUnit b → IsUnit c →
        ∃ x y z : ZMod m, IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ ∀ r s t : ℕ,
          K (a * (↑(n * r) : ZMod q)) (b * (↑(n * s) : ZMod q)) (c * (↑(n * t) : ZMod q)) =
            (A : ℂ) ^ 2 * K (x * (r : ZMod m)) (y * (s : ZMod m)) (z * (t : ZMod m)) := by
  subst q
  obtain ⟨A,hA,hs⟩ := sum_units_reduce m n
  refine ⟨A,hA,?_⟩
  intro a b c ha hb hc
  let π := ZMod.castHom (dvd_mul_right m n) (ZMod m)
  let f := ZMod.unitsMap (dvd_mul_right m n)
  have hu (u : (ZMod (m * n))ˣ) : π u.val = (f u).val := rfl
  refine ⟨π a,π b,π c,ha.map _,hb.map _,hc.map _,?_⟩
  intro r s t
  unfold K
  rw [sq, mul_assoc (A : ℂ) (A : ℂ), ← hs, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← hs]
  refine sum_congr rfl fun y _ => ?_
  push_cast
  let E := a * (r : ZMod (m * n)) * x.val + b * (s : ZMod (m * n)) * y.val +
    c * (t : ZMod (m * n)) * ((x * y)⁻¹).val
  trans phase ((n : ZMod (m * n)) * E)
  · congr 1
    dsimp [E]
    ring
  rw [phase_reduce]
  change phase (π E) = _
  simp only [E, map_add, map_mul, map_natCast, hu, map_inv, f]

/-- Exact information shared by an entire triple of gcd classes. -/
def Reduced (q : ℕ) [NeZero q] (i j k : ℕ) : Prop :=
  ∃ (d V M g₁ g₂ g₃ : ℕ) (_ : NeZero M) (W : ℂ),
    d * V * M = q ∧ i = d * g₁ ∧ j = d * g₂ ∧ k = d * g₃ ∧
    g₁ ∣ V ∧ g₂ ∣ V ∧ g₃ ∣ V ∧
    (∀ r : ℕ, (i * r).gcd q = i → r.Coprime M) ∧
    (∀ r : ℕ, (j * r).gcd q = j → r.Coprime M) ∧
    (∀ r : ℕ, (k * r).gcd q = k → r.Coprime M) ∧
    ‖W‖ ≤ (d : ℝ) ^ 2 * ((g₁ : ℝ) * g₂ * g₃ / V) ∧
    ∀ a b c : ZMod q, IsUnit a → IsUnit b → IsUnit c →
      ∃ z : ZMod M, IsUnit z ∧
      ∀ r s t : ℕ, (i * r).gcd q = i → (j * s).gcd q = j → (k * t).gcd q = k →
        K (a * (↑(i * r) : ZMod q)) (b * (↑(j * s) : ZMod q)) (c * (↑(k * t) : ZMod q)) =
          W * K3 (z * (↑(r * s * t) : ZMod M))

theorem reduce_keys {i j k : ℕ} (hi : i ∣ q) (hj : j ∣ q) (hk : k ∣ q) :
    Reduced q i j k := by
  let d := i.gcd (j.gcd k)
  have di : d ∣ i := Nat.gcd_dvd_left _ _
  have dj : d ∣ j := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have dk : d ∣ k := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have dq := di.trans hi
  let Q := q / d
  have hq : Q * d = q := Nat.div_mul_cancel dq
  have hq0 := NeZero.ne q
  have hd : 0 < d := Nat.pos_of_dvd_of_pos dq (NeZero.pos q)
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero Q := ⟨fun h => hq0 (by rw [← hq, h, zero_mul])⟩
  have hp : (i / d).gcd ((j / d).gcd (k / d)) = 1 := by
    rw [Nat.gcd_div dj dk, Nat.gcd_div di (Nat.dvd_gcd dj dk)]
    exact Nat.div_self hd
  have aux {u : ℕ} (hu : u ∣ q) (du : d ∣ u) : u / d ∣ Q := by
    rw [← Nat.mul_dvd_mul_iff_right hd, Nat.div_mul_cancel du, hq]
    exact hu
  obtain ⟨V,M,hM,B,he,hv,h₁,h₂,h₃,hB,hf⟩ := factor Q (aux hi di) (aux hj dj) (aux hk dk) hp
  obtain ⟨A,hA,hk'⟩ := K_lower hq
  have e : d * V * M = q := by rw [mul_assoc, he, mul_comm, hq]
  have hv0 : 0 < V := Nat.pos_of_dvd_of_pos (show V ∣ Q from ⟨M,he.symm⟩) (NeZero.pos Q)
  have key {u r : ℕ} (du : d ∣ u) (hr : (u * r).gcd q = u) :
      (u / d * r).gcd Q = u / d := by
    apply Nat.eq_of_mul_eq_mul_left hd
    rw [← Nat.gcd_mul_left, ← mul_assoc, Nat.mul_div_cancel' du,
      show d * Q = q by rw [mul_comm,hq], hr]
  have cop {u : ℕ} (du : d ∣ u) (hv' : u / d ∣ V) (r : ℕ) (hr : (u * r).gcd q = u) :
      r.Coprime M := key_coprime hv hv' (by rw [he]; exact key du hr)
  refine ⟨d,V,M,i / d,j / d,k / d,hM,(A : ℂ) ^ 2 * B,e,(Nat.mul_div_cancel' di).symm,
    (Nat.mul_div_cancel' dj).symm,(Nat.mul_div_cancel' dk).symm,h₁,h₂,h₃,
    cop di h₁,cop dj h₂,cop dk h₃,?_,?_⟩
  · rw [norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hA) _)
      ((le_div_iff₀ (by positivity : (0 : ℝ) < V)).mpr hB) (norm_nonneg _) (by positivity)
  intro a b c ha hb hc
  obtain ⟨x,y,z,hx,hy,hz,hk''⟩ := hk' a b c ha hb hc
  obtain ⟨w,hw,ht⟩ := hf x y z hx hy hz
  refine ⟨w,hw,?_⟩
  intro r s t hr hs ht'
  have hu := hk'' (i / d * r) (j / d * s) (k / d * t)
  rw [← mul_assoc d, ← mul_assoc d, ← mul_assoc d, Nat.mul_div_cancel' di,
    Nat.mul_div_cancel' dj, Nat.mul_div_cancel' dk] at hu
  rw [hu, ht _ _ _ (key di hr) (key dj hs) (key dk ht'), mul_assoc ((A : ℂ) ^ 2) B]

end Dwork.Tau.CRT
