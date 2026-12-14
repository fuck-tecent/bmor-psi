import Conjectures.Goldbach.OaildGoldRough.FI.FracMomentOrth

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/FracMomentLayer.lean, Apache-2.0. -/

/-!
# Completing the short interval and grouping by the common divisor

The map from v to its inverse modulo c has multiplicity at most three
on the interval from 1 through 3N when c ≥ N. We keep the quotient of
v − 1 by c as an additional index to obtain an injection.
-/

noncomputable section
namespace FIGold.FracMoment
open Finset Goldbach.Dyadic2k.HighModulus

def phaseSum (A : ℤ) (V : Finset (ℤ × ℕ)) (w : ℤ × ℕ → ℂ) (c v : ℕ) : ℂ :=
  ∑ a ∈ V.filter (fun a => a.2.Coprime c), w a * dispersionInversePhase c (A * a.1) (v * a.2)

def count (m c : ℕ) (A : ℤ) (V : Finset (ℤ × ℕ)) : ℝ :=
  (((Fintype.piFinset (fun _ : Fin (2*m) => V)).filter
    (fun t => (c : ℤ) ∣ A * fracDet t)).card : ℝ)

private theorem phaseSum_eq {c v : ℕ} [NeZero c] (hv : v.Coprime c) (A : ℤ)
    (V : Finset (ℤ × ℕ)) (w : ℤ × ℕ → ℂ) :
    phaseSum A V w c v =
      fracSum A (V.filter (fun a => a.2.Coprime c)) w ((v : ZMod c)⁻¹) := by
  unfold phaseSum fracSum
  refine sum_congr rfl fun a ha => ?_
  have hr : a.2.Coprime c := (mem_filter.mp ha).2
  have he : ((v : ZMod c) * (a.2 : ZMod c))⁻¹ =
      (v : ZMod c)⁻¹ * (a.2 : ZMod c)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [mul_mul_mul_comm, ZMod.coe_mul_inv_eq_one _ hv, ZMod.coe_mul_inv_eq_one _ hr, one_mul]
  rw [dispersionInversePhase_of_neZero, Nat.cast_mul, he, Int.cast_mul, wave]
  congr 2
  ring

private theorem complete {c N : ℕ} [NeZero c] (hNc : N ≤ c)
    (g : ZMod c → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ v ∈ (r5MS N).filter (Nat.Coprime c), g ((v : ZMod c)⁻¹)) ≤
      3 * ∑ x : ZMod c, g x := by
  let f (v : ℕ) := ((v - 1) / c, (v : ZMod c)⁻¹)
  let S := (r5MS N).filter (Nat.Coprime c)
  have hf : Set.InjOn f ↑S := by
    intro u hu v hv he
    obtain ⟨hu, hcu⟩ := mem_filter.mp hu
    obtain ⟨hv, hcv⟩ := mem_filter.mp hv
    have hu₀ := (mem_Ioc.mp hu).1
    have hv₀ := (mem_Ioc.mp hv).1
    have hq : (u-1) / c = (v-1) / c := congrArg Prod.fst he
    have hi : (u : ZMod c)⁻¹ = (v : ZMod c)⁻¹ := congrArg Prod.snd he
    have hmod : (u : ZMod c) = (v : ZMod c) := by
      apply (ZMod.inv_mul_eq_one_of_isUnit ((ZMod.isUnit_iff_coprime u c).2 hcu.symm) _).mp
      rw [hi, mul_comm, ZMod.coe_mul_inv_eq_one _ hcv.symm]
    have hm : (u-1) % c = (v-1) % c := by
      change u - 1 ≡ v - 1 [MOD c]
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sub hu₀, Nat.cast_sub hv₀, hmod]
    have h := Nat.mod_add_div (u-1) c
    rw [hm, hq, Nat.mod_add_div] at h
    omega
  have hf' : S.image f ⊆ range 3 ×ˢ (univ : Finset (ZMod c)) := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨hv₀,hvN⟩ := mem_Ioc.mp (mem_filter.mp hv).1
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos c)).2
    omega
  have h := sum_le_sum_of_injOn (f := fun v : ℕ => g ((v : ZMod c)⁻¹))
    (g := fun p : ℕ × ZMod c => g p.2) f hf hf' (fun _ _ => le_rfl) (fun _ _ _ => hg _)
  simpa only [sum_product, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] using h

theorem interval_moment {N c : ℕ} (hN : 0 < N) (hNc : N ≤ c) (m : ℕ) (A : ℤ)
    (V : Finset (ℤ × ℕ)) (hV : ∀ a ∈ V, flip a ∈ V)
    (w : ℤ × ℕ → ℂ) (hw : ∀ a ∈ V, ‖w a‖ ≤ 1) :
    (∑ v ∈ (r5MS N).filter (Nat.Coprime c), ‖phaseSum A V w c v‖^(2*m)) ≤
      3 * c * count m c A V := by
  let : NeZero c := ⟨(hN.trans_le hNc).ne'⟩
  let U := V.filter (fun a => a.2.Coprime c)
  have hU : ∀ a ∈ U, flip a ∈ U := by
    intro a ha
    exact mem_filter.mpr ⟨hV _ (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  have hsub : count m c A U ≤ count m c A V := by
    unfold count
    apply Nat.cast_le.mpr
    apply card_le_card
    intro t ht
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (fun i => (mem_filter.mp (Fintype.mem_piFinset.mp ht i)).1), hm⟩
  rw [mul_assoc]
  calc
    _ = ∑ v ∈ (r5MS N).filter (Nat.Coprime c),
        ‖fracSum A U w ((v : ZMod c)⁻¹)‖^(2*m) := by
      refine sum_congr rfl fun v hv => ?_
      rw [phaseSum_eq (mem_filter.mp hv).2.symm]
    _ ≤ 3 * ∑ x : ZMod c, ‖fracSum A U w x‖^(2*m) :=
      complete hNc _ (fun _ => by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((moment_le m A U hU (fun _ ha => (mem_filter.mp ha).2) w
        (fun _ ha => hw _ (mem_filter.mp ha).1)).trans
        (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))) (by norm_num)

def bucket (a : ℤ × ℕ) : ℕ := Nat.log 2 (a.1.natAbs.gcd a.2)

theorem pow_sum_bound {ι : Type*} {m : ℕ} (hm : 0 < m) (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ i ∈ S, f i)^m ≤ (S.card : ℝ)^(m-1) * ∑ i ∈ S, (f i)^m := by
  simpa only [Nat.sub_add_cancel hm] using pow_sum_le_card_mul_sum_pow hf (m-1)

theorem split_phase {m k : ℕ} (hm : 0 < m) (A : ℤ) (V : Finset (ℤ × ℕ))
    (hV : ∀ a ∈ V, a.1.natAbs ≤ 2^k ∧ 0 < a.1.natAbs)
    (w : ℤ × ℕ → ℂ) (c v : ℕ) :
    ‖phaseSum A V w c v‖^(2*m) ≤ ((k : ℝ)+1)^(2*m-1) *
      ∑ i ∈ range (k+1), ‖phaseSum A (V.filter (fun a => bucket a = i)) w c v‖^(2*m) := by
  have hmap (a) (ha : a ∈ V) : bucket a ∈ range (k+1) := by
    obtain ⟨h,ha₀⟩ := hV a ha
    refine mem_range.mpr (Nat.lt_succ_of_le ?_)
    have hd := Nat.gcd_le_left a.2 ha₀
    exact (Nat.log_mono_right (b := 2) (hd.trans h)).trans_eq (Nat.log_pow (by decide) k)
  let f (i : ℕ) := phaseSum A (V.filter (fun a => bucket a = i)) w c v
  have he : phaseSum A V w c v = ∑ i ∈ range (k+1), f i := by
    simp only [phaseSum, f, sum_filter]
    rw [← sum_fiberwise_of_maps_to hmap]
    simp only [sum_filter]
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa only [card_range, Nat.cast_add, Nat.cast_one] using
    pow_sum_bound (show 0 < 2*m by positivity) (range (k+1))
      (fun i => ‖f i‖) (fun _ _ => norm_nonneg _)

end FIGold.FracMoment
