import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomExtra
import Conjectures.SieveParity.KloostermanGeneralWeilBound

/-!
Single-frequency estimate on a congruence class of units. The parametrisation
of the units follows GeomGrid and GeomWeil in the Goldbach-Proofs contributors'
FouvryIwaniec1992Tau3ApAverage18over34 (Apache-2.0). The filter is expanded
in the first frequency only, retaining the gcd with the second frequency.
-/

noncomputable section
open Dwork.Tau.Mean.Geom Finset ComplexConjugate
namespace TDAP.Geo

private lemma left_units (q : ℕ) [NeZero q] (F : ℕ → ℂ) :
    (∑ d ∈ units q, F d) = ∑ u : (ZMod q)ˣ, F (u : ZMod q).val := by
  symm
  refine sum_bij (fun u _ => (u : ZMod q).val) (fun u _ =>
    mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩)
      ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ he => Units.ext (ZMod.val_injective q he)
  · intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    refine ⟨ZMod.unitOfCoprime d hc, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (mem_range.mp hd)]

private lemma left_kl (q m l : ℕ) (hq : 0 < q) :
    ‖∑ d ∈ units q, expo (((m:ℝ)*d + (l:ℝ)*(d.gcdA q:ℝ))/q)‖ ≤
      (q.divisors.card:ℝ) * Real.sqrt ((l.gcd q:ℝ) * q) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hw := Conjectures.SieveParity.KloostermanGeneralWeilBound q m l hq
  dsimp only at hw
  rw [dite_eq_right hq.ne'] at hw
  rw [left_units]
  refine le_trans (le_of_eq ?_) (hw.trans ?_)
  · refine congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl (fun u _ => ?_))
    have hinv : (((u:ZMod q).val.gcdA q) : ZMod q) = (↑u⁻¹:ZMod q) := by
      apply u.isUnit.mul_left_cancel
      rw [Units.mul_inv]
      have h := CharP.intCast_mul_natCast_gcdA_eq_gcd (R := ZMod q) (p := q)
        (u:ZMod q).val
      rw [ZMod.natCast_zmod_val, (ZMod.val_coe_unit_coprime u).gcd_eq_one, Nat.cast_one] at h
      exact h
    have e : (((m*(u:ZMod q).val:ℕ) + (l:ℤ)*(u:ZMod q).val.gcdA q:ℤ):ZMod q) =
        (((m*(u:ZMod q).val+l*(↑u⁻¹:ZMod q).val:ℕ):ℤ):ZMod q) := by
      push_cast
      rw [hinv]
      simp only [ZMod.natCast_zmod_val]
    have he := congrArg (ZMod.stdAddChar (N := q)) e
    rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe] at he
    unfold expo
    push_cast at he ⊢
    simp only [mul_div_assoc] at he ⊢
    exact he
  · have hd : (m.gcd l).gcd q ≤ l.gcd q :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right l hq)
        (Nat.gcd_dvd_gcd_of_dvd_left q (Nat.gcd_dvd_right m l))
    gcongr

private lemma orth_indicator {H : ℕ} [NeZero H] (d : ℕ) :
    (∑ h : ZMod H, expo ((h.val:ℝ)*((d:ℝ)-1)/H)) =
      if (H:ℤ) ∣ (d:ℤ)-1 then (H:ℂ) else 0 := by
  have h := AddChar.sum_mulShift (((d:ℤ)-1:ℤ):ZMod H) (ZMod.isPrimitive_stdAddChar H)
  simp only [ZMod.card, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ite, Nat.cast_zero] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun u _ => ?_
  have he : u * (((d:ℤ)-1:ℤ):ZMod H) =
      (((u.val:ℤ)*((d:ℤ)-1):ℤ):ZMod H) := by
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [he,ZMod.stdAddChar_coe,expo]
  push_cast
  simp only [mul_div_assoc]

private theorem left_orth (H q l : ℕ) [NeZero H] (hq : 0 < q) (hd : H ∣ q) :
    (H:ℂ) * (∑ d ∈ units q, if (H:ℤ) ∣ (d:ℤ)-1 then
      expo (((l:ℝ)*d + (l:ℝ)*(d.gcdA q:ℝ))/q) else 0) =
    ∑ h : ZMod H, expo (-(h.val:ℝ)/H) *
      ∑ d ∈ units q, expo ((((l+h.val*(q/H):ℕ):ℝ)*d + (l:ℝ)*(d.gcdA q:ℝ))/q) := by
  simp only [Finset.mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun d _ => ?_
  let a := expo (((l:ℝ)*d + (l:ℝ)*(d.gcdA q:ℝ))/q)
  refine Eq.trans (b := (∑ h : ZMod H, expo ((h.val:ℝ)*((d:ℝ)-1)/H)) * a) ?_ ?_
  · rw [orth_indicator]
    split <;> simp [a]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun h _ => ?_
  unfold a
  rw [← expo_add,← expo_add,Nat.cast_add,Nat.cast_mul,Nat.cast_div hd (by exact_mod_cast NeZero.ne H : (H:ℝ) ≠ 0)]
  congr 1
  have : 0 < H := NeZero.pos _
  field_simp
  ring

private theorem left_weil_nat (H q l : ℕ) (hH : 0 < H) (hq : 0 < q) (hd : H ∣ q) :
    ‖∑ d ∈ units q, if (H:ℤ) ∣ (d:ℤ)-1 then
        expo (((l:ℝ)*d + (l:ℝ)*(d.gcdA q:ℝ))/q) else 0‖ ≤
      (q.divisors.card:ℝ) * Real.sqrt ((l.gcd q:ℝ)*q) := by
  let : NeZero H := ⟨hH.ne'⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  rw [← Complex.norm_natCast, ← norm_mul, left_orth H q l hq hd]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => (q.divisors.card:ℝ) *
    Real.sqrt ((l.gcd q:ℝ)*q)) fun h _ => ?_) ?_
  · rw [norm_mul,norm_expo,one_mul]
    exact left_kl q _ l hq
  · rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Complex.norm_natCast]

theorem left_weil {H : ℕ} (hH : 0 < H) (l : ℕ) {c : ℤ} (hc : c ≠ 0)
    (hd : (H:ℤ) ∣ c) :
    ‖∑ d ∈ units c.natAbs, if (H:ℤ) ∣ (d:ℤ)-1 then
        expo (((l:ℝ)*d + (l:ℝ)*(d.gcdA c.natAbs:ℝ))/c) else 0‖ ≤
      (c.natAbs.divisors.card:ℝ) * Real.sqrt ((l.gcd c.natAbs:ℝ)*c.natAbs) := by
  have hh : H ∣ c.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hw := left_weil_nat H c.natAbs l hH (Int.natAbs_pos.mpr hc) hh
  have ha : (c.natAbs:ℝ) = |(c:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hn : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  rcases lt_or_gt_of_ne hn with ht|ht
  · rw [ha,abs_of_neg ht] at hw ⊢
    have hn' (x : ℝ) : expo (-x) = conj (expo x) := by
      simpa [show expo 0 = 1 by simp [expo]] using expo_sub 0 x
    have hi (p : Prop) [Decidable p] (z : ℂ) : (if p then conj z else 0) = conj (if p then z else 0) := by
      split <;> simp
    simp_rw [div_neg_eq_neg_div, hn', hi, ← map_sum, RCLike.norm_conj] at hw
    exact hw
  · rw [ha,abs_of_pos ht] at hw ⊢
    exact hw

end TDAP.Geo
