import Conjectures.Oeis.A229232Goal4.Common
import Mathlib.Data.Nat.Totient
import Mathlib.Data.List.Chain

/-
Independent proof of the minus-shift tour. Prior work on both signs:
Sai Smaran S B, Hexagon 2611.01223v1 and arXiv:2612.16111.
We use the same independently developed ingredients as our plus-shift proof
in characteristics two and fields of order one modulo four. The remaining
case uses a seam construction for small-order ratios, or separation by
a cubic character together with the elementary cardinality bound.
-/


namespace PrimitiveTourMinus
section Group
variable {G : Type} [CommGroup G] {m : ℕ} {u : G}

lemma prime_order (hp : m.Prime) (h : u^m = 1) (hu : u ≠ 1) :
    IsPrimitiveRoot u m := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  exact ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h)).resolve_left
    (fun e => hu (orderOf_eq_one_iff.mp e))

end Group

section Field
variable {F : Type} [Field F] {m : ℕ} {x : Fˣ}

lemma pick_bad (hx : IsPrimitiveRoot x (2*m)) (hm : 1 < m) :
    ∃ y u : Fˣ, (y = x ∨ y = x⁻¹) ∧ (u : F) = (y : F) + 1 ∧ u^m ≠ 1 := by
  obtain ⟨u, hu⟩ := shifted_unit hx hm
  by_cases ha : u^m = 1
  · refine ⟨x⁻¹, u * x⁻¹, Or.inr rfl, ?_, ?_⟩
    · rw [Units.val_mul, hu, add_mul, Units.mul_inv, one_mul, add_comm]
    · rw [mul_pow, ha, one_mul]
      exact half_not_one (by omega) hx.inv
  · exact ⟨x, u, Or.inl rfl, hu, ha⟩

end Field
end PrimitiveTourMinus

namespace PrimitiveTourMinus
open Finset

/-- Each inverse pair of primitive units contributes at least one usable shift.
The two images of the usable shifts together cover all primitive units. -/
lemma many_odd {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) :
    ∃ B : Finset Fˣ, (2*m).totient ≤ 2*B.card ∧ ∀ u ∈ B,
      IsPrimitiveRoot ((u : F)-1) (2*m) ∧ u^m ≠ 1 := by
  classical
  let P := Finset.univ.filter (fun x : Fˣ => orderOf x = 2*m)
  let B := Finset.univ.filter (fun u : Fˣ => IsPrimitiveRoot ((u : F)-1) (2*m) ∧ u^m ≠ 1)
  let s := fun u : Fˣ => (u : F)-1
  let t := fun u : Fˣ => ((u : F)-1)⁻¹
  refine ⟨B, ?_, fun _ hu => (mem_filter.mp hu).2⟩
  have hn : 2*m ∣ Fintype.card Fˣ := by rw [Fintype.card_units, hc]
  have hp : P.card = (2*m).totient := IsCyclic.card_orderOf_eq_totient hn
  have hsub : P.image (fun x : Fˣ => (x : F)) ⊆ B.image s ∪ B.image t := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have hprim : IsPrimitiveRoot x (2*m) :=
      IsPrimitiveRoot.iff_orderOf.mpr (mem_filter.mp hx).2
    obtain ⟨y,u,hy,hu,hbad⟩ := pick_bad hprim (by omega)
    have hub : u ∈ B := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, hbad⟩
      rw [hu, add_sub_cancel_right, IsPrimitiveRoot.coe_units_iff]
      rcases hy with rfl | rfl
      · exact hprim
      · exact hprim.inv
    rw [mem_union]
    rcases hy with rfl | rfl
    · left
      exact mem_image.mpr ⟨u,hub,by rw [show s u = (u : F)-1 by rfl,hu,add_sub_cancel_right]⟩
    · right
      exact mem_image.mpr ⟨u,hub,by
        unfold t
        rw [hu,add_sub_cancel_right,Units.val_inv_eq_inv_val,inv_inv]⟩
  rw [← hp, ← card_image_of_injective P (show Function.Injective (fun x : Fˣ => (x : F))
    from fun _ _ h => Units.ext h), two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

end PrimitiveTourMinus

namespace PrimitiveTourMinus
open Finset
variable {F : Type} [Field F] [Fintype F] {m p g : ℕ} {u v : Fˣ}

def good (m : ℕ) (u : Fˣ) : Prop :=
  IsPrimitiveRoot ((u : F)-1) (2*m) ∧ u^m ≠ 1

def minusGoal (F : Type) [Field F] (m : ℕ) : Prop :=
  ∃ a : Fin (2*m) ≃ Fˣ, ∀ i,
    IsPrimitiveRoot ((a i : F) * (a (next i) : F) - 1) (2*m)

lemma ratio_pow (hc : 2*m = Fintype.card F - 1) (hu : good m u) (hv : good m v) :
    (v/u)^m = 1 := by
  rw [div_pow,div_eq_one]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,pow_sign hc _ hu.2,pow_sign hc _ hv.2]

lemma large_pair (hc : 2*m = Fintype.card F - 1) (hm : 3 < m)
    (hp : p.Prime) (he : m=g*p) (hl : 2*g < (2*m).totient) :
    ∃ u v : Fˣ, good m u ∧ good m v ∧ IsPrimitiveRoot (v/u) p := by
  classical
  obtain ⟨B,hB,hgood⟩ := many_odd hc hm
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by omega)
  have hg : 0 < g := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at he; omega)
  let f : Fˣ → Fˣ := fun x => (x/w)^p
  have hsub : Set.MapsTo f (↑B) (↑(univ.filter (fun a : Fˣ => a^g = 1))) := by
    intro x hx
    rw [mem_coe,mem_filter]
    refine ⟨mem_univ _,?_⟩
    unfold f
    rw [← pow_mul, Nat.mul_comm,← he]
    exact ratio_pow hc (hgood w hw) (hgood x hx)
  have hsize := IsCyclic.card_pow_eq_one_le (α := Fˣ) hg
  obtain ⟨u,hu,v,hv,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (lt_of_le_of_lt hsize (by omega)) hsub
  refine ⟨u,v,hgood u hu,hgood v hv,prime_order hp ?_ (div_ne_one.mpr hne.symm)⟩
  unfold f at heq
  rw [div_pow,div_pow,div_left_inj] at heq
  rw [div_pow,div_eq_one,heq]

lemma wide_pair (hc : 2*m = Fintype.card F - 1) (hm : 3 < m)
    (hg : 0 < g) (hl : 2*g < (2*m).totient) :
    ∃ u v : Fˣ, good m u ∧ good m v ∧ v^g ≠ u^g := by
  classical
  obtain ⟨B,hB,hgood⟩ := many_odd hc hm
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card by omega)
  by_contra! hneg
  have hsub : Set.MapsTo (fun x => x/u) (↑B) (↑(univ.filter (fun a : Fˣ => a^g = 1))) := by
    intro x hx
    rw [mem_coe,mem_filter]
    refine ⟨mem_univ _,?_⟩
    rw [div_pow,div_eq_one]
    exact hneg u x (hgood u hu) (hgood x hx)
  have hh := card_le_card_of_injOn _ hsub div_left_injective.injOn
  have := hh.trans (IsCyclic.card_pow_eq_one_le hg)
  omega

lemma via_pair (hc : 2*m = Fintype.card F - 1) (hu : good m u) (hv : good m v)
    (hroot : IsPrimitiveRoot (v/u) m) : minusGoal F m :=
  two_field hc rfl hroot hu.2 (· - 1) hu.1 hv.1

lemma some_good (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) : ∃ u : Fˣ, good m u := by
  classical
  obtain ⟨B,hB,hgood⟩ := many_odd hc hm
  have hp := Nat.totient_pos.mpr (by omega : 0 < 2*m)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < B.card by omega)
  exact ⟨u,hgood u hu⟩

end PrimitiveTourMinus

namespace PrimitiveTourMinus
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] {m : ℕ} {χ ψ θ : MulChar F ℂ}

def cubicShift (χ ψ : MulChar F ℂ) (x : F) : ℂ := χ (1+x) - (χ*ψ) (1+x)

omit [Fintype F] in
lemma cubic_ntriv (hχ : IsPrimitiveRoot χ 3) (hψ : IsPrimitiveRoot ψ 2) : χ*ψ ≠ 1 := by
  intro heq
  have he := congrArg (· ^ 2) heq
  rw [mul_pow,hψ.pow_eq_one,mul_one,one_pow] at he
  exact (by decide : ¬ (3:ℕ) ∣ 2) ((hχ.pow_eq_one_iff_dvd _).mp he)

lemma cubic_pair {n : ℕ} (hc : n = Fintype.card F - 1) (hm : 2 < n)
    (hψ : IsPrimitiveRoot ψ 2) {b : ℂ}
    (hb : ∀ v : Fˣ, IsPrimitiveRoot ((v : F)-1) n → ψ (v : F) ≠ 1 → χ (v : F) = b) :
    ∀ u : Fˣ, IsPrimitiveRoot u n →
      cubicShift χ ψ (u : F) + cubicShift χ ψ (↑u⁻¹ : F) = 2*b := by
  have hbase : ∀ u : Fˣ, IsPrimitiveRoot u n →
      cubicShift χ ψ (u : F) = b*(1-ψ (1+(u : F))) := by
    intro u hu
    have hh : 1 + (u : F) ≠ 0 := by
      intro e
      have he : u^2 = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, eq_neg_of_add_eq_zero_right e]
        simp
      exact (not_lt_of_ge (Nat.le_of_dvd (by decide : 0 < 2)
        ((hu.pow_eq_one_iff_dvd 2).mp he))) hm
    let v := Units.mk0 _ hh
    have hv : (v : F) = 1 + (u : F) := rfl
    rw [cubicShift, MulChar.mul_apply, ← hv]
    by_cases hp : ψ (v : F) = 1
    · rw [hp]; ring
    · have hv' : IsPrimitiveRoot ((v : F)-1) n := by
        rw [hv,add_comm,add_sub_cancel_right,IsPrimitiveRoot.coe_units_iff]
        exact hu
      rw [hb v hv' hp]
      ring
  have hpair : ∀ u : Fˣ, IsPrimitiveRoot u n →
      cubicShift χ ψ (u : F) + cubicShift χ ψ (↑u⁻¹ : F) = 2*b := by
    intro u hu
    have hr := eval_generator hc hu hψ
    have he := (sq_eq_one_iff.mp hr.pow_eq_one).resolve_left (hr.ne_one (by decide))
    have hv : ψ (1+(u : F)) = -ψ (1+(↑u⁻¹ : F)) := by
      have heq : (1+(↑u⁻¹ : F)) * (u : F) = 1 + (u : F) := by
        rw [add_mul,one_mul,Units.inv_mul,add_comm]
      rw [← heq,map_mul,he,mul_neg_one]
    rw [hbase u hu,hbase u⁻¹ hu.inv,hv]
    ring
  exact hpair

lemma subtract_bound {n : ℕ} (hc : n = Fintype.card F - 1)
    (hχ : χ ≠ 1) (hnt : ψ ≠ 1)
    {b : ℂ} (hb' : ‖b‖ = 1)
    (hpair : ∀ u : Fˣ, IsPrimitiveRoot u n →
      (χ (1+(u : F)) - ψ (1+(u : F))) + (χ (1+(↑u⁻¹ : F)) - ψ (1+(↑u⁻¹ : F))) = 2*b) :
    (n : ℝ) ≤ 2 * (1 + (2^n.primeFactors.card - 1)*Real.sqrt (Fintype.card F)) := by
  obtain ⟨θ,hθ⟩ := full_character hc
  have he : (∑ x : F, mass θ n x * (χ (1+x) - ψ (1+x))) = ((n : ℕ) : ℂ) * b := by
    let f := fun x : F => mass θ n x * (χ (1+x) - ψ (1+x))
    have hv : ∑ x, f x⁻¹ = ∑ x, f x := Equiv.sum_comp (Equiv.inv F) f
    change ∑ x, f x = _
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [two_mul]
    conv_lhs => rhs; rw [← hv]
    rw [← sum_add_distrib, ← mul_assoc, mul_comm (2:ℂ), mul_assoc]
    refine Eq.trans ?_ (congrArg (· * (2*b)) (mass_sum hc hθ))
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    unfold f
    rw [← mass_inv hc hθ x, ← mul_add]
    by_cases h : mass θ n x = 0
    · rw [h, zero_mul, zero_mul]
    obtain ⟨u,rfl,hu⟩ := mass_support hc h
    rw [← Units.val_inv_eq_inv_val,hpair u hu]
  rw [show ((n : ℕ) : ℝ) = ‖((n : ℕ) : ℂ)*b‖ by rw [norm_mul,hb',mul_one,Complex.norm_natCast],
    ← he]
  conv_lhs => simp only [mul_sub, sum_sub_distrib]
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (mass_bound θ n hχ (Or.inl rfl))
    (mass_bound θ n hnt (Or.inl rfl)))

lemma cubic_bound {n : ℕ} (hc : n = Fintype.card F - 1) (hm : 2 < n)
    (hχ : IsPrimitiveRoot χ 3) (hψ : IsPrimitiveRoot ψ 2)
    {b : ℂ} (hb' : ‖b‖ = 1)
    (hb : ∀ v : Fˣ, IsPrimitiveRoot ((v : F)-1) n → ψ (v : F) ≠ 1 → χ (v : F) = b) :
    ((n : ℕ) : ℝ) ≤ 2 * (1 + (2^n.primeFactors.card - 1)*Real.sqrt (Fintype.card F)) := by
  exact subtract_bound hc (hχ.ne_one (by decide)) (cubic_ntriv hχ hψ) hb'
    (cubic_pair hc hm hψ hb)

lemma cubic_separate (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) (h3 : 3 ∣ 2*m)
    (hi : 2 * (1 + (2^(2*m).primeFactors.card - 1)*Real.sqrt (Fintype.card F)) <
      ((2*m : ℕ) : ℝ)) (u : Fˣ) :
    ∃ v : Fˣ, IsPrimitiveRoot ((v : F)-1) (2*m) ∧ v^m ≠ 1 ∧ v^((2*m)/3) ≠ u^((2*m)/3) := by
  obtain ⟨θ,hθ⟩ := full_character hc
  let χ := θ^((2*m)/3)
  let ψ := θ^m
  have hχ : IsPrimitiveRoot χ 3 := hθ.pow (by omega) (Nat.div_mul_cancel h3).symm
  have hψ : IsPrimitiveRoot ψ 2 := hθ.pow (by omega) (Nat.mul_comm 2 m)
  by_contra! hneg
  apply hi.not_ge
  apply cubic_bound hc (by omega) hχ hψ (mc_norm χ u.ne_zero)
  intro v hv hn
  have hne : v^m ≠ 1 := by
    intro he
    apply hn
    unfold ψ
    rw [MulChar.pow_apply_coe,← map_pow,← Units.val_pow_eq_pow_val,he,Units.val_one,map_one]
  unfold χ
  rw [MulChar.pow_apply_coe,MulChar.pow_apply_coe,← map_pow,← map_pow,
    ← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,hneg v hv hne]
end
end PrimitiveTourMinus

namespace PrimitiveTourMinus
open Finset

lemma pure_card {a m : ℕ} (hm : 3 < m) (he : m=3^a) :
    3 ∣ 2*m ∧ (2*m).primeFactors.card ≤ 3 := by
  have ha : a ≠ 0 := by intro h; rw [h,pow_zero] at he; omega
  rw [he]
  refine ⟨dvd_mul_of_dvd_right (dvd_pow_self 3 ha) 2, ?_⟩
  have hs : (2*3^a).primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    rw [mem_insert,mem_singleton]
    rcases hp.dvd_mul.mp hd with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  exact (card_le_card hs).trans (by decide)

lemma mixed_card {a p m : ℕ} (hp : p.Prime) (h3 : 3 < p) (he : m=3^a*p) :
    2*(3^a)<(2*m).totient ∧ (2*m).primeFactors.card ≤ 3 := by
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  rw [he]
  constructor
  · have ho : Odd (3^a*p) := Odd.mul ((show Odd (3:ℕ) by decide).pow)
      (hp.odd_of_ne_two (by omega))
    have hcp : Nat.Coprime (3^a) p :=
      ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega)).pow_left _
    rw [Nat.totient_two_mul_of_odd ho, Nat.totient_mul hcp, Nat.totient_prime hp]
    cases a with
    | zero => simp only [pow_zero,Nat.totient_one,one_mul,mul_one]; omega
    | succ b =>
      rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide : 0 < 3))
  · have hs : (2*(3^a*p)).primeFactors ⊆ ({2,3,p} : Finset ℕ) := by
      intro r hr
      obtain ⟨hrp,hd,_⟩ := Nat.mem_primeFactors.mp hr
      rw [mem_insert,mem_insert,mem_singleton]
      rcases hrp.dvd_mul.mp hd with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h)
      right
      rcases hrp.dvd_mul.mp h with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (hrp.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp hp).mp h)
    exact (card_le_card hs).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _))

lemma third_power_ne {G : Type} [CommGroup G] {m : ℕ} {z : G}
    (hd : 3 ∣ m) (hc : z^((2*m)/3) ≠ 1) : z^(m/3) ≠ 1 := by
  intro h
  apply hc
  rw [Nat.mul_div_assoc _ hd,Nat.mul_comm, pow_mul,h,one_pow]

lemma pure_root {G : Type} [CommGroup G] {m a : ℕ} {z : G}
    (hm : 3 < m) (he : m=3^a) (hz : z^m=1) (hc : z^((2*m)/3)≠1) :
    IsPrimitiveRoot z m := by
  have hd3 : 3 ∣ m := by
    have ha : a ≠ 0 := by intro h; rw [h,pow_zero] at he; omega
    rw [he]
    exact dvd_pow_self 3 ha
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime hz
  intro q hq hd
  have h : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
    (hq.dvd_of_dvd_pow (he ▸ hd : q ∣ 3^a))
  subst q
  exact third_power_ne hd3 hc

lemma mixed_root {G : Type} [CommGroup G] {m a p : ℕ} {z : G}
    (hp : p.Prime) (h3 : 3 < p) (he : m=3^a*p) (hz : z^m=1)
    (hc : z^((2*m)/3)≠1) (hd : z^(3^a)≠1) : IsPrimitiveRoot z m := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply orderOf_eq_of_pow_and_pow_div_prime hz
  intro q hq hqm
  rcases hq.dvd_mul.mp (he ▸ hqm : q ∣ 3^a*p) with h|h
  · have hq3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
    subst q
    exact third_power_ne hqm hc
  · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h,he,Nat.mul_div_cancel _ (show 0 < p by omega)]
    exact hd

end PrimitiveTourMinus

namespace PrimitiveTourMinus
namespace SmallCert

def cubicQs : List ℕ := [19,31,43,67,79,103,127,139,151,199]

/- A certified pair of colours x and xy. The ratio y traverses the square
subgroup, while x interchanges the two cosets. -/
lemma cubic_pair {F : Type} [Field F] [Fintype F] (p : ℕ) (hc : Fintype.card F = p)
    (hp : p.Prime) (h2 : p ≠ 2) (x y : ℕ)
    (h : pairTest p 0 (p-1) (p-1) (x,0) (y,0) = true) :
    Tour (Fintype.card F - 1) (-1 : F) := by
  obtain ⟨hchar,s,hs⟩ := root_of_card p 0 p 1 hc hp h2 (pow_one _).symm (Or.inl rfl)
  have e : p-1 = Fintype.card F - 1 := by rw [hc]
  have h' := pair_sound hp.pos hs e (x,0) (y,0) h
  rw [neg_one hp.pos, e] at h'
  exact h'

def cubic_bad (q : ℕ) : Bool :=
  decide (7 < q) && (q % 4 == 3) && decide (3 ∣ q - 1) &&
    !(cubicQs.contains q) && decide (q < cutoff q 2) && (q.primeFactors.card == 1)

lemma cubic_clear : (List.range 202).all (fun q => !(cubic_bad q)) = true := by
  decide +kernel

lemma cubic_cutoff {q : ℕ} (hq : 7 < q) (hpow : IsPrimePow q)
    (h3 : 3 ∣ q - 1) (h4 : q % 4 = 3) (hk : (q-1).primeFactors.card ≤ 3)
    (hs : q ∉ cubicQs) : cutoff q 2 ≤ q := by
  by_contra! hlt
  have hmax : cutoff q 2 ≤ 202 := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have hs' := Nat.pow_le_pow_left (show 2^(q-1).primeFactors.card - 1 ≤ (7:ℕ) by omega) 2
    unfold cutoff
    norm_num at hs' ⊢
    omega
  have ha := List.all_eq_true.mp cubic_clear q (List.mem_range.mpr (hlt.trans_le hmax))
  have hb : cubic_bad q = true := by
    simp only [cubic_bad, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hq,h4⟩,h3⟩,by simpa using hs⟩,hlt⟩,isPrimePow_iff_card_primeFactors_eq_one.mp hpow⟩
  simp [hb] at ha

end SmallCert

theorem three_bound {F : Type} [Field F] [Fintype F]
    (hq : 7 < Fintype.card F) (h3 : 3 ∣ Fintype.card F - 1)
    (h4 : Fintype.card F % 4 = 3) (hk : (Fintype.card F-1).primeFactors.card ≤ 3)
    (hs : Fintype.card F ∉ ([19,31,43,67,79,103,127,139,151,199] : List ℕ)) :
    2^2*(2^((Fintype.card F-1).primeFactors.card)-1)^2+2*(2+1) ≤ Fintype.card F :=
  SmallCert.cubic_cutoff hq (FiniteField.isPrimePow_card F) h3 h4 hk hs

theorem smallThree {F : Type} [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ([19,31,43,67,79,103,127,139,151,199] : List ℕ)) :
    ∃ a : Fin (Fintype.card F-1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) - 1) (Fintype.card F-1) := by
  simp only [sub_eq_add_neg]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with h|h|h|h|h|h|h|h|h|h
  · exact SmallCert.cubic_pair 19 h (by decide +kernel) (by decide) 3 5 (by decide +kernel)
  · exact SmallCert.cubic_pair 31 h (by decide +kernel) (by decide) 12 7 (by decide +kernel)
  · exact SmallCert.cubic_pair 43 h (by decide +kernel) (by decide) 19 15 (by decide +kernel)
  · exact SmallCert.cubic_pair 67 h (by decide +kernel) (by decide) 3 4 (by decide +kernel)
  · exact SmallCert.cubic_pair 79 h (by decide +kernel) (by decide) 7 5 (by decide +kernel)
  · exact SmallCert.cubic_pair 103 h (by decide +kernel) (by decide) 6 2 (by decide +kernel)
  · exact SmallCert.cubic_pair 127 h (by decide +kernel) (by decide) 7 17 (by decide +kernel)
  · exact SmallCert.cubic_pair 139 h (by decide +kernel) (by decide) 3 9 (by decide +kernel)
  · exact SmallCert.cubic_pair 151 h (by decide +kernel) (by decide) 7 21 (by decide +kernel)
  · exact SmallCert.cubic_pair 199 h (by decide +kernel) (by decide) 39 2 (by decide +kernel)

end PrimitiveTourMinus

namespace PrimitiveTourMinus
variable {F : Type} [Field F] [Fintype F] {m : ℕ}

lemma separate_or_done (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) (ho : Odd m)
    (h3 : 3 ∣ 2*m) (hk : (2*m).primeFactors.card ≤ 3) (u : Fˣ) :
    minusGoal F m ∨ ∃ v : Fˣ, good m v ∧ v^((2*m)/3) ≠ u^((2*m)/3) := by
  have hF : 7 < Fintype.card F := by omega
  rw [Nat.odd_iff] at ho
  by_cases hs : Fintype.card F ∈ ([19,31,43,67,79,103,127,139,151,199] : List ℕ)
  · left
    unfold minusGoal
    rw [hc]
    exact smallThree hs
  · have hd := three_bound hF (by rwa [← hc]) (by omega) (by rwa [← hc]) hs
    rw [← hc] at hd
    have hi := boundary (n := 2*m) (by omega) hd
    rw [Nat.cast_ofNat] at hi
    obtain ⟨v,hv,hn,he⟩ := cubic_separate hc hm h3 hi u
    exact Or.inr ⟨v,⟨hv,hn⟩,he⟩

lemma pure_done (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) (ho : Odd m)
    {a : ℕ} (he : m=3^a) : minusGoal F m := by
  obtain ⟨h3,hk⟩ := pure_card hm he
  obtain ⟨u,hu⟩ := some_good hc hm
  rcases separate_or_done hc hm ho h3 hk u with h|⟨v,hv,hh⟩
  · exact h
  · apply via_pair hc hu hv
    apply pure_root hm he (ratio_pow hc hu hv)
    rwa [div_pow,div_ne_one]

lemma mixed_done (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) (ho : Odd m)
    {a p : ℕ} (hp : p.Prime) (h3 : 3 < p) (he : m=3^a*p) : minusGoal F m := by
  obtain ⟨hsize,hk⟩ := mixed_card hp h3 he
  obtain ⟨u,v,hu,hv,hg⟩ := wide_pair hc hm (by positivity) hsize
  by_cases ha : a = 0
  · rw [ha,pow_zero,one_mul] at he
    rw [ha,pow_zero,pow_one,pow_one] at hg
    exact via_pair hc hu hv (prime_order (he ▸ hp) (ratio_pow hc hu hv) (div_ne_one.mpr hg))
  have hd : 3 ∣ 2*m := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 ha) p) 2
  have aux : ∀ u v : Fˣ, good m u → good m v → v^(3^a) ≠ u^(3^a) →
      v^((2*m)/3) ≠ u^((2*m)/3) → minusGoal F m := by
    intro r s hr hs h1 h2
    apply via_pair hc hr hs
    apply mixed_root hp h3 he (ratio_pow hc hr hs)
    · rwa [div_pow,div_ne_one]
    · rwa [div_pow,div_ne_one]
  rcases separate_or_done hc hm ho hd hk u with h|⟨w,hw,hh⟩
  · exact h
  by_cases h1 : w^(3^a) = u^(3^a)
  · by_cases h2 : v^((2*m)/3) = u^((2*m)/3)
    · exact aux v w hv hw (by rw [h1]; exact hg.symm) (by rwa [h2])
    · exact aux u v hu hv hg h2
  · exact aux u w hu hw h1 hh

end PrimitiveTourMinus

namespace PrimitiveTourMinus.CubicFactors
open Finset

/-- The factor at 4 is absent. Even this one omitted factor in the
telescoping product over 3,...,p gives enough slack for one large prime. -/
lemma narrow {p : ℕ} (hp : 5 ≤ p) (s : Finset ℕ)
    (hs : ∀ r ∈ s, (r = 3 ∨ 5 ≤ r) ∧ r ≤ p) :
    8 * (∏ r ∈ s, r) ≤ 3*p * (∏ r ∈ s, (r-1)) := by
  induction p, hp using Nat.le_induction generalizing s with
  | base =>
    have h : s ⊆ ({3,5} : Finset ℕ) := by
      intro r hr
      have := hs r hr
      simp only [mem_insert,mem_singleton]
      omega
    have hb : ∀ t ∈ ({3,5} : Finset ℕ).powerset,
        8 * (∏ r ∈ t, r) ≤ 3*5 * (∏ r ∈ t, (r-1)) := by decide +kernel
    exact hb s (mem_powerset.mpr h)
  | succ p hp ih =>
    by_cases h : p+1 ∈ s
    · have ht := ih (s.erase (p+1)) (by
        intro r hr
        obtain ⟨hne,hr⟩ := mem_erase.mp hr
        have := hs r hr
        exact ⟨this.1, by omega⟩)
      rw [← insert_erase h, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _),
        Nat.add_sub_cancel]
      exact le_trans (le_of_eq (by ring : 8 * ((p+1) * ∏ r ∈ s.erase (p+1), r) =
        (p+1) * (8 * ∏ r ∈ s.erase (p+1), r)))
        ((Nat.mul_le_mul_left (p+1) ht).trans (le_of_eq (by ring)))
    · have ht := ih s (by
        intro r hr
        have hne : r ≠ p+1 := fun e => h (e ▸ hr)
        have := hs r hr
        exact ⟨this.1, by omega⟩)
      exact ht.trans (Nat.mul_le_mul_right _ (by omega))

lemma den_pos (s : Finset ℕ) (h : ∀ r ∈ s, r = 3 ∨ 5 ≤ r) :
    0 < ∏ r ∈ s, r := by
  apply Finset.prod_pos
  intro r hr
  have := h r hr
  omega

lemma wide {p : ℕ} (hp : 5 ≤ p) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r = 3 ∨ 5 ≤ r)
    (hu : ∀ r ∈ s, ∀ q ∈ s, p < r → p < q → r = q) :
    2 * (∏ r ∈ s, r) < p * (∏ r ∈ s, (r-1)) := by
  by_cases hq : ∃ q ∈ s, p < q
  · obtain ⟨q,hq,hpq⟩ := hq
    have ht := narrow hp (s.erase q) (by
      intro r hr
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      exact ⟨hs r hr,le_of_not_gt (fun e => hne (hu r hr q hq e hpq))⟩)
    have hpos := den_pos (s.erase q) (fun r hr => hs r (mem_erase.mp hr).2)
    rw [← insert_erase hq,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _)]
    apply Nat.lt_of_mul_lt_mul_left (a := 3)
    calc
      _ = (6*q) * (∏ r ∈ s.erase q, r) := by ring
      _ < (8*(q-1)) * (∏ r ∈ s.erase q, r) := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ = (q-1) * (8*(∏ r ∈ s.erase q, r)) := by ring
      _ ≤ (q-1) * (3*p*(∏ r ∈ s.erase q, (r-1))) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring
  · have ht := narrow hp s (fun r hr => ⟨hs r hr,le_of_not_gt (fun e => hq ⟨r,hr,e⟩)⟩)
    have hp' := den_pos s hs
    rw [Nat.mul_assoc 3] at ht
    omega

end PrimitiveTourMinus.CubicFactors

namespace PrimitiveTourMinus
open Finset

theorem totient_cases {m : ℕ} (hm : 3 < m) (ho : Odd m) :
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ m ∧ p^2 ≤ m ∧ 2*(m/p) < (2*m).totient) ∨
    (∃ a : ℕ, m=3^a) ∨ (∃ a p : ℕ, 3 < p ∧ p.Prime ∧ m=3^a*p) := by
  have hodd : ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ 5 ≤ r := by
    intro r hr hd
    have h2 : r ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ hd)
    have h4 : r ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hr
    have := hr.two_le
    omega
  obtain ⟨a,n,h3,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) 3 (by decide)
  by_cases h1 : n = 1
  · exact Or.inr (Or.inl ⟨a,by simpa [h1] using he⟩)
  have hdn : n ∣ m := he.symm ▸ dvd_mul_left _ _
  by_cases hpr : n.Prime
  · have hn := hodd n hpr hdn
    have hh : n ≠ 3 := fun e => h3 (e.symm ▸ dvd_refl _)
    exact Or.inr (Or.inr ⟨a,n,by omega,hpr,he⟩)
  left
  have hnp : 0 < n := Nat.pos_of_dvd_of_pos hdn (by omega)
  have hne := Nat.minFac_prime h1
  have hnm := (Nat.minFac_dvd n).trans hdn
  have hn5 := (hodd n.minFac hne hnm).resolve_left (fun e => h3 (e ▸ Nat.minFac_dvd n))
  have hn2 := (Nat.minFac_sq_le_self hnp hpr).trans (Nat.le_of_dvd (by omega) hdn)
  let S := m.primeFactors.filter (fun r => r^2 ≤ m)
  have hnS : n.minFac ∈ S :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hne,hnm,by omega⟩,hn2⟩
  let p := S.max' ⟨_,hnS⟩
  have hp5 : 5 ≤ p := hn5.trans (S.le_max' _ hnS)
  have hps : p ∈ S := S.max'_mem _
  obtain ⟨hpf,hp2⟩ := mem_filter.mp hps
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hpf
  refine ⟨p,hpp,hp5,hpd,hp2,?_⟩
  have hlarge : ∀ r ∈ m.primeFactors, p < r → m < r^2 := by
    intro r hr h
    exact lt_of_not_ge (fun e => h.not_ge (S.le_max' r (mem_filter.mpr ⟨hr,e⟩)))
  have hu : ∀ r ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p < r → p < q → r = q := by
    intro r hr q hq hpr hpq
    by_contra hne
    have hmr := hlarge r hr hpr
    have hmq := hlarge q hq hpq
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    have hd := ((Nat.coprime_primes hrp hqp).mpr hne).mul_dvd_of_dvd_of_dvd hrd hqd
    have hh := Nat.le_of_dvd (by omega) hd
    rcases le_total r q with h|h
    · exact hmr.not_ge ((show r^2 ≤ r*q by rw [pow_two]; exact Nat.mul_le_mul_left _ h).trans hh)
    · exact hmq.not_ge ((show q^2 ≤ r*q by rw [pow_two]; exact Nat.mul_le_mul_right _ h).trans hh)
  have ht := CubicFactors.wide hp5 m.primeFactors
    (fun r hr => hodd r (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hr).2.1) hu
  rw [Nat.totient_two_mul_of_odd ho]
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ r ∈ m.primeFactors, r)
  rw [Nat.totient_mul_prod_primeFactors]
  calc
    _ = (m/p) * (2 * ∏ r ∈ m.primeFactors, r) := by ring
    _ < (m/p) * (p * ∏ r ∈ m.primeFactors, (r-1)) :=
      Nat.mul_lt_mul_of_pos_left ht (Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hpp.pos)
    _ = _ := by rw [← Nat.mul_assoc, Nat.div_mul_cancel hpd]

end PrimitiveTourMinus

namespace PrimitiveTourMinus
namespace Seam

section Group
variable {A : Type} [CommGroup A] {a b d e x y : A} {P : A → Prop} {U V : List A}

/- Open paths with a specified head and tail. Coverage, rather than
pairwise distinctness, is checked during the recursive construction. -/
structure Path (P : A → Prop) (a b : A) (U : List A) : Prop where
  first : U.head? = some a
  last : U.getLast? = some b
  chain : U.IsChain (fun u v => P (u * v))

lemma Path.rev (hu : Path P a b U) : Path P b a U.reverse := by
  refine ⟨(List.head?_reverse).trans hu.last, (List.getLast?_reverse).trans hu.first, ?_⟩
  apply List.isChain_reverse.mpr
  exact hu.chain.imp fun u v h => by rw [mul_comm]; exact h

lemma Path.join (hu : Path P a b U) (hv : Path P d e V) (h : P (b*d)) :
    Path P a e (U ++ V) := by
  refine ⟨by rw [List.head?_append, hu.first]; rfl, by rw [List.getLast?_append, hv.last]; rfl,
    hu.chain.append hv.chain ?_⟩
  rw [hu.last, hv.first]
  simpa using h

def ramp (x y a : A) : ℕ → List A
  | 0 => []
  | t+1 => a :: (x/a) :: ramp x y (a*y) t

lemma ramp_len (x y a : A) (t : ℕ) : (ramp x y a t).length = 2*t := by
  induction t generalizing a with
  | zero => simp [ramp]
  | succ t ih => simp only [ramp, List.length_cons, ih]; omega

lemma ramp_path (hx : P x) (hy : P (x*y)) (a : A) (t : ℕ) :
    Path P a (x/(a*y^t)) (ramp x y a (t+1)) := by
  induction t generalizing a with
  | zero =>
    rw [ramp, ramp, pow_zero, mul_one]
    exact ⟨rfl, rfl, List.isChain_pair.mpr (by rwa [mul_div_cancel])⟩
  | succ t ih =>
    have h : Path P a (x/a) [a,x/a] :=
      ⟨rfl,rfl,List.isChain_pair.mpr (by rwa [mul_div_cancel])⟩
    rw [ramp, pow_succ', ← mul_assoc]
    exact h.join (ih (a*y)) (by rwa [← mul_assoc, div_mul_cancel])

lemma ramp_mem (x y a : A) {t j : ℕ} (hj : j < t) :
    a*y^j ∈ ramp x y a t ∧ x/(a*y^j) ∈ ramp x y a t := by
  induction t generalizing a j with
  | zero => omega
  | succ t ih =>
    rw [ramp]
    cases j with
    | zero => simp
    | succ i =>
      rw [pow_succ', ← mul_assoc]
      have h := ih (a*y) (j := i) (by omega)
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.2)⟩

lemma Path.close [Finite A] {n : ℕ} (hu : Path P a b U) (h : P (b*a))
    (hc : n = Nat.card A) (hlen : U.length = n) (hall : ∀ t, t ∈ U)
    (c : A) (Q : A → Prop) (he : ∀ z, P z → Q (c^2*z)) :
    ∃ v : Fin n ≃ A, ∀ i, Q (v i * v (next i)) := by
  classical
  let _ := Fintype.ofFinite A
  let f : Fin n → A := fun i => c * U[i.val]'(by omega)
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp (hall (t/c))
    refine ⟨⟨i, by omega⟩,?_⟩
    change c * U[i] = t
    rw [hi', mul_div_cancel]
  have hb := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hs, by rw [Fintype.card_fin, hc, Nat.card_eq_fintype_card]⟩
  refine ⟨Equiv.ofBijective f hb, fun i => ?_⟩
  change Q ((c * U[i.val]'(by omega)) * (c * U[(next i).val]'(by omega)))
  rw [mul_mul_mul_comm, ← pow_two]
  apply he
  by_cases hi : i.val+1 < n
  · have he' : (next i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    simp only [he']
    exact List.isChain_iff_getElem.mp hu.chain i.val (by omega)
  · have hi' : (next i).val = 0 := by
      change (i.val + 1) % n = 0
      rw [show i.val + 1 = n by omega, Nat.mod_self]
    have ha := hu.first
    have ht := hu.last
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < U.length),
      Option.some.injEq] at ha
    rw [List.getLast?_eq_getElem?, show U.length-1 = i.val by omega,
      List.getElem?_eq_getElem (by omega : i.val < U.length), Option.some.injEq] at ht
    simpa only [hi', ha, ht] using h

end Group
end Seam
end PrimitiveTourMinus

namespace PrimitiveTourMinus.Seam
variable {F : Type} [Field F] {L : ℕ} {x y : Fˣ} {P : Fˣ → Prop}

/- A row is the union of two cosets of the subgroup generated by y.
Breaking its alternating cycle in two places gives two arcs. -/
lemma full_ramp (hl : 1 < L) (hy : IsPrimitiveRoot y L) (x a u : Fˣ)
    (h : u^L = a^L ∨ u^L = (x/a)^L) : u ∈ ramp x y a L := by
  let _ : NeZero L := ⟨by omega⟩
  have get : ∀ w : Fˣ, w^L = a^L → w ∈ ramp x y a L ∧ x/w ∈ ramp x y a L := by
    intro w hw
    have hz : (w/a)^L = 1 := by rw [div_pow, hw, div_self']
    obtain ⟨i,hi,he⟩ := hy.eq_pow_of_mem_rootsOfUnity (ξ := w/a) hz
    have hh := ramp_mem x y a hi
    rwa [he, mul_div_cancel] at hh
  rcases h with h|h
  · exact (get u h).1
  · have hh := (get (x/u) (by rw [div_pow, h, div_pow, div_div_cancel])).2
    rwa [div_div_cancel] at hh

lemma row_forward (hl : 1 < L) (hy : IsPrimitiveRoot y L)
    (hx : P x) (hxy : P (x*y)) (a : Fˣ) :
    ∃ U V : List Fˣ, U.length + V.length = 2*L ∧
      Path P a (x/a) U ∧ Path P (a*y) (x*y/a) V ∧
      ∀ u : Fˣ, u^L = a^L ∨ u^L = (x/a)^L → u ∈ U ∨ u ∈ V := by
  refine ⟨[a,x/a], ramp x y (a*y) (L-1), ?_, ?_, ?_, ?_⟩
  · rw [ramp_len, List.length_cons, List.length_cons, List.length_nil]
    omega
  · exact ⟨rfl,rfl,List.isChain_pair.mpr (by rwa [mul_div_cancel])⟩
  · have ha := ramp_path hx hxy (a*y) (L-2)
    have hh : (a*y*y^(L-2))*y = a := by
      rw [mul_assoc a, ← pow_succ', mul_assoc, ← pow_succ,
        show L-2+1+1 = L by omega, hy.pow_eq_one, mul_one]
    have hdiv : x/(a*y*y^(L-2)) = x*y/a := by
      apply div_eq_div_iff_mul_eq_mul.mpr
      rw [mul_assoc, mul_comm y, hh]
    rwa [show L-2+1 = L-1 by omega, hdiv] at ha
  · intro u hu
    have h := full_ramp hl hy x a u hu
    rw [show L = (L-1)+1 by omega, ramp] at h
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] using h

/- The orientation bit j controls whether the next pair of entrance
points is shifted by a factor of y. Reversing a row interchanges the
two colours and negates the step in its cyclic coordinate. -/
lemma row (hl : 1 < L) (hy : IsPrimitiveRoot y L)
    (hx : P x) (hxy : P (x*y)) (a : Fˣ) {j : ℕ} (hj : j ≤ 1) :
    let a' := a/(x*y^j)
    ∃ U V : List Fˣ, U.length + V.length = 2*L ∧
      Path P a (a'*y)⁻¹ U ∧ Path P (a*y) a'⁻¹ V ∧
      ∀ u : Fˣ, u^L = a^L ∨ u^L = (x/a)^L → u ∈ U ∨ u ∈ V := by
  rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
  · obtain ⟨U,V,hlen,hu,hv,hw⟩ := row_forward hl hy.inv hxy (by rwa [mul_inv_cancel_right]) (a*y)
    rw [mul_inv_cancel_right, mul_inv_cancel_right] at hv
    rw [mul_div_mul_right_eq_div] at hu
    simp only [pow_zero, mul_one, inv_div]
    refine ⟨V,U, by omega, ?_, hu, ?_⟩
    · rwa [div_mul_eq_mul_div, inv_div]
    · intro u h
      have h' := hw u (by rwa [mul_pow, hy.pow_eq_one, mul_one, mul_div_mul_right_eq_div])
      exact h'.symm
  · simp only [pow_one, inv_div]
    rw [show a / (x*y) * y = a/x by rw [div_mul_eq_mul_div, mul_div_mul_right_eq_div], inv_div]
    exact row_forward hl hy hx hxy a

end PrimitiveTourMinus.Seam

namespace PrimitiveTourMinus.Seam
variable {F : Type} [Field F] {g L J : ℕ} {x y a : Fˣ} {P : Fˣ → Prop}

/- Use J forward rows and g-J reversed rows. At a seam, the two exits
are reciprocals of the entrances of the next row, in reverse order.
The equation on a is precisely the last remaining edge condition. -/
lemma trace (hl : 1 < L) (hy : IsPrimitiveRoot y L)
    (h0 : P 1) (hx : P x) (hxy : P (x*y))
    (hg : 0 < g) (hj : J ≤ g) (ha : a^2*y = (x^2)^g * (y^2)^J) :
    ∃ W : List Fˣ, W.length = 2*g*L ∧ Path P a (a*y) W ∧
      ∀ r < g, ∀ u : Fˣ, u^L = a^L / (x^L)^r ∨
        u^L = (x^L)^(r+1) / a^L → u ∈ W := by
  induction g generalizing J a with
  | zero => omega
  | succ g ih =>
    let j := min 1 J
    let b := a/(x*y^j)
    have hj1 : j ≤ 1 := min_le_left _ _
    have hj2 : j ≤ J := min_le_right _ _
    obtain ⟨U,V,hlen,hu,hv,hw⟩ := row hl hy hx hxy a hj1
    change Path P a (b*y)⁻¹ U at hu
    change Path P (a*y) b⁻¹ V at hv
    have hb : b^2*y = (x^2)^g * (y^2)^(J-j) := by
      unfold b
      rw [div_pow, div_mul_eq_mul_div, ha, mul_pow, ← pow_mul y j, Nat.mul_comm j 2, pow_mul,
        div_eq_iff_eq_mul, mul_mul_mul_comm ((x^2)^g), ← pow_succ, ← pow_add,
        Nat.sub_add_cancel hj2]
    have first : ∀ u : Fˣ, u^L = a^L / (x^L)^0 ∨
        u^L = (x^L)^(0+1) / a^L → u ∈ U ∨ u ∈ V := by
      intro u h
      apply hw
      simpa only [pow_zero,div_one,Nat.zero_add,pow_one,div_pow] using h
    by_cases hgz : g=0
    · subst g
      have hje : J-j=0 := by unfold j; omega
      rw [hje,pow_zero,pow_zero,one_mul] at hb
      have hh : P ((b*y)⁻¹ * b⁻¹) := by
        rwa [← mul_inv_rev, ← mul_assoc, ← pow_two, hb, inv_one]
      refine ⟨U ++ V.reverse, ?_, hu.join hv.rev hh, ?_⟩
      · rw [List.length_append,List.length_reverse]
        simpa using hlen
      · intro r hr u h
        obtain rfl : r = 0 := by omega
        rw [List.mem_append, List.mem_reverse]
        exact first u h
    obtain ⟨W,hW,hpath,hmem⟩ := ih (a := b) (J := J-j) (by omega)
      (by unfold j; omega) hb
    have hp := hu.join hpath.rev (by rwa [inv_mul_cancel])
    have hp' := hp.join hv.rev (by rwa [mul_inv_cancel])
    refine ⟨(U ++ W.reverse) ++ V.reverse, ?_, hp', ?_⟩
    · rw [List.length_append,List.length_append,List.length_reverse,List.length_reverse,hW,
        Nat.mul_succ, Nat.add_mul]
      omega
    · intro r hr u h
      rw [List.mem_append,List.mem_append,List.mem_reverse,List.mem_reverse]
      cases r with
      | zero =>
        rcases first u h with H|H
        · exact Or.inl (Or.inl H)
        · exact Or.inr H
      | succ r =>
        left
        right
        apply hmem r (by omega) u
        have hbl : b^L = a^L / x^L := by
          unfold b
          rw [div_pow, mul_pow, ← pow_mul y j, Nat.mul_comm j, pow_mul, hy.pow_eq_one,
            one_pow, mul_one]
        rw [hbl, div_div_eq_mul_div, div_div, ← pow_succ (x^L) (r+1), ← pow_succ' (x^L) r]
        exact h

end PrimitiveTourMinus.Seam

namespace PrimitiveTourMinus

/- The g rows exhaust all 2g cosets. There is enough freedom in
their orientations to prescribe the final edge, since L ≤ g. -/
theorem seam_cycle {F : Type} [Field F] [Fintype F] {n g L : ℕ} {x y : Fˣ}
    (hc : n = Fintype.card F - 1) (hn : n = 2*g*L) (hl : 1 < L) (ho : Odd L)
    (hle : L ≤ g) (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y L)
    (c : Fˣ) (P : Fˣ → Prop) (h0 : P (c^2)) (h1 : P (c^2*x)) (h2 : P (c^2*x*y)) :
    ∃ a : Fin n ≃ Fˣ, ∀ i, P (a i * a (next i)) := by
  have hg : 0 < g := by omega
  have hn0 : 0 < n := by rw [hn]; positivity
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero (2*g) := ⟨by omega⟩
  have hw : (((x^2)^g)⁻¹)^L = 1 := by
    rw [inv_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, ← hn, hx.pow_eq_one, inv_one]
  obtain ⟨J,hJ,he⟩ :=
    (hy.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)).eq_pow_of_mem_rootsOfUnity
      (ξ := ((x^2)^g)⁻¹) hw
  let a := y^(L/2)
  have hall : a^L = 1 := by
    unfold a
    rw [← pow_mul, Nat.mul_comm, pow_mul, hy.pow_eq_one, one_pow]
  have ha : a^2*y = 1 := by
    unfold a
    have ho' := Nat.odd_iff.mp ho
    rw [← pow_mul, ← pow_succ, show L/2*2+1=L by omega, hy.pow_eq_one]
  let Q := fun z => P (c^2*z)
  have hQ : Q 1 := by unfold Q; rwa [mul_one]
  have hxy : Q (x*y) := by unfold Q; rwa [← mul_assoc]
  obtain ⟨W,hW,hw',hmem⟩ := Seam.trace hl hy hQ h1 hxy hg (hJ.le.trans hle)
    (show a^2*y = (x^2)^g * (y^2)^J by rw [ha, he, mul_inv_cancel])
  apply hw'.close (by rw [mul_right_comm, ← pow_two, ha]; exact hQ)
    (by rw [Nat.card_units, Nat.card_eq_fintype_card, hc]) (hW.trans hn.symm) _ c P (fun _ h => h)
  intro u
  have hroot : IsPrimitiveRoot (x^L) (2*g) := hx.pow hn0 (hn.trans (Nat.mul_comm _ _))
  have hunit : (u^L)^(2*g) = 1 := by
    rw [← pow_mul, Nat.mul_comm, ← hn, hc]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, FiniteField.pow_card_sub_one_eq_one _ u.ne_zero, Units.val_one]
  obtain ⟨i,hi,hi'⟩ := hroot.eq_pow_of_mem_rootsOfUnity (ξ := u^L) hunit
  by_cases hi0 : i = 0
  · apply hmem 0 hg u
    left
    rw [← hi', hi0, hall, pow_zero, div_one]
  by_cases hig : i ≤ g
  · apply hmem (i-1) (by omega) u
    right
    rw [hall, div_one, Nat.sub_add_cancel (by omega : 1 ≤ i), hi']
  · apply hmem (2*g-i) (by omega) u
    left
    rw [← hi', hall, one_div]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, show i+(2*g-i)=2*g by omega, hroot.pow_eq_one]

lemma seam_odd {F : Type} [Field F] [Fintype F] {m g L : ℕ} {u v : Fˣ}
    (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) (ho : Odd m) (he : m = g*L)
    (hl : 1 < L) (hle : L ≤ g) (hy : IsPrimitiveRoot (v/u) L)
    (hu : IsPrimitiveRoot ((u:F)-1) (2*m)) (hv : IsPrimitiveRoot ((v:F)-1) (2*m))
    (hun : u^m ≠ 1) :
    ∃ a : Fin (2*m) ≃ Fˣ, ∀ i, IsPrimitiveRoot ((a i : F) * (a (next i) : F) - 1) (2*m) := by
  let x := Units.mk0 ((u:F)-1) (hu.ne_zero (by omega))
  have hx : IsPrimitiveRoot x (2*m) := IsPrimitiveRoot.coe_units_iff.mp hu
  have hxe : (x : F) = (u:F)-1 := rfl
  have ht : (u/x)^m = 1 := by
    rw [div_pow, div_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_sign hc _ hun,
      pow_sign hc _ (half_not_one (by omega) hx)]
  let c := (u/x)^(m/2+1)
  have hs : c^2 = u/x := by
    unfold c
    have ho' := Nat.odd_iff.mp ho
    rw [← pow_mul, show (m/2+1)*2 = m+1 by omega, pow_succ, ht, one_mul]
  have hlodd : Odd L := by
    rw [he] at ho
    exact (Nat.odd_mul.mp ho).2
  apply seam_cycle hc (by rw [he,Nat.mul_assoc]) hl hlodd hle hx hy c
    (fun t => IsPrimitiveRoot ((t:F)-1) (2*m))
  · have hw : ((c^2 : Fˣ) : F) - 1 = ((x:F))⁻¹ := by
      rw [hs, Units.val_div_eq_div_val, div_eq_mul_inv]
      apply mul_right_cancel₀ x.ne_zero
      rw [sub_mul, mul_assoc, inv_mul_cancel₀ x.ne_zero, mul_one, one_mul, hxe]
      ring
    rw [hw, ← Units.val_inv_eq_inv_val, IsPrimitiveRoot.coe_units_iff]
    exact hx.inv
  · rw [hs, div_mul_cancel]
    exact hu
  · rw [hs, div_mul_cancel, mul_div_cancel]
    exact hv

end PrimitiveTourMinus

namespace PrimitiveTourMinus
variable {F : Type} [Field F] [Fintype F] {m : ℕ}

lemma odd_three (hc : 2*m = Fintype.card F - 1) (hm : 3 < m) (ho : Odd m) :
    minusGoal F m := by
  rcases totient_cases hm ho with ⟨p,hp,h5,hd,hle,hbig⟩ | ⟨a,ha⟩ | ⟨a,p,h3,hp,he⟩
  · have he : m = m/p*p := (Nat.div_mul_cancel hd).symm
    have hsize : p ≤ m/p := by
      rw [Nat.le_div_iff_mul_le hp.pos, ← pow_two]
      exact hle
    obtain ⟨u,v,hu,hv,hy⟩ := large_pair hc hm hp he hbig
    exact seam_odd hc hm ho he hp.one_lt hsize hy hu.1 hv.1 hu.2
  · exact pure_done hc hm ho ha
  · exact mixed_done hc hm ho hp h3 he

theorem allMinus (hF : Fintype.card F > 7) :
    ∃ a : Fin (Fintype.card F-1) ≃ Fˣ, ∀ i,
      IsPrimitiveRoot ((a i : F) * (a (next i) : F) - 1) (Fintype.card F-1) := by
  by_cases ho : Odd (Fintype.card F)
  · rw [Nat.odd_iff] at ho
    by_cases h : Fintype.card F % 4 = 3
    · let p := (Fintype.card F - 1)/2
      have hp : 2*p = Fintype.card F - 1 := by unfold p; omega
      rw [← hp]
      exact odd_three hp (by omega) (Nat.odd_iff.mpr (by unfold p; omega))
    · by_cases hs : Fintype.card F ∈ ([9,11,13,25,29,31,37,41,43,61,121,157,169,181,211,421,661,841] : List ℕ)
      · exact smallMinus hs
      have hd := q_bound_odd (d := 2) hF hs (Or.inr ⟨rfl,by omega⟩)
      let p := (Fintype.card F - 1)/4
      have hp : 4*p = Fintype.card F - 1 := by unfold p; omega
      rw [← hp]
      apply quartic_minus hp (by omega)
      rw [← hp] at hd
      simpa only [Nat.cast_ofNat] using boundary (n := 4*p) (by omega) hd
  · obtain ⟨k,hp,hq⟩ := FiniteField.card F (ringChar F)
    have h2 : 2 ∣ Fintype.card F := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    rw [hq] at h2
    have hp2 := ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2)).resolve_left (by decide)
    let _ : CharP F 2 := by rw [hp2]; infer_instance
    have hneg : -(1:F) = 1 := neg_eq_of_add_eq_zero_left (by rw [one_add_one_eq_two,char_two])
    obtain ⟨a,ha⟩ := allEven hF ho
    exact ⟨a,fun i => by rw [sub_eq_add_neg,hneg]; exact ha i⟩

end PrimitiveTourMinus

theorem Conjectures.Oeis.A229232Goal4 : (
by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F] (hF : Fintype.card F > 7), let m := Fintype.card F - 1
        ∃ a : Fin m ≃ Fˣ,
          ∀ i : Fin m, IsPrimitiveRoot
            ((a i : F) * (a ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : F) - 1) m
) := by
  intro F _ _ hF
  exact PrimitiveTourMinus.allMinus hF
