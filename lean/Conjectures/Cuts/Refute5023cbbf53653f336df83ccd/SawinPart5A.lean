import Conjectures.Cuts.Refute5023cbbf53653f336df83ccd.SawinPart4B

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Accepted proof by LRC07, receipt https://lefttosolve.com/r/15043.
Original source: lefttosolve2/open-math-agents, commit 8afb54f7fbd1707e55a938c10322e1ec0c97665f,
proofs/Erdos90.erdos_90.variants.sawin_explicit.lean.
Original SHA256: d4f3eb597ad278e7d8af07e022bf1c93f84b1cce8c3c16d922fbe7af57eeac36.
Mathematical source: Will Sawin, An explicit lower bound for the unit distance problem
(arXiv:2605.20579). Detailed upstream credits remain in the following source.
Local modifications: retargeted to prover release 4.36 with Mathlib-only compatibility types.
See LICENSE and NOTICE for the upstream third-party notices.
-/


section
/-! Deleting the multiples of a single prime from an ideal series. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
abbrev Pr (E : Type) [Field E] [NumberField E] := {p : Ideal (𝓞 E) // Prime p}

def pn (p : Pr E) : NI E := ⟨p.val,mem_nonZeroDivisors_of_ne_zero p.property.ne_zero⟩

def avoids (S : Finset (Pr E)) (I : NI E) := ∀ p ∈ S, ¬p.val ∣ I.val

def sift (S : Finset (Pr E)) (f : NI E → ℝ) (I : NI E) := if avoids S I then f I else 0

theorem sift_le (S : Finset (Pr E)) (f : NI E → ℝ) (I : NI E) : ‖sift S f I‖ ≤ ‖f I‖ := by
  unfold sift
  split <;> simp

theorem sift_sum {f : NI E → ℝ} (hf : Summable f) (S : Finset (Pr E)) : Summable (sift S f) :=
  Summable.of_norm_bounded hf.norm (sift_le S f)

theorem prime_not_dvd {p q : Pr E} (h : p ≠ q) : ¬p.val ∣ q.val := by
  intro e
  have a := (isPrime_of_prime p.property).isMaximal p.property.ne_zero
  have b := (isPrime_of_prime q.property).isMaximal q.property.ne_zero
  exact h (Subtype.ext (b.eq_of_le a.ne_top (Ideal.dvd_iff_le.mp e)).symm)

theorem sift_step {f : NI E → ℝ} (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (S : Finset (Pr E)) (p : Pr E) (np : p ∉ S) :
    ∑' I, sift (insert p S) f I = (1 - f (pn p)) * ∑' I, sift S f I := by
  let F := fun I => sift S f I - sift (insert p S) f I
  let a : NI E → NI E := fun I => pn p * I
  have inj : Function.Injective a := fun _ _ eq => mul_left_cancel eq
  have support : Function.support F ⊆ Set.range a := by
    intro I hi
    by_cases h : p.val ∣ I.val
    · obtain ⟨J,hJ⟩ := h
      have nj : J ≠ 0 := fun z => nonZeroDivisors.ne_zero I.property (by rw [hJ,z,mul_zero])
      exact ⟨⟨J,mem_nonZeroDivisors_of_ne_zero nj⟩,Subtype.ext hJ.symm⟩
    have eq : avoids (insert p S) I ↔ avoids S I := by simp [avoids,h]
    exact (hi (by simp [F,sift,eq])).elim
  have each (I : NI E) : F (a I) = f (pn p) * sift S f I := by
    have no : ¬avoids (insert p S) (a I) := fun h =>
      h p (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    have eq : avoids S (a I) ↔ avoids S I := by
      refine ⟨fun h q hq d => h q hq (dvd_mul_of_dvd_right d _),?_⟩
      intro h q hq d
      exact h q hq ((q.property.dvd_or_dvd d).resolve_left
        (prime_not_dvd (fun e => np (e ▸ hq))))
    unfold F sift
    rw [if_neg no,sub_zero,if_congr eq rfl rfl]
    split <;> simp [a,mul]
  have sum := inj.tsum_eq support
  simp_rw [each] at sum
  rw [tsum_mul_left,show (∑' I, F I) = _ from (sift_sum hf S).tsum_sub (sift_sum hf (insert p S))] at sum
  rw [sub_mul,one_mul]
  exact (eq_sub_iff_add_eq.mpr (by linarith))

theorem sift_prod {f : NI E → ℝ} (hf : Summable f) (mul : ∀ I J, f (I*J) = f I * f J)
    (S : Finset (Pr E)) :
    ∑' I, sift S f I = (∏ p ∈ S, (1 - f (pn p))) * ∑' I, f I := by
  induction S using Finset.induction_on with
  | empty => simp [sift,avoids]
  | @insert p S hp ih => rw [sift_step hf mul S p hp,ih,Finset.prod_insert hp,mul_assoc]

end SawinTower.Factor

end
end

section
/-! Finite Euler factors converge to the reciprocal of the ideal series. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
theorem sift_tendsto {f : NI E → ℝ} (hf : Summable f) (one : f 1 = 1) :
    Tendsto (fun S : Finset (Pr E) => ∑' I, sift S f I) atTop (𝓝 1) := by
  let g (I : NI E) : ℝ := if I = 1 then 1 else 0
  have eq : ∑' I, g I = 1 := by simp [g]
  rw [← eq]
  apply tendsto_tsum_of_dominated_convergence hf.norm _ (Eventually.of_forall fun S => sift_le S f)
  intro I
  apply tendsto_const_nhds.congr'
  by_cases e : I = 1
  · subst I
    have ok (S : Finset (Pr E)) : avoids S 1 := fun p _ h =>
      p.property.not_unit (isUnit_of_dvd_one h)
    exact Eventually.of_forall fun S => by simp [sift,g,ok,one]
  have un : ¬IsUnit I.val := fun h => e (Subtype.ext ((Ideal.isUnit_iff.mp h).trans Ideal.one_eq_top.symm))
  obtain ⟨P,hP,h⟩ := WfDvdMonoid.exists_irreducible_factor un (nonZeroDivisors.ne_zero I.property)
  let p : Pr E := ⟨P,UniqueFactorizationMonoid.irreducible_iff_prime.mp hP⟩
  filter_upwards [eventually_ge_atTop ({p} : Finset (Pr E))] with S hp
  have bad : ¬avoids S I := fun t => t p (hp (Finset.mem_singleton_self _)) h
  simp [sift,g,e,bad]

def localProd (f : NI E → ℝ) (S : Finset (Pr E)) := ∏ p ∈ S, (1 - f (pn p))

theorem euler_limit {f : NI E → ℝ} (hf : Summable f) (one : f 1 = 1)
    (mul : ∀ I J, f (I*J) = f I * f J) :
    Tendsto (fun S => localProd f S * ∑' I, f I) atTop (𝓝 1) := by
  simpa only [sift_prod hf mul,localProd] using sift_tendsto hf one

def twistW (χ : Cl E →* ℝ) (s : ℝ) (I : NI E) := χ (ClassGroup.mk0 I) * wt s I

def classL (χ : Cl E →* ℝ) (s : ℝ) := ∑' I, twistW χ s I

theorem sign_val (χ : Cl E →* ℝ) (x : Cl E) : χ x = 1 ∨ χ x = -1 := by
  have h : IsOfFinOrder (χ x) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card (Cl E), Nat.card_pos, by rw [← map_pow,pow_card_eq_one',map_one]⟩
  exact (isOfFinOrder_iff_pow_eq_one.mp h).elim fun n ⟨hn,e⟩ => by
    have a : |χ x| = 1 := (pow_left_inj₀ (abs_nonneg _) zero_le_one hn.ne').mp
      (by rw [← abs_pow,e,abs_one,one_pow])
    exact abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp a

theorem twist_sum (χ : Cl E →* ℝ) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Summable (twistW χ s) := by
  apply Summable.of_norm_bounded h
  intro I
  rw [twistW,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (wt_pos s I)]
  rcases sign_val χ (ClassGroup.mk0 I) with t|t <;> simp [t]

theorem twist_limit (χ : Cl E →* ℝ) {s : ℝ} (h : Summable (wt s : NI E → ℝ)) :
    Tendsto (fun S => localProd (twistW χ s) S * classL χ s) atTop (𝓝 1) := by
  refine euler_limit (twist_sum χ h) (by simp [twistW]) ?_
  intro I J
  rw [twistW,twistW,twistW,map_mul,map_mul,wt_mul]; ring

end SawinTower.Factor

end
end

section
/-! Group upstairs Euler factors into finite fibers over base primes. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

def below (E : Type) [Field E] [NumberField E] [Algebra E F] (P : Pr F) : Pr E := by
  let : P.val.IsPrime := isPrime_of_prime P.property
  exact ⟨P.val.under (𝓞 E),prime_of_isPrime (under_ne_bot _ P.property.ne_zero) inferInstance⟩

def aboveEquiv (p : Pr E) : {P : Pr F // below E P = p} ≃ p.val.primesOver (𝓞 F) where
  toFun P := ⟨P.val.val,isPrime_of_prime P.val.property,⟨(congrArg Subtype.val P.property).symm⟩⟩
  invFun P := ⟨⟨P.val,prime_of_isPrime (ne_bot_of_mem_primesOver p.property.ne_zero P.property)
    P.property.1⟩,Subtype.ext (over_def P.val p.val).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def above (F : Type) [Field F] [NumberField F] [Algebra E F] (p : Pr E) : Finset (Pr F) := by
  let : p.val.IsPrime := isPrime_of_prime p.property
  let : Fintype (p.val.primesOver (𝓞 F)) := (Algebra.QuasiFinite.finite_primesOver p.val).fintype
  have fin : Finite {P : Pr F // below E P = p} := Finite.of_equiv _ (aboveEquiv (F:=F) p).symm
  exact (show {P : Pr F | below E P = p}.Finite from fin).toFinset

@[simp] theorem mem_above {P : Pr F} {p : Pr E} : P ∈ above F p ↔ below E P = p := by
  simp [above]

theorem above_card (p : Pr E) : (above F p).card = (p.val.primesOver (𝓞 F)).ncard := by
  rw [← Nat.card_coe_set_eq,← Nat.card_congr (aboveEquiv (F:=F) p)]
  have e : (↑(above F p) : Set (Pr F)) = {P : Pr F | below E P = p} := by ext; simp
  have t := congrArg Set.ncard e
  rw [Set.ncard_coe_finset,← Nat.card_coe_set_eq] at t
  exact t

def lifts (F : Type) [Field F] [NumberField F] [Algebra E F] (S : Finset (Pr E)) :=
  S.biUnion (above F)

theorem lifts_top : Tendsto (lifts F : Finset (Pr E) → Finset (Pr F)) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · exact fun _ _ h => Finset.biUnion_subset_biUnion_of_subset_left _ h
  intro P
  exact ⟨{below E P},by simp [lifts]⟩

theorem lifts_prod (S : Finset (Pr E)) (g : Pr F → ℝ) :
    ∏ P ∈ lifts F S, g P = ∏ p ∈ S, ∏ P ∈ above F p, g P := by
  apply Finset.prod_biUnion
  intro i _ j _ ne
  exact Finset.disjoint_left.mpr fun _ h k => ne ((mem_above.mp h).symm.trans (mem_above.mp k))

end SawinTower.Factor

end
end

section
/-! In an unramified quadratic extension a prime either splits into two primes of degree one or has one prolongation of degree two. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

theorem above_rel (p : Pr E) (P : Pr F) (h : P ∈ above F p) :
    relNorm (𝓞 E) P.val = p.val ^ p.val.inertiaDegIn (𝓞 F) := by
  let : p.val.IsPrime := isPrime_of_prime p.property
  let : p.val.IsMaximal := (isPrime_of_prime p.property).isMaximal p.property.ne_zero
  let : P.val.IsPrime := isPrime_of_prime P.property
  let : P.val.LiesOver p.val := ⟨(congrArg Subtype.val (mem_above.mp h)).symm⟩
  let : P.val.IsMaximal := (isPrime_of_prime P.property).isMaximal P.property.ne_zero
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  rw [relNorm_eq_pow_of_isMaximal P.val p.val,inertiaDegIn_eq_inertiaDeg p.val P.val Gal(F/E)]

theorem above_options (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (p : Pr E) :
    ((above F p).card = 2 ∧ p.val.inertiaDegIn (𝓞 F) = 1 ∧
      ClassGroup.mk0 (pn p) ∈ (normC E F).range) ∨
    ((above F p).card = 1 ∧ p.val.inertiaDegIn (𝓞 F) = 2) := by
  let : p.val.IsPrime := isPrime_of_prime p.property
  let : MulSemiringAction Gal(F/E) (𝓞 F) := IsIntegralClosure.MulSemiringAction (𝓞 E) E F (𝓞 F)
  let := IsGaloisGroup.of_isFractionRing Gal(F/E) (𝓞 E) (𝓞 F) E F
  obtain ⟨P⟩ := Ideal.nonempty_primesOver (S:=𝓞 F) p.val
  have h := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.val (𝓞 F) Gal(F/E)
  rw [ramificationIdxIn_eq_ramificationIdx p.val P.val Gal(F/E),local_index_one ur P.val,
    one_mul,IsGalois.card_aut_eq_finrank,deg,← above_card p] at h
  rcases (Nat.prime_two.eq_one_or_self_of_dvd (above F p).card (Dvd.intro _ h)) with a|a
  · right; rw [a,one_mul] at h; exact ⟨a,h⟩
  · left
    rw [a,two_mul] at h
    have c : (above F p).card = 2 := by omega
    have f : p.val.inertiaDegIn (𝓞 F) = 1 := by omega
    obtain ⟨Q,hQ⟩ := Finset.card_pos.mp (show 0 < (above F p).card by omega)
    refine ⟨c,f,ClassGroup.mk0 (pn Q),?_⟩
    rw [normC_mk]
    apply congrArg ClassGroup.mk0
    apply Subtype.ext
    change relNorm (𝓞 E) Q.val = p.val
    rw [above_rel p Q hQ,f,pow_one]

theorem above_product (s : ℝ) (p : Pr E) :
    ∏ P ∈ above F p, (1 - wt s (pn P)) =
      (1 - wt s (pn p) ^ (p.val.inertiaDegIn (𝓞 F))) ^ (above F p).card := by
  apply Finset.prod_eq_pow_card
  intro P h
  have e := congrArg Ideal.absNorm (above_rel p P h)
  rw [absNorm_relNorm,map_pow] at e
  unfold wt pn
  dsimp only
  rw [e,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]

end SawinTower.Factor

end
end

section
/-! Compare the local factors of four class characters with the square of the upstairs Euler factor. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

theorem prime_weight {s : ℝ} (hs : 0 < s) (p : Pr E) : wt s (pn p) < 1 := by
  have gt : 1 < absNorm p.val := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨absNorm_ne_zero_of_nonZeroDivisors (pn p),fun h => p.property.not_isUnit
      (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp h))⟩
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast gt) (neg_lt_zero.mpr hs)

theorem local_four {s : ℝ} (hs : 0 < s)
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (χ ψ : Cl E →* ℝ) (hc : ∀ x ∈ (normC E F).range, χ x = 1)
    (hp : ∀ x ∈ (normC E F).range, ψ x = 1) (p : Pr E) :
    (1-wt s (pn p)) * (1-twistW χ s (pn p)) *
      (1-twistW ψ s (pn p)) * (1-twistW (χ*ψ) s (pn p)) ≤
    (∏ P ∈ above F p, (1 - wt s (pn P)))^2 := by
  rw [above_product]
  simp only [twistW,MonoidHom.mul_apply]
  rcases above_options deg ur p with ⟨a,b,c⟩|⟨a,b⟩
  · rw [a,b,hc _ c,hp _ c,pow_one]; exact le_of_eq (by ring)
  rw [a,b,pow_one]
  have h := prime_weight hs p
  have pos := wt_pos s (pn p)
  have t := mul_nonneg pos.le (sq_nonneg (1 - wt s (pn p)))
  rcases sign_val χ (ClassGroup.mk0 (pn p)) with x|x <;>
    rcases sign_val ψ (ClassGroup.mk0 (pn p)) with y|y <;>
    rw [x,y] <;> linarith

theorem local_many {s : ℝ} (hs : 0 < s)
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (χ ψ : Cl E →* ℝ) (hc : ∀ x ∈ (normC E F).range, χ x = 1)
    (hp : ∀ x ∈ (normC E F).range, ψ x = 1) (S : Finset (Pr E)) :
    localProd (wt s) S * localProd (twistW χ s) S * localProd (twistW ψ s) S *
      localProd (twistW (χ*ψ) s) S ≤ (localProd (wt s) (lifts F S))^2 := by
  unfold localProd
  rw [lifts_prod,← Finset.prod_pow,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p _ => local_four hs deg ur χ ψ hc hp p)
  have t (f : Cl E →* ℝ) : 0 ≤ 1 - twistW f s (pn p) := by
    have x := wt_pos s (pn p)
    have y := prime_weight hs p
    unfold twistW
    rcases sign_val f (ClassGroup.mk0 (pn p)) with e|e <;> rw [e] <;> linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (prime_weight hs p).le) (t χ)) (t ψ)) (t _)

end SawinTower.Factor

end
end

section
/-! Pass from finite Euler factors to the inequality between real zeta values. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
variable [Algebra E F] [IsGalois E F]

theorem scale_limit {X : Type} {l : Filter X} [l.NeBot] {a b : X → ℝ} {A B : ℝ}
    (ha : Tendsto (fun x => a x * A) l (𝓝 1))
    (hb : Tendsto (fun x => b x * B) l (𝓝 1))
    (le : ∀ x, a x ≤ b x) (na : ∀ x, 0 ≤ a x) (nb : 0 ≤ B) : B ≤ A := by
  have pa : 0 ≤ A := by
    obtain ⟨x,h⟩ := (ha.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
    by_contra! neg
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (na x) neg.le)) h
  have t := le_of_tendsto_of_tendsto' (ha.mul_const B) (hb.mul_const A)
    (fun x => show a x*A*B ≤ b x*B*A by rw [mul_right_comm]; gcongr; exact le x)
  simpa using t

theorem euler_bound {s : ℝ} (hs : 0 < s)
    (hE : Summable (wt s : NI E → ℝ)) (hF : Summable (wt s : NI F → ℝ))
    (deg : finrank E F = 2) (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤)
    (χ ψ : Cl E →* ℝ) (hc : ∀ x ∈ (normC E F).range, χ x = 1)
    (hp : ∀ x ∈ (normC E F).range, ψ x = 1) :
    (Z F s)^2 ≤ Z E s * classL χ s * classL ψ s * classL (χ*ψ) s := by
  have a := euler_limit hE (wt_one s) (wt_mul s)
  have b := (euler_limit hF (wt_one s) (wt_mul s)).comp (lifts_top (E:=E) (F:=F))
  apply scale_limit (l:=atTop) (le:=local_many hs deg ur χ ψ hc hp) (nb:=sq_nonneg _)
  · have h := ((a.mul (twist_limit χ hE)).mul (twist_limit ψ hE)).mul (twist_limit (χ*ψ) hE)
    simp only [one_mul] at h
    exact h.congr (fun S => by dsimp [Z]; ring)
  · have h := b.pow 2
    simp only [one_pow] at h
    exact h.congr (fun S => by simp only [Function.comp_apply,mul_pow,Z])
  intro S
  have t (f : Cl E →* ℝ) : 0 ≤ localProd (twistW f s) S := by
    apply Finset.prod_nonneg
    intro p _
    have x := wt_pos s (pn p)
    have y := prime_weight hs p
    unfold twistW
    rcases sign_val f (ClassGroup.mk0 (pn p)) with e|e <;> rw [e] <;> linarith
  have n : 0 ≤ localProd (wt s) S :=
    Finset.prod_nonneg fun p _ => sub_nonneg.mpr (prime_weight hs p).le
  exact mul_nonneg (mul_nonneg (mul_nonneg n (t χ)) (t ψ)) (t _)

end SawinTower.Factor

end
end

section
/-! If the norm image has index greater than two, there are two distinct nontrivial real characters vanishing on it multiplicatively. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical
section Group
variable {G : Type} [CommGroup G] [Finite G] (H : Subgroup G)

def bitSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1
theorem bitSign_add (a b : ZMod 2) : bitSign (a+b) = bitSign a * bitSign b := by
  have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> simp [bitSign,show (1:ZMod 2)+1=0 by decide]

theorem bit_inj : Function.Injective bitSign := by
  have cases2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  intro a b e
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> norm_num [bitSign] at *

abbrev QAdd := Additive (G ⧸ H)

theorem char_pair (square : ∀ x : G, x^2 ∈ H) (big : 2 < Nat.card (G ⧸ H)) :
    ∃ χ ψ : G →* ℝ, χ ≠ 1 ∧ ψ ≠ 1 ∧ χ*ψ ≠ 1 ∧
      (∀ x ∈ H, χ x = 1) ∧ (∀ x ∈ H, ψ x = 1) := by
  letI : Module (ZMod 2) (QAdd H) := AddCommGroup.zmodModule (by
    intro x
    obtain ⟨a,ha⟩ := (QuotientGroup.mk'_surjective H) x.toMul
    apply Additive.toMul.injective
    change x.toMul ^ (2:ℕ) = 1
    rw [← ha,← map_pow,QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff _).mpr (square a))
  let D := Module.Dual (ZMod 2) (QAdd H)
  have size : 2 < Nat.card D := by
    rw [← Nat.card_congr (Module.finBasis (ZMod 2) (QAdd H)).toDualEquiv.toEquiv,
      Nat.card_congr (Additive.toMul : QAdd H ≃ G ⧸ H)]
    exact big
  let : Finite D := Finite.of_equiv _ (Module.finBasis (ZMod 2) (QAdd H)).toDualEquiv.toEquiv
  let : Fintype D := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨f,_,nf⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0} : Finset D).card < (Finset.univ : Finset D).card by simp; omega)
  obtain ⟨g,_,ng⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0,f} : Finset D).card < (Finset.univ : Finset D).card by
      rw [Finset.card_univ]; exact lt_of_le_of_lt (Finset.card_le_two) size)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nf ng
  let q (x : G) := Additive.ofMul (QuotientGroup.mk' H x)
  let ch (a : D) : G →* ℝ := {
    toFun := fun x => bitSign (a (q x))
    map_one' := by simp [q,bitSign]
    map_mul' := by intro x y; simp [q,bitSign_add] }
  have inj : Function.Injective ch := by
    intro a b he
    ext x
    obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective H x.toMul
    have e : q z = x := congrArg Additive.ofMul hz
    rw [← e]
    exact bit_inj (DFunLike.congr_fun he z)
  have zero : ch 0 = 1 := by ext x; change bitSign ((0 : Module.Dual (ZMod 2) (QAdd H)) (q x)) = 1; rfl
  have trivial (a : D) (x : G) (hx : x ∈ H) : ch a x = 1 := by
    have t : q x = 0 := congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr hx)
    change bitSign (a (q x)) = 1
    rw [t,map_zero]; rfl
  refine ⟨ch f,ch g,fun h => nf (inj (h.trans zero.symm)),fun h => ng.1 (inj (h.trans zero.symm)),
    ?_,trivial f,trivial g⟩
  intro eq
  apply ng.2
  apply inj
  ext x
  have e := DFunLike.congr_fun eq x
  change ch f x * ch g x = 1 at e
  have cases2 (a : D) : ch a x = 1 ∨ ch a x = -1 := by
    change bitSign _ = 1 ∨ bitSign _ = -1
    unfold bitSign; split <;> simp
  rcases cases2 f with h|h <;> rcases cases2 g with k|k <;> rw [h,k] at e ⊢ <;> norm_num at *
end Group

end SawinTower.Factor

end
end

section
/-! The pole of the upstairs zeta function rules out an index greater than two once nontrivial class series are bounded. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

def BoundedAtOne (f : ℝ → ℝ) := ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1:ℝ), |f s| ≤ C

theorem BoundedAtOne.mul {f g : ℝ → ℝ} (hf : BoundedAtOne f) (hg : BoundedAtOne g) :
    BoundedAtOne (fun s => f s * g s) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A*B,?_⟩
  filter_upwards [hA,hB] with s a b
  rw [abs_mul]
  exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

def ClassRegular (E : Type) [Field E] [NumberField E] :=
  ∀ χ : Cl E →* ℝ, χ ≠ 1 → BoundedAtOne (classL χ)

variable [Algebra E F] [IsGalois E F]

theorem normC_square (deg : finrank E F = 2) (x : Cl E) : x^2 ∈ (normC E F).range := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective x
  have ne := Ideal.map_ne_bot_of_ne_bot (S:=𝓞 F) (nonZeroDivisors.ne_zero I.property)
  let J : NI F := ⟨_,mem_nonZeroDivisors_of_ne_zero ne⟩
  refine ⟨ClassGroup.mk0 J,?_⟩
  rw [normC_mk,← map_pow]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  change relNorm (𝓞 E) (I.val.map (algebraMap (𝓞 E) (𝓞 F))) = I.val^2
  rw [relNorm_algebraMap,← IsFractionRing.finrank_eq (𝓞 E) E (𝓞 F) F,deg]

theorem lower_of_regular (reg : ClassRegular E) (deg : finrank E F = 2)
    (ur : differentIdeal (𝓞 E) (𝓞 F) = ⊤) : LowerBound E F := by
  suffices t : Nat.card (Cl E ⧸ (normC E F).range) ≤ 2 by
    unfold LowerBound
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (normC E F).range]
    exact Nat.mul_le_mul_right _ t
  by_contra! big
  obtain ⟨χ,ψ,nc,np,ncp,hc,hp⟩ := char_pair _ (normC_square deg) big
  obtain ⟨C,hC⟩ := ((reg χ nc).mul (reg ψ np)).mul (reg _ ncp)
  have t : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) :=
    by simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1:ℝ) ≤ 𝓝 1)).sub_const (1:ℝ))
  have bad := le_of_tendsto_of_tendsto ((Z_limit F).pow 2) (((Z_limit E).mul t).mul_const C) (by
    filter_upwards [wt_eventual E,wt_eventual F,hC,self_mem_nhdsWithin] with s hE hF h hs
    have pos : 0 < s := lt_trans zero_lt_one (show (1:ℝ) < s from hs)
    have nz : 0 ≤ Z E s := tsum_nonneg fun I => (wt_pos s I).le
    have a := euler_bound pos hE hF deg ur χ ψ hc hp
    have b := (le_abs_self _).trans h
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left a (sq_nonneg (s-1)) |>.trans
    convert mul_le_mul_of_nonneg_left b (mul_nonneg (sq_nonneg (s-1)) nz) using 1 <;> ring)
  rw [mul_zero,zero_mul] at bad
  exact (not_lt_of_ge bad) (pow_pos (dedekindZeta_residue_pos F) 2)

theorem from_regular (reg : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K], ClassRegular K) :
    Erdos90.SawinExplicitStatement := by
  apply from_norm_index
  intro K L _ _ _ _ _ _ _ _ deg ur
  exact lower_of_regular (reg K) deg ur

end SawinTower.Factor

end
end

section
/-! Largest and smallest real absolute values and the integral norm. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

def height (a : 𝓞 E) := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace E => w (a:E)
def floorAbs (a : 𝓞 E) := Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace E => w (a:E)
def mass (a : 𝓞 E) : ℝ := absNorm (Ideal.span {a})

theorem le_height (a : 𝓞 E) (w : InfinitePlace E) : w (a:E) ≤ height a :=
  Finset.le_sup' (fun w : InfinitePlace E => w (a:E)) (Finset.mem_univ w)
theorem floor_le (a : 𝓞 E) (w : InfinitePlace E) : floorAbs a ≤ w (a:E) :=
  Finset.inf'_le (fun w : InfinitePlace E => w (a:E)) (Finset.mem_univ w)
theorem height_at (a : 𝓞 E) : ∃ w : InfinitePlace E, height a = w (a:E) := by
  obtain ⟨w,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun w : InfinitePlace E => w (a:E))
  exact ⟨w,h⟩
theorem floor_at (a : 𝓞 E) : ∃ w : InfinitePlace E, floorAbs a = w (a:E) := by
  obtain ⟨w,_,h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun w : InfinitePlace E => w (a:E))
  exact ⟨w,h⟩

theorem place_nn (w : InfinitePlace E) (a : E) : 0 ≤ w a := w.val.nonneg _
theorem place_tri (w : InfinitePlace E) (a b : E) : w (a+b) ≤ w a + w b := w.val.add_le _ _
theorem place_mul (w : InfinitePlace E) (a b : E) : w (a*b) = w a * w b := map_mul w.val _ _
theorem place_neg (w : InfinitePlace E) (a : E) : w (-a) = w a := w.val.map_neg _
theorem floor_nn (a : 𝓞 E) : 0 ≤ floorAbs a := by
  obtain ⟨w,e⟩ := floor_at a
  rw [e]; exact place_nn w _
theorem floor_pos {a : 𝓞 E} (na : a ≠ 0) : 0 < floorAbs a := by
  obtain ⟨w,e⟩ := floor_at a
  rw [e]; exact w.pos_iff.mpr (fun h => na (Subtype.ext h))
theorem floor_height (a : 𝓞 E) : floorAbs a ≤ height a :=
  (floor_le a (Classical.arbitrary (InfinitePlace E))).trans (le_height a _)
theorem height_nn (a : 𝓞 E) : 0 ≤ height a := (floor_nn a).trans (floor_height a)

theorem mass_eq (a : 𝓞 E) : mass a = ∏ w : InfinitePlace E, w (a:E) := by
  have h := prod_eq_abs_norm (a:E)
  have e (w : InfinitePlace E) : w.mult = 1 := mult_isReal ⟨w,IsTotallyReal.isReal w⟩
  simp_rw [e,pow_one] at h
  rw [h,← Algebra.coe_norm_int,mass,absNorm_span_singleton]
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Rat.cast_abs,Rat.cast_intCast]

theorem mass_hi (a : 𝓞 E) : mass a ≤ height a ^ finrank ℚ E := by
  rw [mass_eq,← real_place_card E,← Finset.card_univ,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun w _ => place_nn _ _) fun w _ => le_height a w

theorem mass_one {a : 𝓞 E} (na : a ≠ 0) : 1 ≤ mass a := by
  unfold mass
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt absNorm_eq_zero_iff.mp (span_nz na)))

theorem mass_unit (u : (𝓞 E)ˣ) : mass u.val = 1 := by
  simp [mass,Ideal.span_singleton_eq_top.mpr u.isUnit]

theorem unit_high (u : (𝓞 E)ˣ) : 1 ≤ height u.val := by
  by_contra! h
  exact (not_lt_of_ge ((mass_unit u).ge.trans (mass_hi u.val)))
    (pow_lt_one₀ (height_nn _) h (finrank_pos (R:=ℚ) (M:=E)).ne')

end SawinTower.Factor

end
end

section
/-! Every nonzero integral element has a uniformly balanced associate. -/
noncomputable section
namespace SawinTower.Factor
open NumberField Module Filter Topology Ideal
open scoped NumberField Pointwise nonZeroDivisors
variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F]

open Classical NumberField.InfinitePlace
variable [IsTotallyReal E]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

theorem mixed_mass (a : 𝓞 E) : mixedEmbedding.norm (mixedEmbedding E (a:E)) = mass a := by
  rw [mass_eq,mixedEmbedding.norm_apply]
  apply Finset.prod_congr rfl
  intro w _
  rw [normAtPlace_apply,show w.mult = 1 from mult_isReal ⟨w,IsTotallyReal.isReal w⟩,pow_one]

theorem height_scale (E : Type) [Field E] [NumberField E] [IsTotallyReal E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : 𝓞 E, a ≠ 0 → ∃ u : (𝓞 E)ˣ,
      height (u.val * a) ^ finrank ℚ E ≤ C * mass (u.val*a) := by
  obtain ⟨B,hB⟩ := (isBounded_normLeOne E).exists_norm_le
  let D := max 1 B
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D ^ finrank ℚ E,one_le_pow₀ hd,fun a na => ?_⟩
  have pos : 0 < mass a := zero_lt_one.trans_le (mass_one na)
  obtain ⟨u,hu⟩ := exists_unit_smul_mem (K:=E) (x:=mixedEmbedding E (a:E)) (by rw [mixed_mass]; exact pos.ne')
  let b := u.val * a
  rw [unit_smul_eq_iff_mul_eq.mpr (show u.val * a = b from rfl)] at hu
  have nb : b ≠ 0 := mul_ne_zero u.ne_zero na
  have p : 0 < mass b := zero_lt_one.trans_le (mass_one nb)
  let c := (mass b)^((finrank ℚ E:ℝ)⁻¹)
  have pc : 0 < c := Real.rpow_pos_of_pos p _
  have e : c ^ finrank ℚ E = mass b := Real.rpow_inv_natCast_pow p.le finrank_pos.ne'
  have le := hB (c⁻¹ • mixedEmbedding E (b:E)) (mem_normLeOne.mpr
    ⟨smul_mem_of_mem hu (inv_ne_zero pc.ne'),by
      rw [mixedEmbedding.norm_smul,abs_of_pos (inv_pos.mpr pc),inv_pow,e,mixed_mass,inv_mul_cancel₀ p.ne']⟩)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr pc.le)] at le
  have z : height b ≤ c * D := by
    apply (inv_mul_le_iff₀ pc).mp
    rw [norm_eq_sup'_normAtPlace] at le
    simpa only [height,normAtPlace_apply] using le.trans (le_max_right 1 B)
  refine ⟨u,?_⟩
  change height b ^ finrank ℚ E ≤ D ^ finrank ℚ E * mass b
  rw [← e,← mul_pow,mul_comm D c]
  exact pow_le_pow_left₀ (height_nn b) z _

theorem mass_floor (a : 𝓞 E) :
    mass a ≤ floorAbs a * height a ^ (finrank ℚ E - 1) := by
  obtain ⟨w,e⟩ := floor_at a
  rw [mass_eq,← Finset.mul_prod_erase _ _ (Finset.mem_univ w),e]
  apply mul_le_mul_of_nonneg_left _ (place_nn _ _)
  have t : (Finset.univ.erase w).card = finrank ℚ E - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w),Finset.card_univ,real_place_card]
  rw [← t,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => place_nn _ _) (fun v _ => le_height a v)

theorem balanced_exists (E : Type) [Field E] [NumberField E] [IsTotallyReal E] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : 𝓞 E, a ≠ 0 → ∃ u : (𝓞 E)ˣ,
      height (u.val * a) ≤ C * floorAbs (u.val*a) := by
  obtain ⟨C,hC,h⟩ := height_scale E
  refine ⟨C,hC,fun a na => ?_⟩
  obtain ⟨u,e⟩ := h a na
  have hb := (floor_pos (mul_ne_zero u.ne_zero na)).trans_le (floor_height _)
  refine ⟨u,le_of_mul_le_mul_right ?_ (pow_pos hb (finrank ℚ E - 1))⟩
  rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ finrank ℚ E from finrank_pos),mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (mass_floor _) (zero_le_one.trans hC))

end SawinTower.Factor

end
end

