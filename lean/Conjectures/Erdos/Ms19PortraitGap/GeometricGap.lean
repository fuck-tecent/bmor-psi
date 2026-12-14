import Conjectures.Erdos.Ms19PortraitGap.Differential
import Conjectures.Erdos.Ms19PortraitGap.PaidGain
import Conjectures.Erdos.Ms19VojtaProductCount.NumberFieldJacobianBound

/-! The packet has mean logarithm zero. A lower bound for every
valuation therefore gives a strict lower bound for the mean gain. -/

noncomputable section

namespace Portrait
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open Filter

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]

open Cardinal IntermediateField

variable {K : Type} [Field K] [CharZero K] {c z p : K} {D n t : ℕ}

lemma mean_slope (ev : K →+* M.ty F) (hK : #K ≤ ℵ₀) (ht : Transcendental ℚ c)
    (l : Length D t n) (h : Marked c z p t n) [Nonempty ↥(patches c z p t n)] :
    ∃ d : ℕ, (slope D n : M.R) * M.height (ev c) -
      ((2*width n : ℕ) : M.R) * M.mean
        (gain (fun a : ↥(patches c z p t n) => ev a.val.2)
          (fun a (_ : Unit) => ev a.val.1)) ≤ d := by
  let A := ↥(patches c z p t n)
  let f : A → K := fun a => a.val.1
  let J : A → K := fun a => a.val.2
  let P := packet n (it c p)
  have hp : P ≠ 0 := packet_nonzero ht h
  let G := gain (ev ∘ J) (fun a (_ : Unit) => ev (f a))
  have aux (U : Ultrafilter (M.Place F)) :
      Paid U (2 • M.logAbs (ev P) + slope D n • (M.logAbs (ev c) ⊔ 0) -
        (2*width n) • G) := by
    let := limiting_residue U ev
    obtain ⟨a,ha,he⟩ := good_patch (limitingRing U ev) hK ht l h
    have hj : J a ≠ 0 := (mem_patches.mp a.property).2.2
    exact (paid_slope U ev ht.ne_zero hp hj he).join_gain (paid_gain U ev f J a ha)
  obtain ⟨d,hd⟩ := mean_bound _ aux
  rw [mean_sub,mean_add,mean_nsmul,mean_nsmul,mean_nsmul,mean_logAbs,
    mul_zero,zero_add,← height_eq_mean] at hd
  exact ⟨d,hd⟩

theorem geometric_gap [Algebra.EssFiniteType ℚ K] (ev : K →+* M.ty F)
    (jac : NumberFieldJacobianBound M F) (deg : ∃ b : ℕ, M.degree F ≤ b)
    (hK : #K ≤ ℵ₀) (ht : Transcendental ℚ c)
    (hg : adjoin ℚ ({c,z} : Set K) = ⊤) (l : Length D t n) (h : Marked c z p t n)
    (hu : Unlimited (M.height (ev c)))
    (hm : ∀ x, Modest (M.height (ev c)) (M.height (ev x))) :
    ¬ Minor (M.height (ev c)) (M.disc F + M.height (ev c) - (D : M.R) * M.height (ev c)) := by
  intro hf
  let H := M.height (ev c)
  let A := ↥(patches c z p t n)
  let : Nonempty A := patches_nonempty ht h
  obtain ⟨b,hb⟩ := determinant ht hg h
  let f : A → Unit → K := fun a _ => a.val.1
  let J : A → K := fun a => a.val.2
  have hx (a : A) (_ : Unit) : f a () ≠ 0 := (mem_patches.mp a.property).2.1
  have hj (a : A) : J a ≠ 0 := (mem_patches.mp a.property).2.2
  let G := M.mean (gain (ev ∘ J) (fun a i => ev (f a i)))
  have hG : Minor H (G - M.disc F) := jac deg H hu ev hm b f hx J hb hj
  obtain ⟨d,hd⟩ := mean_slope ev hK ht l h
  change (slope D n : M.R)*H - ((2*width n : ℕ) : M.R)*G ≤ d at hd
  have e := (Limited.natCast (2*width n)).mul_minor (Nat.cast_nonneg _) (hG.add hf)
  have eh : Minor H H := by
    apply (e.add ((Limited.natCast d).little hu).minor).of_le
    change H ≤ ((2*width n : ℕ) : M.R)*((G-M.disc F)+(M.disc F+H-(D:M.R)*H)) + d
    rw [slope,Nat.cast_add,Nat.cast_mul,Nat.cast_sub l.pos,Nat.cast_one] at hd
    linarith only [hd]
  exact lt_irrefl H (by simpa only [Nat.cast_one,one_mul] using eh.lt hu.pos 1)

end Portrait
end
