import Conjectures.Erdos.Ms19VojtaProductCount.RationalJacobian
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
Localize a possible excess of the mean at an ultrafilter of places.
A cost bounded above along that filter by a nonnegative cost of limited
mean may be discarded. Only addition and finite suprema are needed.
-/

noncomputable section

namespace Portrait
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open Filter

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]


def Allowance (a : M.Cost F) := 0 ≤ a ∧ Limited (M.mean a)

def Paid (U : Ultrafilter (M.Place F)) (a : M.Cost F) :=
  ∃ q : M.Cost F, Allowance q ∧ ∀ᶠ v in (U : Filter _), a v ≤ q v

variable {U : Ultrafilter (M.Place F)} {a b : M.Cost F}

lemma Allowance.zero : Allowance (0 : M.Cost F) :=
  ⟨le_rfl,by rw [mean_zero];exact Limited.zero⟩

lemma Allowance.add (ha : Allowance a) (hb : Allowance b) : Allowance (a+b) :=
  ⟨add_nonneg ha.1 hb.1,by rw [mean_add];exact ha.2.add hb.2⟩

omit [M.NumberFieldTheory F] in
lemma Allowance.paid (ha : Allowance a) : Paid U a :=
  ⟨a,ha,Eventually.of_forall fun _ => le_rfl⟩

lemma Paid.zero : Paid U (0 : M.Cost F) := Allowance.zero.paid

lemma Paid.mono (hb : Paid U b) (h : a ≤ b) : Paid U a := by
  obtain ⟨q,hq,hb⟩ := hb
  exact ⟨q,hq,hb.mono fun v hv => (Cost.le_iff.mp h v).trans hv⟩

lemma Paid.add (ha : Paid U a) (hb : Paid U b) : Paid U (a+b) := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  refine ⟨p+q,hp.add hq,?_⟩
  filter_upwards [ha,hb] with v h₁ h₂
  rw [Cost.plus_apply,Cost.plus_apply]
  exact add_le_add h₁ h₂

lemma Paid.sup (ha : Paid U a) (hb : Paid U b) : Paid U (a ⊔ b) := by
  obtain ⟨p,hp,ha⟩ := ha
  obtain ⟨q,hq,hb⟩ := hb
  refine ⟨p+q,hp.add hq,?_⟩
  filter_upwards [ha,hb] with v h₁ h₂
  rw [Cost.sup_apply,Cost.plus_apply]
  exact sup_le (le_add_of_le_of_nonneg h₁ (Cost.nonneg_iff.mp hq.1 v))
    (le_add_of_nonneg_of_le (Cost.nonneg_iff.mp hp.1 v) h₂)

lemma Paid.nsmul (ha : Paid U a) (n : ℕ) : Paid U (n • a) := by
  induction n with
  | zero => rw [zero_smul];exact .zero
  | succ n ih => rw [succ_nsmul];exact ih.add ha

lemma paid_total (U : Ultrafilter (M.Place F)) (a : M.Cost F) :
    Paid U a ∨ Paid U (-a) := by
  rcases U.mem_or_compl_mem {v | a v ≤ (0 : M.Cost F) v} with h|h
  · exact Or.inl ⟨0,.zero,h⟩
  right
  refine ⟨0,.zero,?_⟩
  have e : ∀ᶠ v in (U : Filter _), ¬ a v ≤ (0 : M.Cost F) v := h
  filter_upwards [e] with v hv
  rw [Cost.neg_apply,Cost.zero_apply]
  rw [Cost.zero_apply] at hv
  exact neg_nonpos.mpr (not_le.mp hv).le

theorem mean_bound (a : M.Cost F) (ha : ∀ U, Paid U a) :
    ∃ d : ℕ, M.mean a ≤ d := by
  classical
  by_contra h
  let L : Filter (M.Place F) :=
    { sets := {s | ∃ q, Allowance q ∧ ∀ v, q v < a v → v ∈ s}
      univ_sets := ⟨0,.zero,fun _ _ => Set.mem_univ _⟩
      sets_of_superset := by
        rintro s r ⟨q,hq,hv⟩ hsr
        exact ⟨q,hq,fun v e => hsr (hv v e)⟩
      inter_sets := by
        rintro s r ⟨p,hp,hv⟩ ⟨q,hq,hw⟩
        refine ⟨p+q,hp.add hq,fun v e => ?_⟩
        rw [Cost.plus_apply] at e
        exact ⟨hv v ((le_add_of_nonneg_right (Cost.nonneg_iff.mp hq.1 v)).trans_lt e),
          hw v ((le_add_of_nonneg_left (Cost.nonneg_iff.mp hp.1 v)).trans_lt e)⟩ }
  have : L.NeBot := by
    refine ⟨fun e => ?_⟩
    have he : ∅ ∈ L := e.symm ▸ mem_bot
    obtain ⟨q,hq,hv⟩ := he
    obtain ⟨d,hd⟩ := hq.2
    have eq : a ≤ q := Cost.le_iff.mpr fun v => le_of_not_gt (hv v)
    exact h ⟨d,(M.mean_mono eq).trans ((le_abs_self _).trans hd)⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le L
  obtain ⟨q,hq,hv⟩ := ha U
  have ee : ∀ᶠ v in (U : Filter _), q v < a v := hU (show {v | q v < a v} ∈ L from
    ⟨q,hq,fun _ e => e⟩)
  obtain ⟨v,h₁,h₂⟩ := (ee.and hv).exists
  exact h₁.not_ge h₂

end Portrait
end
