import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Fields

-- Adapted from the local Ogp14SixEnergy Part5Image and PartLocal.
open OAI.NumberTheory.Transcendence Arith Local
open Artin Artin.Actions ArtinLines FiniteLevel DivisionAux WeierstrassCurve
open scoped Classical
noncomputable section
namespace SixFields.Kummer
open LocalDifferent Finset
section
variable {l : Nat.Primes} [Fact l.val.Prime] (L : Layer 6 l)

def NoLine : Prop :=
  ∀ U : Submodule (ZMod l.val) (V l.val),
    (∀ σ : GQ, ∀ x ∈ U, L.g σ x ∈ U) → U = ⊥ ∨ U = ⊤

open Local

def Shape (ι : EmbP l) : Prop :=
  ∃ J : Submodule (ZMod l.val) (V l.val), J ≠ ⊥ ∧
    (∀ s ∈ inertia l.val, ∀ x, L.g (resQ ι s) x - x ∈ J) ∧
    ∀ x ∈ J, ∀ y ∈ J, x ≠ 0 → y ≠ 0 → ∃ s ∈ inertia l.val, L.g (resQ ι s) x = y


end

variable {W : WeierstrassCurve ℤ} {P : Fin 6 → (Curve W).Point}
  {l : Nat.Primes} [Fact l.val.Prime] (D : Division P l) (ι : EmbP l)

-- In characteristic ℓ there are at most ℓ points killed by ℓ, whereas
-- the geometric torsion in characteristic zero has order ℓ².
lemma nontrivial_kernel (hg : (red W l.val).Δ ≠ 0) (R : Reduction W l.val) :
    ((specialize R ι).comp D.t).ker ≠ ⊥ := by
  let E := W.baseChange (k l.val)
  have : E.IsElliptic := red_elliptic hg
  let f := (specialize R ι).comp D.t
  let g : V l.val → AddSubgroup.torsionBy E.toAffine.Point (l.val : ℤ) :=
    fun x => ⟨f x,AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change l.val • specialize R ι (D.t x) = 0
      rw [← map_nsmul, (D.torsion _).mp ⟨x,rfl⟩,map_zero])⟩
  have := E.finite_torsionBy (n := (l.val : ℤ)) (by exact_mod_cast l.property.ne_zero)
  intro h
  have hi : Function.Injective g := fun _ _ eq =>
    (f.ker_eq_bot_iff.mp h) (congrArg Subtype.val eq)
  have hc := (Nat.card_le_card_of_injective _ hi).trans (E.natCard_torsionBy_le l.val)
  simp only [V,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
  exact (pow_lt_pow_right₀ l.property.one_lt (by decide : 1 < 2)).not_ge (by simpa using hc)

def localCost (x : V l.val) := max 1 ‖ι (D.t x).xCoord‖

def inverseParameter (x : V l.val) := ι (D.t x).yCoord / ι (D.t x).xCoord

lemma parameter_action (x : V l.val) (s : GQp l.val) :
    s (inverseParameter D ι x) = inverseParameter D ι (D.g (resQ ι s) x) := by
  rw [inverseParameter, inverseParameter, ← D.onTorsion, act,
    Affine.Point.yCoord_map, Affine.Point.xCoord_map, map_div₀]
  exact congrArg₂ (· / ·) (resQ_apply ι s _).symm (resQ_apply ι s _).symm

lemma parameter_cost (R : Reduction W l.val) {x : V l.val} (hx : x ≠ 0)
    (hk : specialize R ι (D.t x) = 0) :
    1 < localCost D ι x ∧ ‖inverseParameter D ι x‖ ^ 2 = localCost D ι x := by
  have hn := (map_ne_zero_iff _ D.inj).mpr hx
  unfold inverseParameter localCost
  generalize D.t x = a at hn hk ⊢
  cases a with
  | zero => exact (hn rfl).elim
  | some a b h =>
    have h' := (W.toAffine.baseChange_nonsingular ι.toIntAlgHom.injective a b).mpr h
    have ha : 1 < ‖ι a‖ := by
      by_contra! hn'
      obtain ⟨_,hu,he⟩ := R.some h' hn'
      exact Affine.Point.some_ne_zero hu (he.symm.trans hk)
    have := integralW W l.val
    have hv := Affine.valuation_y_sq_eq_valuation_x_cube
      (NormedField.valuation (K := K l.val)) h'.left ha
    have hb : ‖ι b‖ ^ 2 = ‖ι a‖ ^ 3 := by
      simpa only [NormedField.valuation_apply, NNReal.coe_pow, coe_nnNorm] using!
        congrArg (fun t : NNReal => (t:ℝ)) hv
    rw [Affine.Point.xCoord_some,Affine.Point.yCoord_some,max_eq_right ha.le]
    refine ⟨ha,?_⟩
    rw [norm_div,div_pow,hb,div_eq_iff (by positivity)]
    ring

lemma total_cost (hl : 2 < l.val) :
    (∏ x ∈ univ.erase (0 : V l.val), localCost D ι x) ≤ (l.val:ℝ)^2 := by
  let S := (lineTerm D.toLayer).space
  obtain ⟨L,hL,hker⟩ := exists_GK_eq S.ρ.ker (S.lc {1})
  obtain ⟨x,hx⟩ := torsion_coords D (hker.trans (DivisionFiber.kernel _))
  refine le_trans (le_of_eq (prod_congr rfl fun y _ => ?_))
    (torsion_prod D (finPlace L ι) (resPrime_finPlace L ι) hl.ne' x hx)
  rw [localCost,← hx,abv_finPlace]
  rfl

def localOrbit (x : V l.val) : Finset (V l.val) :=
  univ.filter fun y => ∃ s ∈ inertia l.val, D.g (resQ ι s) x = y

lemma mem_localOrbit {x y : V l.val} :
    y ∈ localOrbit D ι x ↔ ∃ s ∈ inertia l.val, D.g (resQ ι s) x = y := by
  simp only [localOrbit,mem_filter,mem_univ,true_and]

lemma localOrbit_unram (x : V l.val) :
    (∏ y ∈ localOrbit D ι x, inverseParameter D ι y) ∈ Local.unram l.val := by
  apply (mem_unram _).mpr
  intro g hg
  rw [map_prod]
  refine prod_bij (fun y _ => D.g (resQ ι g) y) ?_
    (fun _ _ _ _ h => (D.g _).injective h) ?_ (fun y _ => parameter_action D ι y g)
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := (mem_localOrbit D ι).mp hy
    exact (mem_localOrbit D ι).mpr ⟨g*s,(inertia _).mul_mem hg hs,by rw [map_mul,D.lin]⟩
  · intro y hy
    obtain ⟨s,hs,rfl⟩ := (mem_localOrbit D ι).mp hy
    refine ⟨_,(mem_localOrbit D ι).mpr ⟨g⁻¹*s,(inertia _).mul_mem
      ((inertia _).inv_mem hg) hs,rfl⟩,?_⟩
    rw [← D.lin,← map_mul,mul_inv_cancel_left]

-- Each orbit costs at least ℓ². Its product of inverse parameters is
-- inertia-fixed, so its norm is either at most one or at least ℓ.
lemma orbit_lower (R : Reduction W l.val) {x : V l.val} (hx : x ≠ 0)
    (hk : specialize R ι (D.t x) = 0) :
    (l.val:ℝ)^2 ≤ ∏ y ∈ localOrbit D ι x, localCost D ι y := by
  let o := localOrbit D ι x
  have h (y) (hy : y ∈ o) :
      1 < localCost D ι y ∧ ‖inverseParameter D ι y‖ ^ 2 = localCost D ι y := by
    obtain ⟨s,hs,rfl⟩ := (mem_localOrbit D ι).mp hy
    apply parameter_cost D ι R ((map_ne_zero_iff _ (D.g _).injective).mpr hx)
    rw [← D.onTorsion,equivariant R ι s,act_inertia hs,hk]
  have hne : o.Nonempty :=
    ⟨_,(mem_localOrbit D ι).mpr ⟨1,(inertia _).one_mem,rfl⟩⟩
  let z := ∏ y ∈ o, inverseParameter D ι y
  have heq : ‖z‖^2 = ∏ y ∈ o, localCost D ι y := by
    unfold z
    rw [norm_prod,← prod_pow]
    exact prod_congr rfl fun y hy => (h y hy).2
  have hlt : 1 < ‖z‖^2 := by
    rw [heq]
    simpa only [prod_const_one] using
      prod_lt_prod_of_nonempty₀ (f := fun _ => (1:ℝ)) (g := localCost D ι)
        (fun _ _ => zero_lt_one) (fun y hy => (h y hy).1) hne
  rw [← heq]
  apply pow_le_pow_left₀ (by positivity)
  by_contra! hn
  have hu := norm_le_zpow_of_mem_unram (localOrbit_unram D ι x) 0
    (by simpa only [zero_add,zpow_one] using hn)
  rw [zpow_zero] at hu
  exact hlt.not_ge ((pow_le_pow_left₀ (norm_nonneg z) hu _).trans_eq (one_pow _))

lemma same_orbit (hl : 2 < l.val) (R : Reduction W l.val) {x y : V l.val}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hk : specialize R ι (D.t x) = 0) (hk' : specialize R ι (D.t y) = 0) :
    y ∈ localOrbit D ι x := by
  by_contra hn
  have hs : insert y (localOrbit D ι x) ⊆ univ.erase (0 : V l.val) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact hy
    obtain ⟨s,_,rfl⟩ := (mem_localOrbit D ι).mp hz
    exact (map_ne_zero_iff _ (D.g _).injective).mpr hx
  have hu := (prod_le_prod_of_subset_of_one_le₀ (f := localCost D ι) hs
    (fun _ _ => le_max_of_le_left zero_le_one) (fun _ _ _ => le_max_left ..)).trans
      (total_cost D ι hl)
  rw [prod_insert hn] at hu
  have hp : 0 < (l.val:ℝ)^2 := by positivity
  have hb := orbit_lower D ι R hx hk
  exact (lt_mul_of_one_lt_left (hp.trans_le hb) (parameter_cost D ι R hy hk').1).not_ge
    (hu.trans hb)

theorem local_shape (hl : 2 < l.val) (hg : (red W l.val).Δ ≠ 0)
    (ι : EmbP l) : Shape D.toLayer ι := by
  obtain ⟨R⟩ := red_exists hg
  let J := ((specialize R ι).comp D.t).ker
  refine ⟨AddSubgroup.toZModSubmodule l.val J,?_,?_,?_⟩
  · rw [← (AddSubgroup.toZModSubmodule l.val).map_bot,ne_eq,EmbeddingLike.apply_eq_iff_eq]
    exact nontrivial_kernel D ι hg R
  · intro s hs x
    change specialize R ι (D.t (D.g (resQ ι s) x - x)) = 0
    rw [map_sub,← D.onTorsion,map_sub,equivariant R ι s,act_inertia hs,sub_self]
  · intro x hx y hy hx' hy'
    exact (mem_localOrbit D ι).mp (same_orbit D ι hl R hx' hy' hx hy)

end SixFields.Kummer
