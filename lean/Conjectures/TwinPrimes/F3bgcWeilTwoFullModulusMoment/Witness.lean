import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Split
import Mathlib.LinearAlgebra.Dual.Lemmas
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Cohomology
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Boundary

namespace FullMoment.Germ
open Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {X : Finset I → Type} {w : ∀ s, X s → PosReal}
    {U P : FredFamily w} {M : Entries w} {z : K} {k d : ℕ}

def KillsTop (M : Entries w) (d : ℕ) (l : space w univ →L[K] K) : Prop :=
  ∀ s : Level I d, ∀ x, l (M univ s.val x) = 0

def Witness (U : FredFamily w) (M : Entries w) (z : K) (d : ℕ) : Prop :=
  ∃ l : space w univ →L[K] K, l ≠ 0 ∧ (∀ x, z * l (U univ x) = l x) ∧ KillsTop M d l

theorem left_reduce (h : Commutes U M) (l : space w univ →L[K] K)
    (hl : l ≠ 0) (hm : KillsTop M d l)
    (hp : ∀ x, l (((1 - z • U univ)^k) x) = 0) : Witness U M z d := by
  induction k generalizing l with
  | zero =>
    exfalso
    apply hl
    ext x
    simpa using hp x
  | succ k ih =>
    by_cases hh : l.comp (1 - z • U univ) = 0
    · refine ⟨l,hl,fun x => ?_,hm⟩
      have he := DFunLike.congr_fun hh x
      change l ((1 - z • U univ) x) = 0 at he
      rw [sub_apply,one_apply_eq_self,smul_apply,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
      exact he.symm
    apply ih _ hh
    · intro t x
      change l ((1 - z • U univ) (M univ t.val x)) = 0
      rw [sub_apply,one_apply_eq_self,smul_apply, ← h univ t.val x,
        map_sub,map_smul,hm t,hm t,smul_zero,sub_zero]
    · intro x
      have he := hp x
      rw [pow_succ',mul_apply_eq_comp] at he
      exact he

lemma top_unique (hn : Fintype.card I = d+1) (s : Level I (d+1)) :
    s = ⟨univ,card_univ.trans hn⟩ :=
  Subtype.ext (eq_univ_of_card s.val (s.property.trans hn.symm))

theorem dual_of_top {A : Finset I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, FiniteDimensional K (A i)] (N : ∀ t s, A s →ₗ[K] A t)
    (hn : Fintype.card I = d+1) (hh : 0 < Coh.hdim (matrixD N) (d+1)) :
    ∃ f : A univ →ₗ[K] K, f ≠ 0 ∧ ∀ s : Level I d, ∀ x, f (N univ s.val x) = 0 := by
  let t : Level I (d+1) := ⟨univ,card_univ.trans hn⟩
  let B := LinearMap.range ((LinearMap.proj t).comp (matrixD N d))
  have hb : B < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have hs : Function.Surjective (matrixD N d) := by
      intro y
      obtain ⟨x,hx⟩ := (LinearMap.range_eq_top.mp h) (y t)
      refine ⟨x,funext fun s => ?_⟩
      rw [show s = t from top_unique hn s]
      exact hx
    have hz := Coh.hdim_at_exact (D := matrixD N) (d := d+1) (fun x _ => hs x)
    omega
  obtain ⟨f,hf,hb'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hb inferInstance
  refine ⟨f,hf,fun s x => ?_⟩
  have hm : N univ s.val x ∈ B := by
    refine ⟨Pi.single s x,?_⟩
    change matrixD N d (Pi.single s x) t = N univ s.val x
    rw [matrixD_apply, sum_eq_single s]
    · rw [Pi.single_eq_same]
    · intro u _ hu
      rw [Pi.single_eq_of_ne hu,map_zero]
    · simp
  have hy : f (N univ s.val x) ∈ (⊥ : Submodule K K) := by
    rw [← hb']
    exact Submodule.mem_map_of_mem hm
  exact hy

theorem top_witness (h : Commutes U M) (g : Splits U P z k)
    [∀ s, FiniteDimensional K (genEigenspace (U s) z k)]
    (hn : Fintype.card I = d+1) (hh : 0 < Coh.hdim (restrictD h z k) (d+1)) :
    Witness U M z d := by
  obtain ⟨f,hf,hkill⟩ := dual_of_top (restrictEntry h z k) hn hh
  let p (s) := (P s).codRestrict (genEigenspace (U s) z k) (g s).lands
  let l := f.toContinuousLinearMap.comp (p univ)
  refine left_reduce (k := k) h l ?_ ?_ ?_
  · intro hz
    apply hf
    ext x
    have he : p univ x.val = x := Subtype.ext ((g univ).fixes _ x.property)
    have hx : f (p univ x.val) = 0 := DFunLike.congr_fun hz x.val
    rwa [he] at hx
  · intro t y
    have he : p univ (M univ t.val y) = restrictEntry h z k univ t.val (p t.val y) :=
      Subtype.ext (((g t.val).intertwine_pow (g univ) _ _ z k rfl rfl
        (M univ t.val) (h univ t.val) y).symm)
    change f (p univ _) = 0
    rw [he,hkill t]
  · intro x
    have he : p univ (((1 - z • U univ)^k) x) = 0 := Subtype.ext ((g univ).kills x)
    change f (p univ _) = 0
    rw [he,map_zero]

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {X : Finset I → Type} {w : ∀ s, X s → PosReal}
    {U P : FredFamily w} {M : Entries w} {z : K} {k d : ℕ}

theorem Witness.top (h : Commutes U M) (g : Splits U P z k)
    [∀ s, FiniteDimensional K (genEigenspace (U s) z k)]
    (hn : Fintype.card I = d+1) (hk : 1 ≤ k) (hw : Witness U M z d) :
    0 < Coh.hdim (restrictD h z k) (d+1) := by
  obtain ⟨l,hl,he,hm⟩ := hw
  have ht : restrictD h z k (d+1) = 0 := hn ▸ Coh.graded_top K _ (restrictD h z k)
  rw [Coh.hdim,Coh.boundaries,ht,LinearMap.ker_zero]
  apply Nat.sub_pos_of_lt
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_top_iff_ne_top.mpr
  intro hh
  apply hl
  ext x
  let t : Level I (d+1) := ⟨univ,card_univ.trans hn⟩
  let a : genEigenspace (U t.val) z k := ⟨P univ x,(g univ).lands x⟩
  have hs := LinearMap.range_eq_top.mp hh
  obtain ⟨y,hy⟩ := hs (Pi.single t a)
  have hp : (∑ s : Level I d, M univ s.val (y s).val) = P univ x := by
    have hy' := congrFun hy t
    rw [Pi.single_eq_same,restrictD,matrixD_apply] at hy'
    have hv := congrArg Subtype.val hy'
    rw [Submodule.coe_sum] at hv
    exact hv
  have hproj : l (P univ x) = l x := (g univ).eigenfunctional hk l.toLinearMap he x
  change l x = 0
  rw [← hproj,← hp,map_sum]
  exact sum_eq_zero fun s _ => hm s _

end
end FullMoment.Germ

namespace FullMoment.Forms
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)} {z : K} {d k : ℕ}

def ClearBelow (T R : Finset I) (b : J → K) (W : J → Index I)
    (e : Order I) (d : ℕ) : Prop :=
  ∀ n < d, daggerCycles T R b W e n ≤ daggerBoundaries T R b W e n

lemma Compatible.exactBelow (hc : Compatible U T R b W e) (hg : Gains U)
    {P : FredFamily (weights I r)} (hs : Splits U P z k)
    (h : ClearBelow T R b W e d) : ∀ n < d, Coh.ExactAt (spectralDiff hc z k) n :=
  fun n hn => spectral_exact hc hg hs n (h n hn)

theorem Compatible.two_witness (hc : Compatible U T R b W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hz : z ≠ 0)
    (hn : Fintype.card I = d+1) (h : ClearBelow T R b W e d)
    (hp : 0 < (-1 : ℤ)^(d+1) * wedgeWeight U z) :
    Witness U (entries r T R b W e) z d := by
  obtain ⟨m,hm⟩ := wedge_splits U hu {z} (by simpa using hz)
  obtain ⟨Q,g,hh⟩ := hm m le_rfl
  obtain ⟨hf,hr⟩ := hh z (mem_singleton_self z)
  have hs := g ⟨z,mem_singleton_self z⟩
  have hex := hc.exactBelow hg hs h
  have he := wedge_top_two (spectral_squared hc z m) hn hex
  refine top_witness hc.commutes hs hn ?_
  rw [hr,he] at hp
  change 0 < Coh.hdim (spectralDiff hc z m) (d+1)
  omega

theorem Compatible.one_sign (hc : Compatible U T R b W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hz : z ≠ 0)
    (hn : Fintype.card I = d+1) (h : ClearBelow T R b W e (d+1)) :
    0 ≤ (-1 : ℤ)^(d+1) * wedgeWeight U z ∧
    (Witness U (entries r T R b W e) z d → 0 < (-1 : ℤ)^(d+1) * wedgeWeight U z) := by
  obtain ⟨m,hm⟩ := wedge_splits U hu {z} (by simpa using hz)
  obtain ⟨Q,g,hh⟩ := hm (m+1) (Nat.le_succ _)
  obtain ⟨hf,hr⟩ := hh z (mem_singleton_self z)
  have hs := g ⟨z,mem_singleton_self z⟩
  have hex := hc.exactBelow hg hs (d := Fintype.card I) (by rwa [hn])
  have he := wedge_top (spectral_squared hc z (m+1)) hex
  rw [hn] at he
  rw [hr,he]
  refine ⟨by positivity,fun hw => ?_⟩
  have hpos := Witness.top hc.commutes hs hn (Nat.succ_pos _) hw
  exact Nat.cast_pos.mpr hpos

end
end FullMoment.Forms

namespace FullMoment.Germ
open Dwork Finset TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius} {d : ℕ} {z : K}

def DirWitness (F : Op 3 I r) (D : I → Op 3 I r) (z : K) : Prop :=
  ∃ l : Dual I r, l ≠ 0 ∧ (∀ x, z * l (F x) = l x) ∧ ∀ i x, l (D i x) = 0

lemma DirWitness.pull {F G : Op 3 I r} {D E : I → Op 3 I r}
    (w : DirWitness G E z) (A : (Op 3 I r)ˣ)
    (h : G * A.val = A.val * F) (hd : ∀ i, E i * A.val = A.val * D i) :
    DirWitness F D z := by
  obtain ⟨l,hl,hf,hk⟩ := w
  refine ⟨l.comp A.val,?_,fun x => ?_,fun i x => ?_⟩
  · intro he
    apply hl
    ext x
    have hh : l ((A.val * (A⁻¹).val) x) = 0 := DFunLike.congr_fun he ((A⁻¹).val x)
    rw [Units.mul_inv,one_apply_eq_self] at hh
    exact hh
  · change z * l ((A.val * F) x) = l (A.val x)
    rw [← h]
    exact hf _
  · change l ((A.val * D i) x) = 0
    rw [← hd]
    exact hk _ _

lemma dir_iff {F G : Op 3 I r} {D E : I → Op 3 I r} (A : (Op 3 I r)ˣ)
    (h : G * A.val = A.val * F) (hd : ∀ i, E i * A.val = A.val * D i) :
    DirWitness G E z ↔ DirWitness F D z := by
  refine ⟨fun w => w.pull A h hd,fun w => w.pull A⁻¹ ?_ ?_⟩
  · apply A.isUnit.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul,mul_one,mul_assoc,h,← mul_assoc, Units.inv_mul,one_mul]
  · intro i
    apply A.isUnit.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul,mul_one,mul_assoc,hd i,← mul_assoc, Units.inv_mul,one_mul]

lemma dirs_iff {U : wedgeOp I r} {T R : Finset I} {a : J → K} {W : J → Index I}
    {e : Forms.Order I} (hn : Fintype.card I = d+1) :
    Witness U (Forms.entries r T R a W e) z d ↔
      DirWitness (U univ) (Forms.mixed r T R a W) z := by
  constructor
  · rintro ⟨l,hl,hf,hk⟩
    refine ⟨l,hl,hf,fun i x => ?_⟩
    let s := (univ : Finset I).erase i
    have hs : s.card = d := by simp [s,card_erase_of_mem,hn]
    have he : Forms.coeff r T R a W e univ s =
        Forms.sign e s i • Forms.mixed r T R a W i := by
      rw [Forms.coeff,sum_eq_single_of_mem i (mem_univ i)]
      · rw [ite_eq_left]
        exact ⟨notMem_erase _ _,(insert_erase (mem_univ i)).symm⟩
      · intro j _ hj
        exact ite_eq_right fun h => h.1 (mem_erase.mpr ⟨hj,mem_univ _⟩)
    have h : l (Forms.coeff r T R a W e univ s x) = 0 := hk ⟨s,hs⟩ x
    rw [he, smul_apply,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · rintro ⟨l,hl,hf,hk⟩
    refine ⟨l,hl,hf,fun s x => ?_⟩
    change l (Forms.coeff r T R a W e univ s.val x) = 0
    rw [Forms.coeff, linearFamilySum_apply,map_sum]
    refine sum_eq_zero fun i _ => ?_
    split
    · rw [smul_apply,map_smul,hk,smul_zero]
    · simp

variable {m : ℕ} {hm : 0 < m} {a : J → FF 3 m 1} {W : J → Index I}
    (R : Realization hm a W r) (T : Finset I) (h : I)
    {b : J → K} (hb : Action.near r (fun j => lift 3 m 1 (a j)) b W)
    {e : Forms.Order I}

theorem six_dirs (hn : Fintype.card I = d+1) :
    Witness (R.conjugated T hb) (Forms.entries r T ∅ b W e) z d ↔
      DirWitness (R.op T univ) (Action.deriv r T (Realization.liftA a) W) z := by
  rw [dirs_iff hn]
  refine dir_iff (R.gauge hb) (R.conjugated_mul T hb univ) (fun i => ?_)
  rw [Forms.mixed,ite_eq_right (notMem_empty i)]
  exact R.gauge_dir T hb i

theorem log_dirs (hn : Fintype.card I = d+1) (hh : h ∉ T) :
    Witness (R.logConjugated T h hb) (Forms.entries r T {h} b W e) z d ↔
      DirWitness (R.logOp T h univ)
        (fun i => Realization.logDir h i (Action.deriv r T (Realization.liftA a) W i)) z := by
  rw [dirs_iff hn]
  exact dir_iff (R.gauge hb) (R.logConjugated_mul T h hb univ) (R.gauge_logDir T h hb hh)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open Filter Topology
open scoped Classical
noncomputable section

variable {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] {d d' : ℕ}

def goodAt (a : J → FF 3 d 1) (W : J → Index I) (b : J → K) (t : ℝ) : Prop :=
  ∀ j, t ^ (3 * total (W j)) < maxDist 3 ∧
    ‖lift 3 d 1 (a j) - b j‖ * t ^ (3 * total (W j)) < 1

lemma goodAt_eventually (a : J → FF 3 d 1) (W : J → Index I) (b : J → K)
    (hb : ∀ j, ‖lift 3 d 1 (a j) - b j‖ < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 1, goodAt a W b t := by
  refine eventually_all.mpr fun j => ?_
  have hc : Continuous fun t : ℝ => t ^ (3 * total (W j)) := by fun_prop
  have hc' : Continuous fun t : ℝ => ‖lift 3 d 1 (a j) - b j‖ * t ^ (3 * total (W j)) :=
    continuous_const.mul hc
  exact (hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using high 3))).and
    (hc'.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hb j)))

def realizedNear (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I) (b : J → K)
    (r : Radius) : Prop :=
  Nonempty (Realization hd a W r) ∧ near r (fun j => lift 3 d 1 (a j)) b W

lemma goodAt.realized {a : J → FF 3 d 1} {W : J → Index I} {b : J → K}
    (hd : 0 < d) {r : Radius} (h : goodAt a W b r.r) : realizedNear hd a W b r := by
  have hg : ∀ j, good 3 r (total (W j)) := fun j => (h j).1
  obtain ⟨e,he,hc⟩ := all_comm (by decide : Odd 3) hd a hg
  exact ⟨⟨⟨e,hg,he,hc⟩⟩,fun j => (h j).2⟩

theorem realization_near_pair (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I) (b : J → K)
    (hb : ∀ j, ‖lift 3 d 1 (a j) - b j‖ < 1)
    (hd' : 0 < d') (a' : J' → FF 3 d' 1) (W' : J' → Index I') (b' : J' → K)
    (hb' : ∀ j, ‖lift 3 d' 1 (a' j) - b' j‖ < 1) :
    ∃ r, realizedNear hd a W b r ∧ realizedNear hd' a' W' b' r := by
  obtain ⟨t,⟨ht,ht'⟩,ht1⟩ := (((goodAt_eventually a W b hb).and
    (goodAt_eventually a' W' b' hb')).and
      (show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin)).exists
  exact ⟨⟨t,ht1⟩, goodAt.realized hd ht, goodAt.realized hd' ht'⟩

def padDiff (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) :=
  P - phaseForm (fun j => lift 3 d 1 (a j)) W

abbrev padCoeff (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) :=
  padA (↥(padDiff a W P).support) a

abbrev padIndex (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) :=
  padW W (extraIndices (padDiff a W P))

abbrev padTarget (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) :=
  extraCoeffs a (padDiff a W P)

theorem padTarget_form (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) :
    phaseForm (padTarget a W P) (padIndex a W P) = P := by
  rw [phaseForm_extra, padDiff, add_comm, sub_add_cancel]

abbrev PaddedReal (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I)
    (P : MvPolynomial I K) (r : Radius) :=
  Realization hd (padCoeff a W P) (padIndex a W P) r

abbrev PaddedNear (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) (r : Radius) :=
  near r (fun j => lift 3 d 1 (padCoeff a W P j)) (padTarget a W P) (padIndex a W P)

abbrev closeForm (a : J → FF 3 d 1) (W : J → Index I) (P : MvPolynomial I K) :=
  closePoly P (phaseForm (fun j => lift 3 d 1 (a j)) W)

theorem padded_pair (hd : 0 < d) (a : J → FF 3 d 1) (W : J → Index I)
    (P : MvPolynomial I K) (hP : closeForm a W P)
    (hd' : 0 < d') (a' : J' → FF 3 d' 1) (W' : J' → Index I')
    (Q : MvPolynomial I' K) (hQ : closeForm a' W' Q) :
    ∃ r, (Nonempty (PaddedReal hd a W P r) ∧ PaddedNear a W P r) ∧
      (Nonempty (PaddedReal hd' a' W' Q r) ∧ PaddedNear a' W' Q r) :=
  realization_near_pair hd (padCoeff a W P) (padIndex a W P) (padTarget a W P)
    (pad_near_coeffs a (padDiff a W P) hP) hd' (padCoeff a' W' Q)
    (padIndex a' W' Q) (padTarget a' W' Q) (pad_near_coeffs a' (padDiff a' W' Q) hQ)

variable {ι : Type} [Fintype ι] (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)
    (P : MvPolynomial (Fin 6) K) (Q : MvPolynomial (Option (ChainBlock k)) K)

abbrev PaddedSixReal (r : Radius) :=
  PaddedReal (by decide : 0 < 1) (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P r

abbrev PaddedSplitReal (hd : 0 < d) (r : Radius) :=
  PaddedReal hd (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q r

theorem padded_six_split (hd : 0 < d) (hP : closePoly P (teichPoly 1 (sixPoly b Δ)))
    (hQ : closeForm (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q) :
    ∃ r, (Nonempty (PaddedSixReal b Δ P r) ∧
          PaddedNear (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P r) ∧
      (Nonempty (PaddedSplitReal b Δ k M c Q hd r) ∧
          PaddedNear (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q r) := by
  rw [← phaseForm_teich] at hP
  exact padded_pair (by decide : 0 < 1) _ _ _ hP hd _ _ _ hQ


end
end FullMoment.Germ
