import Conjectures.LogRank.SzQuarter.Part16

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentAlgebra.Power
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I : Type} [Fintype I] {c : ℝ} {d : ℕ}

private lemma moment_shift (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    2*c * x^k ≤ x^(k+1) + (2*c)^(k+1) := by
  rcases le_total x (2*c) with h|h
  · rw [pow_succ' (2*c)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h k)
      (by positivity)).trans (le_add_of_nonneg_left (by positivity))
  rw [pow_succ' x]
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg hx _)).trans
    (le_add_of_nonneg_right (by positivity))

lemma moment_bound (hc : 0 < c) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hd : Fintype.card I < d)
    (ht : ∑ i, f i ^ (d+d+1) ≤ c * (c^(d+d) + ∑ i, f i ^ (d+d))) (i : I) :
    f i ≤ 4*c := by
  let k := d+d
  have hs : 2*c * ∑ j, f j ^ k ≤ (∑ j, f j ^ (k+1)) + (Fintype.card I:ℝ) * (2*c)^(k+1) := by
    simpa only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset I)) fun j _ => moment_shift hc (hf j) k)
  have hb : 2*c * c^k ≤ (2*c)^(k+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (by linarith) _) (by positivity)
  have hn : (Fintype.card I:ℝ) + 1 ≤ 2^(k+1) := by
    have h : Fintype.card I + 1 ≤ k+1 := by unfold k; omega
    exact_mod_cast h.trans (Nat.lt_two_pow_self (n := k+1)).le
  apply (pow_le_pow_iff_left₀ (hf i) (by positivity : (0:ℝ) ≤ 4*c)
    (Nat.succ_ne_zero k)).mp
  calc
    _ ≤ ∑ j, f j ^ (k+1) := single_le_sum (fun j _ => pow_nonneg (hf j) _) (mem_univ i)
    _ ≤ ((Fintype.card I:ℝ)+1) * (2*c)^(k+1) := by
      change (∑ i, f i^(k+1)) ≤ c * (c^k + ∑ i, f i^k) at ht
      linarith only [ht,hs,hb]
    _ ≤ 2^(k+1) * (2*c)^(k+1) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by rw [← mul_pow,show 2*(2*c) = 4*c by ring]

variable [DecidableEq I]

lemma frame_power (e : Frame I) (f : I → ℝ) (k : ℕ) :
    (e.op f)^k = e.op fun i => f i ^ k := by
  induction k with
  | zero => simp only [pow_zero,e.op_one]
  | succ k ih => simp only [pow_succ,ih,e.op_mul]

def order (I : Type) [Fintype I] : ℕ := Fintype.card I + 1

def divisor (c : ℝ) (B : Mat I) : ℝ := max (c ^ order I) (fnorm (B ^ order I))

def powerTest (c : ℝ) (B : Mat I) : Mat I :=
  (divisor c B)⁻¹ • B ^ order I

lemma divisor_pos (hc : 0 < c) (B : Mat I) : 0 < divisor c B :=
  (pow_pos hc _).trans_le (le_max_left _ _)

lemma powerTest_valid (hc : 0 < c) {B : Mat I} (hb : B.PosSemidef) :
    powerTest c B ∈ coneBall I := by
  have hp := divisor_pos hc B
  refine ⟨(hb.pow _).smul (inv_pos.mpr hp).le,?_⟩
  rw [powerTest,fnorm_scale,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
  exact le_max_right _ _

lemma powerTest_continuous (hc : 0 < c) : Continuous (powerTest c : Mat I → Mat I) := by
  have hp (k : ℕ) : Continuous (fun B : Mat I => B^k) := by
    induction k with
    | zero => simp only [pow_zero]; exact continuous_const
    | succ k ih => simp only [pow_succ]; exact ih.matrix_mul continuous_id
  have hd : Continuous (divisor c : Mat I → ℝ) :=
    continuous_const.max (ScaleAlgebra.fnorm_continuous.comp (hp _))
  exact (hd.inv₀ fun B => (divisor_pos hc B).ne').smul (hp (order I))

theorem powerTest_bound (hc : 0 < c) {B : Mat I} (hb : B.PosSemidef)
    (ht : ip B (powerTest c B * powerTest c B) ≤ c) :
    Dom B ((4*c) • (1 : Mat I)) := by
  let e := frame hb.isHermitian
  let f := hb.isHermitian.eigenvalues
  let d := order I
  have he : B = e.op f := (spectral hb.isHermitian).symm
  have hp := divisor_pos hc B
  have hm : divisor c B ^ 2 ≤ c^(d+d) + ∑ i, f i^(d+d) := by
    have hn : fnorm (B ^ d)^2 = ∑ i, f i ^ (d+d) := by
      rw [fnorm_sq,hs2_tr,symm_of_psd (hb.pow _),← pow_add,he,frame_power,e.op_trace]
    rw [divisor,max_def]
    split
    · exact (show fnorm (B^d)^2 ≤ _ from hn.le.trans
        (le_add_of_nonneg_left (pow_nonneg hc.le _)))
    change (c^d)^2 ≤ _
    rw [sq,← pow_add,← hn]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs : (∑ i, f i ^ (d+d+1)) ≤ c * (c^(d+d) + ∑ i, f i^(d+d)) := by
    rw [powerTest,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,
      ip_smul_right,inv_mul_le_iff₀ (pow_pos hp 2),ip,symm_of_psd hb,← pow_add,
      ← pow_succ',mul_comm (divisor _ _ ^ 2)] at ht
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hm hc.le)
    rw [he,frame_power,e.op_trace] at ht'
    exact ht'
  have h := e.op_dom (moment_bound hc f (spectral_nn hb) (Nat.lt_succ_self _) hs)
  rw [he,← e.op_one,e.op_scale]
  simpa only [mul_one] using h

end LogRank.TangentAlgebra
end

-- LogRank.ScaleAlgebra.Selection
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V I : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {n : ℕ}

structure Qualified (D : Family A W) : Prop where
  adm : Admissible D
  natural : Natural D
  derived : ∃ Z, Derived D Z

variable [DecidableEq W] [DecidableEq V] [Nonempty (A → W)] [Nonempty (B → V)] [Fintype I]

lemma qualified_trial {C : I → Finset A} {X : Tests C W}
    (hi : Fintype.card I ≤ 2^n) (hx : Valid C X) : Qualified (trialFamily n hx) :=
  ⟨trial_valid hi hx,trial_natural _ _,_,trial_derived _ _⟩

abbrev Scenarios (C : I → Finset A) (T : I → Finset B) (W V : Type)
    [Fintype W] [Fintype V] :=
  Domain (fun i => Words W (C i)) (fun i => Words V (T i))

variable {C : I → Finset A} {T : I → Finset B} {F : Matrix (A → W) (B → V) ℝ}

def leftFamily (n : ℕ) (p : Scenarios C T W V) : Family A W :=
  trialFamily n (C := C) (X := p.val.1) p.property.1

def rightFamily (n : ℕ) (p : Scenarios C T W V) : Family B V :=
  trialFamily n (C := T) (X := p.val.2) p.property.2

omit [Fintype B] [DecidableEq V] [Nonempty (B → V)] in
lemma left_ok (hi : Fintype.card I ≤ 2^n) (p : Scenarios C T W V) :
    Qualified (leftFamily n p) := qualified_trial (X := p.val.1) hi p.property.1

omit [Fintype A] [DecidableEq W] [Nonempty (A → W)] in
lemma right_ok (hi : Fintype.card I ≤ 2^n) (p : Scenarios C T W V) :
    Qualified (rightFamily n p) := qualified_trial (X := p.val.2) hi p.property.2

def trialTest (n : ℕ) (F : Matrix (A → W) (B → V) ℝ) (p : Scenarios C T W V) :=
  witness (whole n (leftFamily n p)) (whole n (rightFamily n p)) F

def trialForm (n : ℕ) (F : Matrix (A → W) (B → V) ℝ) (p : Scenarios C T W V)
    (i : I) : Mat (Words W (C i) × Words V (T i)) :=
  form n (leftFamily n p) (rightFamily n p) (trialTest n F p) (C i) (T i)

lemma trialForm_psd (hi : Fintype.card I ≤ 2^n) (F : Matrix (A → W) (B → V) ℝ)
    (p : Scenarios C T W V) (i : I) : (trialForm n F p i).PosSemidef :=
  form_psd n (left_ok hi p).adm (right_ok hi p).adm _ _ _

lemma trialForm_continuous (C : I → Finset A) (T : I → Finset B)
    (hi : Fintype.card I ≤ 2^n) (hne : F ≠ 0) (i : I) :
    Continuous fun p : Scenarios C T W V => trialForm n F p i := by
  have hl (S : Finset A) : Continuous fun p : Scenarios C T W V => leftFamily n p S :=
    continuous_trialFamily (X := fun p : Scenarios C T W V => p.val.1)
      hi continuous_first (fun p => p.property.1) S
  have hr (U : Finset B) : Continuous fun p : Scenarios C T W V => rightFamily n p U :=
    continuous_trialFamily (X := fun p : Scenarios C T W V => p.val.2)
      hi continuous_second (fun p => p.property.2) U
  exact continuous_form n hl hr
    (continuous_witness (continuous_whole n hl) (continuous_whole n hr)
      (fun p => whole_pd n (left_ok hi p).adm) (fun p => whole_pd n (right_ok hi p).adm) hne)
    (C i) (T i)

lemma trialForm_value (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (hi : Fintype.card I ≤ 2^n) (hf : BiSymmetric F) (hne : F ≠ 0)
    (p : Scenarios C T W V) (i : I) :
    probe (trialForm n F p i) (p.val.1 i) (p.val.2 i) ≤ threshold n (C i).card (T i).card := by
  have d := left_ok hi p
  have e := right_ok hi p
  exact covered_test d.adm e.adm
    (witness_symmetry hf (d.natural.whole_invariant n) (e.natural.whole_invariant n))
    (witness_norm (whole_pd n d.adm) (whole_pd n e.adm) hne)
    (p.property.1 i).1 (p.property.2 i).1
    (trial_covers (X := p.val.1) ha p.property.1 i) (trial_covers (X := p.val.2) hb p.property.2 i)

local instance {A W : Type} [Nonempty (A → W)] (S : Finset A) : Nonempty (Words W S) := words_nonempty S

theorem selected (C : I → Finset A) (T : I → Finset B) (ha : Fintype.card A ≤ n)
    (hb : Fintype.card B ≤ n) (hi : Fintype.card I ≤ 2^n) (hf : BiSymmetric F)
    (hne : F ≠ 0) :
    ∃ p : Scenarios C T W V, ∀ (i : I) (X : Mat (Words W (C i))), X.PosSemidef →
      ∀ Y : Mat (Words V (T i)), Y.PosSemidef →
      probe (trialForm n F p i) X Y ≤
        2 * threshold n (C i).card (T i).card * fnorm X * fnorm Y :=
  simultaneous_response (U := fun i => Words W (C i)) (V := fun i => Words V (T i))
    (fun i => threshold n (C i).card (T i).card) (fun _ => threshold_pos _ _ _)
    (trialForm n F) (trialForm_psd hi F) (trialForm_continuous C T hi hne)
    (trialForm_value ha hb hi hf hne)

theorem choose_weights (hn : Fintype.card A + Fintype.card B = n)
    (hf : BiSymmetric F) (hne : F ≠ 0) :
    ∃ (D : Family A W) (E : Family B V), Qualified D ∧ Qualified E ∧
      TestBound n D E (witness (whole n D) (whole n E) F) := by
  have hi : Fintype.card (Finset A × Finset B) ≤ 2^n := by
    rw [Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,← pow_add,hn]
  obtain ⟨p,hp⟩ := selected (Prod.fst : Finset A × Finset B → _) Prod.snd
    (by omega) (by omega) hi hf hne
  refine ⟨leftFamily n p,rightFamily n p,left_ok hi p,right_ok hi p,?_⟩
  intro S T X hx Y hy
  have ht := hp (S,T) X hx Y hy
  rw [trialForm,form_probe] at ht
  exact ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Regroup
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {S L : Finset A} {T M : Finset B} {p : Blocks A} {q : Blocks B}

abbrev halfWords (W : Type) (S L : Finset A) := (Division.remainder S L).words W

abbrev innerSlots (W : Type) (S L : Finset A) :=
  Words W (L ∩ S) × Words W (L ∩ Sᶜ)

abbrev outerSlots (W : Type) (S L : Finset A) :=
  Words W (S \ L) × Words W (Sᶜ \ L)

abbrev partsWord (W : Type) (S L : Finset A) :=
  ((Division.slices L S).words W).prodCongr ((Division.outside L S).words W)

def regroup (W : Type) (S L : Finset A) :
    (A → W) ≃ innerSlots W S L × outerSlots W S L :=
  (cutWords W L).trans (partsWord W S L)

lemma regroup_halves (S L : Finset A) (x : A → W) :
    Equiv.prodProdProdComm _ _ _ _ (regroup W S L x) =
      (halfWords W S L (portionOf S x),halfWords W Sᶜ L (portionOf Sᶜ x)) := rfl

def testTensor (S : Finset A) (T : Finset B) (w : Matrix (Words W S) (Words V T) ℝ)
    (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :=
  via (cutWords W S) (cutWords V T) (w ⊗ₖ v)

def separate (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (G : Matrix (A → W) (B → V) ℝ) :=
  via (regroup W S L).symm (regroup V T M).symm G

def separateHalf (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (w : Matrix (Words W S) (Words V T) ℝ) :=
  via (halfWords W S L).symm (halfWords V T M).symm w

lemma separate_tensor (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    separate S T L M (testTensor S T w v) =
      interleave (separateHalf S T L M w) (separateHalf Sᶜ Tᶜ L M v) := by
  apply via_injective (regroup W S L) (regroup V T M)
  rw [separate,via_cancel']
  ext x y
  rw [via_apply,interleave,Matrix.submatrix_apply,regroup_halves,regroup_halves,kron_entry,
    separateHalf,separateHalf,via_apply,via_apply]
  simp only [Equiv.symm_apply_apply]
  rfl

lemma separate_cut (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (G : Matrix (A → W) (B → V) ℝ) :
    separate S T L M G =
    via (partsWord W S L).symm (partsWord V T M).symm (cutAt L M G) := rfl

def freePair (n : ℕ) (D : Family A W) (S L : Finset A) : Mat (outerSlots W S L) :=
  assemble n D (S \ L) ⊗ₖ assemble n D (Sᶜ \ L)

lemma pull_freePair (n : ℕ) (D : Family A W) (S L : Finset A) (X : Mat (innerSlots W S L)) :
    pull (partsWord W S L) (X ⊗ₖ freePair n D S L) =
      pull ((Division.slices L S).words W) X ⊗ₖ outsideSum n D S L := rfl

lemma pull_sideTerm (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :
    pull (regroup W S (covered p)).symm (sideTerm n D S p) =
      coeff n p ^ 2 • (acrossBlocks D S p ⊗ₖ freePair n D S (covered p)) := by
  apply pull_injective (regroup W S (covered p))
  rw [pull_cancel',pull_smul]
  unfold regroup
  rw [← pull_comp,pull_freePair,acrossBlocks,pull_cancel',sideTerm,weightedBlock,
    smul_kronecker,pull_smul]

lemma pull_slice [Fintype W] (n : ℕ) {D : Family A W} (d : Admissible D)
    (hp : p ∈ crossings S) :
    Dom (coeff n (sliced S p)^2 • (onSlice D S p ⊗ₖ assemble n D (S \ covered p)))
      (pull (halfWords W S (covered p)).symm (assemble n D S)) := by
  apply pull_dom (halfWords W S (covered p))
  rw [pull_cancel',← smul_kronecker]
  exact retain n d (Division.remainder _ _) (packing_sliced hp) (covered_sliced _ _)

end LogRank.ScaleAlgebra
end

-- LogRank.TangentAlgebra.Weights
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A W V : Type} {p : Blocks A} {E S : Finset A}

def SymmetricRows (F : Matrix (A → W) V ℝ) : Prop :=
  ∀ x v (σ : Equiv.Perm A), F (x ∘ σ) v = F x v

variable [Fintype A] [DecidableEq A] [Fintype W] [Fintype V]

omit [Fintype V] in
lemma SymmetricRows.action {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    {R : Mat (A → W)} (hr : Invariant R) : SymmetricRows (R * F) := by
  intro x v σ
  simp only [Matrix.mul_apply]
  refine Fintype.sum_equiv (permWord W σ).symm _ _ fun y => ?_
  obtain ⟨z,rfl⟩ := (permWord W σ).surjective y
  rw [Equiv.symm_apply_apply,permWord_apply,h]
  have he := congrArg (fun T => T x z) (hr σ)
  change R (x ∘ σ) (z ∘ σ) = R x z at he
  rw [he]

omit [Fintype W] [Fintype V] [DecidableEq A] [Fintype A] in
lemma SymmetricRows.scale {F : Matrix (A → W) V ℝ} (h : SymmetricRows F) (a : ℝ) :
    SymmetricRows (a • F) := by
  intro x v σ
  rw [Matrix.smul_apply,h,Matrix.smul_apply]

lemma SymmetricRows.witness [DecidableEq W] [DecidableEq V]
    {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    {R : Mat (A → W)} (hr : Invariant R) :
    SymmetricRows (ScaleAlgebra.witness R 1 F) := by
  rw [ScaleAlgebra.witness,act,inv_one,transpose_one,Matrix.mul_one]
  exact (h.action hr.inv).scale _

structure Profile (D : Family A W) : Prop where
  adm : Admissible D
  tr : ∀ S, (D S).trace ≤ 1
  origin : ∃ ρ, D = marginals ρ

variable {D : Family A W}

lemma profile_marginals [Nonempty (A → W)] {ρ : Mat (A → W)} (hp : ρ.PosDef)
    (ht : ρ.trace ≤ 1) : Profile (marginals ρ) := by
  refine ⟨⟨fun S => marginal_pd S hp,fun S => ?_⟩,
    fun S => (marginal_trace S ρ).trans_le ht,ρ,rfl⟩
  have h := (frob_bound (marginal S ρ)).1
  rw [psd_eq (marginal_pd S hp).posSemidef,marginal_trace] at h
  exact (fnorm_iff zero_le_one).mpr (h.trans (pow_le_pow_left₀ hp.posSemidef.trace_nonneg ht _))

lemma Profile.block_trace (d : Profile D) (hp : Packing p) (he : covered p = E) :
    (blockTensor D E p).trace ≤ 1 := by
  induction p using Finset.induction_on generalizing E with
  | empty =>
    rw [← he,covered_empty,blockTensor_empty,trace_one]
    simp [Words]
  | @insert C p hc ih =>
    obtain ⟨hn,hp,hd⟩ := (Packing.insert_iff hc).mp hp
    have hu : Division E C (covered p) := ⟨hd,(covered_insert _ _).symm.trans he⟩
    rw [blockTensor_insert D hu hn,hu.trace_combine]
    exact (mul_le_of_le_one_right (d.adm.pd C).posSemidef.trace_nonneg (ih hp rfl)).trans
      (d.tr C)

lemma Profile.whole_trace (d : Profile D) (n : ℕ) :
    (whole n D).trace ≤ budget (Fintype.card A) := by
  rw [whole,trace_pull,assemble,trace_sum,← card_univ]
  refine le_trans ?_ (mass_bound n univ)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,he⟩ := mem_parts.mp hp
  rw [weightedBlock,trace_smul,smul_eq_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (d.block_trace hp he)

def limit (n s : ℕ) := (portion n * blockWeight n s ^ 2)⁻¹

lemma limit_pos (n s : ℕ) : 0 < limit n s :=
  inv_pos.mpr (mul_pos (portion_pos n) (pow_pos (blockWeight_pos _ _) _))

def effect (n : ℕ) (D : Family A W) (Z : Mat (A → W)) (S : Finset A) :=
  response (pull (cutWords W S).symm Z) (assemble n D Sᶜ)

lemma effect_psd {Z : Mat (A → W)} (d : Admissible D) (hz : Z.PosSemidef)
    (n : ℕ) (S : Finset A) : (effect n D Z S).PosSemidef :=
  response_psd (pull_psd _ hz) (assemble_pd n d _).posSemidef

def Controlled [DecidableEq W] (n : ℕ) (D : Family A W) (Z : Mat (A → W)) : Prop :=
  ∀ S : Finset A, Dom (effect n D Z S) ((4 * limit n S.card) • 1)

lemma effect_pair (n : ℕ) (D : Family A W) (Z : Mat (A → W)) (S : Finset A)
    (X : Mat (Words W S)) :
    ip (effect n D Z S) X =
      ip (pull (cutWords W S).symm Z) (X ⊗ₖ assemble n D Sᶜ) := by
  rw [ip_comm,effect,← probe_response,probe]

lemma effect_left {F : Matrix (A → W) V ℝ} (h : SymmetricRows F)
    (n : ℕ) (D : Family A W) (S : Finset A) :
    symm W S * effect n D (F * Fᵀ) S = effect n D (F * Fᵀ) S := by
  ext x y
  apply congrFun (symm_fixed (v := (effect n D (F * Fᵀ) S).col y) ?_) x
  intro u σ
  unfold SymmetricRows at h
  simp only [effect,Matrix.col_apply,response,of_apply,pull_apply,Matrix.mul_apply,
    transpose_apply,cut_permute,h]

lemma projected_powerTest {F : Matrix (A → W) V ℝ} (h : SymmetricRows F) [DecidableEq W]
    (n : ℕ) (d : Admissible D) (S : Finset A) :
    let B := effect n D (F * Fᵀ) S
    projectTest (powerTest (limit n S.card) B) = powerTest (limit n S.card) B := by
  intro B
  let X := powerTest (limit n S.card) B
  have hx : X.PosSemidef :=
    (powerTest_valid (limit_pos _ _) (effect_psd d (cogram_psd _) _ _)).1
  have hl : symm W S * X = X := by
    unfold X powerTest order
    rw [Matrix.mul_smul,pow_succ',← Matrix.mul_assoc]
    have hh : symm W S * B = B := effect_left h n D S
    rw [hh]
  have hr : X * (symm W S)ᵀ = X := by
    apply Matrix.transpose_injective
    rw [transpose_mul,transpose_transpose,symm_of_psd hx,hl]
  change symm W S * X * (symm W S)ᵀ = X
  rw [hl,hr]

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Select
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open scoped Matrix.Norms.Frobenius
variable {A W V : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype V]
  {Z : Mat (A → W)} {D : Family A W} {n : ℕ}

lemma ip_dom {I : Type} [Fintype I] {X Y Z : Mat I} (hz : Z.PosSemidef)
    (h : Dom X Y) : ip Z X ≤ ip Z Y := by
  rw [ip,ip,symm_of_psd hz,trace_mul_comm,trace_mul_comm Z]
  exact h.pair hz

lemma ip_pull {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (X Y : Mat J) :
    ip (pull e X) (pull e Y) = ip X Y := ip_via e e X Y

lemma cut_limit {S : Finset A} {X : Mat (Words W S)}
    (d : Admissible D) (hz : Z.PosSemidef)
    (he : ip Z (whole n D) = 1) (hx : X.PosSemidef)
    (h : Dom (portion n • X) (D S)) :
    ip (effect n D Z S) X ≤ limit n S.card := by
  have h₁ := kron_dom (hx.smul (portion_pos n).le) (assemble_pd n d Sᶜ).posSemidef
    (d.pd _).posSemidef (assemble_pd n d _).posSemidef h (Dom.refl _)
  have h₂ : Dom ((portion n * blockWeight n S.card^2) •
      (X ⊗ₖ assemble n D Sᶜ)) (pull (cutWords W S).symm (whole n D)) := by
    apply pull_dom (cutWords W S)
    rw [pull_cancel',whole,← all_cut,← pull_comp]
    apply dom_pull
    refine Dom.trans ?_ (retain_one n d S)
    apply dom_pull
    rw [smul_kronecker,mul_comm,← smul_smul,← smul_kronecker]
    exact h₁.scale (sq_nonneg _)
  have hu := ip_dom (pull_psd (cutWords W S).symm hz) h₂
  rw [ip_pull,he,ip_smul_right] at hu
  rw [limit,← one_div,le_div_iff₀ (mul_pos (portion_pos n) (pow_pos (blockWeight_pos _ _) _)),
    effect_pair,mul_comm]
  exact hu

abbrev Candidates (A W : Type) [DecidableEq A] [Fintype W] := ↥(testSpace fun S : Finset A => Words W S)

variable [DecidableEq W] [Nonempty (A → W)]

def weights (n : ℕ) (X : Candidates A W) : Family A W :=
  marginals (trial n id X.val)

lemma weights_profile (ha : Fintype.card A ≤ n) (X : Candidates A W) :
    Profile (weights n X) := by
  have hi : Fintype.card (Finset A) ≤ 2^n := by
    rw [Fintype.card_finset]
    exact Nat.pow_le_pow_right (by norm_num) ha
  exact profile_marginals (trial_pd (C := id) (X := X.val) n X.property)
    (trial_trace (C := id) (X := X.val) hi X.property)

lemma weights_covered (ha : Fintype.card A ≤ n) (X : Candidates A W) (S : Finset A) :
    Dom (portion n • (projectTest (X.val S) * projectTest (X.val S))) (weights n X S) := by
  refine ((seed_dominates ha (X.property S).1).scale (portion_pos n).le).trans ?_
  rw [← marginal_scale]
  exact marginal_dom _ (trial_dom (C := id) (X := X.val) n X.property S)

omit [Nonempty (A → W)] in
lemma weights_continuous (n : ℕ) (S : Finset A) :
    Continuous fun X : Candidates A W => weights n X S := by
  apply continuous_marginal
  exact continuous_trial (C := id) (X := fun X : Candidates A W => X.val) n fun i =>
    (continuous_apply i).comp continuous_subtype_val

variable [DecidableEq V] {F : Matrix (A → W) V ℝ}

def normalized (n : ℕ) (F : Matrix (A → W) V ℝ) (X : Candidates A W) :=
  witness (whole n (weights n X)) 1 F

def tested (n : ℕ) (F : Matrix (A → W) V ℝ) (X : Candidates A W) (S : Finset A) :=
  effect n (weights n X) (normalized n F X * (normalized n F X)ᵀ) S

lemma tested_psd (ha : Fintype.card A ≤ n) (F : Matrix (A → W) V ℝ)
    (X : Candidates A W) (S : Finset A) : (tested n F X S).PosSemidef :=
  effect_psd (weights_profile ha X).adm (cogram_psd _) _ _

lemma tested_continuous (ha : Fintype.card A ≤ n) (hf : F ≠ 0) (S : Finset A) :
    Continuous fun X : Candidates A W => tested n F X S := by
  have hn : Continuous (normalized n F : Candidates A W → _) :=
    continuous_witness (continuous_whole n (weights_continuous n))
      (continuous_const (y := (1 : Mat V)))
      (fun X => whole_pd n (weights_profile ha X).adm) (fun _ => PosDef.one) hf
  exact continuous_response (continuous_pull _ (hn.matrix_mul hn.matrix_transpose))
    (continuous_assemble n (weights_continuous n) Sᶜ)

lemma test_value (ha : Fintype.card A ≤ n) (hf : F ≠ 0) (X : Candidates A W) (S : Finset A) :
    ip (tested n F X S) (projectTest (X.val S) * projectTest (X.val S)) ≤ limit n S.card := by
  have hd := (weights_profile ha X).adm
  refine cut_limit hd (cogram_psd _) ?_ ?_ (weights_covered ha X S)
  · rw [ip_cogram]
    have he := witness_norm (whole_pd n hd) PosDef.one hf
    rwa [energy,act,transpose_one,Matrix.mul_one] at he
  have hu := projectTest_psd (X.property S).1
  simpa only [symm_of_psd hu] using gram_psd (projectTest (X.val S))

theorem select (ha : Fintype.card A ≤ n) (hs : SymmetricRows F) (hf : F ≠ 0) :
    ∃ X : Candidates A W, Controlled n (weights n X)
      (normalized n F X * (normalized n F X)ᵀ) := by
  let u : Candidates A W → Candidates A W := fun X =>
    ⟨fun S => powerTest (limit n S.card) (tested n F X S),
      fun S => powerTest_valid (limit_pos _ _) (tested_psd ha F X S)⟩
  have hu : Continuous u := by
    apply Continuous.subtype_mk
    exact continuous_pi fun S =>
      (powerTest_continuous (limit_pos _ _)).comp (tested_continuous ha hf S)
  obtain ⟨X,hX⟩ := Brouwer.fixed_point (testSpace_compact _) (testSpace_convex _)
    (testSpace_nonempty _) u hu
  refine ⟨X,fun S => powerTest_bound (limit_pos _ _) (tested_psd ha F X S) ?_⟩
  have hh : X.val S = powerTest (limit n S.card) (tested n F X S) :=
    congrArg (fun X : Candidates A W => X.val S) hX.symm
  have hn : SymmetricRows (normalized n F X) :=
    hs.witness ((trial_invariant _ _ _).marginals.whole_invariant _)
  have hp : projectTest (powerTest (limit n S.card) (tested n F X S)) =
      powerTest (limit n S.card) (tested n F X S) :=
    projected_powerTest hn n (weights_profile ha X).adm S
  have ht := test_value ha hf X S
  rwa [hh,hp] at ht

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Certificate
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {A W V I J : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype V]
  [Fintype I] [Fintype J] {M : ℝ} {n a : ℕ}

lemma factorial_base (a : ℕ) (M : ℝ) : (a.factorial:ℝ) ≤ base a M := by
  unfold base
  exact_mod_cast (show a.factorial ≤ 2 ^ TangentAlgebra.scale a M from calc
    _ ≤ a^a := Nat.factorial_le_pow a
    _ ≤ (2^a)^a := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := a)).le a
    _ = 2^(a*a) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
      (le_trans (by nlinarith : a*a ≤ (a+1)^2) (scale_lower _ _)))

lemma budget_base (a : ℕ) (M : ℝ) : budget a ≤ base a M ^ 3 := by
  have hh := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ a)).trans
    (base_pow a M)
  rw [budget,pow_succ' _ 2]
  exact mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_base _ _) _)
    (sq_nonneg _) (by unfold base; positivity)

def size (a : ℕ) (M : ℝ) : ℝ := base a M ^ (a+1)

lemma size_base (a : ℕ) (M : ℝ) : base a M ≤ size a M :=
  le_self_pow₀ (base_one _ _) (Nat.succ_ne_zero _)

lemma size_one (a : ℕ) (M : ℝ) : 1 ≤ size a M := (base_one _ _).trans (size_base _ _)

lemma size_positive (a : ℕ) (M : ℝ) : 0 < size a M :=
  zero_lt_one.trans_le (size_one _ _)

lemma base_large (ha : 1 ≤ a) (M : ℝ) : 16 ≤ base a M := by
  rw [base,show (16:ℝ) = 2^4 by norm_num]
  exact pow_le_pow_right₀ (by norm_num)
    ((show 4 ≤ (a+1)^2 by nlinarith).trans (scale_lower _ _))

lemma size_large (ha : 1 ≤ a) (M : ℝ) : 16 ≤ size a M :=
  (base_large ha M).trans (size_base _ _)

lemma penalty_eq (a : ℕ) (M : ℝ) :
    penalty (TangentAlgebra.scale a M) = (base a M ^ 14)⁻¹ := by
  rw [penalty,base,← pow_mul,mul_comm]

lemma portion_inv (n : ℕ) : (portion n)⁻¹ = 1 + ((2:ℝ)^n)^2 := by
  rw [portion,inv_inv,← pow_mul,mul_comm]

lemma limit_bound (a : ℕ) (M : ℝ) :
    4 * limit (TangentAlgebra.scale a M) a ≤ (size a M ^ 20)^2 := by
  have hb := base_two a M
  have hx := base_one a M
  have hn : 0 < base a M := by linarith
  have hf : 1 ≤ (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
  have ht : ((a.factorial:ℝ)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hf)
  rw [limit,mul_inv,portion_inv,blockWeight,mul_pow,mul_inv,penalty_eq,inv_pow,
    inv_pow,inv_inv,← base]
  calc
    _ ≤ base a M ^ 2 * ((base a M ^ 3) *
        (1 * ((base a M ^ 14)^(a-1))^2)) := by
      refine mul_le_mul (by nlinarith) (mul_le_mul ?_ (mul_le_mul_of_nonneg_right ht
        (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)
      have hx' := one_le_pow₀ (n := 2) hx
      nlinarith only [hx',mul_le_mul_of_nonneg_right hb (sq_nonneg (base a M))]
    _ ≤ _ := by
      rw [one_mul,size]
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ hx (by omega)

lemma energy_nuclear [DecidableEq I] {R : Mat I} (hr : R.PosSemidef)
    {G : Matrix I J ℝ} (hn : ip (G*Gᵀ) R = 1) (z : ℝ) :
    nuclear (z • (R*G))^2 ≤ z^2 * R.trace := by
  have hg : hs2 (root hr * G) = 1 := by
    rw [hs2_tr,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (root hr)ᵀ,root_gram]
    rw [ip_cogram,ip] at hn
    exact hn
  rw [ScaleNuclear.scale,mul_pow,sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h := schatten_sq (root hr) (root hr * G)ᵀ
  rwa [transpose_transpose,hs2_transpose,hg,mul_one,hs2_tr,root_gram,← Matrix.mul_assoc,
    root_mul] at h

variable [DecidableEq W] {D : Family A W} {G F : Matrix (A → W) V ℝ}

structure Certificate (n : ℕ) (D : Family A W) (G : Matrix (A → W) V ℝ) : Prop where
  profile : Profile D
  sym : SymmetricRows G
  normal : ip (G*Gᵀ) (whole n D) = 1
  control : Controlled n D (G*Gᵀ)

lemma Controlled.full {Z : Mat (A → W)} (hz : Z.PosSemidef) (h : Controlled n D Z) :
    Dom Z ((4 * limit n (Fintype.card A)) • 1) := by
  intro v
  have ht := ip_dom (pull_psd (allWords A W).symm (posSemidef_projector v)) (h univ)
  rw [ip_comm,effect_pair,← ip_pull (cutWords W univ),pull_cancel',all_extension] at ht
  rw [card_univ,← ip_pull (allWords A W),pull_cancel',pull_smul,pull_one,ip,
    symm_of_psd hz,← quad_trace,ip_comm,ip,
    symm_of_psd (PosSemidef.one.smul (show 0 ≤ 4 * limit n (Fintype.card A) from
      mul_nonneg (by norm_num) (limit_pos _ _).le)),← quad_trace] at ht
  exact ht

lemma Certificate.operator (h : Certificate (TangentAlgebra.scale a M) D G)
    (ha : Fintype.card A = a) : Op G (size a M ^ 20) := by
  have he := h.control.full (cogram_psd G)
  rw [ha] at he
  suffices ht : Op Gᵀ (size a M ^ 20) by simpa only [transpose_transpose] using ht.transpose
  have hb := pow_nonneg (size_positive a M).le 20
  refine ⟨hb, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg hb (vnorm_nn _)),← quad_gram,transpose_transpose,mul_pow,vnorm_sq]
  apply (he v).trans
  rw [quad,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (limit_bound _ _) (dot_nn _)

theorem certificate [DecidableEq V] [Nonempty (A → W)] (ha : Fintype.card A ≤ n)
    (hs : SymmetricRows F) (hf : F ≠ 0) :
    ∃ (D : Family A W) (G : Matrix (A → W) V ℝ) (z : ℝ),
      Certificate n D G ∧ 0 < z ∧ F = z • (whole n D * G) ∧
      nuclear F ^ 2 ≤ z^2 * budget (Fintype.card A) := by
  obtain ⟨X,hX⟩ := select ha hs hf
  let D := weights n X
  let G := normalized n F X
  let z := ScaleAlgebra.scale (whole n D) 1 F
  have hd : Profile D := weights_profile ha X
  have hp := whole_pd n hd.adm
  have hn : ip (G*Gᵀ) (whole n D) = 1 := by
    rw [ip_cogram]
    have he := witness_norm hp PosDef.one hf
    rwa [energy,act,transpose_one,Matrix.mul_one] at he
  have he : F = z • (whole n D * G) := by
    have he := witness_recover hp PosDef.one hf
    rwa [act,transpose_one,Matrix.mul_one] at he
  refine ⟨D,G,z,⟨hd,hs.witness ((trial_invariant _ _ _).marginals.whole_invariant _),
    hn,hX⟩,scale_pos hp PosDef.one hf,he,?_⟩
  rw [he]
  exact (energy_nuclear hp.posSemidef hn z).trans
    (mul_le_mul_of_nonneg_left (hd.whole_trace n) (sq_nonneg _))

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Cross
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I J K L U V W T H N : Type}

lemma interleave_entry (D : Mat (I × J)) (E : Mat (K × L))
    (i i' : I) (j j' : J) (k k' : K) (l l' : L) :
    interleave D E ((i,k),(j,l)) ((i',k'),(j',l')) =
      D (i,j) (i',j') * E (k,l) (k',l') := rfl

lemma interleave_pull (D : Mat (I × J)) (E : Mat (K × L))
    (u : U ≃ I) (v : V ≃ J) (w : W ≃ K) (t : T ≃ L) :
    pull ((u.prodCongr w).prodCongr (v.prodCongr t)) (interleave D E) =
      interleave (pull (u.prodCongr v) D) (pull (w.prodCongr t) E) := rfl

lemma interleave_pair (D : Mat (I × J)) (E : Mat (K × L)) (A : Mat U) (B : Mat V)
    (C : Mat W) (F : Mat T) :
    pull ((Equiv.prodProdProdComm I K U W).prodCongr (Equiv.prodProdProdComm J L V T))
      (interleave (interleave D (A ⊗ₖ B)) (interleave E (C ⊗ₖ F))) =
    interleave (interleave D E) ((A ⊗ₖ C) ⊗ₖ (B ⊗ₖ F)) := by
  ext ⟨⟨⟨i,k⟩,⟨u,w⟩⟩,⟨⟨j,l⟩,⟨v,t⟩⟩⟩ ⟨⟨⟨i',k'⟩,⟨u',w'⟩⟩,⟨⟨j',l'⟩,⟨v',t'⟩⟩⟩
  simp only [pull_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.prodProdProdComm_apply,interleave_entry,
    kron_entry]
  ring

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype U] [Fintype V] [Fintype W] [Fintype T]

lemma interleave_psd {D : Mat (I × J)} {E : Mat (K × L)}
    (hd : D.PosSemidef) (he : E.PosSemidef) : (interleave D E).PosSemidef :=
  pull_psd (Equiv.prodProdProdComm I K J L) (kron_psd hd he)

lemma probe_pull (e : K ≃ I) (f : L ≃ J) (R : Mat (I × J)) (X : Mat I) (Y : Mat J) :
    probe (pull (e.prodCongr f) R) (pull e X) (pull f Y) = probe R X Y := by
  rw [probe,← pull_prod,ip_pull,probe]

lemma probe_interleave (D : Mat (I × J)) (E : Mat (K × L)) (X : Mat (I × K))
    (Y : Mat (J × L)) :
    probe (interleave D E) X Y = probe (interleave X Y) D E := by
  rw [probe,← ip_pull (Equiv.prodProdProdComm I J K L),ip_comm]
  change ip (interleave X Y) (pull _ (pull (Equiv.prodProdProdComm I K J L) (D ⊗ₖ E))) = _
  rw [pull_comp]
  rfl

omit [Fintype I] [Fintype J] in
lemma response_interleave (X : Mat (I × U)) (Y : Mat (J × V)) (A : Mat U) (B : Mat V) :
    response (interleave X Y) (A ⊗ₖ B) = response X A ⊗ₖ response Y B := by
  ext ⟨i,j⟩ ⟨i',j'⟩
  simp only [response,of_apply,Fintype.sum_prod_type,interleave_entry,kron_entry,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u' _ => sum_congr rfl fun v _ =>
    sum_congr rfl fun v' _ => ?_
  ring

lemma probe_contract (D : Mat (I × J)) (X : Mat (I × U)) (Y : Mat (J × V))
    (A : Mat U) (B : Mat V) :
    probe (interleave D (A ⊗ₖ B)) X Y = probe D (response X A) (response Y B) := by
  rw [probe_interleave,probe_response,response_interleave,probe]

lemma probe_contracted (X : Mat ((I × U) × (J × V))) (A : Mat U) (B : Mat V)
    (D : Mat I) (E : Mat J) :
    ip (response (pull (Equiv.prodProdProdComm I J U V) X) (A ⊗ₖ B)) (D ⊗ₖ E) =
      ip X ((D ⊗ₖ A) ⊗ₖ (E ⊗ₖ B)) := by
  rw [ip_comm,← probe_response,probe,← ip_pull (Equiv.prodProdProdComm I J U V) X,
    ← interleave_kron D E A B]
  rfl

theorem probe_crossed [DecidableEq I] [DecidableEq K]
    {D : Mat (I × J)} {E : Mat (K × L)} {A : Mat U} {B : Mat V} {C : Mat W} {F : Mat T}
    {X : Mat ((I × U) × (K × W))} {Y : Mat ((J × V) × (L × T))} {b : ℝ}
    (hd : D.PosSemidef) (he : E.PosSemidef)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hc : C.PosSemidef) (hf : F.PosSemidef)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (hu : 0 ≤ b)
    (ht : Dom (response (pull (Equiv.prodProdProdComm I K U W) X) (A ⊗ₖ C)) (b • 1)) :
    probe (interleave (interleave D (A ⊗ₖ B)) (interleave E (C ⊗ₖ F))) X Y ≤
      b * ip Y ((ptr D ⊗ₖ B) ⊗ₖ (ptr E ⊗ₖ F)) := by
  rw [← probe_pull (Equiv.prodProdProdComm I K U W) (Equiv.prodProdProdComm J L V T),
    interleave_pair,probe_contract]
  have hz := response_psd (pull_psd (Equiv.prodProdProdComm J L V T) hy) (kron_psd hb hf)
  refine (probe_mono (interleave_psd hd he)
    (response_psd (pull_psd _ hx) (kron_psd ha hc)) hz
    (PosSemidef.one.smul hu) hz ht (Dom.refl _)).trans_eq ?_
  rw [probe,smul_kronecker,ip_smul_right,← probe,probe_one_left,interleave_ptr,
    probe_contracted]

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Reindex
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I J K L U V W T : Type}

lemma probe_reindex [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype U] [Fintype V] [Fintype W] [Fintype T]
    (u : U ≃ I) (v : V ≃ J) (w : W ≃ K) (t : T ≃ L)
    (D : Mat (I × J)) (E : Mat (K × L)) (X : Mat (I × K)) (Y : Mat (J × L)) :
    probe (interleave D E) X Y =
      probe (interleave (pull (u.prodCongr v) D) (pull (w.prodCongr t) E))
        (pull (u.prodCongr w) X) (pull (v.prodCongr t) Y) := by
  rw [← interleave_pull,probe_pull]

lemma probe_scale (D : Mat (I × J)) (E : Mat (K × L)) (a b : ℝ) :
    interleave (a • D) (b • E) = (a*b) • interleave D E := by
  ext ⟨⟨i,k⟩,⟨j,l⟩⟩ ⟨⟨i',k'⟩,⟨j',l'⟩⟩
  simp only [interleave_entry,Matrix.smul_apply,smul_eq_mul]
  ring

variable {A : Type} [Fintype A] [DecidableEq A]

abbrev cutOp (S : Finset A) (D : Mat (A → W)) := pull (cutWords W S).symm D

lemma cutOp_apply (S : Finset A) (D : Mat (A → W)) (x y : A → W) :
    cutOp S D (cutWords W S x) (cutWords W S y) = D x y := by
  simp only [cutOp,pull_apply,Equiv.symm_apply_apply]

def acrossCut (W : Type) (S : Finset A) :
    ((A → W) × (A → W)) ≃ ((Words W S × Words W Sᶜ) × (Words W Sᶜ × Words W S)) :=
  ((cutWords W S).prodCongr ((cutWords W S).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodProdProdComm _ _ _ _)

def swapped (S : Finset A) (Z : Mat (A → W)) :=
  pull (shuffle W (exchange S)) (Z ⊗ₖ Z)

lemma swapped_pair [Fintype W] (S : Finset A) (D E Z : Mat (A → W)) :
    ip (D ⊗ₖ E) (swapped S Z) =
      probe (interleave (cutOp S D) (turn (cutOp S E))) (cutOp S Z) (turn (cutOp S Z)) := by
  rw [probe,ip_sum,ip_sum]
  refine Fintype.sum_equiv (acrossCut W S) _ _ fun ⟨x,y⟩ => ?_
  refine Fintype.sum_equiv (acrossCut W S) _ _ fun ⟨x',y'⟩ => ?_
  rw [swapped,pull_apply,kron_entry,kron_entry]
  conv_lhs =>
    simp only [← cutOp_apply S D,← cutOp_apply S E,← cutOp_apply S Z,
      exchange_cut_left,exchange_cut_right]
  rfl

abbrev halves (W : Type) (S P : Finset A) :=
  ((halfWords W S P).prodCongr (halfWords W Sᶜ P)).symm

lemma halves_pull (S : Finset A) (P : Finset A) (X : Mat (A → W)) :
    pull (halves W S P) (cutOp S X) =
      pull (Equiv.prodProdProdComm _ _ _ _) (pull (regroup W S P).symm X) := by
  apply pull_injective (halves W S P).symm
  rw [pull_cancel]
  apply pull_injective (cutWords W S)
  rw [cutOp,pull_cancel',pull_comp,pull_comp]
  change X = pull (regroup W S P) (pull (regroup W S P).symm X)
  rw [pull_cancel']

lemma side_halves (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :
    pull (halves W S (covered p)) (cutOp S (sideTerm n D S p)) =
      coeff n p ^ 2 • interleave (acrossBlocks D S p)
        (assemble n D (S \ covered p) ⊗ₖ assemble n D (Sᶜ \ covered p)) := by
  rw [halves_pull,pull_sideTerm,pull_smul]
  rfl

lemma other_halves (n : ℕ) (D : Family A W) (S : Finset A) (q : Blocks A) :
    pull ((halfWords W Sᶜ (covered q)).symm.prodCongr (halfWords W S (covered q)).symm)
      (turn (cutOp S (sideTerm n D S q))) =
      coeff n q ^ 2 • interleave (turn (acrossBlocks D S q))
        (assemble n D (Sᶜ \ covered q) ⊗ₖ assemble n D (S \ covered q)) := by
  change turn (pull (halves W S (covered q)) (cutOp S (sideTerm n D S q))) = _
  rw [side_halves]
  change coeff n q ^ 2 • turn (interleave (acrossBlocks D S q)
    (assemble n D (S \ covered q) ⊗ₖ assemble n D (Sᶜ \ covered q))) = _
  rw [interleave_turn,turn_kron]

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Mixed
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma response_pull (e : K ≃ I) (f : L ≃ J) (R : Mat (I × J)) (Y : Mat L) :
    response (pull (e.prodCongr f) R) Y = pull e (response R (pull f.symm Y)) := by
  apply ip_ext
  intro X
  rw [← probe_response,← ip_pull e.symm X,pull_cancel,← probe_response,
    ← probe_pull e f R,pull_cancel',pull_cancel']

lemma response_mono {R : Mat (I × J)} {P Q : Mat J}
    (hr : R.PosSemidef) (hp : P.PosSemidef) (hq : Q.PosSemidef) (h : Dom P Q) :
    Dom (response R P) (response R Q) := by
  intro v
  have hv := posSemidef_projector v
  have ht := probe_mono hr hv hp hv hq (Dom.refl _) h
  rwa [probe_response,probe_response,ip,ip,symm_of_psd hv,
    trace_mul_comm,trace_mul_comm (projector v),← quad_trace,← quad_trace] at ht

variable {A W : Type} [Fintype A] [DecidableEq A] {S P Q : Finset A}

def mixedSlot (S P Q : Finset A) := (P ∩ S) ∪ (Q ∩ Sᶜ)

lemma mixLeft (S P Q : Finset A) :
    Division (mixedSlot S P Q) (P ∩ S) (Q ∩ Sᶜ) :=
  ⟨Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right,rfl⟩

lemma mixRight (S P Q : Finset A) :
    Division (mixedSlot S P Q)ᶜ (S \ P) (Sᶜ \ Q) := by
  refine ⟨Disjoint.mono sdiff_subset sdiff_subset disjoint_compl_right,?_⟩
  ext i
  by_cases h : i ∈ S <;> simp [mixedSlot,h]

abbrev mixedHalf (W : Type) (S P Q : Finset A) :=
  (halfWords W S P).symm.prodCongr (halfWords W Sᶜ Q).symm

abbrev mixedOrder (W : Type) (S P Q : Finset A) :=
  Equiv.prodProdProdComm (Words W (P ∩ S)) (Words W (Q ∩ Sᶜ))
    (Words W (S \ P)) (Words W (Sᶜ \ Q))

lemma mixed_reindex (S P Q : Finset A) (Z : Mat (A → W)) :
    pull (mixedOrder W S P Q) (pull (mixedHalf W S P Q) (cutOp S Z)) =
    pull (((mixLeft S P Q).words W).symm.prodCongr ((mixRight S P Q).words W).symm)
      (cutOp (mixedSlot S P Q) Z) := by
  unfold cutOp
  rw [pull_comp,pull_comp,pull_comp]
  congr 1
  apply Equiv.symm_bijective.injective
  exact Equiv.ext fun _ => rfl

variable [Fintype W] {Z : Mat (A → W)} {D : Family A W} {n : ℕ}

theorem Controlled.mixed [DecidableEq W] (h : Controlled n D Z)
    (d : Admissible D) (hz : Z.PosSemidef) (S P Q : Finset A) :
    Dom (response (pull (mixedOrder W S P Q) (pull (mixedHalf W S P Q) (cutOp S Z)))
      (assemble n D (S \ P) ⊗ₖ assemble n D (Sᶜ \ Q)))
      ((4 * limit n (mixedSlot S P Q).card) • 1) := by
  rw [mixed_reindex,response_pull,Equiv.symm_symm]
  have hu := response_mono (pull_psd (cutWords W (mixedSlot S P Q)).symm hz)
    ((mixRight S P Q).combine_psd (assemble_pd n d _).posSemidef
      (assemble_pd n d _).posSemidef)
    (assemble_pd n d _).posSemidef (assemble_split n d (mixRight S P Q))
  have hv := dom_pull ((mixLeft S P Q).words W).symm (hu.trans (h _))
  rwa [pull_smul,pull_one] at hv

lemma Profile.across_right (d : Profile D) {p : Blocks A} (hp : p ∈ crossings S) :
    ptr (acrossBlocks D S p) = onSlice D Sᶜ p := by
  obtain ⟨ρ,rfl⟩ := d.origin
  exact ptr_blocks ρ hp (Division.slices _ _) rfl rfl rfl

lemma Profile.across_left (d : Profile D) {p : Blocks A} (hp : p ∈ crossings S) :
    ptr (turn (acrossBlocks D S p)) = onSlice D S p := by
  obtain ⟨ρ,rfl⟩ := d.origin
  exact ptr_blocks_left ρ hp (Division.slices _ _) rfl rfl rfl

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Slices
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {n : ℕ} {Z : Mat (A → W)} {D : Family A W} {S : Finset A} {p q : Blocks A}

lemma ip_turn {I J : Type} [Fintype I] [Fintype J] (X Y : Mat (I × J)) :
    ip (turn X) (turn Y) = ip X Y := ip_pull (Equiv.prodComm _ _) _ _

lemma free_bound (d : Admissible D) (hz : Z.PosSemidef) (hn : ip Z (whole n D) = 1)
    (S : Finset A) :
    probe (turn (cutOp S Z)) (assemble n D Sᶜ) (assemble n D S) ≤ 1 := by
  have ht := ip_dom hz (uncrossed_dom n d S)
  rw [hn,← ip_pull (cutWords W S).symm Z (uncrossed n D S),uncrossed,pull_cancel] at ht
  rw [probe,← turn_kron,ip_turn]
  exact ht

abbrev otherOrder (W : Type) (S P Q : Finset A) :=
  (halfWords W Sᶜ P).symm.prodCongr (halfWords W S Q).symm

abbrev slice (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :=
  onSlice D S p ⊗ₖ assemble n D (S \ covered p)

lemma slice_bound (d : Admissible D) (hz : Z.PosSemidef) (hn : ip Z (whole n D) = 1)
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) :
    (coeff n (sliced Sᶜ p)^2 * coeff n (sliced S q)^2) *
      ip (pull (otherOrder W S (covered p) (covered q)) (turn (cutOp S Z)))
        (slice n D Sᶜ p ⊗ₖ slice n D S q) ≤ 1 := by
  have hw := pull_psd (otherOrder W S (covered p) (covered q))
    (turn_psd (pull_psd (cutWords W S).symm hz))
  have h₁ := pull_slice n d (crossings_compl hp)
  have h₂ := pull_slice n d hq
  have hb := probe_mono hw
    ((kron_psd (onSlice_pd d (crossings_compl hp)).posSemidef
      (assemble_pd n d _).posSemidef).smul (sq_nonneg _))
    ((kron_psd (onSlice_pd d hq).posSemidef
      (assemble_pd n d _).posSemidef).smul (sq_nonneg _))
    (pull_psd _ (assemble_pd n d _).posSemidef)
    (pull_psd _ (assemble_pd n d _).posSemidef) h₁ h₂
  rw [otherOrder,probe_pull,probe_smul,← mul_assoc] at hb
  exact hb.trans (free_bound d hz hn _)

def crossRatio (n : ℕ) (S : Finset A) (p q : Blocks A) : ℝ :=
  coeff n p ^ 2 * coeff n q ^ 2 *
    (4 * limit n (mixedSlot S (covered p) (covered q)).card) /
      (coeff n (sliced Sᶜ p)^2 * coeff n (sliced S q)^2)

private lemma scalar_cross {a b t x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t)
    (hx : x ≤ t*y) (hy : b*y ≤ 1) : a*x ≤ a*t/b := by
  rw [le_div_iff₀ hb]
  calc
    _ ≤ a * (t*y) * b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx ha) hb.le
    _ = a*t*(b*y) := by ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ha ht) hy

theorem crossed_trace [DecidableEq W] (d : Profile D) (hz : Z.PosSemidef)
    (hn : ip Z (whole n D) = 1) (h : Controlled n D Z)
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) :
    ip (sideTerm n D S p ⊗ₖ sideTerm n D S q) (swapped S Z) ≤ crossRatio n S p q := by
  rw [swapped_pair,probe_reindex (halfWords W S (covered p)).symm
    (halfWords W Sᶜ (covered p)).symm (halfWords W Sᶜ (covered q)).symm
    (halfWords W S (covered q)).symm]
  change probe (interleave (pull (halves W S (covered p)) _)
    (pull (otherOrder W S (covered q) (covered q)) _)) _ _ ≤ _
  rw [otherOrder,side_halves,other_halves,probe_scale,probe,ip_smul,← probe,crossRatio]
  refine scalar_cross (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_pos (pow_pos (coeff_pos _ _) _) (pow_pos (coeff_pos _ _) _))
    (mul_nonneg (by norm_num) (limit_pos _ _).le) ?_ (slice_bound d.adm hz hn hp hq)
  have hu := pull_psd (cutWords W S).symm hz
  have hv := probe_crossed (acrossBlocks_pd d.adm (mem_crossings.mp hp).1 S).posSemidef
    (turn_psd (acrossBlocks_pd d.adm (mem_crossings.mp hq).1 S).posSemidef)
    (assemble_pd n d.adm (S \ covered p)).posSemidef
    (assemble_pd n d.adm (Sᶜ \ covered p)).posSemidef
    (assemble_pd n d.adm (Sᶜ \ covered q)).posSemidef
    (assemble_pd n d.adm (S \ covered q)).posSemidef
    (pull_psd (mixedHalf W S (covered p) (covered q)) hu)
    (pull_psd (otherOrder W S (covered p) (covered q)) (turn_psd hu))
    (mul_nonneg (by norm_num) (limit_pos _ _).le)
    (h.mixed d.adm hz S (covered p) (covered q))
  rw [d.across_right hp,d.across_left hq] at hv
  exact hv

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Loss
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {A : Type} [Fintype A] [DecidableEq A] {p q : Blocks A}
  {S : Finset A} {n a : ℕ} {M : ℝ}

omit [Fintype A] [DecidableEq A] in
lemma pf_one (p : Blocks A) : 1 ≤ pf p := by
  unfold pf
  exact one_le_prod₀ (fun C _ => by exact_mod_cast Nat.factorial_pos C.card)

lemma mixed_count (S P Q : Finset A) :
    (mixedSlot S P Q).card = (P ∩ S).card + (Q ∩ Sᶜ).card :=
  card_union_of_disjoint (mixLeft S P Q).disj

lemma decay_count (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    ((covered p).card - p.card) + ((covered q).card - q.card) =
      1 + ((mixedSlot S (covered p) (covered q)).card - 1) +
      ((covered (sliced Sᶜ p)).card - (sliced Sᶜ p).card) +
      ((covered (sliced S q)).card - (sliced S q).card) := by
  have hl := (packing_sliced hp).card_le
  have hr := (packing_sliced (crossings_compl hp)).card_le
  have gl := (packing_sliced hq).card_le
  have gr := (packing_sliced (crossings_compl hq)).card_le
  have hh : p.card + q.card ≠ 0 := by
    simpa only [ne_eq,Prod.mk.injEq,Nat.add_eq_zero_iff,card_eq_zero] using hne
  simp only [covered_sliced,sliced_card hp,sliced_card (crossings_compl hp),
    sliced_card hq,sliced_card (crossings_compl hq)] at hl hr gl gr
  rw [mixed_count,covered_sliced,covered_sliced,sliced_card (crossings_compl hp),sliced_card hq]
  have h₁ := partition_card (covered p) S
  have h₂ := partition_card (covered q) S
  omega

lemma decay (n : ℕ) (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    coeff n p * coeff n q ≤ penalty n * (pf p * pf q) *
      (blockWeight n (mixedSlot S (covered p) (covered q)).card *
        coeff n (sliced Sᶜ p) * coeff n (sliced S q)) := by
  rw [coeff_eq n (mem_crossings.mp hp).1,coeff_eq n (mem_crossings.mp hq).1,
    mul_mul_mul_comm,← pow_add,decay_count hp hq hne,pow_add,pow_add,pow_add,pow_one]
  rw [blockWeight,coeff_eq n (packing_sliced (crossings_compl hp)),coeff_eq n (packing_sliced hq)]
  have hf (m : ℕ) : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have ht := penalty_pos n
  have hu := pf_pos p
  have hv := pf_pos q
  have hz := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hf (mixedSlot S (covered p) (covered q)).card)
      (pf_one (sliced Sᶜ p))) (pf_one (sliced S q))
  apply le_trans (le_mul_of_one_le_right (by positivity) hz)
  exact le_of_eq (by ring)

lemma ratio_bound (a : ℕ) (M : ℝ)
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    crossRatio (TangentAlgebra.scale a M) S p q ≤
      (4 * base a M * penalty (TangentAlgebra.scale a M) * (pf p * pf q))^2 := by
  let n := TangentAlgebra.scale a M
  let t := (mixedSlot S (covered p) (covered q)).card
  let u := coeff n (sliced Sᶜ p)
  let v := coeff n (sliced S q)
  let b := blockWeight n t
  have hb : 0 < b := blockWeight_pos _ _
  have hu : 0 < u := coeff_pos _ _
  have hv : 0 < v := coeff_pos _ _
  have hd := portion_pos n
  have hf : 4 * (portion n)⁻¹ ≤ (4 * base a M)^2 := by
    rw [portion_inv]
    change 4 * (1 + base a M ^ 2) ≤ _
    nlinarith [base_two a M]
  have hh := mul_le_mul
    (pow_le_pow_left₀ (mul_nonneg (coeff_pos _ _).le (coeff_pos _ _).le)
      (decay n hp hq hne) 2) hf (by positivity) (sq_nonneg _)
  change (coeff n p)^2 * (coeff n q)^2 * (4 * (portion n * b^2)⁻¹) / (u^2 * v^2) ≤ _
  change (coeff n p * coeff n q)^2 * _ ≤
    (penalty n * (pf p * pf q) * (b*u*v))^2 * _ at hh
  rw [mul_inv]
  field_simp
  have hh' := mul_le_mul_of_nonneg_right hh hd.le
  field_simp at hh'
  exact le_of_eq_of_le (by ring) (le_trans hh' (le_of_eq (by unfold n; ring)))

lemma sum_pf (ha : Fintype.card A = a) (M : ℝ) (S : Finset A) :
    ∑ p ∈ crossings S, pf p ≤ base a M ^ 2 := by
  have hf (E : Finset A) : ∑ p ∈ crossings S with covered p = E, pf p ≤ 2^a * a.factorial := by
    have ht : E.card ≤ a := ha ▸ card_le_univ E
    refine le_trans (b := ∑ p ∈ parts E, pf p) ?_ ((count_parts _).trans ?_)
    · refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => (pf_pos p).le
      intro p hp
      obtain ⟨hp,hE⟩ := mem_filter.mp hp
      exact mem_parts.mpr ⟨(mem_crossings.mp hp).1,hE⟩
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
      (Nat.cast_le.mpr (Nat.factorial_le ht)) (Nat.cast_nonneg _) (by positivity)
  rw [← sum_fiberwise_of_maps_to (g := covered) (fun _ _ => mem_univ _) pf]
  refine (sum_le_sum fun E _ => hf E).trans ?_
  rw [sum_const,card_univ,Fintype.card_finset,ha,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_assoc,← pow_add,sq]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num)
    ((show a+a ≤ (a+1)^2 by nlinarith).trans (scale_lower _ _)))
    (factorial_base _ _) (Nat.cast_nonneg _) (by unfold base; positivity)

def crossingFee (a : ℕ) (M : ℝ) (p q : Blocks A) :=
  M * (4 * base a M * penalty (TangentAlgebra.scale a M) * (pf p * pf q))

theorem crossing_fee_sum (ha : Fintype.card A = a) (hM : 1 ≤ M) (S : Finset A) :
    ∑ t ∈ errors S S, crossingFee a M t.1 t.2 ≤ 4 / base a M ^ 8 := by
  have hp := base_two a M
  have hu := penalty_pos (TangentAlgebra.scale a M)
  have hm := zero_lt_one.trans_le hM
  have hb := sum_pf ha M S
  rw [errors]
  apply le_trans (b := ∑ t ∈ crossings S ×ˢ crossings S, crossingFee a M t.1 t.2)
  · refine sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun t _ _ => ?_
    have hf := pf_pos t.1
    have hg := pf_pos t.2
    unfold crossingFee
    positivity
  simp only [crossingFee,← mul_sum,Finset.sum_product,← sum_mul]
  calc
    _ ≤ base a M * (4 * base a M * penalty (TangentAlgebra.scale a M) *
        (base a M ^ 2 * base a M ^ 2)) := by
      have hh := sum_nonneg (s := crossings S) fun p _ => (pf_pos p).le
      exact mul_le_mul (base_factor _ hM)
        (mul_le_mul_of_nonneg_left (mul_le_mul hb hb hh (sq_nonneg _)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by rw [penalty_eq]; field_simp

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Rotate
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {I J K L : Type}

def rotate (e : Equiv.Perm I) (X : Matrix I J ℝ) := via e (Equiv.refl _) X

lemma rotate_apply (e : Equiv.Perm I) (X : Matrix I J ℝ) (i : I) (j : J) :
    rotate e X i j = X (e i) j := rfl

lemma rotate_eq {e : Equiv.Perm I} {X : Matrix I J ℝ} (h : ∀ i j, X (e i) j = X i j) :
    rotate e X = X := Matrix.ext h

lemma rotate_sub (e : Equiv.Perm I) (X Y : Matrix I J ℝ) :
    rotate e (X-Y) = rotate e X - rotate e Y := rfl

lemma rotate_scale (e : Equiv.Perm I) (s : ℝ) (X : Matrix I J ℝ) :
    rotate e (s • X) = s • rotate e X := rfl

lemma rotate_mul [Fintype J] (e : Equiv.Perm I) (X : Matrix I J ℝ) (Y : Matrix J K ℝ) :
    rotate e (X*Y) = rotate e X * Y := rfl

lemma rotate_left [Fintype I] (e : Equiv.Perm I) (A : Mat I) (X : Matrix I J ℝ) :
    rotate e (A*X) = pull e A * rotate e X := by
  ext i j
  simp only [rotate_apply,Matrix.mul_apply,pull_apply]
  exact (Equiv.sum_comp e (fun k => A (e i) k * X k j)).symm

lemma rotate_cogram [Fintype J] (e : Equiv.Perm I) (X : Matrix I J ℝ) :
    rotate e X * (rotate e X)ᵀ = pull e (X*Xᵀ) := rfl

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma rotate_norm (e : Equiv.Perm I) (X : Matrix I J ℝ) :
    fnorm (rotate e X) = fnorm X := fnorm_via e (Equiv.refl _) _

lemma ip_kronecker (A B : Matrix I J ℝ) (C D : Matrix K L ℝ) :
    ip (A ⊗ₖ C) (B ⊗ₖ D) = ip A B * ip C D := by
  rw [ip,ip,ip,kron_trans,← mul_kronecker_mul,trace_kronecker]

lemma rotate_error (e : Equiv.Perm I) (X Y : Matrix I J ℝ) :
    |ip X (rotate e X) - ip Y (rotate e Y)| ≤
      fnorm (X-Y) * (fnorm X + fnorm Y) := by
  rw [show ip X (rotate e X) - ip Y (rotate e Y) =
      ip (X-Y) (rotate e X) + ip Y (rotate e (X-Y)) by
        rw [ip_sub,rotate_sub,ip_sub_right]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (ip_bound _ _) (ip_bound _ _)).trans_eq ?_)
  rw [rotate_norm,rotate_norm]
  ring

lemma root_cost [DecidableEq I] {P : Mat I} (hp : P.PosSemidef) (X : Matrix I J ℝ) :
    fnorm (root hp * X)^2 = ip P (X*Xᵀ) := by
  rw [fnorm_sq,← ip_self,ip_adjoint,← Matrix.mul_assoc,root_gram,ip_comm P,ip_cogram]

lemma root_pair [DecidableEq I] {P : Mat I} (hp : P.PosSemidef)
    (X Y : Matrix I J ℝ) :
    ip (P * X) Y = ip (root hp * X) (root hp * Y) := by
  rw [ip_adjoint (root hp),← Matrix.mul_assoc,root_gram,ip_adjoint,symm_of_psd hp]

lemma rotate_bound {M b : ℝ} (e : Equiv.Perm I) {P : Mat I} (hp : P.PosSemidef)
    (X : Matrix I J ℝ) {Y : Matrix K J ℝ} (hM : 0 ≤ M) (hy : Op Y (√M))
    (hx : ip P (X*Xᵀ) ≤ 1) (hb : 0 ≤ b)
    (he : ip P (pull e (X*Xᵀ)) ≤ b^2) :
    |ip (P*X*Yᵀ) (rotate e (X*Yᵀ))| ≤ M*b := by
  have h₁ : fnorm (root hp * X) ≤ 1 := by
    apply real_square_of_square_le zero_le_one
    rwa [root_cost,one_pow]
  have h₂ : fnorm (root hp * rotate e X) ≤ b := by
    apply real_square_of_square_le hb
    rwa [root_cost,rotate_cogram]
  rw [rotate_mul,Matrix.mul_assoc,root_pair hp,← Matrix.mul_assoc,
    ← Matrix.mul_assoc (root hp) (rotate e X)]
  refine (ip_bound _ _).trans ?_
  have hu := (op_fnorm_right hy.transpose _).trans (mul_le_mul_of_nonneg_left h₁ hy.nn)
  have hv := (op_fnorm_right hy.transpose _).trans (mul_le_mul_of_nonneg_left h₂ hy.nn)
  exact (mul_le_mul hu hv (fnorm_nn _) (by positivity)).trans_eq (by
    rw [mul_one,← mul_assoc,mul_self_sqrt hM])

lemma rotate_commute [DecidableEq I] (e : Equiv.Perm I) {P : Mat I}
    (hp : P.PosSemidef) (he : pull e P = P) (X : Matrix I J ℝ) :
    ip (P*X) (rotate e X) = ip (root hp * X) (rotate e (root hp * X)) := by
  have ht : pull e (root hp) = root hp := by
    apply square_unique (pull_psd _ (root_psd _)) (root_psd _)
    rw [← pull_mul,root_mul,he]
  rw [rotate_left,ht,root_pair hp]

lemma tensor_root [DecidableEq I] [DecidableEq J] [DecidableEq (I × J)]
    {P : Mat I} {Q : Mat J} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    root (kron_psd hp hq) = root hp ⊗ₖ root hq := by
  apply square_unique (root_psd _) (kron_psd (root_psd _) (root_psd _))
  rw [root_mul,← mul_kronecker_mul,root_mul,root_mul]

end LogRank.TangentAlgebra
end

-- LogRank.ScaleAlgebra.TestInputs
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {S L : Finset A} {T M : Finset B}
  {p : Blocks A} {q : Blocks B} {n : ℕ}
  {D : Family A W} {E : Family B V} {G : Matrix (A → W) (B → V) ℝ}

lemma outside_psd (n : ℕ) (d : Admissible D) (S L : Finset A) :
    (outsideSum n D S L).PosSemidef :=
  (Division.outside L S).combine_psd (assemble_pd _ d _).posSemidef
    (assemble_pd _ d _).posSemidef

lemma outside_dom (n : ℕ) (d : Admissible D) (S L : Finset A) :
    Dom (outsideSum n D S L) (assemble n D Lᶜ) := assemble_split n d (Division.outside _ _)

lemma outside_test (d : Admissible D) (e : Admissible E) (h : TestBound n D E G)
    (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (X : Mat (Words W L)) (hx : X.PosSemidef) (Y : Mat (Words V M)) (hy : Y.PosSemidef) :
    energy (cutAt L M G) (X ⊗ₖ outsideSum n D S L) (Y ⊗ₖ outsideSum n E T M) ≤
      2 * threshold n L.card M.card * fnorm X * fnorm Y := by
  have a := (assemble_pd n d Lᶜ).posSemidef
  have b := (assemble_pd n e Mᶜ).posSemidef
  have c := outside_psd n d S L
  have f := outside_psd n e T M
  exact (energy_mono _ (kron_psd hx a) (kron_psd hy f)
    (kron_dom hx c hx a (Dom.refl _) (outside_dom _ d _ _))
    (kron_dom hy f hy b (Dom.refl _) (outside_dom _ e _ _))).trans (h _ _ X hx Y hy)

lemma separate_test (d : Admissible D) (e : Admissible E) (h : TestBound n D E G)
    (S : Finset A) (T : Finset B) (L : Finset A) (M : Finset B)
    (X : Mat (innerSlots W S L)) (hx : X.PosSemidef)
    (Y : Mat (innerSlots V T M)) (hy : Y.PosSemidef) :
    energy (separate S T L M G) (X ⊗ₖ freePair n D S L) (Y ⊗ₖ freePair n E T M) ≤
      2 * threshold n L.card M.card * fnorm X * fnorm Y := by
  rw [separate_cut,energy_pull,Equiv.symm_symm,Equiv.symm_symm,pull_freePair,pull_freePair]
  have hh := outside_test d e h S T L M _ (pull_psd ((Division.slices L S).words W) hx)
    _ (pull_psd ((Division.slices M T).words V) hy)
  simpa only [pull,fnorm_via] using hh

def halfWeight (n : ℕ) (D : Family A W) (S : Finset A) (p : Blocks A) :=
  onSlice D S p ⊗ₖ assemble n D (S \ covered p)

def halfCost (n : ℕ) (D : Family A W) (E : Family B V) (S : Finset A) (T : Finset B)
    (p : Blocks A) (q : Blocks B) (w : Matrix (Words W S) (Words V T) ℝ) :=
  energy (separateHalf S T (covered p) (covered q) w) (halfWeight n D S p) (halfWeight n E T q)

lemma halfWeight_psd (n : ℕ) (d : Admissible D) (hp : p ∈ crossings S) :
    (halfWeight n D S p).PosSemidef :=
  kron_psd (onSlice_pd d hp).posSemidef (assemble_pd _ d _).posSemidef

lemma halfCost_nonneg (n : ℕ) (d : Admissible D) (e : Admissible E) (hp : p ∈ crossings S)
    (hq : q ∈ crossings T) (w : Matrix (Words W S) (Words V T) ℝ) :
    0 ≤ halfCost n D E S T p q w :=
  energy_nonneg _ (halfWeight_psd _ d hp) (halfWeight_psd _ e hq)

lemma halfCost_le (n : ℕ) (d : Admissible D) (e : Admissible E) (hp : p ∈ crossings S)
    (hq : q ∈ crossings T) (w : Matrix (Words W S) (Words V T) ℝ) :
    coeff n (sliced S p)^2 * coeff n (sliced T q)^2 * halfCost n D E S T p q w ≤
      energy w (assemble n D S) (assemble n E T) := by
  have ht := energy_mono (separateHalf S T (covered p) (covered q) w)
    (pull_psd _ (assemble_pd n d S).posSemidef)
    ((halfWeight_psd n e hq).smul (sq_nonneg _))
    (pull_slice n d hp) (pull_slice n e hq)
  rw [energy_scale,separateHalf,energy_via] at ht
  exact ht

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Charge
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

private lemma cost_sqrt {x X a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (h : a^2 * b^2 * x ≤ X) : √x ≤ √X / (a * b) := by
  rw [le_div_iff₀ (mul_pos ha hb)]
  apply real_square_of_square_le (sqrt_nonneg _)
  have hX := (show 0 ≤ a^2 * b^2 * x by positivity).trans h
  rw [sq_sqrt hX,mul_pow,mul_pow,sq_sqrt hx,mul_comm x]
  exact h

private lemma cost_factors (n s t : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z^2 ≤ 2 * threshold n s t * x * y) :
    |z| ≤ amplification n / (blockWeight n s * blockWeight n t) * √x * √y := by
  have hs := blockWeight_pos n s
  have ht := blockWeight_pos n t
  have ha := amplification_pos n
  apply real_square_of_square_le (by positivity)
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt hy]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (threshold_bound _ _ _) hx) hy)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

lemma charge (n : ℕ) (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B)
    {x y X Y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : coeff n (sliced S p)^2 * coeff n (sliced T q)^2 * x ≤ X)
    (hr : coeff n (sliced Sᶜ p)^2 * coeff n (sliced Tᶜ q)^2 * y ≤ Y)
    (h : z^2 ≤ 2 * threshold n (covered p).card (covered q).card * x * y) :
    |(coeff n p^2 * coeff n q^2) * z| ≤
      amplification n * (ratio n S p * ratio n T q) * √X * √Y := by
  have hs := blockWeight_pos n (covered p).card
  have ht := blockWeight_pos n (covered q).card
  have ha := amplification_pos n
  have h1 := coeff_pos n (sliced S p)
  have h2 := coeff_pos n (sliced T q)
  have h3 := coeff_pos n (sliced Sᶜ p)
  have h4 := coeff_pos n (sliced Tᶜ q)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ coeff n p^2 * coeff n q^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left (cost_factors _ _ _ hx hy h) (by positivity)).trans ?_
  have hu := cost_sqrt hx h1 h2 hl
  have hv := cost_sqrt hy h3 h4 hr
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hv
      (sqrt_nonneg _) (by positivity)) (by positivity))
  rw [ratio,ratio]
  exact le_of_eq (by field_simp)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Contribution
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {S : Finset A} {T : Finset B}
  {p : Blocks A} {q : Blocks B} {n : ℕ}
  {D : Family A W} {E : Family B V} {G : Matrix (A → W) (B → V) ℝ}

def contribution (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B) :=
  act (sideTerm n D S p) (sideTerm n E T q) G

def localPair (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :=
  ip (act (acrossBlocks D S p ⊗ₖ freePair n D S (covered p))
    (acrossBlocks E T q ⊗ₖ freePair n E T (covered q))
    (separate S T (covered p) (covered q) G))
    (interleave (separateHalf S T (covered p) (covered q) w)
      (separateHalf Sᶜ Tᶜ (covered p) (covered q) v))

lemma contribution_pair (n : ℕ) (D : Family A W) (E : Family B V)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) (p : Blocks A) (q : Blocks B)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    ip (contribution n D E G S T p q) (testTensor S T w v) =
      (coeff n p^2 * coeff n q^2) * localPair n D E G S T p q w v := by
  rw [contribution,← ip_via (regroup W S (covered p)).symm (regroup V T (covered q)).symm,
    via_act,pull_sideTerm,pull_sideTerm,act_smul,ip_smul]
  rw [localPair,← separate_tensor]
  rfl

lemma localPair_sq (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (hp : p ∈ crossings S) (hq : q ∈ crossings T)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    localPair n D E G S T p q w v ^ 2 ≤
      2 * threshold n (covered p).card (covered q).card *
        halfCost n D E S T p q w * halfCost n D E Sᶜ Tᶜ p q v := by
  obtain ⟨_,hd⟩ := d.derived
  obtain ⟨_,he⟩ := e.derived
  exact crossing_cut (mul_nonneg (by norm_num) (threshold_pos n _ _).le)
    (separate S T (covered p) (covered q) G)
    (separateHalf S T (covered p) (covered q) w)
    (separateHalf Sᶜ Tᶜ (covered p) (covered q) v)
    (acrossBlocks_pd d.adm (mem_crossings.mp hp).1 S).posSemidef
    (acrossBlocks_pd e.adm (mem_crossings.mp hq).1 T).posSemidef
    (onSlice_pd d.adm hp) (onSlice_pd e.adm hq)
    (onSlice_pd d.adm (crossings_compl hp)) (onSlice_pd e.adm (crossings_compl hq))
    (assemble_pd n d.adm (S \ covered p)).posSemidef
    (assemble_pd n e.adm (T \ covered q)).posSemidef
    (assemble_pd n d.adm (Sᶜ \ covered p)).posSemidef
    (assemble_pd n e.adm (Tᶜ \ covered q)).posSemidef
    (across_marginals d.adm hd hp) (across_marginals e.adm he hq)
    (separate_test d.adm e.adm hg S T (covered p) (covered q))

theorem contribution_bound (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (hp : p ∈ crossings S) (hq : q ∈ crossings T)
    (w : Matrix (Words W S) (Words V T) ℝ) (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    |ip (contribution n D E G S T p q) (testTensor S T w v)| ≤
      amplification n * (ratio n S p * ratio n T q) *
      √(energy w (assemble n D S) (assemble n E T)) *
      √(energy v (assemble n D Sᶜ) (assemble n E Tᶜ)) := by
  rw [contribution_pair]
  exact charge n S T p q
    (halfCost_nonneg _ d.adm e.adm hp hq w)
    (halfCost_nonneg _ d.adm e.adm (crossings_compl hp) (crossings_compl hq) v)
    (halfCost_le _ d.adm e.adm hp hq w)
    (halfCost_le _ d.adm e.adm (crossings_compl hp) (crossings_compl hq) v)
    (localPair_sq d e hg hp hq w v)

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleAlgebra.Errors
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {I J K L : Type} [Fintype I] [Fintype J]

lemma act_sum (p : Finset K) (q : Finset L) (X : K → Mat I) (Y : L → Mat J)
    (G : Matrix I J ℝ) :
    act (∑ i ∈ p, X i) (∑ j ∈ q, Y j) G =
    ∑ z ∈ p ×ˢ q, act (X z.1) (Y z.2) G := by
  rw [act,Matrix.sum_mul,Matrix.sum_mul,transpose_sum,Finset.sum_product]
  simp only [Matrix.mul_sum,act]

lemma ip_sum_left (p : Finset K) (F : K → Matrix I J ℝ) (X : Matrix I J ℝ) :
    ip (∑ i ∈ p, F i) X = ∑ i ∈ p, ip (F i) X := by
  simp only [ip,transpose_sum,Matrix.sum_mul,trace_sum]

variable {A B W V : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype W] [Fintype V] {n : ℕ}
  {D : Family A W} {E : Family B V} {G : Matrix (A → W) (B → V) ℝ}

lemma sum_errors (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) :
    act (whole n D) (whole n E) G - act (uncrossed n D S) (uncrossed n E T) G =
      ∑ z ∈ errors S T, contribution n D E G S T z.1 z.2 := by
  rw [whole_expansion n D S,whole_expansion n E T,act_sum,errors,
    sum_erase_eq_sub (mem_product.mpr ⟨empty_crossings S,empty_crossings T⟩)]
  simp only [contribution,sideTerm_empty]

lemma error_pair (n : ℕ) (D : Family A W) (E : Family B V) (G : Matrix (A → W) (B → V) ℝ)
    (S : Finset A) (T : Finset B) (w : Matrix (Words W S) (Words V T) ℝ)
    (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    ip (cutAt S T (act (whole n D) (whole n E) G) -
      act (assemble n D S ⊗ₖ assemble n D Sᶜ) (assemble n E T ⊗ₖ assemble n E Tᶜ)
        (cutAt S T G)) (w ⊗ₖ v) =
      ∑ z ∈ errors S T, ip (contribution n D E G S T z.1 z.2) (testTensor S T w v) := by
  rw [← ip_sum_left,← sum_errors]
  have hu (F : Matrix (A → W) (B → V) ℝ) :
      via (cutWords W S) (cutWords V T) (cutAt S T F) = F :=
    via_cancel' (cutWords W S) (cutWords V T) F
  have hs (P Q : Matrix (Words W S × Words W Sᶜ) (Words V T × Words V Tᶜ) ℝ) :
      via (cutWords W S) (cutWords V T) (P-Q) =
        via (cutWords W S) (cutWords V T) P - via (cutWords W S) (cutWords V T) Q := rfl
  rw [← ip_via (cutWords W S) (cutWords V T),hs,hu,via_act,hu]
  rfl

theorem error_bound (hn : 0 < n) (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (S : Finset A) (T : Finset B) (w : Matrix (Words W S) (Words V T) ℝ)
    (v : Matrix (Words W Sᶜ) (Words V Tᶜ) ℝ) :
    |ip (cutAt S T (act (whole n D) (whole n E) G) -
      act (assemble n D S ⊗ₖ assemble n D Sᶜ) (assemble n E T ⊗ₖ assemble n E Tᶜ)
        (cutAt S T G)) (w ⊗ₖ v)| ≤
      tolerance n * √(energy w (assemble n D S) (assemble n E T)) *
        √(energy v (assemble n D Sᶜ) (assemble n E Tᶜ)) := by
  rw [error_pair]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (total_loss hn ha hb S T) (sqrt_nonneg _)) (sqrt_nonneg _))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun z hz => ?_
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_erase.mp hz).2
  exact contribution_bound d e hg hp hq w v

lemma uncrossed_energy (n : ℕ) (d : Admissible D) (e : Admissible E)
    (G : Matrix (A → W) (B → V) ℝ) (S : Finset A) (T : Finset B) :
    energy (cutAt S T G) (assemble n D S ⊗ₖ assemble n D Sᶜ)
      (assemble n E T ⊗ₖ assemble n E Tᶜ) ≤ energy G (whole n D) (whole n E) := by
  have he : (uncrossed n E T).PosSemidef := pull_psd _
    (kron_psd (assemble_pd _ e _).posSemidef (assemble_pd _ e _).posSemidef)
  refine le_trans ?_ (energy_mono G (whole_pd n d).posSemidef he
    (uncrossed_dom n d S) (uncrossed_dom n e T))
  exact le_of_eq (energy_pull (cutWords W S).symm (cutWords V T).symm _ _ G)

theorem across_trace (hn : 0 < n) (ha : Fintype.card A ≤ n) (hb : Fintype.card B ≤ n)
    (d : Qualified D) (e : Qualified E) (hg : TestBound n D E G)
    (he : energy G (whole n D) (whole n E) = 1) (S : Finset A) (T : Finset B) :
    let X := across S T (act (whole n D) (whole n E) G) * (across S T G)ᵀ
    (-(tolerance n ^ 2)) ≤ (X * X).trace :=
  cut_trace_lower (assemble_pd n d.adm S) (assemble_pd n e.adm T)
    (assemble_pd n d.adm Sᶜ).posSemidef (assemble_pd n e.adm Tᶜ).posSemidef
    (cutAt S T (act (whole n D) (whole n E) G)) (cutAt S T G)
    ((uncrossed_energy n d.adm e.adm G S T).trans_eq he)
    (error_bound hn ha hb d e hg S T)

end LogRank.ScaleAlgebra
end

-- LogRank.TangentAlgebra.Estimate
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel
variable {I V Y : Type} [Fintype V]

def liftPair (G : Matrix I V ℝ) (T : Matrix Y (V × V) ℝ) :=
  (G ⊗ₖ G) * Tᵀ

lemma liftPair_mul [Fintype I] (P : Mat I) (G : Matrix I V ℝ) (T : Matrix Y (V × V) ℝ) :
    liftPair (P*G) T = (P ⊗ₖ P) * liftPair G T := by
  rw [liftPair,liftPair,mul_kronecker_mul,Matrix.mul_assoc]

lemma liftPair_scale (s : ℝ) (G : Matrix I V ℝ) (T : Matrix Y (V × V) ℝ) :
    liftPair (s • G) T = s^2 • liftPair G T := by
  rw [liftPair,liftPair,smul_kronecker,kronecker_smul,smul_smul,sq,Matrix.smul_mul]

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
  {n a : ℕ} {M : ℝ} {Z : Mat (A → W)} {D : Family A W}
  {S : Finset A} {p q : Blocks A} {G : Matrix (A → W) V ℝ}

lemma side_psd (n : ℕ) (d : Admissible D) (hp : p ∈ crossings S) :
    (sideTerm n D S p).PosSemidef :=
  pull_psd _ (kron_psd (term_pd n d (mem_parts.mpr ⟨(mem_crossings.mp hp).1,rfl⟩)).posSemidef
    ((Division.outside _ _).combine_psd (assemble_pd _ d _).posSemidef
      (assemble_pd _ d _).posSemidef))

lemma side_dom (n : ℕ) (d : Admissible D) (hp : p ∈ crossings S) :
    Dom (sideTerm n D S p) (whole n D) := by
  intro v
  rw [whole_expansion n D S,quad_sum]
  exact single_le_sum (f := fun q => quad (sideTerm n D S q) v)
    (fun q hq => quad_nonneg (side_psd _ d hq) _) hp

lemma free_psd (n : ℕ) (d : Admissible D) (S : Finset A) :
    (uncrossed n D S).PosSemidef :=
  pull_psd _ (kron_psd (assemble_pd _ d _).posSemidef (assemble_pd _ d _).posSemidef)

omit [Fintype W] in
lemma free_invariant (n : ℕ) (D : Family A W) (S : Finset A) :
    swapped S (uncrossed n D S) = uncrossed n D S ⊗ₖ uncrossed n D S := by
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [swapped,uncrossed,pull_apply,kron_entry,exchange_cut_left,exchange_cut_right]
  ring

variable [Fintype Y]

def pairFee (G : Matrix (A → W) V ℝ) (T : Matrix Y (V × V) ℝ)
    (S : Finset A) (P Q : Mat (A → W)) :=
  ip ((P ⊗ₖ Q) * liftPair G T) (rotate (shuffle W (exchange S)) (liftPair G T))

lemma pairFee_free [DecidableEq W] (G : Matrix (A → W) V ℝ)
    (T : Matrix Y (V × V) ℝ) (S : Finset A) (n : ℕ) (d : Admissible D) :
    pairFee G T S (uncrossed n D S) (uncrossed n D S) =
      let B := liftPair (root (free_psd n d S) * G) T
      ip B (rotate (shuffle W (exchange S)) B) := by
  have hp := free_psd n d S
  dsimp only
  rw [pairFee,rotate_commute _ (kron_psd hp hp) (free_invariant n D S),tensor_root,
    liftPair_mul]

lemma pairFee_sum (G : Matrix (A → W) V ℝ) (T : Matrix Y (V × V) ℝ)
    (S : Finset A) (n : ℕ) (D : Family A W) :
    pairFee G T S (whole n D) (whole n D) -
        pairFee G T S (uncrossed n D S) (uncrossed n D S) =
      ∑ z ∈ errors S S, pairFee G T S (sideTerm n D S z.1) (sideTerm n D S z.2) := by
  rw [whole_expansion n D S,errors,sum_erase_eq_sub
    (mem_product.mpr ⟨empty_crossings S,empty_crossings S⟩),sideTerm_empty,Finset.sum_product]
  simp only [pairFee,kron_sum_left,kron_sum_right,Matrix.sum_mul,ip_sum_left]
  rw [sum_comm]

variable [DecidableEq W] {T : Matrix Y (V × V) ℝ}

lemma Certificate.pairFee (h : Certificate (TangentAlgebra.scale a M) D G)
    (hM : 1 ≤ M) (ht : Op T (√M))
    (hp : p ∈ crossings S) (hq : q ∈ crossings S) (hne : (p,q) ≠ (∅,∅)) :
    |TangentAlgebra.pairFee G T S (sideTerm (TangentAlgebra.scale a M) D S p)
      (sideTerm (TangentAlgebra.scale a M) D S q)| ≤ crossingFee a M p q := by
  let n := TangentAlgebra.scale a M
  let P := sideTerm n D S p
  let Q := sideTerm n D S q
  have hd := h.profile.adm
  have hg := cogram_psd G
  have hx : ip (P ⊗ₖ Q) ((G ⊗ₖ G) * (G ⊗ₖ G)ᵀ) ≤ 1 := by
    rw [kron_trans,← mul_kronecker_mul,ip_comm,ip_kronecker]
    exact (mul_le_of_le_one_left (ip_nonneg hg (side_psd n hd hq))
      ((ip_dom hg (side_dom n hd hp)).trans_eq h.normal)).trans
      ((ip_dom hg (side_dom n hd hq)).trans_eq h.normal)
  have hu := penalty_pos n
  have hf := pf_pos p
  have hk := pf_pos q
  have hb := base_two a M
  have he := (crossed_trace h.profile hg h.normal h.control hp hq).trans
    (ratio_bound a M hp hq hne)
  rw [TangentAlgebra.pairFee,liftPair,← Matrix.mul_assoc]
  refine rotate_bound _ (kron_psd (side_psd _ hd hp) (side_psd _ hd hq)) _
    (zero_le_one.trans hM) ht hx ?_ ?_
  · unfold n at hu
    positivity
  rw [kron_trans,← mul_kronecker_mul]
  exact he

theorem Certificate.cut_loss (h : Certificate (TangentAlgebra.scale a M) D G)
    (ha : Fintype.card A = a) (hM : 1 ≤ M) (ht : Op T (√M)) (S : Finset A) :
    let n := TangentAlgebra.scale a M
    let B := liftPair (root (free_psd n h.profile.adm S) * G) T
    ip B (rotate (shuffle W (exchange S)) B) ≤
      ip (liftPair (whole n D * G) T) (rotate (shuffle W (exchange S)) (liftPair G T)) +
        4 / base a M ^ 8 := by
  let n := TangentAlgebra.scale a M
  have he := pairFee_sum G T S n D
  have hu := (abs_sum_le_sum_abs _ _).trans
    (le_trans (sum_le_sum (s := errors S S) (f := fun z =>
      |TangentAlgebra.pairFee G T S (sideTerm n D S z.1) (sideTerm n D S z.2)|)
      fun z hz => by
        obtain ⟨hn,hz⟩ := mem_erase.mp hz
        exact h.pairFee hM ht (mem_product.mp hz).1 (mem_product.mp hz).2 hn)
      (crossing_fee_sum ha hM S))
  rw [← he,pairFee_free G T S n h.profile.adm] at hu
  dsimp only
  rw [liftPair_mul (whole _ _)]
  exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact (neg_le_abs _).trans hu)

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Approximation
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleModel

variable {I V : Type} [Fintype I] [Fintype V] {U K z η Q : ℝ}
  {G X B : Matrix I V ℝ} {P R : Mat I} {θ : Mat V}

lemma mixed_dom (A B : Matrix I V ℝ) :
    Dom (Aᵀ * B) (Bᵀ * B + Aᵀ * A) := by
  intro v
  have h := dot_nn (A *ᵥ v - B *ᵥ v)
  rw [dot_sub_sq] at h
  rw [quad_plus,quad_gram,quad_gram,quad,← mulVec_mulVec,mv_dot,transpose_transpose]
  linarith only [h,dot_nn (A *ᵥ v),dot_nn (B *ᵥ v)]

theorem approximate_weight (hg : Op G U) (hk : 0 < K) (hz : 0 < z)
    (he : X * θ = z • (R * G)) (hd : Dom (Bᵀ*B) (Gᵀ * R * G)) :
    ∃ T : Matrix I V ℝ, Op T (K/z) ∧ fnorm (B - T*θ) ≤ U * fnorm X / K := by
  let A := K⁻¹ • (Xᵀ * G)
  have hu : Aᵀ * ((K/z) • θ) = Gᵀ * R * G := by
    rw [show A = _ from rfl,transpose_smul,transpose_mul,transpose_transpose,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,he,Matrix.mul_smul,
      smul_smul,smul_smul,show K⁻¹ * (K / z) * z = 1 by field_simp,one_smul,
      Matrix.mul_assoc]
  have hv := mixed_dom A ((K/z) • θ)
  rw [hu] at hv
  obtain ⟨T,ht,ht'⟩ := approximate_factor (by positivity : 0 ≤ K/z) (hd.trans hv)
  refine ⟨T,ht,ht'.trans ?_⟩
  rw [show A = _ from rfl,fnorm_scale,abs_of_pos (inv_pos.mpr hk),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((op_fnorm_right hg Xᵀ).trans_eq
    (by rw [fnorm_tr])) hk.le

lemma weighted_copy [DecidableEq I] (hp : P.PosSemidef) (hd : Dom P R)
    (hn : ip (G*Gᵀ) R = 1) :
    fnorm (root hp * G) ≤ 1 ∧ Dom ((root hp * G)ᵀ * (root hp * G)) (Gᵀ*R*G) := by
  constructor
  · apply real_square_of_square_le zero_le_one
    rw [root_cost,ip_comm,one_pow]
    exact (ip_dom (cogram_psd G) hd).trans_eq hn
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (root hp)ᵀ,root_gram,← Matrix.mul_assoc]
  exact hd.compress G

lemma approximate_weight_size (hq : 1 ≤ Q) (hx : 0 < fnorm X)
    (hg : Op G (Q ^ 20)) (hz : 0 < z) (he : X * θ = z • (R * G))
    (hd : Dom (Bᵀ*B) (Gᵀ * R * G)) (hη : fnorm X^2 * η ≤ z^2 / Q^100) :
    ∃ (T : Matrix I V ℝ) (b : ℝ), Op T b ∧
      fnorm (B - T*θ) ≤ 1 / Q^10 ∧ b^2 * η ≤ 1 / Q^10 := by
  have h₀ : 0 < Q := zero_lt_one.trans_le hq
  obtain ⟨T,ht,ht'⟩ := approximate_weight hg (show 0 < Q^30 * fnorm X by positivity)
    hz he hd
  refine ⟨T,_,ht,ht'.trans_eq ?_,?_⟩
  · field_simp
  calc
    _ = Q^60 / z^2 * (fnorm X^2 * η) := by ring
    _ ≤ Q^60 / z^2 * (z^2 / Q^100) := mul_le_mul_of_nonneg_left hη (by positivity)
    _ = 1 / Q^40 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq (by norm_num))

variable {Y : Type} [Fintype Y] {M b : ℝ}
  {T : Matrix I V ℝ} {S L : Matrix Y (V × V) ℝ}

lemma pair_difference (B C : Matrix I V ℝ) :
    fnorm (B ⊗ₖ B - C ⊗ₖ C) ≤ fnorm (B-C) * (fnorm B + fnorm C) := by
  have he : B ⊗ₖ B - C ⊗ₖ C = (B-C) ⊗ₖ B + C ⊗ₖ (B-C) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,kron_entry]
    ring
  rw [he]
  exact (fnorm_add _ _).trans_eq (by rw [fnorm_kron,fnorm_kron]; ring)

lemma norm_change (A B : Matrix I V ℝ) : fnorm B ≤ fnorm A + fnorm (A-B) := by
  simpa only [sub_sub_cancel] using fnorm_sub A (A-B)

omit [Fintype I] [Fintype Y] in
lemma paired_root (T : Matrix I V ℝ) (L : Matrix Y (V × V) ℝ)
    (hθ : θᵀ = θ) :
    liftPair (T * θ) L = liftPair T (L * (θ ⊗ₖ θ)) := by
  rw [liftPair,liftPair,mul_kronecker_mul,Matrix.mul_assoc,transpose_mul,kron_trans,hθ]

lemma paired_approximation (ht : Op T b) (hl : Op L (√M))
    (hθ : θᵀ = θ) (hs : fnorm (S - L * (θ ⊗ₖ θ)) ≤ η) :
    fnorm (liftPair B L - liftPair T S) ≤
      √M * (fnorm (B - T*θ) * (fnorm B + fnorm (T*θ))) + b^2 * η := by
  have he : liftPair B L - liftPair T S =
      (liftPair B L - liftPair (T*θ) L) - (liftPair T S - liftPair (T*θ) L) := by abel
  rw [he]
  refine (fnorm_sub _ _).trans (add_le_add ?_ ?_)
  · rw [liftPair,liftPair,← Matrix.sub_mul]
    exact (op_fnorm_right hl.transpose _).trans
      (mul_le_mul_of_nonneg_left (pair_difference _ _) hl.nn)
  rw [paired_root T L hθ,liftPair,liftPair,← Matrix.mul_sub,← transpose_sub,sq]
  exact (op_fnorm_left (ht.kron ht) _).trans (mul_le_mul_of_nonneg_left
    (by rwa [fnorm_tr]) (mul_self_nonneg b))

end LogRank.TangentAlgebra
end

-- LogRank.TangentAlgebra.Sample
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {I V Y : Type} [Fintype V]

lemma sampled_column (T : Matrix I V ℝ) [Fintype Y] {μ : Law Y} (s : Y → V → ℝ) (y : Y) :
    (T * (sample μ s)ᵀ).col y = √(μ y) • (T *ᵥ s y) := by
  rw [col_mul]
  have h : (sample μ s)ᵀ.col y = √(μ y) • s y := rfl
  rw [h,mulVec_smul]

variable [Fintype Y] [Fintype I]

omit [Fintype I] in
lemma lifted_column (T : Matrix I V ℝ) (μ : Law Y) (s : Y → V → ℝ) (y : Y) :
    (liftPair T (doubleSample μ s)).col y =
      √(μ y) • prodVec (T *ᵥ s y) (T *ᵥ s y) := by
  rw [liftPair,doubleSample,sampled_column,kron_prodVec]

lemma transformed_energy [DecidableEq V] (T : Matrix I V ℝ) (μ : Law Y) (s : Y → V → ℝ) :
    fnorm (T * thetaRoot μ s)^2 = μ.E (fun y => vnorm (T *ᵥ s y)^2) := by
  have h : hs2 (T * thetaRoot μ s) = hs2 (T * (sample μ s)ᵀ) := by
    rw [hs2_trace,hs2_trace,transpose_mul,transpose_mul T (sample μ s)ᵀ,
      transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc T (sample μ s)ᵀ,
      ← Matrix.mul_assoc (thetaRoot μ s),← Matrix.mul_assoc (sample μ s)ᵀ,sample_gram,
      thetaRoot_transpose,thetaRoot,root_mul]
  rw [fnorm_sq,h,hs2_cols]
  simp only [sampled_column,dot_scale,sq_sqrt (μ.nn _),Law.E,vnorm_sq]

lemma sample_lower [DecidableEq V] (T : Matrix I V ℝ) (μ : Law Y) (s : Y → V → ℝ) :
    fnorm (T * thetaRoot μ s)^4 ≤ ip (liftPair T (doubleSample μ s))
      (liftPair T (doubleSample μ s)) := by
  rw [show 4 = 2*2 by rfl,pow_mul,transformed_energy,ip_self,hs2_cols]
  apply le_trans (ScaleModel.E_square μ _)
  simp only [Law.E,lifted_column,dot_scale,sq_sqrt (μ.nn _)]
  simp only [← vnorm_sq,vnorm_prod,sq]
  exact le_rfl

variable {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]

lemma pure_exchange (S : Finset A) (v : (A → W) → ℝ) :
    0 ≤ (prodVec v v) ⬝ᵥ ((prodVec v v) ∘ shuffle W (exchange S)) := by
  let R : Matrix (Words W S) (Words W Sᶜ) ℝ :=
    Matrix.of fun i j => v ((cutWords W S).symm (i,j))
  have hn := psd_pair (cogram_psd R) (cogram_psd R)
  rw [trace_square_sum] at hn
  refine hn.trans_eq ?_
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (((cutWords W S).prodCongr (cutWords W S)).trans
    (Equiv.prodProdProdComm _ _ _ _)) _ _ fun ⟨x,y⟩ => ?_
  have hh (x : A → W) : v x = R (cutWords W S x).1 (cutWords W S x).2 := by
    simp [R]
  simp only [prodVec,Function.comp_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.prodProdProdComm_apply]
  rw [mul_comm,hh,hh,hh x,hh y,exchange_cut_left,exchange_cut_right]

theorem sample_exchange (T : Matrix (A → W) V ℝ) (μ : Law Y) (s : Y → V → ℝ)
    (S : Finset A) :
    0 ≤ ip (liftPair T (doubleSample μ s))
      (rotate (shuffle W (exchange S)) (liftPair T (doubleSample μ s))) := by
  rw [ip_sum,sum_comm]
  refine sum_nonneg fun y _ => ?_
  let B := liftPair T (doubleSample μ s)
  let e := shuffle W (exchange S)
  change 0 ≤ B.col y ⬝ᵥ (B.col y ∘ e)
  unfold B
  rw [lifted_column]
  have hm (t : ℝ) (v : (A → W) × (A → W) → ℝ) : (t • v) ∘ e = t • (v ∘ e) := rfl
  rw [hm,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_nonneg (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (pure_exchange S _))

end LogRank.TangentAlgebra
end
