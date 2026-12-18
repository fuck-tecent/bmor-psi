import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Chain
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Forms
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Gauge
import Conjectures.Goldbach.TgfqtLong.TraceReduction

namespace FullMoment
open Finset Polynomial Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {k d n : ℕ}

/- Keep the monomials of each six-coordinate block separated. This ensures
   that no use of additivity of Teichmüller lifts is needed at h = 0. -/
abbrev ChainTerms (k M : ℕ) (b : ι → Poly) (Δ : Poly) :=
  (Fin k × ↥(sixPoly b Δ).support) ⊕ Option ↥(chainEdgePoly k M).support

def chainSplitCoeffs (c : FF 3 d 1) (k M : ℕ) (b : ι → Poly) (Δ : Poly) :
    ChainTerms k M b Δ → FF 3 d 1
  | .inl (_,j) => phaseCoeffs d (sixPoly b Δ) j
  | .inr none => c
  | .inr (some j) => phaseCoeffs d (chainEdgePoly k M) j

def chainEmbIdx (i : Fin k) (m : EvalSum.Index (Fin 6)) : EvalSum.Index (Option (ChainBlock k))
  | none => 0
  | some t => if t.1 = i then m t.2 else 0

def chainHEdge (m : EvalSum.Index (ChainBlock k)) : EvalSum.Index (Option (ChainBlock k))
  | none => 1
  | some t => m t

def chainSplitIndices (k M : ℕ) (b : ι → Poly) (Δ : Poly) :
    ChainTerms k M b Δ → EvalSum.Index (Option (ChainBlock k))
  | .inl (i,j) => chainEmbIdx i (phaseIndices (sixPoly b Δ) j)
  | .inr none => chainHEdge 0
  | .inr (some j) => chainHEdge (phaseIndices (chainEdgePoly k M) j)

section Monomials
variable {R : Type} [CommMonoid R]

lemma chainEmbIdx_prod (i : Fin k) (m : EvalSum.Index (Fin 6))
    (x : Option (ChainBlock k) → R) :
    (∏ t, x t ^ (chainEmbIdx i m t)) = ∏ l, x (some (i,l)) ^ m l := by
  rw [Fintype.prod_option, Fintype.prod_prod_type]
  simp only [chainEmbIdx, pow_zero, one_mul]
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [hj])]
  simp

lemma chainHEdge_prod (m : EvalSum.Index (ChainBlock k)) (x : Option (ChainBlock k) → R) :
    (∏ t, x t ^ (chainHEdge m t)) = x none * ∏ t, x (some t) ^ m t := by
  rw [Fintype.prod_option]
  simp only [chainHEdge, pow_one]

end Monomials

lemma phaseCoeffs_lift {I : Type} (P : MvPolynomial I (ZMod 3)) (j : ↥P.support) :
    lift 3 d 1 (phaseCoeffs d P j) = lift 3 1 1 (phaseCoeffs 1 P j) := by
  unfold phaseCoeffs
  rw [← ZMod.natCast_zmod_val (P.coeff j.val), map_natCast (algebraMap (ZMod 3) (FF 3 d 1)),
    map_natCast (algebraMap (ZMod 3) (FF 3 1 1))]
  apply congrArg (teichLift 3)
  change (FqSubfield 3 d 1).subtype ↑(P.coeff j.val).val =
    (FqSubfield 3 1 1).subtype ↑(P.coeff j.val).val
  rw [map_natCast, map_natCast]

lemma split_zero_three (d : ℕ) : Expansion.split 3 d 0 = 1 := by
  unfold Expansion.split
  exact prod_eq_one fun i _ => by rw [zero_pow (by positivity : (3:ℕ)^i ≠ 0), dworkTheta_zero]

theorem chainSplit_zero (c : FF 3 d 1) (k M : ℕ) (b : ι → Poly) (Δ : Poly)
    (x : ChainBlock k → K) :
    (∏ j, Expansion.split 3 d (lift 3 d 1 (chainSplitCoeffs c k M b Δ j) *
      mon (chainSplitIndices k M b Δ j) (fun t => t.elim 0 x))) =
    ∏ i : Fin k, ∏ j, Expansion.split 3 d (lift 3 1 1 (phaseCoeffs 1 (sixPoly b Δ) j) *
      mon (phaseIndices (sixPoly b Δ) j) (fun l => x (i,l))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_option]
  simp only [chainSplitCoeffs, chainSplitIndices, mon, chainEmbIdx_prod, chainHEdge_prod,
    Option.elim_none, Option.elim_some, zero_mul, mul_zero, split_zero_three,
    prod_const_one, mul_one]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [phaseCoeffs_lift]

theorem chainSplit_eval (c : FF 3 d 1) (k M : ℕ) (b : ι → Poly) (Δ : Poly)
    (x : Option (ChainBlock k) → FF 3 d n) :
    EvalSum.poly (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) x =
    EvalSum.poly (chainPlusCoeffs c (chainPlusPoly k M b Δ))
      (chainPlusIndices (chainPlusPoly k M b Δ)) x := by
  rw [chainPlusPoly_eval, EvalSum.poly, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_option]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← sixPoly_eval, ← phasePoly_eval, EvalSum.poly]
    exact sum_congr rfl fun j _ => by rw [chainSplitCoeffs, chainSplitIndices, chainEmbIdx_prod]
  erw [← chainEdgePoly_eval M (x ∘ some)]
  conv_rhs => rw [mul_add, add_comm, ← phasePoly_eval, EvalSum.poly, mul_sum]
  congr 1
  · simp only [chainSplitCoeffs, chainSplitIndices, chainHEdge_prod, Pi.zero_apply,
      pow_zero, prod_const_one, mul_one]
    rw [mul_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [chainSplitCoeffs, chainSplitIndices, chainHEdge_prod, mul_left_comm]
  rfl

theorem chainSplit_logTwisted (c : FF 3 d 1) (k M : ℕ) (b : ι → Poly) (Δ : Poly) (n : ℕ) :
    logTwisted (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ)
      (chainPlusMask k) none n = chainLogTwisted n k M c b Δ := by
  unfold chainLogTwisted logTwisted
  refine sum_congr rfl fun x _ => ?_
  rw [chainSplit_eval]

abbrev SplitReal (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1) (hd : 0 < d)
    (ρ : Radius) :=
  Realization hd (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) ρ

theorem splitReal_exists (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1) (hd : 0 < d) :
    ∃ ρ, Nonempty (SplitReal b Δ k M c hd ρ) := realization_exists _ _ _

theorem splitReal_zero {b : ι → Poly} {Δ : Poly} {M : ℕ} {c : FF 3 d 1} {hd : 0 < d}
    {ρ : Radius} (R : SplitReal b Δ k M c hd ρ) (x : ChainBlock k → K) (hx : ClosedPoint x) :
    R.e.eval (fun t => t.elim 0 x) =
      ∏ i : Fin k, ∏ j, Expansion.split 3 d (lift 3 1 1 (phaseCoeffs 1 (sixPoly b Δ) j) *
        mon (phaseIndices (sixPoly b Δ) j) (fun l => x (i,l))) := by
  rw [R.realizes.2, chainSplit_zero]
  exact fun t => by cases t with
                    | none => simp
                    | some i => exact hx i


end
end FullMoment

namespace FullMoment.Germ.Realization
open TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
    {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I} {r : Radius}
    (R : Realization hd a W r) (T : Finset I) (h : I) {b : J → K}
    (hb : near r (fun j => lift 3 d 1 (a j)) b W)

def logOp : wedgeOp I r := Reduction.logL hd T h R.e

def logConjugated : wedgeOp I r :=
  fun S => (R.gauge hb).val * R.logOp T h S * ((R.gauge hb)⁻¹).val

theorem logOp_nuclear (S : Finset I) : IsNuclear (R.logOp T h S) :=
  Reduction.logL_nuclear hd T h R.e R.realizes.1 S

theorem logConjugated_nuclear (S : Finset I) : IsNuclear (R.logConjugated T h hb S) :=
  ((R.logOp_nuclear T h S).comp_left (R.gauge hb).val).comp_right ((R.gauge hb)⁻¹).val

theorem logConjugated_mul (S : Finset I) :
    R.logConjugated T h hb S * (R.gauge hb).val = (R.gauge hb).val * R.logOp T h S := by
  rw [logConjugated,mul_assoc,Units.inv_mul,mul_one]

theorem logOp_trace (hh : h ∉ T) (n : ℕ) (hn : 0 < n) :
    ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((R.logOp T h S)^n) =
      logTwisted a W T h n := by
  rw [Reduction.logTwisted_sum a W T h hh (by decide : Odd 3) hd R.realizes hn]
  rfl

theorem logConjugated_trace (hh : h ∉ T) (n : ℕ) (hn : 0 < n) :
    ∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((R.logConjugated T h hb S)^n) =
      logTwisted a W T h n := by
  rw [← R.logOp_trace T h hh n hn]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine sum_congr rfl fun S _ => ?_
  rw [Reduction.conjugate_trace (R.gauge hb) (R.logConjugated_mul T h hb S)
    (R.logConjugated_nuclear T h hb S)]

def logDir (h i : I) (X : Op 3 I r) : Op 3 I r :=
  if i = h then mov 3 r (coord h) * X else X

theorem logDir_intertwines (hh : h ∉ T) {i : I} (X : Op 3 I r)
    (hX : ∀ S, i ∉ S → X * R.op T S = R.op T (insert i S) * X)
    (S : Finset I) (hi : i ∉ S) :
    logDir h i X * R.logOp T h S = R.logOp T h (insert i S) * logDir h i X := by
  by_cases he : i = h
  · subst i
    have h1 : mov 3 r (coord h) * R.op T (insert h S) =
        R.logOp T h (insert h S) * mov 3 r (coord h) := by
      rw [op,Reduction.L,logOp,Reduction.logL,erase_insert hi,mul_smul_comm,smul_mul_assoc,
        mov_operator hd hh hi R.realizes.1]
    have h2 : R.logOp T h S = R.op T S := Reduction.logL_eq_L_of_notMem hd T h R.e S hi
    rw [logDir,ite_eq_left rfl,h2,mul_assoc,hX S hi,← mul_assoc,h1,mul_assoc]
  rw [logDir,ite_eq_right he,logOp]
  by_cases hs : h ∈ S
  · have hj : h ∈ insert i S := mem_insert_of_mem hs
    have he' : (3:ℕ) ≠ 0 := by decide
    apply (smul_right_injective (Op 3 I r) (pow_ne_zero d
      (show ((3:ℕ) : K) ≠ 0 from Nat.cast_ne_zero.mpr he')))
    dsimp only
    rw [← mul_smul_comm,← smul_mul_assoc,
      Reduction.logL_smul_eq_L_erase hd T h R.e S hs,
      Reduction.logL_smul_eq_L_erase hd T h R.e _ hj,erase_insert_of_ne he]
    exact hX _ (fun hp => hi (mem_of_mem_erase hp))
  · rw [Reduction.logL_eq_L_of_notMem hd T h R.e S hs,
      Reduction.logL_eq_L_of_notMem hd T h R.e _ (by simp [hs,Ne.symm he])]
    exact hX S hi

def selectDir (i : I) (_ : Finset I) (j : I) : K := if j = i then 1 else 0

lemma arrow_select {i : I} {S : Finset I} (hi : i ∉ S) (a : J → K) (W : J → Index I) :
    arrow 3 a W r T (selectDir i) (insert i S) S = deriv r T a W i := by
  rw [arrow,sum_eq_single_of_mem i (mem_univ i)]
  · simp [hi,selectDir]
  · intro j _ hn
    simp [selectDir,hn]

lemma chain_select {i : I} {S : Finset I} (hi : i ∉ S) (a : J → K) (W : J → Index I) :
    chainMap r a W T (selectDir i) (insert i S) S = simple r T a W i := by
  rw [chainMap,sum_eq_single_of_mem i (mem_univ i)]
  · simp [hi,selectDir]
  · intro j _ hn
    simp [selectDir,hn]

abbrev liftA (a : J → FF 3 d 1) := fun j => lift 3 d 1 (a j)

lemma deriv_intertwines (i : I) (S : Finset I) (hi : i ∉ S) :
    deriv r T (liftA a) W i * R.op T S = R.op T (insert i S) * deriv r T (liftA a) W i := by
  rw [← arrow_select T hi]
  exact R.comm T (selectDir i) _ _

lemma gauge_dir (i : I) :
    simple r T b W i * (R.gauge hb).val = (R.gauge hb).val * deriv r T (liftA a) W i := by
  have hs : i ∉ (∅ : Finset I) := notMem_empty _
  rw [← chain_select T hs,← arrow_select T hs]
  exact R.gauge_intertwines T hb (selectDir i) _ _

lemma gauge_logDir (hh : h ∉ T) (i : I) :
    Forms.mixed r T {h} b W i * (R.gauge hb).val =
      (R.gauge hb).val * logDir h i (deriv r T (liftA a) W i) := by
  by_cases hi : i = h
  · subst i
    have hc : Commute (R.gauge hb).val (mov 3 r (coord h)) :=
      (adjust_movable R.support_lift b (coord h)).exp_left
    have hs : mov 3 r (coord h) * simple r T b W h = plain r T b W h := by
      rw [simple,ite_eq_right hh,← mul_assoc,keep_plain b W r hh]
    rw [Forms.mixed,ite_eq_left (mem_singleton_self _),logDir,ite_eq_left rfl,← hs,
      mul_assoc,R.gauge_dir T hb h,← mul_assoc,hc.symm.eq,mul_assoc]
  rw [Forms.mixed,ite_eq_right (by simp [hi]),logDir,ite_eq_right hi,R.gauge_dir T hb i]

def logArrow (r : Radius) (T : Finset I) (h : I) (a : J → K) (W : J → Index I)
    (e : Forms.Order I) (U S : Finset I) : Op 3 I r :=
  ∑ i, if i ∉ S ∧ U = insert i S then
    Forms.sign e S i • logDir h i (deriv r T a W i) else 0

lemma logArrow_comm (hh : h ∉ T) (e : Forms.Order I) (U S : Finset I) :
    logArrow r T h (liftA a) W e U S * R.logOp T h S =
      R.logOp T h U * logArrow r T h (liftA a) W e U S := by
  rw [logArrow,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  next hs =>
    rw [smul_mul_assoc,mul_smul_comm,hs.2,R.logDir_intertwines T h hh _
      (R.deriv_intertwines T i) S hs.1]
  next => simp

lemma gauge_logArrow (hh : h ∉ T) (e : Forms.Order I) (U S : Finset I) :
    Forms.coeff r T {h} b W e U S * (R.gauge hb).val =
      (R.gauge hb).val * logArrow r T h (liftA a) W e U S := by
  rw [Forms.coeff,logArrow,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [smul_mul_assoc,mul_smul_comm,R.gauge_logDir T h hb hh]
  · simp

theorem logConjugated_compatible (hh : h ∉ T) (e : Forms.Order I) :
    Forms.Compatible (R.logConjugated T h hb) T {h} b W e := by
  intro U S
  apply (R.gauge hb).isUnit.mul_left_inj.mp
  rw [mul_assoc, R.logConjugated_mul T h hb, ← mul_assoc, R.gauge_logArrow T h hb hh,
    mul_assoc, R.logArrow_comm T h hh, ← mul_assoc, ← R.logConjugated_mul T h hb, mul_assoc,
    ← R.gauge_logArrow T h hb hh, mul_assoc]

theorem conjugated_compatible (e : Forms.Order I) :
    Forms.Compatible (R.conjugated T hb) T ∅ b W e :=
  Forms.compatible_empty (R.conjugated_comm T hb (Forms.sign e))

end
end FullMoment.Germ.Realization

namespace FullMoment.Germ
open Dwork Finset
open scoped Classical
noncomputable section

section Extract
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace K A]
    [NormedAddCommGroup B] [NormedSpace K B]
    {u p : A →L[K] A} {v q : B →L[K] B} {z : K} {k : ℕ}

def extract (u p : A →L[K] A) (z : K) (k n : ℕ) : A →L[K] A :=
  (spectralInverse u p z k)^n * p

lemma extract_mem (h : StableSplit ((1 - z • u)^k) p) (n : ℕ) (x : A) :
    extract u p z k n x ∈ spectralPart u z k := by
  cases n with
  | zero => rw [extract,pow_zero,one_mul]; exact h.lands x
  | succ n =>
    rw [extract,pow_succ',mul_assoc,mul_apply_eq_comp]
    exact h.inverse_mem _

lemma extract_pow (h : StableSplit ((1 - z • u)^k) p) (n : ℕ) (x : A) :
    extract u p z k n ((u^n) x) = p x := by
  induction n generalizing x with
  | zero => rw [extract,pow_zero,one_mul,pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ u,mul_apply_eq_comp,extract,pow_succ',mul_assoc,mul_apply_eq_comp]
    change spectralInverse u p z k (extract u p z k n ((u^n) (u x))) = _
    rw [ih,← h.commute,h.spectral_left,h.fixes _ (h.lands x)]

lemma extract_natural (h : StableSplit ((1 - z • u)^k) p)
    (g : StableSplit ((1 - z • v)^k) q)
    (D : A →ₗ[K] B) (hd : ∀ x, D (u x) = v (D x)) (n : ℕ) (x : A) :
    D (extract u p z k n x) = extract v q z k n (D x) := by
  induction n with
  | zero =>
    simp only [extract,pow_zero,one_mul]
    exact h.intertwine_pow g u v z k rfl rfl D hd x
  | succ n ih =>
    simp only [extract,pow_succ',mul_assoc,mul_apply_eq_comp] at ih ⊢
    rw [h.spectral_natural g D hd,ih]

end Extract

variable {I : Type} [Fintype I] {X : Finset I → Type} {w : ∀ s, X s → PosReal}
    {U P : FredFamily w} {z : K} {k : ℕ}

def Splits (U P : FredFamily w) (z : K) (k : ℕ) : Prop :=
  ∀ s, StableSplit ((1 - z • U s)^k) (P s)

def atPower (U : FredFamily w) (n d : ℕ) :
    Coh.graded (space w) d →ₗ[K] Coh.graded (space w) d :=
  levelMap (fun s => ((U s)^n).toLinearMap) d

def pullBack (g : Splits U P z k) (n d : ℕ) :
    Coh.graded (space w) d →ₗ[K] spectralWedge U z k d :=
  levelMap (fun s => ((extract (U s) (P s) z k n).toLinearMap).codRestrict
    (genEigenspace (U s) z k) (extract_mem (g s) n)) d

lemma pullBack_natural {M : Entries w} (h : Commutes U M) (g : Splits U P z k)
    (n d : ℕ) (x : Coh.graded (space w) d) :
    pullBack g n (d+1) (matrixD M d x) = restrictD h z k d (pullBack g n d x) := by
  unfold pullBack restrictD
  refine matrix_natural _ ?_ d x
  intro t s y
  exact Subtype.ext (extract_natural (g s) (g t) (M t s) (h t s) n y).symm

omit [Fintype I] in
lemma pullBack_self (g : Splits U P z k) (n d : ℕ) (x : spectralWedge U z k d) :
    pullBack g n d (atPower U n d (toSpace U z k d x)) = x := by
  funext s
  apply Subtype.ext
  exact (extract_pow (g s.val) n (x s).val).trans ((g s.val).fixes _ (x s).property)

omit [Fintype I] in
lemma pullBack_other {P' : FredFamily w} {v : K} (g : Splits U P z k) (g' : Splits U P' v k)
    (hz : z ≠ v) (n d : ℕ) (x : spectralWedge U v k d) :
    pullBack g n d (atPower U n d (toSpace U v k d x)) = 0 := by
  funext s
  apply Subtype.ext
  refine (extract_pow (g s.val) n (x s).val).trans ?_
  rw [← (g' s.val).fixes _ (x s).property]
  exact (g s.val).annihilate (g' s.val) hz _

def gather (U : FredFamily w) (S : Finset K) (k d : ℕ) :
    (∀ z : ↥S, spectralWedge U z.val k d) →ₗ[K] Coh.graded (space w) d :=
  ∑ z : ↥S, (toSpace U z.val k d).comp (LinearMap.proj z)

variable {S : Finset K} {Q : ↥S → FredFamily w}

omit [Fintype I] in
lemma pullBack_gather (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (z : ↥S) (n d : ℕ) (x : ∀ v : ↥S, spectralWedge U v.val k d) :
    pullBack (g z) n d (atPower U n d (gather U S k d x)) = x z := by
  rw [gather, LinearMap.sum_apply,map_sum,map_sum,sum_eq_single_of_mem z (mem_univ z)]
  · exact pullBack_self (g z) n d (x z)
  · intro v _ hv
    exact pullBack_other (g z) (g v) (fun he => hv (Subtype.ext he.symm)) n d (x v)

omit [Fintype I] in
lemma gather_injective (g : ∀ z : ↥S, Splits U (Q z) z.val k) (d : ℕ) :
    Function.Injective (gather U S k d) := by
  intro x y h
  funext z
  rw [← pullBack_gather g z 0 d x,h,pullBack_gather]

lemma gather_lift {M : Entries w} (h : Commutes U M)
    (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (n d : ℕ) (x : ∀ v : ↥S, spectralWedge U v.val k d)
    (hx : atPower U n d (gather U S k d x) ∈ Coh.boundaries (matrixD M) d) :
    ∀ z : ↥S, x z ∈ Coh.boundaries (restrictD h z.val k) d := by
  intro z
  cases d with
  | zero =>
    rw [Coh.boundaries,Submodule.mem_bot] at hx ⊢
    rw [← pullBack_gather g z n 0 x,hx,map_zero]
  | succ d =>
    obtain ⟨y,hy⟩ := hx
    exact ⟨pullBack (g z) n d y,by rw [← pullBack_natural,hy,pullBack_gather]⟩


lemma gather_natural {M : Entries w} (h : Commutes U M) (S : Finset K) (k d : ℕ)
    (x : ∀ v : ↥S, spectralWedge U v.val k d) :
    matrixD M d (gather U S k d x) =
      gather U S k (d+1) (fun v => restrictD h v.val k d (x v)) := by
  rw [gather,gather,LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun z _ => (restrict_natural h d (x z)).symm

theorem wedge_splits [∀ s, DecidableEq (X s)]
    (U : FredFamily w) (hu : ∀ t, IsNuclear (U t)) (S : Finset K) (hs : ∀ z ∈ S, z ≠ 0) :
    ∃ m : ℕ, ∀ k ≥ m, ∃ Q : ↥S → FredFamily w,
      (∀ z : ↥S, Splits U (Q z) z.val k) ∧
      ∀ z ∈ S, (∀ t, FiniteDimensional K (genEigenspace (U t) z k)) ∧
        wedgeWeight U z = wedgeRank U z k := by
  choose a ha using fun t => riesz_family (hu t) S hs
  obtain ⟨b,hb⟩ := wedge_orders U hu S hs
  refine ⟨max (∑ t, a t) b,fun k hk => ?_⟩
  choose P hp _ using fun t => ha t k
    ((single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans
      ((le_max_left _ _).trans hk))
  exact ⟨fun z t => P t z.val,fun z t => hp t _ z.property,hb k ((le_max_right _ _).trans hk)⟩

end
end FullMoment.Germ

noncomputable section
namespace FullMoment.Forms

open TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open Narrow Dwork Finset FullMoment.Germ
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {r l : Radius} {T R : Finset I}
    {W : J → Index I} {b : J → K} {e : Order I}
    {U : FredFamily (weights I r)} {S : Finset K} {k : ℕ}

def Gains (U : FredFamily (weights I r)) : Prop :=
  ∀ l : Radius, ∀ hl : l.r ≤ r.r, ∃ n : ℕ, ∃ G : Finset I → Grows 3 I l r,
    ∀ t, (G t).comp (includeMap 3 I hl) = (U t)^n

lemma Compatible.cross (hc : Compatible U T R b W e)
    (hl : l.r ≤ r.r) (n : ℕ) (G : Finset I → Grows 3 I l r)
    (hg : ∀ t, (G t).comp (includeMap 3 I hl) = (U t)^n)
    (t s : Finset I) :
    (coeff r T R b W e t s).comp (G s) = (G t).comp (coeff l T R b W e t s) := by
  refine Wide.cross_step hl (hg t) (hg s) ?_ ?_
  · ext1 x
    exact (coeff_natural hl T R b W e t s x).symm
  · exact SemiconjBy.pow_right (hc t s) n

lemma Compatible.cross_boundary (hc : Compatible U T R b W e) (hg : Gains U)
    (hl : l.r ≤ r.r) (d : ℕ) (x : Coh.graded (space (weights I r)) d)
    (hx : inclusion I hl d x ∈ Coh.boundaries (diff l T R b W e) d) :
    ∃ n : ℕ, atPower U n d x ∈ Coh.boundaries (diff r T R b W e) d := by
  obtain ⟨n,G,hG⟩ := hg l hl
  let f : ∀ s, space (weights I l) s →ₗ[K] space (weights I r) s :=
    fun s => (G s).toLinearMap
  have hP : levelMap f d (inclusion I hl d x) = atPower U n d x :=
    funext fun s => DFunLike.congr_fun (hG s.val) (x s)
  refine ⟨n,?_⟩
  rw [← hP]
  cases d with
  | zero =>
    rw [Coh.boundaries,Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]
  | succ d =>
    obtain ⟨y,hy⟩ := hx
    refine ⟨levelMap f d y,?_⟩
    rw [← hy]
    symm
    exact matrix_natural (M := entries l T R b W e) (N := entries r T R b W e) f
      (fun t s v => DFunLike.congr_fun (hc.cross hl n G hG t s).symm v) d y

def DaggerBoundary (r : Radius) (T R : Finset I) (b : J → K) (W : J → Index I)
    (e : Order I) (d : ℕ) (x : Coh.graded (space (weights I r)) d) : Prop :=
  ∃ l : Radius, ∃ hl : l.r ≤ r.r, inclusion I hl d x ∈ Coh.boundaries (diff l T R b W e) d

theorem spectral_injective (hc : Compatible U T R b W e) (hg : Gains U)
    {Q : ↥S → FredFamily (weights I r)} (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (d : ℕ) (x : ∀ v : ↥S, spectralWedge U v.val k d)
    (hx : DaggerBoundary r T R b W e d (gather U S k d x)) :
    ∀ z : ↥S, x z ∈ Coh.boundaries (spectralDiff hc z.val k) d := by
  obtain ⟨l,hl,hx⟩ := hx
  obtain ⟨n,hn⟩ := hc.cross_boundary hg hl d _ hx
  exact gather_lift hc.commutes g n d x hn

end FullMoment.Forms

namespace FullMoment.Germ.Realization
open TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open Narrow Dwork Finset
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}
    {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I} {r : Radius}
    (R : Realization hd a W r) (T : Finset I) (h : I) {b : J → K}
    (hb : near r (fun j => lift 3 d 1 (a j)) b W)

theorem conjugated_gains : Forms.Gains (R.conjugated T hb) := by
  intro l hl
  obtain ⟨V,hV⟩ := is_unit (supp_less R.support_lift hl) (near_less hb hl)
  have hu : V.val.comp (includeMap 3 I hl) = (includeMap 3 I hl).comp (R.gauge hb).val := by
    rw [hV]
    exact exp_nat hl R.support_lift hb
  obtain ⟨n,_,hn⟩ := Wide.many R.e hl hd (by decide : Odd 3) T R.realizes
  obtain ⟨G,hg,hg'⟩ := hn n le_rfl
  choose X _ hy using fun i => Wide.gauge_lift hl hu (R.conjugated_mul T hb i) n (hg' i) (hg i)
  exact ⟨n,X,hy⟩

theorem logConjugated_scale (S : Finset I) :
    ∃ c : K, R.logConjugated T h hb S = c • R.conjugated T hb (S.erase h) := by
  suffices ∃ c : K, R.logOp T h S = c • R.op T (S.erase h) by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,by rw [logConjugated,conjugated,hc,mul_smul_comm,smul_mul_assoc]⟩
  by_cases hs : h ∈ S
  · refine ⟨(((3:ℕ) : K)^d)⁻¹,?_⟩
    have hc : ((3:ℕ) : K)^d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by decide))
    rw [logOp,op,← Reduction.logL_smul_eq_L_erase hd T h R.e S hs,inv_smul_smul₀ hc]
  · refine ⟨1,?_⟩
    rw [logOp,Reduction.logL_eq_L_of_notMem hd T h R.e S hs,erase_eq_of_notMem hs,one_smul]
    rfl

theorem logConjugated_gains : Forms.Gains (R.logConjugated T h hb) := by
  intro l hl
  obtain ⟨n,G,hG⟩ := R.conjugated_gains T hb l hl
  choose c hc using R.logConjugated_scale T h hb
  refine ⟨n,fun S => (c S)^n • G (S.erase h),fun S => ?_⟩
  rw [ContinuousLinearMap.smul_comp,hG,hc,smul_pow]

end FullMoment.Germ.Realization
end
