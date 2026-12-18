import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Representation
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ExactX
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Estimates
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ActionX

noncomputable section
namespace FullMoment.Affine

open Polynomial Finset
variable {I : Type}

lemma vTag_local (π : K) (D : Polynomial K) (f g : Src (I × ℕ) → K)
    (i j : I) (h k : ℕ) (a : K)
    (hp : ∀ v t w, f (((i,h),v),t,w) = a * g (((j,k),v),t,w))
    (r : Fin D.natDegree) (ℓ : ℤ) :
    getS (vTag π D 1 f) (((i,r),h),ℓ) =
      a • getS (vTag π D 1 g) (((j,r),k),ℓ) :=
  normal_component π D f g ((i,h),r) ((j,k),r) ℓ a
    (fun v t w _ => toU_const_on D f g (i,h) (j,k) a hp r v t w)

lemma chainVWProj_local (π : K) (D : Polynomial K) (M : ℕ) (f g : Src (I × ℕ) → K)
    (i j : I) (a : K)
    (hp : ∀ n v t w, f (((i,n),v),t,w) = a * g (((j,n),v),t,w))
    (r : Fin D.natDegree) (h : ℕ) (ℓ : ℤ) :
    chainVWProj π D M f (((i,r),h),ℓ) = a * chainVWProj π D M g (((j,r),h),ℓ) :=
  chainVWProj_component π D M f g (i,r) (j,r) a
    (fun n => toU_const_on D f g (i,n) (j,n) a (hp n) r) h ℓ

lemma chainVWProj_delay (π : K) (D : Polynomial K) (M : ℕ) (f g : Src (I × ℕ) → K)
    (i j : I) (a : K) (m : ℕ)
    (hp : ∀ n v t w, f (((i,n),v),t,w) =
      if n < m then 0 else a * g (((j,n-m),v),t,w))
    (r : Fin D.natDegree) (h : ℕ) (ℓ : ℤ) :
    chainVWProj π D M f (((i,r),h),ℓ) =
      if h < m then 0 else a * chainVWProj π D M g (((j,r),h-m),ℓ) := by
  let u := (((i,r),h),ℓ)
  let v := (((j,r),h-m),ℓ)
  have hz (k : ℕ) (hk : h-k < m) : expTerm π M (vTag π D 1 f) u k = 0 := by
    have hh := vTag_local π D f g i j (h-k) 0 0
      (by intro v t w; rw [hp,ite_eq_left hk,zero_mul]) r (ℓ+((M*k:ℕ):ℤ))
    rw [expTerm,show getS (vTag π D 1 f) (slide M k u) = 0 from
      hh.trans (zero_smul K _),map_zero,smul_zero]
  have hn (k : ℕ) (hk : m ≤ h-k) :
      expTerm π M (vTag π D 1 f) u k = a • expTerm π M (vTag π D 1 g) v k := by
    have hh : getS (vTag π D 1 f) (slide M k u) =
        a • getS (vTag π D 1 g) (slide M k v) :=
      vTag_local π D f g i j (h-k) (h-m-k) a
        (by intro v t w; rw [hp,ite_eq_right (not_lt.mpr hk),
          show h-k-m = h-m-k by omega]) r (ℓ+((M*k:ℕ):ℤ))
    rw [expTerm,expTerm,hh,map_smul,smul_comm]
  change (∑ k ∈ range (h+1), expTerm π M (vTag π D 1 f) u k) 0 =
    if h < m then 0 else a * (∑ k ∈ range (h-m+1), expTerm π M (vTag π D 1 g) v k) 0
  split
  · rw [sum_eq_zero (fun k _ => hz k (by omega))]
    rfl
  rw [← sum_subset (s₁ := range (h-m+1)) (range_mono (by omega))
    (by intro k hk0 hk; rw [mem_range] at hk hk0; exact hz k (by omega))]
  rw [Finset.sum_apply,Finset.sum_apply,Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [hn k (by omega)]
  rfl

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial
variable {I : Type} {d : I → ℕ} {P : BiPoly} {D : Polynomial K} {c : ℕ} {π : K}
  {f : Src (Aux (I × ℕ)) → K}

def projectChain (π : K) (P : BiPoly) (D : Polynomial K) (M : ℕ)
    (f : Src (Aux (I × ℕ)) → K) : StdCore (I × ℕ) P.natDegree D → K :=
  toStd _ D (chainProj π P D M f)

lemma projectChain_delay (π : K) (P : BiPoly) (D : Polynomial K) (M : ℕ)
    (f g : Src (Aux (I × ℕ)) → K) (i j : I) (a : K) (m : ℕ)
    (hp : ∀ n v w y t x, f (((((i,n),v),w),y),t,x) =
      if n < m then 0 else a * g (((((j,n-m),v),w),y),t,x))
    (r : Fin P.natDegree) (s : Fin D.natDegree) (h : ℕ) (ℓ k : ℤ) :
    projectChain π P D M f (((((i,h),r),ℓ),s),k) =
      if h < m then 0 else a * projectChain π P D M g (((((j,h-m),r),ℓ),s),k) := by
  refine chainVWProj_delay π D M (firstProj π P f ∘ shuffleH) (firstProj π P g ∘ shuffleH)
    ((i,r),ℓ) ((j,r),ℓ) a m ?_ s h k
  intro n v t w
  simp only [Function.comp_apply,shuffleH,Equiv.coe_fn_mk,firstProj_cut]
  by_cases hn : n < m
  · have hx : cut (i,n) v w f = 0 := by funext z; simp [cut,hp,hn]
    rw [hx,sourceYProj_zero,ite_eq_left hn]
    rfl
  have hx : cut (i,n) v w f = a • cut (j,n-m) v w g := by
    funext z
    simp [cut,hp,hn]
  rw [hx,sourceYProj_const,ite_eq_right hn]
  rfl

def preEulerH (f : Src (Aux (I × ℕ)) → K) : Src (Aux (I × ℕ)) → K :=
  fun z => (z.1.1.1.1.2:K) * f z

def preChainH (π : K) (M : ℕ) (f : Src (Aux (I × ℕ)) → K) : Src (Aux (I × ℕ)) → K :=
  preEulerH f + π • preHW M f

lemma OC.preEulerH (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) :
    OC (srcDeg (AuxDeg (lineDeg d)) c) (preEulerH f) :=
  hf.diag _ (B := 1) (by norm_num) (fun z => (IsUltrametricDist.norm_natCast_le_one K _).trans
    (by rw [one_mul]; exact le_add_of_nonneg_left (by positivity)))

lemma firstProj_preEulerH (π : K) (P : BiPoly) (f : Src (Aux (I × ℕ)) → K) :
    firstProj π P (preEulerH f) ∘ shuffleH =
      blockScalar (fun p => (p.2:K)) (firstProj π P f ∘ shuffleH) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,r⟩,ℓ⟩,h⟩,v⟩,t,w⟩ := z
  have he : cut (i,h) v w (preEulerH f) = (h:K) • cut (i,h) v w f := rfl
  simp only [Function.comp_apply,shuffleH,Equiv.coe_fn_mk,firstProj_cut,he,sourceYProj_const,
    blockScalar,Pi.smul_apply,smul_eq_mul]

lemma firstProj_preChainH (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) (M : ℕ) :
    firstProj π P (preChainH π M f) ∘ shuffleH =
      chainH π M (firstProj π P f ∘ shuffleH) := by
  have hs : OC (srcDeg (AuxDeg (lineDeg d)) c) (π • preHW M f) := (hf.preHW _).const _
  rw [preChainH,firstProj_add hc he hp hP hπ hf.preEulerH hs,
    firstProj_const,chainH,← firstProj_preHW,← firstProj_preEulerH]
  rfl

theorem projectChain_h (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) (M : ℕ) :
    projectChain π P D M (preChainH π M f) =
      standardHDH π M (projectChain π P D M f) := by
  have hy := hf.firstProj hc he hp hP hπ
  have ht : OC (srcDeg (lineDeg (outDeg d P.natDegree)) 1)
      (firstProj π P f ∘ shuffleH) := hy.select shuffleH 0 (by intro z; rw [shuffleH_deg,add_zero])
  unfold projectChain chainProj
  rw [firstProj_preChainH hc he hp hP hπ hf,chainVWProj_h hd hπ ht,toStd_reducedH]

end FullMoment.Affine
end

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}
    {a : J → K} {W : J → Index (Option (ChainBlock (n+1)))} {z : K}

abbrev fGroup (n : ℕ) := ytx (Option (ChainBlock n))
abbrev fView (x : chainSource n) := asFive (fGroup n) residual x.val
abbrev fRest (n : ℕ) (a : J → K) (W : J → Index (Option (ChainBlock (n+1)))) :=
  reduced (first n) (chainPlusMask (n+1)) {none} a W

open MvPolynomial in
lemma biEval_first (n : ℕ) (A : Affine.BiPoly) :
    rename (blockLoc (0 : Fin (n+1))) (biEval A) =
      biForm (withZ (first n) (fGroup n)) A := by
  induction A using Polynomial.induction_on' with
  | add A B ha hb => rw [map_add,map_add,map_add,ha,hb]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,biEval_C,biEval_X,
      map_mul,map_pow,rename_X,← Polynomial.aeval_algHom_apply,rename_X,map_mul,map_pow]
    have hc : biForm (withZ (first n) (fGroup n)) (Polynomial.C c) =
        Polynomial.aeval (X (base (withZ (first n) (fGroup n)))) c := by
      unfold biForm
      change Polynomial.eval₂ _ _ _ = _
      rw [Polynomial.eval₂_C]
      rfl
    have hx : biForm (withZ (first n) (fGroup n)) Polynomial.X =
        X (minor (withZ (first n) (fGroup n))) := by
      unfold biForm
      change Polynomial.eval₂ _ _ _ = _
      rw [Polynomial.eval₂_X]
    rw [hc,hx]
    rfl

theorem fView_dx (he : phaseForm a W = firstPhase b Δ n M z) (x : chainSource n) :
    fView (fRest n a W (blockLoc 0 1) x) =
      Affine.horizSrc (dworkGamma 3) (Polynomial.derivative (biRoots (liftUni ∘ b)))
        Affine.sX Prod.snd (fView x) := by
  have ht : first n (some (minor (fGroup n))) ∉ chainPlusMask (n+1) := by
    change blockLoc 0 1 ∉ chainPlusMask (n+1)
    simp [blockLoc,chainPlusMask,chainBodyMask,sixMask]
  have hr : first n (some (minor (fGroup n))) ∉ ({none} : Finset _) := by
    change blockLoc 0 1 ∉ ({none} : Finset (Option (ChainBlock (n+1))))
    simp [blockLoc]
  have hh : MvPolynomial.pderiv (first n (some (minor (fGroup n)))) (phaseForm a W) =
      MvPolynomial.X (major (withZ (first n) (fGroup n))) *
        biForm (withZ (first n) (fGroup n)) (Polynomial.derivative (biRoots (liftUni ∘ b))) := by
    change MvPolynomial.pderiv (blockLoc 0 1) (phaseForm a W) = _
    rw [he,firstPhase,fullChain_deriv_of_ne _ _ _ M 0 1 (by decide) (by decide),
      fullSixForm_eq,sixOver_x,map_mul,MvPolynomial.rename_X,biEval_first]
    rfl
  have heq : fRest n a W (blockLoc 0 1) =
      Koszul.direction (trimMask (first n) (chainPlusMask (n+1))) (trimMask (first n) {none}) a
        (fun j => trimIndex (first n) (W j)) (minor (fGroup n)) :=
    trim_rest (first n) (chainPlusMask (n+1)) {none} a W (minor (fGroup n))
  rw [heq]
  exact five_x (first n) (fGroup n) residual ht hr _ hh x.val

lemma fView_oc (hc : 0 < c) (x : chainSource n) :
    Affine.OC (Affine.srcDeg (Affine.AuxDeg (Affine.lineDeg (total (I := ChainBlock n)))) c)
      (fView x) :=
  (oc_asFive (fGroup n) residual (total_line (Equiv.refl _)) hc x.val).mpr x.property

theorem Good.fProj_dx (h : Good (liftUni ∘ b) (liftUni Δ) c)
    (he : phaseForm a W = firstPhase b Δ n M z) (x : chainSource n) :
    Affine.toStd _ (liftUni Δ) (h.chainMap n M (fRest n a W (blockLoc 0 1) x)).val =
      Affine.standardDX (biRoots (liftUni ∘ b)) h.deg h.main
        (Affine.toStd _ (liftUni Δ) (h.chainMap n M x).val) := by
  have hx := fView_oc h.weight x
  change Affine.chainStandard _ _ M (Affine.firstProj _ (biRoots (liftUni ∘ b))
    (fView (fRest n a W (blockLoc 0 1) x))) = _
  rw [fView_dx he,Affine.firstProj_dx h.weight h.deg (Connection.roots_monic _) h.bound
    gamma_norm_three hx,Affine.chainStandard_firstDX h.weight h.deg (Connection.roots_monic _)
    h.bound h.main gamma_norm_three M
    (hx.firstProj h.weight h.deg (Connection.roots_monic _) h.bound gamma_norm_three)]
  rfl

end
end FullMoment.Forms.Slots

noncomputable section
namespace FullMoment.Affine

open Polynomial
variable {I : Type} {d : I → ℕ} {P : BiPoly} {D : Polynomial K} {c : ℕ} {π : K}
  {f g : Src (Aux (I × ℕ)) → K}

lemma OC.shuffled (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) :
    OC (srcDeg (lineDeg (outDeg d P.natDegree)) 1) (FullMoment.Affine.firstProj π P f ∘ shuffleH) :=
  (hf.firstProj hc he hp hP hπ).select shuffleH 0 (by intro z; rw [shuffleH_deg,add_zero])

lemma projectChain_add (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f)
    (hg : OC (srcDeg (AuxDeg (lineDeg d)) c) g) (M : ℕ) :
    projectChain π P D M (f+g) = projectChain π P D M f + projectChain π P D M g := by
  unfold projectChain chainProj
  rw [firstProj_add hc he hp hP hπ hf hg,
    show (firstProj π P f + firstProj π P g) ∘ shuffleH =
      (firstProj π P f ∘ shuffleH) + (firstProj π P g ∘ shuffleH) from rfl,
    chainVWProj_add hd hπ M (hf.shuffled hc he hp hP hπ) (hg.shuffled hc he hp hP hπ)]
  rfl

lemma projectChain_smul (π : K) (P : BiPoly) (D : Polynomial K) (M : ℕ)
    (a : K) (f : Src (Aux (I × ℕ)) → K) :
    projectChain π P D M (a • f) = a • projectChain π P D M f := by
  unfold projectChain chainProj
  rw [firstProj_const,show (a • firstProj π P f) ∘ shuffleH =
    a • (firstProj π P f ∘ shuffleH) from rfl,chainVWProj_const]
  rfl

lemma projectChain_poly (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f) (M : ℕ) (A : Polynomial K) :
    projectChain π P D M (baseMul A f) = plainPoly hd A (projectChain π P D M f) := by
  unfold projectChain chainProj
  rw [firstProj_baseMul hc he hp hP hπ hf,
    show (baseMul A (firstProj π P f)) ∘ shuffleH =
      baseMul A (firstProj π P f ∘ shuffleH) from rfl,
    chainVWProj_poly hd hπ M (hf.shuffled hc he hp hP hπ),toStd_poly]

def rowMove (op : I → Option I) (a : I → K) (m : ℕ)
    (f : Src (Aux (I × ℕ)) → K) : Src (Aux (I × ℕ)) → K := fun z =>
  let i := z.1.1.1.1.1
  let n := z.1.1.1.1.2
  (op i).elim 0 fun j => if n < m then 0 else a i * f
    (((((j,n-m),z.1.1.1.2),z.1.1.2),z.1.2),z.2)

def stdMove {e : ℕ} (op : I → Option I) (a : I → K) (m : ℕ)
    (q : StdCore (I × ℕ) e D → K) : StdCore (I × ℕ) e D → K := fun z =>
  let i := z.1.1.1.1.1
  let n := z.1.1.1.1.2
  (op i).elim 0 fun j => if n < m then 0 else a i * q
    (((((j,n-m),z.1.1.1.2),z.1.1.2),z.1.2),z.2)

lemma projectChain_move (π : K) (P : BiPoly) (D : Polynomial K) (M : ℕ)
    (op : I → Option I) (a : I → K) (m : ℕ) (f : Src (Aux (I × ℕ)) → K) :
    projectChain π P D M (rowMove op a m f) =
      stdMove op a m (projectChain π P D M f) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,h⟩,r⟩,ℓ⟩,s⟩,k⟩ := z
  cases hy : op i with
  | none =>
    have hz := projectChain_delay π P D M (rowMove op a m f) f i i 0 0
      (by intro n v w y t x; simp [rowMove,hy]) r s h ℓ k
    simpa [stdMove,hy] using hz
  | some j =>
    have hz := projectChain_delay π P D M (rowMove op a m f) f i j (a i) m
      (by intro n v w y t x; simp [rowMove,hy]) r s h ℓ k
    simpa [stdMove,hy] using hz

end FullMoment.Affine
end

namespace FullMoment.Affine
open Polynomial FullMoment.Forms.Koszul
open scoped Classical
noncomputable section

variable {I : Type} {e : ℕ} {D : Polynomial K}

def embedChain (d : I → ℕ) (e : ℕ) (D : Polynomial K) :
    oc (xDeg (lineDeg d) e D) →ₗ[K] oc (tagDeg (outDeg d e) D) where
  toFun u := ⟨fromStd e D (embed u.val), (OC.embed u.property).fromStd⟩
  map_add' u v := by
    apply Subtype.ext
    change fromStd _ D (embed (u.val + v.val)) = _
    rw [embed_add]
    rfl
  map_smul' a u := by
    apply Subtype.ext
    change fromStd _ D (embed (a • u.val)) = _
    rw [embed_const]
    rfl

lemma toStd_inj : Function.Injective (toStd (I := I) e D) :=
  fun _ _ h => congrArg (fromStd e D) h

variable {d : I → ℕ} {P : BiPoly} {he : 0 < P.natDegree} {hd : Mono D}

lemma ExactX.complement_chain (h : ExactX (lineDeg d) P he hd)
    {F : Module.End K (oc (tagDeg (outDeg d P.natDegree) D))}
    (hF : ∀ x, toStd _ D (F x).val = standardDX P he hd (toStd _ D x.val)) :
    Complement F (embedChain d P.natDegree D) := by
  constructor
  · intro x
    obtain ⟨f,v,hf,hv,hx⟩ := h.onto _ x.property.toStd
    let u : oc (tagDeg (outDeg d P.natDegree) D) := ⟨fromStd _ D f,hf.fromStd⟩
    refine ⟨u,⟨v,hv⟩,Subtype.ext (toStd_inj ?_)⟩
    change toStd _ D (F u).val + embed v = _
    rw [hF]
    exact hx
  · intro u v hx
    have heq : toStd _ D (F u).val + embed v.val = 0 :=
      congrArg (fun x => toStd _ D x.val) hx
    rw [hF] at heq
    obtain ⟨h₁,h₂⟩ := h.zero _ _ u.property.toStd v.property heq
    exact ⟨Subtype.ext (toStd_inj h₁),Subtype.ext h₂⟩

end
end FullMoment.Affine

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}
    {a : J → K} {W : J → Index (Option (ChainBlock (n+1)))} {z : K}

abbrev afterFirstX (n : ℕ) :=
  (rest (first n)).erase (blockLoc 0 1)

abbrev dropChainX (n : ℕ) (b : ι → Poly) (Δ : Poly) :=
  Affine.embedChain (total (I := ChainBlock n)) (biRoots (liftUni ∘ b)).natDegree (liftUni Δ)

lemma first_mem_x (n : ℕ) : blockLoc 0 1 ∈ rest (first n) := by
  simp [rest,afterV,afterY,afterZ,first_loc,blockLoc]

theorem Good.firstBlock_X (h : Good (liftUni ∘ b) (liftUni Δ) c)
    (e : Order (Option (ChainBlock (n+1)))) (hM : 0 < M)
    (he : phaseForm a W = firstPhase b Δ n M z)
    (hx : Affine.ExactX (Affine.lineDeg (total (I := ChainBlock n)))
      (biRoots (liftUni ∘ b)) h.deg h.main) :
    ∃ (E : Option (ChainBlock (n+1)) → Module.End K (chainSpace n b Δ))
      (u : Koszul.Complement (E (blockLoc 0 1)) (dropChainX n b Δ)),
      Koszul.Reduces univ (Koszul.direction (chainPlusMask (n+1)) {none} a W)
        (afterFirstX n) (Koszul.reducedOp E u) 5 ∧
      (∀ x, Affine.toStd _ (liftUni Δ) (E (blockLoc 0 1) x).val =
        Affine.standardDX (biRoots (liftUni ∘ b)) h.deg h.main
          (Affine.toStd _ (liftUni Δ) x.val)) ∧
      ∀ i ∈ rest (first n), ∀ x : chainSource n,
        E i (h.chainMap n M x) = h.chainMap n M (fRest n a W i x) := by
  obtain ⟨E,hE,hact⟩ := h.firstBlock e hM he
  have hfx (x : chainSpace n b Δ) : Affine.toStd _ (liftUni Δ) (E (blockLoc 0 1) x).val =
      Affine.standardDX (biRoots (liftUni ∘ b)) h.deg h.main
        (Affine.toStd _ (liftUni Δ) x.val) := by
    obtain ⟨y,rfl⟩ := h.chainMap_surj n M x
    rw [hact _ (first_mem_x n)]
    exact h.fProj_dx he y
  have u := hx.complement_chain (F := E (blockLoc 0 1)) hfx
  have hflat := hE.flat (Koszul.direction_flat (chainPlusMask (n+1)) {none} a W e)
  have hs := u.step hflat (first_mem_x n)
  refine ⟨E,u,?_,hfx,hact⟩
  convert hE.trans hs.reduces using 1
  ext i
  simp [afterFirstX]

end
end FullMoment.Forms.Slots
