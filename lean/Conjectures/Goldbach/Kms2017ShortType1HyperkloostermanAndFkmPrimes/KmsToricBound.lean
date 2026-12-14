import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsJoin

/- Chain together copies by Fourier pairings, as in the tensor argument
described by D. Zhang (arXiv 2611.30749). The face projection controls
power traces. Letting the chain length grow gives the square-root bound. -/

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open scoped ComplexConjugate
variable {I X K : Type} [Fintype I] [DecidableEq I] [Fintype X] [Field K] [Fintype K]

def pairing (ψ : AddChar K ℂ) (x y : I → K) : ℂ := ψ (∑ i, x i * y i)

open scoped Classical in
lemma pair_orthogonal {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (x y : I → K) :
    ∑ z, pairing ψ x z * conj (pairing ψ y z) =
      if x = y then (Fintype.card K : ℂ) ^ Fintype.card I else 0 := by
  by_cases h : x = y
  · subst y
    simp [pairing,Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hg (z : I → K) : pairing ψ x z * conj (pairing ψ y z) =
      ∏ j, ψ ((x j - y j) * z j) := by
    rw [pairing,pairing,← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,
      ← sub_eq_add_neg,← sum_sub_distrib,char_sum]
    exact prod_congr rfl fun j _ => by rw [sub_mul]
  simp only [hg]
  rw [← Fintype.prod_sum (fun j (a : K) => ψ ((x j - y j) * a))]
  apply prod_eq_zero (mem_univ i)
  exact AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) (sub_ne_zero.mpr hi))

def synthesize (ψ : AddChar K ℂ) (u : X → I → K) (f : X → ℂ) (z : I → K) :=
  ∑ x, f x * pairing ψ (u x) z

lemma synth_energy {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    {u : X → I → K} (hu : Function.Injective u) (f : X → ℂ) :
    ∑ z, ‖synthesize ψ u f z‖ ^ 2 = (Fintype.card K : ℝ)^Fintype.card I * ∑ x, ‖f x‖ ^ 2 := by
  classical
  have hp (x : X) : ∑ z, pairing ψ (u x) z * conj (synthesize ψ u f z) =
      conj (f x) * (Fintype.card K : ℂ)^Fintype.card I := by
    simp only [synthesize,map_sum,map_mul,mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm (pairing ψ (u x) _) (conj _), ← mul_sum, pair_orthogonal hψ]
    simp [hu.eq_iff]
  have ht : (∑ z, synthesize ψ u f z * conj (synthesize ψ u f z)) =
      (Fintype.card K : ℂ)^Fintype.card I * ∑ x, f x * conj (f x) := by
    calc
      _ = ∑ z, ∑ x, f x * (pairing ψ (u x) z * conj (synthesize ψ u f z)) := by
        simp only [synthesize,sum_mul,mul_assoc]
      _ = _ := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, hp]
        ring
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at ht
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow] using ht

def Contractive (N : ℝ) (T : X → X → ℂ) : Prop :=
  ∀ f : X → ℂ, (∑ y, ‖∑ x, f x * T x y‖^2) ≤ N * ∑ x, ‖f x‖^2

lemma restricted_fourier {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) {u v : X → I → K}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Contractive ((Fintype.card K : ℝ)^Fintype.card I) (fun x y => pairing ψ (u x) (v y)) := by
  classical
  intro f
  rw [← synth_energy hψ hu]
  change (∑ y, ‖synthesize ψ u f (v y)‖^2) ≤ _
  rw [← sum_image (f:=fun z => ‖synthesize ψ u f z‖^2) hv.injOn]
  exact sum_le_univ_sum_of_nonneg fun z => sq_nonneg _

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {X : Type} [Fintype X] {t : ℕ}

lemma norm_sum_sq (f : X → ℂ) :
    ‖∑ x, f x‖ ^ 2 ≤ (Fintype.card X : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1:ℝ)) (fun x => ‖f x‖)

def pathSum (T : X → X → ℂ) (w : Fin (t+1) → X → ℂ) (f : X → ℂ) :=
  ∑ y : Fin (t+1) → X, f (y 0) * (∏ i, w i (y i)) *
    ∏ i : Fin t, T (y i.castSucc) (y i.succ)

lemma pathSum_succ (T : X → X → ℂ) (w : Fin (t+2) → X → ℂ) (f : X → ℂ) :
    pathSum T w f = pathSum T (fun i => w i.succ) (fun z => ∑ x, f x * w 0 x * T x z) := by
  rw [pathSum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+2) => X)),
    Fintype.sum_prod_type,sum_comm,pathSum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_succ (n:=t), Fin.prod_univ_succ (n:=t+1)]
  simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
    Fin.castSucc_zero,← Fin.succ_castSucc]
  ring

lemma path_bound (T : X → X → ℂ) {N : ℝ} (hn : 0 ≤ N) (hc : (Fintype.card X : ℝ) ≤ N)
    (ht : Contractive N T) (w : Fin (t+1) → X → ℂ) (hw : ∀ i x, ‖w i x‖ = 1) (f : X → ℂ) :
    ‖pathSum T w f‖ ^ 2 ≤ N ^ (t+1) * ∑ x, ‖f x‖ ^ 2 := by
  induction t generalizing f with
  | zero =>
    rw [pathSum]
    apply (norm_sum_sq _).trans
    rw [pow_one]
    have he : Fintype.card (Fin 1 → X) = Fintype.card X := by simp
    rw [he]
    refine mul_le_mul_of_nonneg_right hc (by positivity) |>.trans ?_
    apply mul_le_mul_of_nonneg_left _ hn
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) X).symm]
    exact le_of_eq (sum_congr rfl fun x _ => by simp [hw])
  | succ t ih =>
    rw [pathSum_succ]
    refine (ih _ (fun i => hw i.succ) _).trans ?_
    rw [pow_succ N (t+1),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [norm_mul,hw] using ht (fun x => f x * w 0 x)

lemma chain_bound (T : X → X → ℂ) {N : ℝ} (hn : 0 ≤ N) (hc : (Fintype.card X : ℝ) ≤ N)
    (ht : Contractive N T) (w : Fin (t+1) → X → ℂ) (hw : ∀ i x, ‖w i x‖ = 1) :
    ‖∑ y : Fin (t+1) → X, (∏ i, w i (y i)) *
      ∏ i : Fin t, T (y i.castSucc) (y i.succ)‖ ^ 2 ≤ N ^ (t+2) := by
  have hh := path_bound T hn hc ht w hw (fun _ => 1)
  simp only [pathSum,one_mul,norm_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  rw [pow_succ N (t+1)]
  exact hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I R J E K : Type} [Fintype I] [Field K] [Fintype R] [Fintype J] [Fintype E]

lemma laurent_zero (x : I → Kˣ) : laurent 0 x = 1 := by simp [laurent,monVal]

lemma laurent_plus (v w : Lat I) (x : I → Kˣ) :
    laurent (v+w) x = laurent v x * laurent w x :=
  monVal_add _ _ _ (fun i => (x i).ne_zero)

lemma laurent_pow (m : ℕ) (v : Lat I) (x : I → Kˣ) :
    laurent (m • v) x = laurent v x ^ m := monVal_scale _ _ _

lemma laurent_tower (k : ℤ) (v : Lat I) (x : Option I → Kˣ) :
    laurent (tower k v) x = (x none : K)^k * laurent v (x ∘ some) := by
  rw [laurent,monVal,Fintype.prod_option]
  rfl

namespace Label
variable [DecidableEq R]

lemma laurent_block (r : R) (v : Lat I) (x : R × I → Kˣ) :
    laurent (block r v) x = laurent v (fun i => x (r,i)) := by
  rw [laurent,monVal,Fintype.prod_prod_type,prod_eq_single_of_mem r (mem_univ _)]
  · simp [laurent,monVal,block]
  exact fun s _ hs => by simp [block,hs]

lemma plain_phase (e : J → Lat I) (c : J → K) (x : R × I → Kˣ) :
    phase (plain (E:=E) e) (lows c) x =
      ∑ r, phase e c (fun i => x (r,i)) := by
  rw [phase,sum_family]
  change 0 * _ + ((∑ r, ∑ j, c j * laurent (block r (e j)) x) +
    ((∑ _r : R, ∑ _j : J, (0:K) * laurent 0 x) + ∑ _ : E, (0:K) * laurent 0 x)) = _
  simp [laurent_block,phase]

lemma plain_power [Fintype Kˣ] [DecidableEq I] (R E : Type) [Fintype R] [DecidableEq R]
    [Fintype E] (e : J → Lat I) (c : J → K) (ψ : AddChar K ℂ) :
    torusSum (plain (R:=R) (E:=E) e) (lows c) ψ = torusSum e c ψ ^ Fintype.card R := by
  have he : torusSum e c ψ ^ Fintype.card R =
      ∏ _ : R, ∑ x : I → Kˣ, ψ (phase e c x) := by simp [torusSum]
  rw [he,Fintype.prod_sum,torusSum]
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ fun x => ?_
  rw [plain_phase,char_sum]
  rfl

def diagonal (e : J → Lat I) (c : J → K) (d : J → ℕ) (h : K) (x : I → Kˣ) :=
  phase e c x + ∑ j, h * laurent (d j • e j) x

def rowAt (x : Option (R × I) → Kˣ) (r : R) (i : I) := x (some (r,i))

def valueAt (e : J → Lat I) (x : R → I → Kˣ) (j : R × J) :=
  laurent (e j.2) (x j.1)

lemma joined_phase (e : J → Lat I) (D : R → J → ℕ) (a b : E → R × J)
    (c : J → K) (x : Option (R × I) → Kˣ) :
    phase (joined e D a b) (highs c) x =
      (x none:K)^2 + ((∑ r, diagonal e c (D r) (x none) (rowAt x r)) +
      ∑ k, (x none:K) * (valueAt e (rowAt x) (a k) * valueAt e (rowAt x) (b k))) := by
  rw [phase,sum_family]
  simp only [joined,highs,low,high,edge,family,Option.elim_none,Option.elim_some,
    Sum.elim_inl, Sum.elim_inr, Function.uncurry_apply_pair,Pi.one_apply,one_mul,
    laurent_tower,laurent_zero,mul_one,zpow_zero,zpow_one,laurent_plus,laurent_pow,
    laurent_block,diagonal,phase,valueAt,Function.comp_apply,sum_add_distrib]
  simp [add_assoc]
  rfl

end Label

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J K : Type} [Fintype I] [Field K]
  {e : J → Lat I} {t : ℕ}

def coordinates (e : J → Lat I) (b : I → J) (x : I → Kˣ) (i : I) := laurent (e (b i)) x

def ToricCoords (e : J → Lat I) (b : I → J) :=
  ∀ (K : Type) [Field K], Function.Injective (coordinates (K:=K) e b)

namespace Label
def fromEdge (b : I → J) (j : Fin t × I) : Fin (t+1) × J := (j.1.castSucc,b j.2)
def toEdge (b : I → J) (j : Fin t × I) : Fin (t+1) × J := (j.1.succ,b j.2)

def pathPhase [Fintype J] (e : J → Lat I) (D : Fin (t+1) → J → ℕ)
    (b : I → J) (c : J → K) (h : K) (x : Fin (t+1) → I → Kˣ) :=
  h^2 + ((∑ r, diagonal e c (D r) h (x r)) +
    ∑ k : Fin t × I, h * (valueAt e x (fromEdge b k) * valueAt e x (toEdge b k)))

lemma path_phase [Fintype J] (D : Fin (t+1) → J → ℕ) (b : I → J) (c : J → K)
    (h : K) (x : Fin (t+1) → I → Kˣ) (ψ : AddChar K ℂ) :
    ψ (pathPhase e D b c h x) = ψ (h^2) *
      ((∏ r, ψ (diagonal e c (D r) h (x r))) *
      ∏ k : Fin t, pairing ψ (fun i => h * coordinates e b (x k.castSucc) i)
        (coordinates e b (x k.succ))) := by
  rw [pathPhase,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,char_sum,
    Fintype.sum_prod_type,char_sum]
  simp only [pairing,mul_assoc,coordinates,fromEdge,toEdge,valueAt]

variable [Fintype Kˣ] [Fintype K] [DecidableEq I] [Fintype J]

omit [Fintype K] in
lemma joined_split (D : Fin (t+1) → J → ℕ) (b : I → J) (c : J → K) (ψ : AddChar K ℂ) :
    torusSum (joined e D (fromEdge b) (toEdge b)) (highs c) ψ =
      ∑ h : Kˣ, ∑ x : Fin (t+1) → I → Kˣ, ψ (pathPhase e D b c h x) := by
  let f : (Option (Fin (t+1) × I) → Kˣ) ≃ Kˣ × (Fin (t+1) → I → Kˣ) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.curry _ _ _))
  rw [torusSum, ← Fintype.sum_prod_type (fun u : Kˣ × (Fin (t+1) → I → Kˣ) =>
    ψ (pathPhase e D b c u.1 u.2))]
  refine Fintype.sum_equiv f _ _ fun x => ?_
  rw [joined_phase]
  rfl

lemma path_bound_sq (D : Fin (t+1) → J → ℕ) {b : I → J} (hb : ToricCoords e b)
    (c : J → K) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) (h : Kˣ) :
    ‖∑ x : Fin (t+1) → I → Kˣ, ψ (pathPhase e D b c h x)‖ ^ 2 ≤
      ((Fintype.card K : ℝ)^Fintype.card I)^(t+2) := by
  let T := fun x y => pairing ψ (fun i => (h:K) * coordinates e b x i) (coordinates e b y)
  let w := fun r x => ψ (diagonal e c (D r) h x)
  have hv : Function.Injective (coordinates (K:=K) e b) := hb K
  have hu : Function.Injective (fun x i => (h:K) * coordinates e b x i) :=
    fun _ _ hxy => hv (funext fun i => mul_left_cancel₀ h.ne_zero (congrFun hxy i))
  have hc : (Fintype.card (I → Kˣ) : ℝ) ≤ (Fintype.card K : ℝ)^Fintype.card I := by
    have hh := Fintype.card_le_of_injective _ hv
    rw [Fintype.card_fun (β:=K)] at hh
    exact_mod_cast hh
  simp_rw [path_phase]
  rw [← mul_sum, norm_mul, AddChar.norm_apply, one_mul]
  exact chain_bound T (by positivity) hc (restricted_fourier hψ hu hv) w
    (fun _ _ => AddChar.norm_apply _ _)

lemma joined_bound (D : Fin (t+1) → J → ℕ) {b : I → J} (hb : ToricCoords e b)
    (c : J → K) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) :
    ‖torusSum (joined e D (fromEdge b) (toEdge b)) (highs c) ψ‖^2 ≤
      (Fintype.card K : ℝ)^tensorExp (Fintype.card I) (t+1) := by
  rw [joined_split]
  apply (norm_sum_sq _).trans
  have hu : (Fintype.card Kˣ : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_le_of_injective (Units.val : Kˣ → K) Units.val_injective
  refine (mul_le_mul hu (sum_le_sum (fun h _ => path_bound_sq D hb c hψ h))
    (by exact sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,tensorExp,pow_add (Fintype.card K:ℝ),pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity))
    (by positivity))
  rw [← mul_assoc,mul_comm,sq]

end Label

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {p n m : ℕ} [Fact p.Prime]

def base (c : J → ZMod p) : J → FF p := algebraMap (ZMod p) (FF p) ∘ c

def extMap (p m : ℕ) [Fact p.Prime] : ZMod p →+* FqSubfield p 1 m :=
  algebraMap (ZMod p) (FqSubfield p 1 m)

omit [Fintype J] in
lemma ext_base (c : J → ZMod p) (m : ℕ) :
    overlineCoeff (extMap p m ∘ c) = base c := by
  have he : (FqSubfield p 1 m).subtype.comp (extMap p m) = algebraMap (ZMod p) (FF p) :=
    Subsingleton.elim _ _
  exact funext fun j => DFunLike.congr_fun he (c j)

omit [Fintype J] in
lemma defined_base (c : J → ZMod p) : DefinedOver (base c) 1 := by
  intro i
  simp [base,← map_pow]

lemma sumChar_ne (p m : ℕ) [Fact p.Prime] : sumChar p 1 m ≠ 1 :=
  canonicalAddChar_ne_one p 1 m _ (expTwoPiI_ne_one (Fact.out : p.Prime).one_lt)

lemma ext_char (x : ZMod p) : sumChar p 1 1 (extMap p 1 x) = ZMod.stdAddChar x := by
  have ht : fqTrace p 1 1 (extMap p 1 x) = x := by
    apply (algebraMap (ZMod p) (FF p)).injective
    have he : (extMap p 1 x).val = algebraMap (ZMod p) (FF p) x :=
      congrFun (ext_base (fun _ : Unit => x) 1) ()
    rw [algebraMap_fqTrace]
    simpa using he
  rw [sumChar, canonicalAddChar_apply,ht,expTwoPiI,← Complex.exp_nat_mul]
  have hz : ZMod.stdAddChar ((x.val:ℤ) : ZMod p) = ZMod.stdAddChar x := by simp
  rw [← hz,ZMod.stdAddChar_coe,Int.cast_natCast]
  congr 1
  ring

def extEquiv (p : ℕ) [Fact p.Prime] : ZMod p ≃+* FqSubfield p 1 1 :=
  RingEquiv.ofBijective (extMap p 1) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(extMap p 1).injective,by rw [ZMod.card,card_fqSubfield p 1 1 le_rfl le_rfl];simp⟩)

lemma ext_torus (e : J → Lat I) (c : J → ZMod p) :
    torusSum e (extMap p 1 ∘ c) (sumChar p 1 1) = torusSum e c ZMod.stdAddChar := by
  symm
  let h := (extEquiv p).toMulEquiv
  let f : (I → (ZMod p)ˣ) ≃ (I → (FqSubfield p 1 1)ˣ) :=
    Equiv.arrowCongr (Equiv.refl I) (Units.mapEquiv h).toEquiv
  refine Fintype.sum_equiv f _ _ fun x => ?_
  rw [← ext_char]
  congr 1
  simp only [phase,laurent,monVal,map_sum,map_mul,map_prod,map_zpow₀]
  rfl

variable {e : J → Lat I} {τ : Fin n ≃ J} {c : J → ZMod p}

lemma Model.ext_norm (R : Model e τ (base c)) {σ : ℂ_[p] →+* ℂ}
    (hσ : σ (dworkTheta p 1) = expTwoPiI p) (hm : 1 ≤ m) :
    ‖torusSum e (extMap p m ∘ c) (sumChar p 1 m)‖ = ‖(σ.mapMatrix (R.mat le_rfl) ^ m).trace‖ :=
  R.norm_complex hσ le_rfl (defined_base c) le_rfl hm hm rfl _ (ext_base _ m)

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {p n : ℕ} [Fact p.Prime] {e : J → Lat I} {g : J → Lat (Option I)}
  {c d : J → ZMod p}

lemma Smooth.model (h : Smooth e c) (he : FullRank e) (τ : Fin n ≃ J) :
    Nonempty (Model e τ (base c)) :=
  model_exists τ he (h.non_degenerate
    ((padicResidueLift p).comp (algebraMap (ZMod p) (FF p))))

omit [Fintype J] [Fintype I] [DecidableEq I] in
lemma OnFace.base_map (h : OnFace g c d) : OnFace g (base c) (base d) := by
  intro j
  simp only [base, Function.comp_apply, h j, apply_ite (algebraMap (ZMod p) (FF p)),map_zero]

lemma projection_bound (he : FullRank e) (hg : FullRank g)
    (hf : Face e g) (hc : OnFace g c d) (hs : Smooth e c) (ht : Smooth g d)
    {v : ℝ} (hv : 0 < v)
    (hh : ∀ m : ℕ, 1 ≤ m →
      ‖torusSum g (extMap p m ∘ d) (sumChar p 1 m)‖^2 ≤ v^m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ‖torusSum e (extMap p m ∘ c) (sumChar p 1 m)‖^2 ≤ C * v^m := by
  classical
  let τ := (Fintype.equivFin J).symm
  obtain ⟨R⟩ := hs.model he τ
  obtain ⟨T⟩ := ht.model hg τ
  obtain ⟨σ,hσ⟩ := compatible_embedding p
  obtain ⟨P,hp,hq⟩ := hf.complex_factor R T hc.base_map le_rfl
    (defined_base c) (defined_base d) σ
  refine ⟨(Fintype.card R.S:ℝ)^2,sq_nonneg _,fun m hm => ?_⟩
  rw [R.ext_norm hσ hm]
  apply square_factor _ _ P hp hq hv
  intro k hk
  rw [← T.ext_norm hσ hk]
  exact hh k hk

lemma Smooth.square_root (hs : Smooth e c) (he : FullRank e) (D : ℕ)
    (hd : ∀ j i, |e j i| ≤ D)
    (h : ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ‖torusSum e (extMap p m ∘ c) (sumChar p 1 m)‖^(2*(t+1)) ≤
        C * ((p:ℝ)^tensorExp (Fintype.card I) (t+1))^m) :
    ‖torusSum e c ZMod.stdAddChar‖ ≤ (dimCap I D:ℝ) * Real.sqrt ((p:ℝ)^Fintype.card I) := by
  classical
  obtain ⟨M⟩ := hs.model he (Fintype.equivFin J).symm
  obtain ⟨σ,hσ⟩ := compatible_embedding p
  have hg : Growth p (Fintype.card I) (σ.mapMatrix (M.mat le_rfl)) := by
    intro t ht
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    obtain ⟨C,hc,hh⟩ := h k
    refine ⟨1,C,le_rfl,hc,fun m hm => ?_⟩
    rw [one_mul,← M.ext_norm hσ hm,pow_one]
    exact hh m hm
  rw [← ext_torus, M.ext_norm hσ le_rfl,pow_one]
  exact (hg.trace_le (Fact.out : p.Prime).pos).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast M.bound D hd) (by positivity))

end KmsFkm.Toric

end
end

section
open Finset Filter Dwork
noncomputable section
namespace KmsFkm.Toric

open Label

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {p t : ℕ} [Fact p.Prime] {e : J → Lat I} {c : J → ZMod p}

lemma tensor_bound {b : I → J} (hb : ToricCoords e b) (he : FullRank e)
    (hs : Smooth e c) (s : Supply p e) (hp : 2 < p) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ‖torusSum e (extMap p m ∘ c) (sumChar p 1 m)‖^(2*(t+1)) ≤
        C * ((p:ℝ)^tensorExp (Fintype.card I) (t+1))^m := by
  classical
  obtain ⟨D,hD⟩ := chosen_exists (Fin (t+1)) (by omega : 0 < p) s.δ s.pool
  let E := Fin t × I
  let l : E → Fin (t+1) × J := fromEdge b
  let r : E → Fin (t+1) × J := toEdge b
  let n := tensorExp (Fintype.card I) (t+1)
  have hv : 0 < (p:ℝ)^n := by positivity
  have hh (m : ℕ) (hm : 1 ≤ m) :
      ‖torusSum (joined e D l r) (extMap p m ∘ highs c) (sumChar p 1 m)‖^2 ≤
        ((p:ℝ)^n)^m := by
    have hc : extMap p m ∘ (highs c : Labels (Fin (t+1)) J E → ZMod p) =
        highs (extMap p m ∘ c) := by
      funext j
      rcases j with _|(_|(_|_)) <;>
        simp [highs,family,Function.comp_def,Function.uncurry]
    rw [hc]
    have ht := joined_bound D hb (extMap p m ∘ c) (sumChar_ne p m)
    rw [card_fqSubfield _ _ _ le_rfl hm,one_mul,Nat.cast_pow,pow_right_comm] at ht
    exact ht
  obtain ⟨C,hC,h⟩ := projection_bound (plain_full (Fin (t+1)) E he)
    (joined_full D l r he) (joined_face e D l r) (joined_coeff e D l r c)
    (plain_smooth _ _ hs) (joined_smooth hp hs s hD l r) hv hh
  refine ⟨C,hC,fun m hm => ?_⟩
  have ht := h m hm
  have hc : extMap p m ∘ (lows c : Labels (Fin (t+1)) J E → ZMod p) =
      lows (extMap p m ∘ c) := by
    funext j
    rcases j with _|(_|(_|_)) <;>
      simp [lows,family,Function.comp_def,Function.uncurry]
  rw [hc,plain_power,Fintype.card_fin,norm_pow,← pow_mul,Nat.mul_comm (t+1) 2] at ht
  exact ht

/-- A square-root estimate uniform in smooth coefficients, with an exceptional-prime
    threshold depending only on the original set of exponents. -/
theorem toric_bound {b : I → J} (hb : ToricCoords e b) (he : FullRank e)
    (D : ℕ) (hd : ∀ j i, |e j i| ≤ D) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p → ∀ c : J → ZMod p, Smooth e c →
      ‖torusSum e c ZMod.stdAddChar‖ ≤ (dimCap I D:ℝ) * Real.sqrt ((p:ℝ)^Fintype.card I) := by
  obtain ⟨N,hN⟩ := supply_exists e
  refine ⟨max 2 N,?_⟩
  intro p _ hp c hs
  obtain ⟨hp',hl⟩ := max_lt_iff.mp hp
  obtain ⟨s⟩ := hN p hl
  exact hs.square_root he D hd (tensor_bound hb he hs s hp')

end KmsFkm.Toric

end
end
