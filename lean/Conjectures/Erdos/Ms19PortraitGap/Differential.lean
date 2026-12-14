import Conjectures.Erdos.Ms19PortraitGap.FunctionField
import Conjectures.Erdos.Ms19PortraitGap.Patches

/-!
The same basis dc / ((multiplier - 1) * tail derivative) works at
finite and infinite places. The last chart uses dlog ((p+1)/p).
-/

noncomputable section
namespace Portrait
open Module IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry (dlog)
open scoped Classical

variable {K : Type} [Field K] [CharZero K] {c z p : K} {t n : ℕ}

lemma it_diff (c z : K) (i : ℕ) :
    KaehlerDifferential.D ℚ K (it c z i) = mult (it c z) i • KaehlerDifferential.D ℚ K z + drive (it c z) i • KaehlerDifferential.D ℚ K c := by
  induction i with
  | zero => simp [drive]
  | succ i ih =>
    rw [it_succ,map_add,Derivation.leibniz_pow,ih,mult_succ,drive]
    norm_num
    module

lemma cycle_diff (h : it c p n = p) :
    (mult (it c p) n - 1) • KaehlerDifferential.D ℚ K p = -(drive (it c p) n • KaehlerDifferential.D ℚ K c) := by
  have e := it_diff c p n
  rw [h] at e
  rw [sub_smul,one_smul]
  conv_lhs => rhs; rw [e]
  abel

lemma tail_diff (h : Marked c z p t n) :
    jacC c z p t n • KaehlerDifferential.D ℚ K z = signedZ c z p t n • KaehlerDifferential.D ℚ K c := by
  have e := cycle_diff h.ret
  rw [signedZ,jacC,jacZ,tailJac]
  split
  next he =>
    rcases he with ⟨rfl,rfl⟩
    simpa [drive] using e
  next he =>
    have u := it_diff c z t
    rw [h.tail.resolve_left he,map_neg] at u
    rw [mul_smul,eq_sub_of_add_eq u.symm,smul_sub,smul_neg,e,neg_neg,sub_smul (drive (it c p) n),
      mul_smul]

lemma infinity_diff (h : Marked c z p t n) (u : (p+1)/p ≠ 0) :
    jacC c z p t n • dlog ℚ ((p+1)/p) = jacInf c z p t n • KaehlerDifferential.D ℚ K c := by
  have hp : p ≠ 0 := fun e => u (by rw [e,div_zero])
  have hq : p+1 ≠ 0 := fun e => u (by rw [e,zero_div])
  have eq : KaehlerDifferential.D ℚ K ((p+1)/p) = -(p⁻¹^2) • KaehlerDifferential.D ℚ K p := by
    rw [add_div,div_self hp,one_div,map_add,Derivation.map_one_eq_zero,zero_add,
      Derivation.leibniz_inv]
  rw [jacC,mul_comm _ (mult _ t),mul_smul,dlog,eq,smul_comm (mult _ n - 1),
    smul_comm (mult _ n - 1),cycle_diff h.ret]
  simp only [smul_neg,neg_smul,neg_neg]
  simp only [smul_smul,jacInf]
  congr 1
  field_simp

lemma log_patch (h : Marked c z p t n) (a : ↥(patches c z p t n)) :
    jacC c z p t n • dlog ℚ a.val.1 = a.val.2 • KaehlerDifferential.D ℚ K c := by
  rcases a with ⟨a,ha⟩
  rcases mem_patches.mp ha with ⟨e,hu,_⟩
  have aff (x y w : K) (he : jacC c z p t n • KaehlerDifferential.D ℚ K x = w • KaehlerDifferential.D ℚ K c) (hy : KaehlerDifferential.D ℚ K y = KaehlerDifferential.D ℚ K x) :
      jacC c z p t n • dlog ℚ y = (w/y) • KaehlerDifferential.D ℚ K c := by
    rw [dlog,hy,smul_comm,he,smul_smul,div_eq_mul_inv,mul_comm]
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact aff c _ _ rfl rfl
  · exact aff c _ _ rfl (by simp)
  · exact aff z _ _ (tail_diff h) rfl
  · exact aff z _ _ (tail_diff h) (by simp)
  · exact infinity_diff h hu

theorem determinant (ht : Transcendental ℚ c) (hg : adjoin ℚ ({c,z} : Set K) = ⊤)
    (h : Marked c z p t n) :
    ∃ b : Basis Unit K Ω[K⁄ℚ], ∀ a : ↥(patches c z p t n),
      a.val.2 = b.det (fun _ => dlog ℚ a.val.1) := by
  let w : Unit → K := fun _ => (jacC c z p t n)⁻¹
  have hw : ∀ i, IsUnit (w i) := fun _ => isUnit_iff_ne_zero.mpr (inv_ne_zero (jacC_ne ht h))
  let b := (kaehlerBasis (parameter_basis ht hg h.bounded)).isUnitSMul hw
  refine ⟨b,fun a => ?_⟩
  have e (i : Unit) : dlog ℚ a.val.1 = a.val.2 • b i := by
    simp only [b,Basis.isUnitSMul_apply,kaehlerBasis_apply,w]
    rw [smul_comm,← log_patch h a,inv_smul_smul₀ (jacC_ne ht h)]
  rw [show (fun _ : Unit => dlog ℚ a.val.1) = fun i => a.val.2 • b i from funext e,
    AlternatingMap.map_smul_univ,Basis.det_self,smul_eq_mul,mul_one]
  simp

end Portrait
end
