import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightAssembly
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightCovers
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelApproximations
import Conjectures.Goldbach.AlreadFourTerm.Higher.ModelRelations
import Conjectures.Goldbach.AlreadFourTerm.Higher.PositiveCharacteristic
import Conjectures.Goldbach.AlreadFourTerm.Higher.WittTaylorTransfer

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M64901 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open NumberField Height MvPolynomial Module

section Bounds

variable {G G' : ℕ → ℕ}

private theorem w424165 (hG : ValH G) (b : ℕ) : b ≤ G b :=
  (Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG.2 b) |>.trans' (by simp)

private theorem w390778 (hG : ValH G) (b : ℕ) : 2 ^ b ≤ G b :=
  (Nat.pow_le_pow_left (by omega : 2 ≤ b + 2) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega : b ≤ b + 2)).trans (hG.2 b))

private theorem w496146Aux64901 (hG : ValH G) {i j b c : ℕ} (hij : i ≤ j) (hbc : b ≤ c) :
    G^[i] b ≤ G^[j] c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] c := hG.1.iterate i hbc
    _ ≤ G^[k] (G^[i] c) := Function.id_le_iterate_of_id_le (w424165 hG) k _
    _ = G^[i + k] c := by rw [add_comm, Function.iterate_add_apply]

private theorem w814784 {n g : ℕ} (hG : Lift G G') (hn : n ≤ g) (H : MvPolynomial (Fin n) ℤ)
    (hdegAux : H.totalDegree ≤ G (2 ^ g)) (hcoeff : ∀ a, (H.coeff a).natAbs ≤ G (2 ^ g)) :
    BddDegA (G' g) H := by
  classical
  set D := G (2 ^ g)
  set E := G (G g)
  have hDE : D ≤ E := hG.1.1 (w390778 hG.1 g)
  have hgEImpl : g ≤ E := (w424165 hG.1 g).trans (w424165 hG.1 _)
  have hE : G E ≤ G' g := (w496146Aux64901 hG.1 (by norm_num : 3 ≤ 99) le_rfl).trans (hG.2 g)
  have hsupp : H.support ⊆ (Fintype.piFinset fun _ : Fin n => Finset.range (D + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding := by
    intro a ha
    refine Finset.mem_map.mpr ⟨a, Fintype.mem_piFinset.mpr fun i => ?_, by simp⟩
    refine Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((?_ : a i ≤ _).trans (le_totalDegree ha) |>.trans hdegAux))
    by_cases hi : i ∈ a.support
    · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hcard : H.support.card ≤ (D + 1) ^ n :=
    (Finset.card_le_card hsupp).trans (by simp)
  refine ⟨hdegAux.trans (hDE.trans ((w424165 hG.1 E).trans hE)), ?_⟩
  calc ∑ a ∈ H.support, (H.coeff a).natAbs ≤ H.support.card * D := by
        simpa using Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (E + 2) ^ (E + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G E := hG.1.2 E
    _ ≤ G' g := hE
    _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le

private theorem w726331 (hG : Lift G G') (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G' (g + d) := by
  set A := G (g + d)
  set B := G A
  have hA : (g + d + 2) ^ 2 ≤ A :=
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + d + 2)).trans (hG.1.2 _)
  have hgd : 2 ^ g + d ≤ 2 ^ (g + d) := by
    have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [pow_add]; nlinarith
  have hA1 : 2 ^ g + d ≤ A := hgd.trans (w390778 hG.1 _)
  have hA2 : 3 * g ≤ A := le_trans (by nlinarith) hA
  have hAB : A ≤ B := w424165 hG.1 A
  have hB : 4 ≤ B := le_trans (by nlinarith) (hA.trans hAB)
  have h3 : (B + 2) ^ 3 ≤ G B :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ B + 2)).trans (hG.1.2 B)
  have h4 : G^[3] (g + d) ≤ G' (g + d) :=
    (w496146Aux64901 hG.1 (by norm_num : 3 ≤ 99) le_rfl).trans (hG.2 _)
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * B + 2 * B * B := by
        gcongr
        · exact hG.1.1 hA1
        · exact hG.1.1 hA2
        · exact le_trans (by omega) ((w424165 hG.1 _).trans hAB)
    _ ≤ (B + 2) ^ 3 := by
        have h5 : (B + 2) ^ 3 = B ^ 3 + 6 * B ^ 2 + 12 * B + 8 := by ring
        rw [h5]; nlinarith
    _ ≤ G B := h3
    _ ≤ G' (g + d) := h4

end Bounds

section w410055

variable {ι κ : Type}

private theorem w775949 (P : MvPolynomial ι ℤ) (a : ι →₀ ℕ) :
    (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs := by
  by_cases h : a ∈ P.support
  · exact Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.mp h]

private theorem w370511Aux64901 {f : ι → κ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem w881517 (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 := add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support, P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hdegAux := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans hdegAux
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem w954167 {g N : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous N)
    (hb : BddDegA g P) (i : ι) : BddDegA (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := w881517 P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem w004514 (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

end w410055

private def w067365 {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def w525008 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem w271248 {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => w067365 w s (w525008 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => w067365 w s (w525008 none t)) = 1 := by
      ext s t; simp [w067365, w525008, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => w067365 w s' (w525008 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [w067365, w525008, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [w067365, w525008, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

theorem w422456 : w803928 := by
  intro G G' hG w092569 w214339 g n N Φ hN hΦ hb hsmImpl F _ _ x hx h0
  classical
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (hsmImpl 1 fun i => by simp) none
    simp at this
  have hUnivGtGood_2 : N ≤ g := (hΦ.totalDegree mvPowerSeriesConstantCoeff_4).symm.le.trans hb.1
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  let j : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  have hj : Function.Injective j := by rintro (_ | a) (_ | b) h <;> simp_all [j]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have w263252 : x' ∘ j = x := by funext o; cases o <;> rfl
  have hxx' : logHeight x' = logHeight x := by
    refine le_antisymm ?_ ?_
    · have : x' = x ∘ Sum.elim some fun _ => none := by funext l; cases l <;> rfl
      rw [this]; exact logHeight_comp_le _ _
    · rw [← w263252]; exact logHeight_comp_le _ _
  have hderAux : ∀ o, aeval x' (pderiv (j o) (rename j Φ)) = aeval x (pderiv o Φ) := by
    intro o; rw [pderiv_rename hj, aeval_rename, w263252]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  have finsuppSingle_53 : w313156.MatDer (fun _ : Fin n ⊕ Unit => ()) (2 ^ g) (rename j Φ) := by
    refine ⟨⟨fun _ => N, (w004514 _ _).mpr hΦ.rename_isHomogeneous⟩,
      (totalDegree_rename_le j Φ).trans (hb.1.trans hg.le), fun a => ?_⟩
    exact (w775949 _ a).trans ((w370511Aux64901 hj Φ).le.trans hb.2)
  obtain hH | hh := w214339 (2 ^ g) (Fin n) Unit Unit (fun _ => ()) (fun _ => rename j Φ)
    (by simp; omega) (fun _ => finsuppSingle_53) F x' (w067365 w)
    (fun _ => by rw [aeval_rename, w263252, hx])
    (by rw [Matrix.det_unique, Matrix.of_apply]; exact (hderAux none).trans_ne h0)
    (fun _ _ => rfl)
    (fun s _ => by
      rw [Fintype.sum_sum_type]
      simp only [w067365, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
      rw [show (Sum.inl s : Fin n ⊕ Unit) = j (some s) from rfl, hderAux,
        show (Sum.inr default : Fin n ⊕ Unit) = j none from rfl, hderAux]
      simp only [w]
      field_simp
      ring)
  · obtain ⟨H, hH0, ⟨⟨k, hk⟩, w403624, hHc⟩, w708344⟩ := hH
    exact Or.inl ⟨H, k (), hH0, (w004514 H k).mp hk,
      w814784 hG (by omega) H w403624 hHc, w708344⟩
  right
  set d := finrank ℚ F
  set L := 1 + Real.log |(discr F : ℝ)|
  have hL : 1 ≤ L := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg this
    linarith
  have hSumEqZero : ∀ b, w313156.w485692 (fun _ : Fin n ⊕ Unit => ()) x' b = logHeight x := by
    intro b
    rw [← hxx']
    exact logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _) x'
  simp only [hSumEqZero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul, Nat.cast_one, one_mul, w300917] at hh
  let fmA : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ :=
    fun o => o.elim (pderiv none Φ) fun s => -pderiv (some s) Φ
  have w694793 := w092569 (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) fmA
    (by simp; omega)
    (fun o => by
      cases o with
      | none => exact ⟨hΦ.pderiv, w954167 hΦ hb none⟩
      | some s =>
        refine ⟨hΦ.pderiv.neg, ?_⟩
        simpa [fmA, BddDegA, totalDegree_neg] using w954167 hΦ hb (some s))
    (fun y hy => hsmImpl y fun i => by
      cases i with
      | none => exact hy none
      | some s => simpa [fmA] using hy (some s))
    F x
  have w564680 : (fun o => aeval x (fmA o)) =
      c • fun o => (Matrix.of fun s t => w067365 w s (w525008 o t)).det := by
    funext o
    cases o with
    | none => simp [fmA, w271248, hc]
    | some s =>
      simp only [fmA, w271248, Pi.smul_apply, smul_eq_mul, Option.elim_some, w, map_neg]
      field_simp
  have hupAux : logHeight (fun o => aeval x (fmA o)) ≤
      logHeight fun I : {I : Fin n → Fin n ⊕ Unit //
        (fun _ : Fin n ⊕ Unit => ()) ∘ I = (fun _ => ()) ∘ (Sum.inl : Fin n → Fin n ⊕ Unit)} =>
          (Matrix.of fun s t => w067365 w s (I.1 t)).det := by
    rw [w564680, logHeight_smul_eq_logHeight _ h0]
    exact logHeight_comp_le (ι := Option (Fin n)) (fun o => ⟨w525008 o, rfl⟩)
      fun I : {I : Fin n → Fin n ⊕ Unit // (fun _ : Fin n ⊕ Unit => ()) ∘ I =
        (fun _ => ()) ∘ (Sum.inl : Fin n → Fin n ⊕ Unit)} =>
          (Matrix.of fun s t => w067365 w s (I.1 t)).det
  have hplAux := hupAux.trans hh
  change _ ≤ _ + (G (3 * g) : ℝ) * d at w694793
  simp only [w300917]
  have w083233 : ((2 * G (2 ^ g + d) + 2 * G (3 * g) * d : ℕ) : ℝ) * L ≤ (G' (g + d) : ℝ) * L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast w726331 hG g d) (by linarith)
  push_cast at w083233
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have hq : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    gcongr
    linarith
  have coeffAux_59 := mul_le_mul_of_nonneg_right hq hx0
  have w807147 := mul_le_mul_of_nonneg_right hN1 hx0
  have hd : (G (3 * g) : ℝ) * d ≤ G (3 * g) * d * L :=
    le_mul_of_one_le_right (by positivity) hL
  nlinarith

end Arithmetic.V.w618655.w798481
end
end

/- P.M60381 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF NumberField Module AbcStatement Height Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.Core (BinGauss)

variable {G : ℕ → ℕ}

private theorem w424165Aux60381 (hG : ValH G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w496146Aux60381 (hG : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => w424165Aux60381 hG b) hij b).trans (hG.1.iterate j hb)

private theorem v119957Aux60381 (hG : ValH G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (w496146Aux60381 hG hij hb)

private theorem w552700Aux60381 (hG : ValH G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem w877084Aux60381 (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  have hx' := v119957Aux60381 hG hx (le_max_left i j) le_rfl
  have hy' := v119957Aux60381 hG hy (le_max_right i j) le_rfl
  have := w552700Aux60381 hG (max i j) b
  nlinarith

private theorem w475500Aux60381 (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  have hx' := v119957Aux60381 hG hx (le_max_left i j) le_rfl
  have hy' := v119957Aux60381 hG hy (le_max_right i j) le_rfl
  have := w552700Aux60381 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem w114545 (hG : ValH G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w470720 (hG : ValH G) (b : ℕ) : 3 ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (by omega : 3 ≤ 4).trans (h4.trans (w424165Aux60381 hG _))

private theorem w586498Aux60381 {σ : Type} {a b : ℕ} (h : a ≤ b) {P : MvPolynomial σ ℤ}
    (hP : BddDegA a P) : BddDegA b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w069882 {σ : Type} {a b : ℕ} (h : a ≤ b)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w596923 a q) : w596923 b q :=
  ⟨hq.1.trans h, fun k => w586498Aux60381 h (hq.2 k)⟩

private theorem w984947 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s a b : ℕ}
    (h : a ≤ b) {𝓜 : BinGauss γ s Φ B} (hM : w674945 a 𝓜) : w674945 b 𝓜 :=
  ⟨hM.1.trans h, w586498Aux60381 h hM.2.1, w069882 h hM.2.2.1,
    fun f => w069882 h (hM.2.2.2.1 f), fun β => w586498Aux60381 h (hM.2.2.2.2 β)⟩

private theorem w655306 {Φ B : Type} {s l c W A b : ℕ} {κ : v943885 Φ B s}
    (hκ : κ.NatAbsMin l c W A) (hA : A ≤ b) (hW : W + 1 ≤ b) : w216022 b κ := by
  refine ⟨fun i => (hκ.1 i).trans hA, ?_⟩
  obtain ⟨-, ⟨-, hε, hN⟩ | ⟨-, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · omega
  · have := min_le_right (l + c + ∑ i, (κ.e i).natAbs) W
    omega
  · omega

theorem w408459 : w892975 := by
  intro w209400 G G' hGG' w092569 w888278 γ Φ B _ _ _ s 𝓜 I g δ C hs w013541 w812065 w989108 w162930 hExpSymNonneg
  have hG := hGG'.1
  obtain ⟨D, c₀, w058356, w731590⟩ := w092569 γ Φ B s 𝓜 g hs w989108
  obtain ⟨l, w004168⟩ : ∃ l, l = g * ((D + c₀ + s + 3) * Fintype.card Φ * g + 2) := ⟨_, rfl⟩
  obtain ⟨n, W, k, w743212, hn, w080907⟩ := w731590 l
  obtain ⟨g₁, w395444⟩ : ∃ g₁, g₁ = g + G (g + l) := ⟨_, rfl⟩
  have w099125 : w674945 g₁ 𝓜 := w984947 (by omega) w989108
  have w920709 : C ≤ g₁ := hExpSymNonneg.trans (by rw [w395444]; exact_mod_cast Nat.le_add_right g _)
  obtain ⟨e, he, w464901⟩ := w888278 γ Φ B s 𝓜 I n k g₁ C w013541 w812065 w099125 hn (by omega) w920709
  have hsg : s ≤ G^[0] g := by have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have w482167 : Fintype.card Φ ≤ G^[0] g := by
    have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have hgg : g ≤ G^[0] g := le_rfl
  have w105040 : D ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hcg : c₀ ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have hl : l ≤ G^[8] g := w004168 ▸ v119957Aux60381 hG (w475500Aux60381 hG hgg (w877084Aux60381 hG
    (w475500Aux60381 hG (w475500Aux60381 hG (w877084Aux60381 hG (w877084Aux60381 hG
      (w877084Aux60381 hG w105040 hcg) hsg) (w470720 hG g)) w482167) hgg)
    ((by omega : 2 ≤ 3).trans (w470720 hG g)))) (by norm_num) le_rfl
  have sg125 : G (g + l) ≤ G^[10] g :=
    v119957Aux60381 hG (w114545 hG (w877084Aux60381 hG hgg hl)) (by norm_num) le_rfl
  have hg₁ : g₁ ≤ G^[11] g :=
    w395444 ▸ v119957Aux60381 hG (w877084Aux60381 hG hgg sg125) (by norm_num) le_rfl
  refine ⟨e, he.trans ((v119957Aux60381 hG (w114545 hG hg₁) (by norm_num)
    le_rfl).trans (hGG'.2 g)), fun d g' r hgd hr => ?_⟩
  have hgg' : g ≤ g' := by omega
  have w245804 : d ≤ G^[0] g' := by simp only [Function.iterate_zero_apply]; omega
  have w326372 : g' ≤ G^[0] g' := le_rfl
  have w229887 : g ≤ G^[0] g' := hgg'
  have h3 := w470720 hG g'
  have hW' : W ≤ G^[10] g' :=
    v119957Aux60381 hG (((by omega : W ≤ n + W + k).trans w743212).trans sg125) le_rfl hgg'
  have hk' : k ≤ G^[10] g' :=
    v119957Aux60381 hG (((by omega : k ≤ n + W + k).trans w743212).trans sg125) le_rfl hgg'
  have hA' : W * d + 1 ≤ G^[12] g' := v119957Aux60381 hG (w877084Aux60381 hG
    (w475500Aux60381 hG hW' w245804) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  have hC' : 2 * g * d * g + 1 ≤ G^[6] g' := v119957Aux60381 hG (w877084Aux60381 hG
    (w475500Aux60381 hG (w475500Aux60381 hG (w475500Aux60381 hG ((by omega : 2 ≤ 3).trans h3) w229887)
      w245804) w229887) ((by omega : 1 ≤ 3).trans h3)) (by norm_num) le_rfl
  obtain ⟨g₂, w165619⟩ :
      ∃ g₂, g₂ = g₁ + l + D + (k + (W * d + 1)) + d + (W + 1) + (2 * g * d * g + 1) + g' :=
    ⟨_, rfl⟩
  have hg₂ : g₂ ≤ G^[18] g' := w165619 ▸ v119957Aux60381 hG (w877084Aux60381 hG (w877084Aux60381 hG
    (w877084Aux60381 hG (w877084Aux60381 hG (w877084Aux60381 hG (w877084Aux60381 hG
      (w877084Aux60381 hG (v119957Aux60381 hG hg₁ le_rfl hgg') (v119957Aux60381 hG hl le_rfl hgg'))
      (v119957Aux60381 hG w105040 le_rfl hgg')) (w877084Aux60381 hG hk' hA')) w245804)
      (w877084Aux60381 hG hW' ((by omega : 1 ≤ 3).trans h3))) hC') w326372) (by norm_num) le_rfl
  have w681389 : G g₂ ≤ G' g' :=
    (v119957Aux60381 hG (w114545 hG hg₂) (by norm_num) le_rfl).trans (hGG'.2 g')
  have w467323 : W * d + 1 ≤ G' g' :=
    (v119957Aux60381 hG hA' (by norm_num) le_rfl).trans (hGG'.2 g')
  have hr0 : 0 < r := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g' : (0 : ℝ) ≤ g') (not_lt.1 h)
    linarith
  have w357194 : max C 0 ≤ g := max_le hExpSymNonneg (Nat.cast_nonneg g)
  have hΦ : (Fintype.card Φ : ℝ) ≤ g := by exact_mod_cast w989108.1.trans' (by omega)
  have hl' : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 + 2 ≤ l * δ := by
    have hX : ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * max C 0 ≤
        ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g :=
      mul_le_mul_of_nonneg_left w357194 (by positivity)
    have w452148 : (l : ℝ) * δ = (((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2) * (g * δ) := by
      rw [w004168]; push_cast; ring
    rw [w452148]
    exact (by linarith : _ ≤ ((D : ℝ) + c₀ + s + 3) * Fintype.card Φ * g + 2).trans
      (le_mul_of_one_le_right (by positivity) w162930)
  have w422697 : 2 * Fintype.card Φ * d * max C 0 + 1 ≤ ((2 * g * d * g + 1 : ℕ) : ℝ) := by
    push_cast
    have h1 : (Fintype.card Φ : ℝ) * max C 0 ≤ g * g :=
      mul_le_mul hΦ w357194 (le_max_right C 0) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * d)
    linarith
  obtain ⟨ρ', hLamBd4, w951404⟩ := w464901 {κ | κ.NatAbsMin l c₀ W (W * d + 1)} l D (max k (W * d + 1)) d g₂
    (2 * Fintype.card Φ * d * max C 0 + 1) r (by omega)
    (w422697.trans (by exact_mod_cast (by omega : 2 * g * d * g + 1 ≤ g₂)))
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : g' ≤ g₂)) hr0.le))
    (fun κ hκ => w655306 hκ (by omega) (by omega)) (w080907 (W * d + 1) I w013541)
  have w921895 : (0 : ℝ) < ((W * d + 1 : ℕ) : ℝ) := by positivity
  have w369139 : (0 : ℝ) ≤ G' g' := Nat.cast_nonneg _
  have w953708 : 0 < ρ' := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G g₂) : (0 : ℝ) ≤ G g₂) (not_lt.1 h)
    linarith
  refine ⟨min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)), ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ w369139]
    refine le_min ?_ ?_
    · exact hLamBd4.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w681389) w953708.le)
    · rw [mul_one_div, le_div_iff₀ w921895, one_mul]
      exact_mod_cast w467323
  intro F _ _ hd J c t ϑ v w840653 w535621 hc hValuePos_4 hvAux hDl hW hNormLeMul a b hclosedAux
  have w328260 : IsUnit (w021680 c t 𝓜.dl) := isUnit_iff_ne_zero.2 hDl
  have hInv : ∀ g, v g * v (𝓜.inv g) = 1 := fun g =>
    (w013541 F c t ϑ v w535621 w328260 hW hNormLeMul).2.1 g
  obtain ⟨u, a', b', hu, ha', hb', w230038⟩ :=
    w209400 γ Φ B s 𝓜 l D c₀ W (W * d + 1) (Nat.succ_pos _) F v a b hInv
  rw [hd] at w230038
  have hd1Aux : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hm0 : 0 < min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) := lt_min w953708 (by positivity)
  have w934791 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) ≤ 1 / ((W * d + 1 : ℕ) : ℝ) := min_le_right _ _
  have hA1 : 1 / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one w921895]; exact_mod_cast Nat.succ_pos _
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have hIsEqIdeal : 1 ≤ min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J := by linarith
  have hJA : 1 ≤ J := by
    by_contra h
    have := mul_lt_of_lt_one_right hm0 (not_le.mp h)
    linarith
  have exp149 : ∀ f, logHeight₁ (v f) ≤ d * max C 0 * J := by
    intro f
    have h := hvAux f
    simp only [AbcStatement.ht, hd] at h
    have hd0Aux : (0 : ℝ) < d := by linarith
    rw [div_le_iff₀ hd0Aux] at h
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 0)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ J) hd0Aux.le)
    linarith
  have hH : ∑ f, logHeight₁ (v f) ≤ Fintype.card Φ * d * max C 0 * J := by
    calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * max C 0 * J :=
          Finset.sum_le_sum fun f _ => exp149 f
      _ = Fintype.card Φ * d * max C 0 * J := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hq0Aux : (0 : ℝ) ≤ (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) := by positivity
  have hq1Aux : (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one w921895]; push_cast; linarith
  have cofNorm : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) ≤
      3 * (Fintype.card Φ * d * max C 0 * J) := by
    have e1 : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) =
        3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) := by ring
    rw [e1]
    calc 3 * (∑ f, logHeight₁ (v f)) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) ≤
        3 * (Fintype.card Φ * d * max C 0 * J) * ((W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hq0Aux
      _ ≤ 3 * (Fintype.card Φ * d * max C 0 * J) := mul_le_of_le_one_right (by positivity) hq1Aux
  have hT2Impl : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    have hWEqPoly : (0 : ℝ) ≤ W * d := by positivity
    have h1 : (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) ≤
        W * d * (min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J) := mul_le_mul_of_nonneg_left w840653 hWEqPoly
    have h2 : min ρ' (1 / ((W * d + 1 : ℕ) : ℝ)) * J ≤ 1 / ((W * d + 1 : ℕ) : ℝ) * J :=
      mul_le_mul_of_nonneg_right w934791 (by linarith)
    have h3 : (W : ℝ) * d * (1 / ((W * d + 1 : ℕ) : ℝ) * J) =
        (W : ℝ) * d / ((W * d + 1 : ℕ) : ℝ) * J := by ring
    have h4 := mul_le_mul_of_nonneg_left h2 hWEqPoly
    have h5 := mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ J) hq1Aux
    linarith
  have w213934 : (0 : ℝ) ≤ d * J := by positivity
  have hS1 := mul_le_mul_of_nonneg_left hclosedAux (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  have hS2 := mul_le_mul_of_nonneg_right hl' w213934
  have w578794 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (D : ℝ) + c₀ + s)
  refine w951404 F hd J c t ϑ v u a' b' (w840653.trans ?_) w535621 (fun g => (hc g).trans ?_) hValuePos_4 hvAux ?_
    hDl hW hNormLeMul (fun w => ⟨(ha' w).1, (ha' w).2⟩) (fun w => ⟨(hb' w).1, (hb' w).2⟩) ?_
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  · intro j
    refine (hu j).trans ?_
    linarith
  · have hsplit : (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ) +
        (1 + Real.log |(discr F : ℝ)|)) =
        (W : ℝ) * d * (3 * (∑ f, logHeight₁ (v f)) / ((W * d + 1 : ℕ) : ℝ)) +
        (W : ℝ) * d * (1 + Real.log |(discr F : ℝ)|) := by ring
    rw [hsplit] at w230038
    have w246838 : J ≤ d * J := le_mul_of_one_le_left (by linarith) hd1Aux
    linarith

end Arithmetic.V.w618655.MatFld
end
end

/- P.M94150 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

section w410055

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w390746 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem w900371 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [w390746 (P - Q) (support_sub σ P Q),
    w390746 P Finset.subset_union_left, w390746 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

private theorem w858201 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

private theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem w817619 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA g P)
    (hQ : BddDegA g Q) (i : σ) : BddDegA (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (w900371 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [w858201, pow_succ]
    have := hP.2
    have := hQ.2
    omega

end w410055

section Quotients

variable {σ ν κ F : Type} [Field F]

private def v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

private theorem w868765 : Function.Injective (v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

private def extendZero {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

private theorem w850605 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    extendZero x u ∘ v710062 = x :=
  funext fun l => by cases l <;> rfl

private theorem w955525 (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extendZero x u) (rename v710062 P) = aeval x P := by
  rw [aeval_rename, w850605]

private theorem w739252 (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extendZero x u) (pderiv (v710062 l) (rename v710062 P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename w868765, w955525]

private theorem w190277 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [v710062] at hl

private theorem w768872 [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, extendZero v v' l * aeval (extendZero x u) (pderiv l (rename v710062 P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, w190277, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (w739252 x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (w739252 x u (.inr j) P))

private def w063309 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename v710062 (ρ i))
    fun k => rename v710062 (q k) * X (.inr (.inr k)) - rename v710062 (p k)

private theorem w633123 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : v732650 ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    v732650 (w063309 ρ p q) (extendZero x u) fun s => extendZero (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (w955525 x u _).trans (hT.1 i)
    · simp only [w063309, Sum.elim_inr, map_sub, map_mul, w955525, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (extendZero x u) (pderiv (.inr j) (w063309 ρ p q i))
    have h11Aux : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact w739252 x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, w063309, w190277]
    have memComplSingletonIff_2 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, w063309, w190277, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [w955525]
    rw [← Matrix.fromBlocks_toBlocks M, h11Aux, h12, memComplSingletonIff_2, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (w768872 x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (extendZero x u) (pderiv l (w063309 ρ p q (.inr k))) =
          aeval (extendZero x u) (pderiv l (rename v710062 (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (extendZero x u) (pderiv l (rename v710062 (p k))) := by
        intro l
        simp only [w063309, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (extendZero x u)), map_zero,
          mul_ite, mul_one, mul_zero, w955525, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [extendZero, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        w768872]
      simp only [extendZero, Sum.elim_inr]
      linear_combination h

end Quotients

section PairComm

private def w593426 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + g * G g) + 2

private theorem w654104 {G : ℕ → ℕ} (hG : ValH G) (g d : ℕ) :
    w593426 G g + d ≤ G (G (g + d)) := by
  set a := G (g + d)
  have hb : g + d + 2 ≤ a := (Nat.le_self_pow (by omega) _).trans (hG.2 _)
  have hg : (g + 1) * (1 + g * G g) ≤ (a + 1) * (1 + a * a) :=
    Nat.mul_le_mul (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (hG.1 (by omega : g ≤ g + d))) 1)
  calc w593426 G g + d ≤ (a + 2) ^ 3 := by
        unfold w593426
        nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G a := hG.2 a

private theorem cardBd9 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 2 * b ≤ G b := by
  have : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem w496146Aux94150 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun c => (Nat.le_mul_of_pos_left c two_pos).trans
    (cardBd9 hG c)) h b

private theorem w241343 {S U A d L C C' : ℝ} {g n : ℕ} (hS : 0 ≤ S) (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hL : 1 ≤ L) (hU : U ≤ g * A * (d + S)) (hn : (g + 1) * (1 + g * A) ≤ n + 1)
    (hC : C + d ≤ C') : 1 / (n + 1) * (S + U) + C * L ≤ 1 / (g + 1) * S + C' * L := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 / (n + 1) * (S + U) ≤ 1 / (g + 1) * S + d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN]
    have e : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) = S * (1 + g * A) := by
      field_simp
    have m : 1 / (g + 1) * S * ((g + 1) * (1 + g * A)) ≤ 1 / (g + 1) * S * (n + 1) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hn hd, mul_nonneg (mul_nonneg (Nat.cast_nonneg g) hA) hd]
  nlinarith [mul_le_mul_of_nonneg_right hC (by linarith : (0 : ℝ) ≤ L)]

end PairComm

theorem w800121 : w703689 := by
  intro G G' hGG' w465117 hF g σ ν κ _ _ _ _ _ ρ p q hcard hρ hpq F _ _ x v u v' hT hu hv'
  classical
  have hG := hGG'.1
  set n := w593426 G g
  have hgn : g + 1 ≤ n := by
    have := Nat.le_mul_of_pos_right (g + 1) (by positivity : 0 < 1 + g * G g)
    simp only [n, w593426]
    omega
  have hcardA : card (σ ⊕ (ν ⊕ κ)) ≤ n := by
    simp only [Fintype.card_sum] at hcard ⊢
    omega
  have hLamBd4 : ∀ i, BddDegA n (w063309 ρ p q i) := by
    rintro (i | k)
    · exact w586498 (by omega) (w903527 w868765 (hρ i))
    · exact w586498 hgn (w817619 (w903527 w868765 (hpq k).1)
        (w903527 w868765 (hpq k).2) _)
  rcases hF n σ (ν ⊕ κ) (w063309 ρ p q) hcardA hLamBd4 F (extendZero x u) _
    (w633123 hT hu hv') with ⟨H, hH, hb, hz⟩ | hI
  · refine .inl ⟨H, hH, w586498 ?_ hb, hz⟩
    calc G n ≤ G^[3] g := hG.1 (w654104 hG g 0)
      _ ≤ G^[99] g := w496146Aux94150 hG (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  refine .inr fun a b ha hb => (hI (fun w s => .inr (.inr (a w s)))
    (fun w s => .inr (.inr (b w s))) ha hb).trans ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (extendZero x u l) =
      ∑ l, logHeight₁ (x l) + ∑ k, logHeight₁ (u k) := by
    simp only [Fintype.sum_sum_type, extendZero, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have hk : ∀ k, logHeight₁ (u k) ≤ G g * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    intro k
    have h := w465117 g F (σ ⊕ ν) x (u k) ⟨p k, q k, (hpq k).1, (hpq k).2, (hu k).1, (hu k).2⟩
    simp only [ht, ← Finset.sum_div] at h
    rw [div_le_iff₀ hd] at h
    calc _ ≤ _ := h
      _ = _ := by field_simp
  have hU : ∑ k, logHeight₁ (u k) ≤
      g * (G g : ℝ) * (finrank ℚ F + ∑ l, logHeight₁ (x l)) := by
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]
    have : (card κ : ℝ) ≤ g := by
      simp only [Fintype.card_sum] at hcard
      exact_mod_cast (by omega : card κ ≤ g)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set d := finrank ℚ F
  have hC : G (n + d) + d ≤ G' (g + d) := by
    have h3 : G (n + d) ≤ G^[3] (g + d) := hG.1 (w654104 hG g d)
    have h0 : d ≤ G^[3] (g + d) := by
      have := w496146Aux94150 hG (Nat.zero_le 3) (g + d)
      rw [Function.iterate_zero_apply] at this
      omega
    calc G (n + d) + d ≤ 2 * G^[3] (g + d) := by omega
      _ ≤ G^[4] (g + d) := (cardBd9 hG _).trans   (Function.iterate_succ_apply' G 3 _).ge
      _ ≤ G^[99] (g + d) := w496146Aux94150 hG            (by norm_num) _
      _ ≤ G' (g + d) := hGG'.2 _
  have hL : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [hsum]
  exact w241343 (by positivity) (by positivity) hd.le hL hU
    (by exact_mod_cast (by simp only [n, w593426]; omega)) (by exact_mod_cast hC)

end Arithmetic.V.w618655.w798481
end
end

/- P.M29297 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.v756704

variable {G : ℕ → ℕ}

private theorem w424165Aux29297 (hG : ValH G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w496146Aux29297 (hG : ValH G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => w424165Aux29297 hG b) hij b).trans (hG.1.iterate j hb)

private theorem v119957Aux29297 (hG : ValH G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (w496146Aux29297 hG hij hb)

private theorem w552700Aux29297 (hG : ValH G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem w877084Aux29297 (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := v119957Aux29297 hG hx (le_max_left i j) le_rfl
  have hy' := v119957Aux29297 hG hy (le_max_right i j) le_rfl
  have := w552700Aux29297 hG (max i j) b
  nlinarith

private theorem w475500Aux29297 (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := v119957Aux29297 hG hx (le_max_left i j) le_rfl
  have hy' := v119957Aux29297 hG hy (le_max_right i j) le_rfl
  have := w552700Aux29297 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem w466590 (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := v119957Aux29297 hG hx (le_max_left i j) le_rfl
  have hy' := v119957Aux29297 hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem w929410 (hG : ValH G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (v119957Aux29297 hG hx (le_max_left i j) le_rfl)
    (v119957Aux29297 hG hy (le_max_right i j) le_rfl)

private theorem w353570 (hG : ValH G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem qMemDep {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K ω x) (h : x ≤ y) : Q ∈ smDep p dep K ω y := by
  rw [smDep, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem w930468 {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem w206210 : w807164 := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs w989108
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, w206356, hU⟩ := univ γ Φ B s 𝓜 g w989108
  have hsg : s ≤ G^[0] g := by have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := w989108.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans w206356
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans w206356
  have hE := w475500Aux29297 hG (w475500Aux29297 hG (w475500Aux29297 hG
    (w353570 hG (k := 100) (by norm_num) g) hBg) (w475500Aux29297 hG (w877084Aux29297 hG hρ
      (w353570 hG (k := 1) (by norm_num) g)) (w466590 hG hg₁ hsg)))
    (w466590 hG (w475500Aux29297 hG (w475500Aux29297 hG
      (w353570 hG (k := 2000) (by norm_num) g) hg₁)
      (w466590 hG hsg (w353570 hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (v119957Aux29297 hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize hCdef : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := w475500Aux29297 hG (w475500Aux29297 hG (w475500Aux29297 hG
    (w353570 hG (k := 27) (by norm_num) b) (v119957Aux29297 hG hg₁ le_rfl hb))
    (w466590 hG (v119957Aux29297 hG hsg le_rfl hb) (w353570 hG (k := 2)
      (by norm_num) b)))
    (w475500Aux29297 hG (w353570 hG (k := 4) (by norm_num) b)
      (v119957Aux29297 hG hCdef.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have w058356 := w877084Aux29297 hG (hD le_rfl) (w475500Aux29297 hG
      (w353570 hG (k := 4) (by norm_num) g) hCdef.ge)
    exact (v119957Aux29297 hG w058356 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have hslAux := v119957Aux29297 hG hsg le_rfl hl
  have hClosureMembership := v119957Aux29297 hG hCdef.ge le_rfl hl
  have h1 := w353570 hG (k := 1) (by norm_num) (g + l)
  have h2 := w353570 hG (k := 2) (by norm_num) (g + l)
  have w885339 := w475500Aux29297 hG (w353570 hG (k := 4) (by norm_num) (g + l)) hClosureMembership
  have w126279 := w466590 hG h2 hll
  have hW := w877084Aux29297 hG (w475500Aux29297 hG (w475500Aux29297 hG w126279 hslAux)
    (w877084Aux29297 hG hll w885339)) w885339
  have hK := w929410 hG (w475500Aux29297 hG hslAux (w877084Aux29297 hG (w877084Aux29297 hG hll w885339)
    h1)) (w929410 hG (w877084Aux29297 hG (hD hl) (w475500Aux29297 hG
      (w353570 hG (k := 4) (by norm_num) (g + l)) hW)) (w475500Aux29297 hG h2 w126279))
  have w743212 := w877084Aux29297 hG (w877084Aux29297 hG (w877084Aux29297 hG w126279 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (v119957Aux29297 hG w743212 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have w626069 := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, w869676, w426128, M, hM⟩ := hU I hI (WittVector p (ResGeo.PFC p)) c hc
  obtain ⟨Q, hAevalGtElim, w308868, hQ⟩ :=
    loc p (WittVector p (ResGeo.PFC p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, hAevalGtElim, qMemDep w308868 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, qMemDep hInsertNotMem hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := w930468 hi (lt_of_le_of_lt (hA i) w626069)
    obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, qMemDep hInsertNotMem hR, hF⟩
  · obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, qMemDep hInsertNotMem hR, hF⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M23047 -/
section
namespace Arithmetic.V.w618655

private theorem ValH.w605277 {G : ℕ → ℕ} (hG : ValH G) (x : ℕ) : x < G x :=
  lt_of_lt_of_le (by calc x < x + 2 := by omega
    _ ≤ (x + 2) ^ (x + 2) := Nat.lt_pow_self (by omega) |>.le) (hG.2 x)

private theorem w612744 (m : ℕ) : 4 * (m + 1) ^ 2 ≤ (m + 2) ^ (m + 2) := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m <;> norm_num
  · have h₁ : 4 ≤ (m + 2) ^ 2 := by nlinarith
    have h₂ : (m + 1) ^ 2 ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 4 * (m + 1) ^ 2 ≤ (m + 2) ^ 2 * (m + 2) ^ 2 := Nat.mul_le_mul h₁ h₂
      _ = (m + 2) ^ 4 := by ring
      _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem ValH.w522362 {G : ℕ → ℕ} (hG : ValH G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m ∧ x * y ≤ G m ∧ 4 * (m + 1) ^ 2 ≤ G m := by
  have h : (m + 2) ^ 2 ≤ G m := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 m)
  have h₄ : 4 * (m + 1) ^ 2 ≤ G m := (w612744 m).trans (hG.2 m)
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul hx hy]
  · exact h₄

private theorem ValH.iterateMonoAt {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun x => (hG.w605277 x).le) h b

private theorem BddDegA.mono {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : BddDegA g P)
    (hg : g ≤ g') : BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by omega) hg)⟩

namespace MatFld
open APF.PPM.WCP Arithmetic.V Arithmetic.V.v748001 Polynomial
open Fintype (card)

private theorem w420545.mono {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ}
    (h : w420545 g 𝒜) (hg : g ≤ g') : w420545 g' 𝒜 := by
  have hp : ∀ q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ), w596923 g q → w596923 g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => (hq.2 k).mono hg⟩
  exact ⟨h.1.mono hg, hp _ h.2.1, fun f i => hp _ (h.2.2.1 f i), fun f => hp _ (h.2.2.2 f)⟩

theorem w126252 : w633369 := by
  intro lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C r _ hn etaleLam fmA hg hsize
    hδ hC hr
  have hG : ValH G := hL.1
  have hitAux : ∀ i, g ≤ G^[i] g := fun i => hG.iterateMonoAt (Nat.zero_le i) g
  have hsq : 4 * (g + 1) ^ 2 ≤ G g := (hG.w522362 le_rfl le_rfl).2.2
  have hSqrtEqSqrtNonneg : 4 * g ≤ 4 * (g + 1) ^ 2 := by nlinarith
  have hN : 𝒜.W.natDegree ≤ g := hsize.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hsize.2.2.2 f).1, fun i => (hsize.2.2.1 f i).1⟩
  obtain ⟨E, k', w348608, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  have w777427 : E + k' ≤ G^[2] g := w348608.trans (hG.1 (by omega))
  obtain ⟨τ, w925897, hτ⟩ := sum 𝒜.W.natDegree E
  have h₃ : 𝒜.W.natDegree + E ≤ G^[3] g := by
    rw [Function.iterate_succ_apply']
    exact (hG.w522362 (hN.trans (hitAux 2)) (show E ≤ G^[2] g by omega)).1
  have h₄ : G (𝒜.W.natDegree + E) ≤ G^[4] g := by
    rw [Function.iterate_succ_apply']
    exact hG.1 h₃
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (G^[4] g) τ
    (by
      have := hG.iterateMonoAt (show 1 ≤ 4 by omega) g
      simp only [Function.iterate_one] at this
      omega)
    (hsize.mono (hitAux 4)) (w925897.mono h₄)
  rw [← Function.iterate_succ_apply' G] at hℬs
  have et' : ℬ.v961944 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, w930919]
  have w502181 : ℬ.w026080 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, q, h₀, he, hq, hR⟩ := fmA p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM etaleLam hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    refine ⟨m, Q, A, R', q, h₀, he, hq, fun i => ⟨?_, fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
    exact depIffSupp.2 fun a ha => (depIffSupp.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk)
  have hcard : n + k' + e + d + card γ + card σ + card (Option ν) +
      card (Base 𝒜.W.natDegree g ζ) + card φ ≤ G^[5] g := by
    have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) ^ 2 := by nlinarith
    have h₃' : G^[2] g + 4 * (g + 1) ^ 2 ≤ G^[3] g := by
      rw [Function.iterate_succ_apply']
      exact (hG.w522362 le_rfl (hsq.trans (hG.iterateMonoAt (show 1 ≤ 2 by omega) g))).1
    have := hG.iterateMonoAt (show 3 ≤ 5 by omega) g
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit]
    omega
  have hδ₀ : 0 ≤ δ := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hr₀ : 0 ≤ r := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have w698821 : (g : ℝ) ≤ (G^[5] g : ℕ) := by exact_mod_cast hitAux 5
  obtain ⟨ρ, hρ, hc⟩ := h γ σ (Option ν) _ φ ℬ I n k' e d (G^[5] g) δ C r (by simp [hℬ.trivial])
    hn et' w502181 hcard hℬs (hδ.trans (mul_le_mul_of_nonneg_right w698821 hδ₀)) (hC.trans w698821)
    (hr.trans (mul_le_mul_of_nonneg_right w698821 hr₀))
  refine ⟨ρ, ?_, lift γ σ ν ζ φ 𝒜 I g E τ ℬ d e δ C r ρ hE etaleLam hτ hℬ hc⟩
  have hOneBound_25 : 0 ≤ ρ := by
    by_contra hneg
    nlinarith [(Nat.cast_nonneg (G (G^[5] g)) : (0 : ℝ) ≤ _)]
  have hG' : G (G^[5] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G]
    exact (hG.iterateMonoAt (by omega) g).trans (hL.2 g)
  exact hρ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hG') hOneBound_25)

end MatFld

end Arithmetic.V.w618655
end

/- P.M80821 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open Height MvPolynomial Module NumberField

private lemma w566132 {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (n : ℤ) :
    v (n : K) ≤ n.natAbs := by
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using v.apply_nat_le_self a

private lemma w269795 {K : Type*} [Field K] [CharZero K] [AdmissibleAbsValues K]
    {ι ι' : Type*} [Finite ι'] [Nonempty ι'] {e : ℕ} (p : ι' → MvPolynomial ι ℤ)
    (hp : ∀ j, ∑ s ∈ (p j).support, ((p j).coeff s).natAbs ≤ 2 ^ e) :
    mulHeightBound (fun j ↦ map (Int.castRingHom K) (p j)) ≤ (2 ^ e : ℝ) ^ totalWeight K := by
  have hsupp (j : ι') : (map (Int.castRingHom K) (p j)).support = (p j).support :=
    support_map_of_injective _ Int.cast_injective
  have hnon (v : AdmissibleAbsValues.nonarchAbsVal (K := K)) :
      ⨆ j, max (⨆ s : (map (Int.castRingHom K) (p j)).support,
        v.val ((map (Int.castRingHom K) (p j)).coeff s)) 1 = 1 := by
    refine (iSup_congr fun j ↦ max_eq_right <| Real.iSup_le (fun s ↦ ?_) zero_le_one).trans
      ciSup_const
    simpa [coeff_map] using (AdmissibleAbsValues.isNonarchimedean _ v.prop).apply_intCast_le_one
      (by simp) v.val.map_one v.val.map_neg (n := (p j).coeff s)
  rw [mulHeightBound_eq, finprod_congr hnon, finprod_one, mul_one]
  calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ ↦ (2 ^ e : ℝ)).prod := by
        refine Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ by positivity)
          fun v _ ↦ Real.iSup_le (fun j ↦ ?_) (by positivity)
        change ∑ s ∈ (map (Int.castRingHom K) (p j)).support,
          v ((map (Int.castRingHom K) (p j)).coeff s) ≤ _
        rw [hsupp]
        calc _ ≤ ∑ s ∈ (p j).support, (((p j).coeff s).natAbs : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ by simpa [coeff_map] using w566132 v _
          _ ≤ 2 ^ e := by exact_mod_cast hp j
    _ = _ := by simp [totalWeight]

private lemma w909704 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    (g : ℝ) + G g * Real.log 2 ≤ G' g := by
  have hG (b : ℕ) : 2 * b ≤ G b := by
    calc 2 * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := h.1.2 b
  have hidAux : id ≤ G := fun b ↦ (Nat.le_mul_of_pos_left b two_pos).trans (hG b)
  have w083233 : g + G g ≤ G' g := by
    calc g + G g ≤ 2 * G g := by have : g ≤ G g := hidAux g; omega
      _ ≤ G^[2] g := hG (G g)
      _ ≤ G^[97] (G^[2] g) := Function.id_le_iterate_of_id_le hidAux 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := h.2 g
  have diffExp : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have : (G g : ℝ) * Real.log 2 ≤ G g := mul_le_of_le_one_right (Nat.cast_nonneg _) diffExp
  exact_mod_cast (add_le_add_right this _).trans (by exact_mod_cast w083233)

theorem w189232 : w856223 := by
  intro G G' hG hzeroA g m ι κ _ _ f hcard hf oneLeExpExp F _ _ x
  obtain ⟨M, R, a, hR, -, ha⟩ := hzeroA g m ι κ f hcard hf oneLeExpExp
  rcases eq_or_ne x 0 with rfl | hx
  · rw [logHeight_zero, mul_zero]
    positivity
  have hrel (i : ι) : ∑ k, aeval x (a i k) * aeval x (f k) = R * x i ^ (M + m) := by
    simpa [map_sum] using congrArg (aeval x) (ha i).2
  have : Nonempty κ := by
    by_contra hκ
    have : IsEmpty κ := not_nonempty_iff.mp hκ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h0 : (R : F) * x i ^ (M + m) = 0 := by simp [← hrel i]
    exact hi (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0).resolve_left (by exact_mod_cast hR.ne')))
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  set q : ι × κ → MvPolynomial ι F := fun j ↦ map (Int.castRingHom F) (a j.1 j.2)
  have hlinAux := logHeight_linearMap_apply_le (fun j : ι × κ ↦ (q j).eval x) fun k ↦ aeval x (f k)
  have hvalAux : (fun i ↦ ∑ k, (q (i, k)).eval x * aeval x (f k)) = (R : F) • x ^ (M + m) := by
    ext i
    simp [q, eval_map, aeval_def, ← hrel i]
  rw [hvalAux, logHeight_smul_eq_logHeight _ (by exact_mod_cast hR.ne'), logHeight_pow] at hlinAux
  have heval := logHeight_eval_le (fun j : ι × κ ↦ (ha j.1).1 j.2 |>.1.map (Int.castRingHom F)) x
  have hbound : Real.log (max (mulHeightBound q) 1) ≤ totalWeight F * (G g * Real.log 2) := by
    have hB := w269795 (K := F) (fun j : ι × κ ↦ a j.1 j.2)
      fun j ↦ ((ha j.1).1 j.2).2.2
    have h2 : (totalWeight F : ℝ) * (G g * Real.log 2) = Real.log (2 ^ (G g * totalWeight F)) := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [h2]
    refine Real.log_le_log (by positivity) (max_le ?_ (one_le_pow₀ one_le_two))
    simpa [← pow_mul] using hB
  have w739757 : Real.log (Nat.card κ) ≤ g := by
    refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hcard)
  have hw : (totalWeight F : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have hC := mul_le_mul_of_nonneg_left (w909704 hG g) (Nat.cast_nonneg (totalWeight F))
  have := mul_le_mul_of_nonneg_left w739757 (Nat.cast_nonneg (totalWeight F))
  rw [hw] at hC this hbound
  push_cast at hlinAux
  nlinarith

end Arithmetic.V.w618655.w798481
end
end

/- P.M21449 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481

open w313156 NumberField Height MvPolynomial Module Arithmetic.V.valAuxL Arithmetic.V.valAuxL.w778159

private theorem w513296 {F : Type} [Field F] [NumberField F] {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ c * (1 + Real.log |(discr F : ℝ)|) := by
  refine mul_nonneg hc (add_nonneg zero_le_one (Real.log_nonneg ?_))
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w833285 : w184697 := by
  intro S ε e C hε he hC hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine fun F _ _ x v _ => Or.inr ?_
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [JetSystem.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _))
      (w513296 (hC _))
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.w892719 lead := fun s => hlead _ ⟨s, rfl⟩
  intro F _ _ x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, w354196 _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with w215133
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have hderAux : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (w401155 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (w277663 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have w048444 : S.OrderHypotheses (fun l => c (S.β l) * x l)
      (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [w044781 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => w401155 c (k i)) *
            (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
              Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hderAux]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => w993378 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have htermA : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l *
          aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
            ((c (S.β (.inl s)))⁻¹ * w401155 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) :=
          fun l => by
        rw [hderAux]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => htermA l, ← Finset.mul_sum, h4, mul_zero]
  have w912555 : S.w192684 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, w215133]
    exact inv_mul_cancel₀ (hz _)
  rcases hN lead hL F _ _ w048444 w912555 with hE | hle
  ·
    obtain ⟨H, hH0, hHs, w387121⟩ := hE
    refine Or.inl ⟨H, hH0, hHs, ?_⟩
    obtain ⟨trEqMul, hkH⟩ := hHs.1
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H =
        w401155 c trEqMul * aeval (x ∘ Sum.inl) H :=
      w044781 (β := S.β ∘ Sum.inl) hkH c (x ∘ Sum.inl)
    rw [w387121] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (w993378 hc _)
  · right
    have hP : S.w349835 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.w349835 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [JetSystem.w349835]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, w485692 S.β (fun l => c (S.β l) * x l) b = w485692 S.β x b := fun b => by
      simp only [w485692]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) =
          c b • fun l : {l // S.β l = b} => x l.1 from funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [JetSystem.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end Arithmetic.V.w618655.w798481
end
end

/- P.M17716 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481

open AbcStatement NumberField Height MvPolynomial Module

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (h : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, ⟨hdegAux, hsum⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hdegAux.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem w331226 {G : ℕ → ℕ} (hG : ValH G) (n : ℕ) : n < G n :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (n + 2))) (hG.2 n)

private theorem w496146Aux17716 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun n => (w331226 hG n).le) hij b

private theorem w034647 {G G' : ℕ → ℕ} (hL : Lift G G') {g d N : ℕ} (hN : N ≤ (g + 1) ^ g) :
    N * d * G (G g) * (1 + G (g + d)) ≤ G' (g + d) := by
  obtain ⟨hG, hG'⟩ := hL
  set b := g + d
  have hb := w331226 hG b
  have w075897 := w331226 hG (G b)
  have hN' : N ≤ G (G b) := hN.trans <| (Nat.pow_le_pow_left (by omega) g).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega)).trans <| (hG.2 b).trans w075897.le
  have w048693 : G (G g) ≤ G (G b) := hG.1 (hG.1 (by omega))
  set c := G (G b)
  calc N * d * G (G g) * (1 + G b) ≤ c * c * c * c := by gcongr <;> omega
    _ ≤ (c + 2) ^ (c + 2) := by
      rw [show c * c * c * c = c ^ 4 by ring]
      exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G^[3] b := hG.2 c
    _ ≤ G' b := (w496146Aux17716 hG (by norm_num) b).trans        (hG' b)

theorem w250979 : w315431 := by
  intro w875129 G G' hL hQ hT hN g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hvAux
  set D := 1 + Real.log |(discr F : ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Real.log_nonneg (by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this))
  have hsum : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  rcases le_or_gt ((G (g + finrank ℚ F) : ℝ) * D) (∑ l, ht (x l)) with hbig | finsuppSingle_53
  · by_cases w677666 : w899219 g x v
    · have liftAux_38 : G g ≤ G' g := (w496146Aux17716 hL.1 (i := 1) (by norm_num) g).trans (hL.2 g)
      exact .inl (w211533 liftAux_38 (hN g σ ν ρ hcard hρ F x v hvAux w677666 hbig))
    refine .inr fun a b ha hb => ?_
    have := not_lt.1 fun h => w677666 ⟨a, b, ha, hb, h⟩
    have : (0 : ℝ) ≤ w300917 G' g (finrank ℚ F) * D := by positivity
    linarith
  refine .inr fun a b ha hb => ?_
  set d := finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast finrank_pos
  have w083319 (I : σ → σ ⊕ ν) :
      logHeight₁ (w015344 x v I) ≤ d * (G (G g) * (1 + ∑ l, ht (x l))) := by
    have := hQ (G g) F (σ ⊕ ν) x _ ((hT g σ ν F ρ x v hcard hρ hvAux).2.2 I)
    rwa [ht, div_le_iff₀ hd, mul_comm] at this
  have hcountA : Fintype.card (σ → σ ⊕ ν) ≤ (g + 1) ^ g := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      ((Fintype.card_le_of_embedding (Function.Embedding.inl)).trans hcard))
  have w083233 : ((Fintype.card (σ → σ ⊕ ν) * d * G (G g) * (1 + G (g + d)) : ℕ) : ℝ) ≤
      w300917 G' g d := by exact_mod_cast w034647 hL hcountA
  push_cast at w083233
  have hptAux : 1 + ∑ l, ht (x l) ≤ (1 + G (g + d)) * D := by nlinarith
  calc w449595 (w015344 x v) (fun I s => x (I s)) a b
      ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (w015344 x v I) := w875129 F _ σ _ _ a b
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + ∑ l, ht (x l)))) := by
      refine (Finset.sum_le_sum fun I _ => w083319 I).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ Fintype.card (σ → σ ⊕ ν) * (d * (G (G g) * ((1 + G (g + d)) * D))) := by gcongr
    _ ≤ w300917 G' g d * D := by nlinarith
    _ ≤ _ := by linarith

end Arithmetic.V.w618655.w798481
end
end

/- P.M81183 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open MvPolynomial Arithmetic.V.valAuxL Arithmetic.V.valAuxL.w069332

variable {S : JetSystem} {lead : S.B → S.σ}

private def w294510 (S : JetSystem) (lead : S.B → S.σ) (s : S.σ) : MvPolynomial S.σ ℤ :=
  if lead (S.β (.inl s)) = s then 1 else X s

private theorem w969598 (hl : S.w892719 lead) {H : MvPolynomial (S.LeadInlCarrier lead) ℤ}
    (hH : H ≠ 0) : v089293 S lead (rename Subtype.val H) ≠ 0 := by
  intro h0
  have hy : ∀ s, w294510 S lead (lead (S.β (.inl s))) = 1 := fun s => by
    simp [w294510, hl s]
  have key := w631035 (w294510 S lead) hy (rename Subtype.val H)
  have hvalAux : (w294510 S lead ∘ Subtype.val : S.LeadInlCarrier lead → _) = X ∘ Subtype.val :=
    funext fun t => by simp [w294510, t.2]
  rw [h0, map_zero, aeval_rename, hvalAux] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

private theorem w207495 (p : MvPolynomial S.σ ℤ) :
    (v089293 S lead p).totalDegree ≤ (Fintype.card S.σ + 1) * p.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α hα => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (α + w800140 S lead p.totalDegree α) ≤ _
  have hα : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  have hcard : (w040571 S).card ≤ Fintype.card S.σ := Finset.card_image_le
  rw [map_add, w800140, map_sum]
  simp only [Finsupp.degree_single]
  calc _ ≤ p.totalDegree + ∑ _b ∈ w040571 S, p.totalDegree := add_le_add hα (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _)
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul]
      nlinarith

private theorem w479607 (p : MvPolynomial S.σ ℤ) (γ : S.σ →₀ ℕ) :
    ((v089293 S lead p).coeff γ).natAbs ≤ ∑ α ∈ p.support, (p.coeff α).natAbs := by
  rw [v089293, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [coeff_monomial]
  split_ifs <;> simp

private theorem w370511Aux81183 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) : ∑ α ∈ (rename f p).support, ((rename f p).coeff α).natAbs =
      ∑ α ∈ p.support, (p.coeff α).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_rename_mapDomain f hf]

private theorem w227438 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (g + 2) ^ (g + 2) ≤ G' g := by
  have hidAux : id ≤ G := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  calc (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidAux 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hG.2 g

theorem w044061 : w775391 := by
  intro G G' hG S lead g hl hσ F _ x hx ⟨H, hH0, w954584, w708344⟩
  have hpowA := w227438 hG g
  refine ⟨v089293 S lead (rename Subtype.val H), w969598 hl hH0,
    ⟨⟨_, w022206 hl _⟩, ?_, fun γ => ?_⟩, ?_⟩
  · calc _ ≤ (Fintype.card S.σ + 1) * (rename Subtype.val H).totalDegree :=
          w207495 _
      _ ≤ (g + 2) * (g + 2) :=
        Nat.mul_le_mul (by omega) (((totalDegree_rename_le _ _).trans w954584.1).trans (by omega))
      _ = (g + 2) ^ 2 := (sq _).symm
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hpowA
  · refine (w479607 _ γ).trans ?_
    rw [w370511Aux81183 Subtype.val_injective]
    calc _ ≤ 2 ^ g := w954584.2
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) (by omega)).trans hpowA
  · rw [w631035 _ (fun s => hx.2 s), aeval_rename]
    exact w708344

end Arithmetic.V.w618655.w798481
end
end

/- P.M48159 -/
section
namespace Arithmetic.V.w618655.MatFld
open Arithmetic.V.v756704
open Fintype (card)

private def w061099 {Φ B : Type} {s : ℕ} (g : ℕ)
    (x : B × Φ × Bool × (Fin s → Fin (2 * g + 1)) × Fin (g + 1) × Fin (g + 1)) : v943885 Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, fun i => (x.2.2.2.1 i : ℤ) - g, x.2.2.2.2.1, x.2.2.2.2.2⟩

private theorem w457310 {Φ B : Type} {s : ℕ} (g : ℕ) :
    {κ : v943885 Φ B s | w216022 g κ} ⊆ Set.range (w061099 g) := by
  rintro ⟨b, f, o, e, ε, N⟩ ⟨he, hN⟩
  dsimp only at he hN
  refine ⟨(b, f, o, fun i => ⟨(e i + g).toNat, ?_⟩, ⟨ε, by omega⟩, ⟨N, by omega⟩), ?_⟩
  · have := he i
    omega
  · simp only [w061099, v943885.mk.injEq, true_and, and_true]
    funext i
    have := he i
    omega

private theorem w939596 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ)
    (h : s + card Φ + card B ≤ g) :
    card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) ≤ (2 * g + 2) ^ (g + 5) := by
  have hB : card B ≤ 2 * g + 2 := by omega
  have hΦ : card Φ ≤ 2 * g + 2 := by omega
  have hg : g + 1 ≤ 2 * g + 2 := by omega
  have hs : (2 * g + 1) ^ s ≤ (2 * g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (2 * g + 2) * ((2 * g + 2) * ((2 * g + 2) * ((2 * g + 2) ^ g *
          ((2 * g + 2) * (2 * g + 2))))) :=
        Nat.mul_le_mul hB (Nat.mul_le_mul hΦ (Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul hs (Nat.mul_le_mul hg hg))))
    _ = (2 * g + 2) ^ (g + 5) := by ring

private theorem w623117 {G : ℕ → ℕ} (hG : ValH G) (g : ℕ) :
    (2 * g + 2) ^ (g + 5) ≤ G (G g) := by
  have h1 : 4 * g + 4 ≤ G g :=
    calc 4 * g + 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  calc (2 * g + 2) ^ (g + 5) ≤ (G g + 2) ^ (g + 5) := by gcongr; omega
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := hG.2 _

theorem w131178 : w283774 := by
  intro G G' hL Φ B _ _ s g h
  have hsub := w457310 (Φ := Φ) (B := B) (s := s) g
  have hfin : (Set.range (w061099 (Φ := Φ) (B := B) (s := s) g)).Finite := Set.finite_range _
  refine ⟨hfin.subset hsub, ?_⟩
  have hidAux : id ≤ G := fun b => show b ≤ G b from
    ((by omega : b ≤ b + 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hL.1.2 b)
  calc {κ : v943885 Φ B s | w216022 g κ}.ncard
      ≤ (Set.range (w061099 (Φ := Φ) (B := B) (s := s) g)).ncard :=
        Set.ncard_le_ncard hsub hfin
    _ ≤ card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
        rw [← Set.image_univ]
        refine (Set.ncard_image_le Set.finite_univ).trans ?_
        simp [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ ≤ (2 * g + 2) ^ (g + 5) := w939596 Φ B s g h
    _ ≤ G (G g) := w623117 hL.1 g
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hidAux (by norm_num : 2 ≤ 99) g
    _ ≤ G' g := hL.2 g

end Arithmetic.V.w618655.MatFld
end

/- P.M79393 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF Arithmetic.V.v756704 Arithmetic.V.v756704.w054419
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)

section PairComm
open MvPolynomial Arithmetic.submoduleMatrix.w930355
variable {σ τ : Type}

private def w854829 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, w526300 (q.coeff k)

private def w393091 (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ w854829 q ≤ 2 ^ n

private theorem w043778 {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : w854829 q = ∑ k ∈ S, w526300 (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, w802252]

private theorem w122925 (p q : Polynomial (MvPolynomial σ ℤ)) :
    w854829 (p + q) ≤ w854829 p + w854829 q := by
  classical
  rw [w043778 (Polynomial.support_add (p := p) (q := q)),
    w043778 (Finset.subset_union_left (s₂ := q.support)),
    w043778 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact w187810 _ _

private theorem w560485 {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    w854829 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w854829 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w854829]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w122925 _ _).trans (Nat.add_le_add_left ih _)

private theorem w783119 (k : ℕ) (c : MvPolynomial σ ℤ) :
    w854829 (Polynomial.monomial k c) = w526300 c := by
  rw [w043778 (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem w831225 (p q : Polynomial (MvPolynomial σ ℤ)) :
    w854829 (p * q) ≤ w854829 p * w854829 q := by
  calc w854829 (p * q)
      = w854829 (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        apply congrArg w854829
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, w526300 (p.coeff i) * w526300 (q.coeff j) :=
        (w560485 _ _).trans <| Finset.sum_le_sum fun i _ =>
          (w560485 _ _).trans <| Finset.sum_le_sum fun j _ =>
            (w783119 _ _).trans_le (w748342 _ _)
    _ = w854829 p * w854829 q := by rw [w854829, w854829, Finset.sum_mul_sum]

private theorem w097468 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w526300 (rename f P) ≤ w526300 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w856059 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, w289370]

private theorem w586498Aux79393 {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : BddDegA m P) :
    BddDegA n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w248387 {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : BddDegA m P)
    (hQ : BddDegA n Q) :
    BddDegA (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w266155 {n : ℕ} {P : MvPolynomial σ ℤ} (hP : BddDegA n P) (k : ℕ) :
    BddDegA (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w248387 ih hP

private theorem w721313 (i : σ) : BddDegA 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (w289370 (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem w903527 {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : BddDegA n P) :
    BddDegA n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (w097468 f P).trans hP.2⟩

private theorem w140772 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : w393091 m q) : w393091 n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w394549 {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : w393091 m p) (hq : w393091 n q) : w393091 (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (w831225 p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem w944016 : w393091 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, w783119, w775602]; simp

private theorem w300003 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : w393091 n q)
    (k : ℕ) :
    w393091 (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact w944016
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w394549 ih hq

private theorem w803502 {n : ℕ} {c : MvPolynomial σ ℤ} (hc : BddDegA n c) :
    w393091 n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, w783119]; exact hc.2

private theorem w525251 {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w393091 n q) :
    w393091 n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [w043778 (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact w097468 f _

private theorem w826119 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w596923 g q) :
    w393091 (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [w043778 (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), w526300 (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem w577781 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : w393091 n q) :
    w596923 n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => w526300 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq w802252).trans (Nat.zero_le _)

end PairComm

section Cover
open MvPolynomial Arithmetic.submoduleMatrix.w930355
variable {γ Φ B : Type} {s : ℕ}

private theorem w392602 {g : ℕ} (𝓜 : BinGauss γ s Φ B) (w298783 : ∀ f, w596923 g (𝓜.el f))
    (f : Φ) :
    w393091 (2 * g) (w745937 𝓜 f) :=
  w525251 _ (w826119 (w298783 f))

private theorem w944748 {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : BddDegA g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : w393091 m P) :
    w393091 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (polynomialMvPoly_4 dl a b k j z P) :=
  w394549 (w803502 (w248387 (w248387 (w266155 (w903527 _ hdl) _)
    (w266155 (w721313 _) _)) (w266155 (w721313 _) _))) hP

private theorem w684315 {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem w578595 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, w216022 g (κ f)) : w942959 κ ≤ g * (g * g + g) :=
  calc w942959 κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem w280585 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, hpowA⟩, hitAux⟩ := hG
  have w547274 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hpowA b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hpowA g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have h8Aux : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul h8Aux hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := hpowA _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (w547274 g) (by norm_num)
    _ ≤ G' g := hitAux g

private theorem w846640 {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : BinGauss γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → v943885 Φ B s) {l D g : ℕ}
    (w989108 : w674945 g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, w216022 g (κ f)) :
    w420545 (G' g) (val6 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, w298783, -⟩ := w989108
  have hb := w578595 κ (by omega) (by omega) hκ
  have hM := w280585 hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      w393091 (8 * (g + 2) ^ 3) q → w596923 (G' g) q := fun hq =>
    w577781 (w140772 hM hq)
  have w785962 := w392602 𝓜 w298783
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine w586498Aux79393 ?_ (w248387 (w266155 (w903527 _ hdl) _)
      (w266155 (w248387 (w721313 _) (w721313 _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact w577781 (w140772 (by nlinarith)
      (w525251 _ (w826119 hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 1 _ 0 (w785962 _))
    · exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 2 _ 0 (w394549 (w785962 _) (w785962 _)))
    · exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 0 _ 1 w944016)
    · have := he i
      exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 1 _ (-(κ f).e i) (w785962 _))
    · have := he i
      exact w140772 (w684315 (by omega) hb (by omega) (by nlinarith))
        (w944748 hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (w785962 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact w140772 (w684315 (by omega) hb (by omega) hm)
      (w944748 hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (w394549 (w300003 (w785962 _) l) (w300003 (w785962         _) D)))

end Cover

section Properties
open APF.PPM.WCP
variable {γ Φ B : Type} {s : ℕ}

private theorem w708964 (𝓜 : BinGauss γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s)
    (l D : ℕ) :
    (∀ I, w072041 𝓜 I → (val6 𝓜 κ l D).v961944 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) Q R,
      (κ f).FpDual 𝓜 l D p n c Q R → (val6 𝓜 κ l D).FpDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
      (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      w021680 c x (val6 𝓜 κ l D).D ≠ 0 ∧ w930919 c x ϑ (val6 𝓜 κ l D).W = 0 ∧
        (∀ f i, w930919 c x ϑ ((val6 𝓜 κ l D).z f i) / w021680 c x (val6 𝓜 κ l D).D =
          (κ f).tower 𝓜 v u i) ∧
        ∀ f, w930919 c x ϑ ((val6 𝓜 κ l D).β f) / w021680 c x (val6 𝓜 κ l D).D =
          (κ f).mvP4 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : w021680 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change w021680 c x (v198511 _ _ _) = 0
      rw [w727557, h, zero_pow (by omega), zero_mul])
    have hW' : w930919 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← w073878]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (w021680 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * w930919 c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change w930919 c x Θ (Polynomial.derivative (𝓜.W.map w354809)) ≠ 0
    rw [Polynomial.derivative_map, w073878]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW hZImpl hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
    have hValEqOne : IsUnit (w021680 c' x (val6 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have w938349 := hValEqOne
    change IsUnit (w021680 c' x (v198511 _ _ _)) at w938349
    rw [w727557, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at w938349
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := w938349
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have hvAux : ∀ f, w021680 c' (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : w930919 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← w073878]; exact hW
    have hZ' : Z = (κ f).tower 𝓜 v u := funext fun i => hValEqOne.mul_left_cancel ((hZImpl i).trans
      (w114823 𝓜 hvAux u hx (κ f) (by omega) (w127123 κ f) i))
    have hβ' : β = (κ f).mvP4 𝓜 l D v u := hValEqOne.mul_left_cancel (hβ.trans
      (w040031 𝓜 hvAux u hx (κ f) (by omega) (w322750 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' hvAux
  · intro F _ c t ϑ v u hdl hW hvAux x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, w021680 c (x ∘ Sum.inl) 𝓜.dl * v f =
        w930919 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact hvAux
    have hD : w021680 c x (val6 𝓜 κ l D).D ≠ 0 := by
      change w021680 c x (v198511 _ _ _) ≠ 0
      rw [w727557, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change w930919 c x ϑ (𝓜.W.map w354809) = 0
      rw [w073878]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact w114823 𝓜 hv' u hx (κ f) (by omega) (w127123 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact w040031 𝓜 hv' u hx (κ f) (by omega) (w322750 κ f)

end Properties

theorem w783495 : w324776 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g w989108 hg hκ
  exact ⟨val6 𝓜 κ l D, w846640 hG 𝓜 κ w989108 hg hκ, w708964 𝓜 κ l D⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M06418 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP NumberField Module AbcStatement Height Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)

private theorem w809458 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w398365 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (w809458 hG b))

private theorem w438069 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w659456 {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => w398365 h.1 x) hi b).trans (h.2 b)

private theorem w814784 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : BddDegA g P) : BddDegA g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w204526 {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : w596923 g q) : w596923 g' q :=
  ⟨hq.1.trans h, fun k => w814784 h (hq.2 k)⟩

private theorem w249337 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : BinGauss γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : w674945 g 𝓜) : w674945 g' 𝓜 :=
  ⟨hM.1.trans h, w814784 h hM.2.1, w204526 h hM.2.2.1,
    fun f => w204526 h (hM.2.2.2.1 f), fun β => w814784 h (hM.2.2.2.2 β)⟩

private theorem w628373 {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : w420545 g 𝒜) : w420545 g' 𝒜 :=
  ⟨w814784 h hA.1, w204526 h hA.2.1, fun f i => w204526 h (hA.2.2.1 f i),
    fun f => w204526 h (hA.2.2.2 f)⟩

private theorem w966708 {G : ℕ → ℕ} (hG : ValH G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (w809458 hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem w142654 : w326947 := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C elimPos hcomp hbdAux hn hnk hExpSymNonneg
  have w139606 := hG.1
  have mono := w139606.1
  have w547274 := w398365 w139606
  have toIntegerAux := w809458 w139606
  have htLeRk := hbdAux.1
  obtain ⟨D', w935196, hD'⟩ := family γ Φ B s 𝓜 I g elimPos hcomp hbdAux n hn
  set scale : ℕ := D' * card Φ * g + 1 with w869997
  obtain ⟨e, w687124, he⟩ := hD' k scale
  have hgm : g ≤ G (G g) := (w547274 g).trans (w547274 _)
  have w671276 : D' ≤ G (G g) := by
    refine w935196.trans (mono ?_)
    have := w966708 w139606 g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have w551413 : scale ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := toIntegerAux (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have w337467 : e ≤ G (G (G (G (G g)))) := by
    refine w687124.trans (mono ?_)
    have h1 := w966708 w139606 (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (w547274 _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, w337467.trans (w659456 hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize w694793
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have w665333 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with w749989
  have w840669 : g' ≤ b := (w547274 g').trans ((w547274 _).trans (w547274 _))
  have w611138 : scale ≤ b := w551413.trans (mono (mono (mono hgg')))
  have w491870 : D' ≤ b := w671276.trans ((mono (mono hgg')).trans (w547274 _))
  have hcb : card 𝒞 ≤ b := w665333.trans (mono ((w547274 g').trans (w547274 _)))
  have hb1 := toIntegerAux b
  have w222481 : scale * l + (scale * D + D') + card 𝒞 ≤ G b := by
    have h1 : scale * l ≤ b * b := Nat.mul_le_mul w611138 (by omega)
    have h2 : scale * D ≤ b * b := Nat.mul_le_mul w611138 (by omega)
    nlinarith
  have hEvalE7 : ∀ f : 𝒞, w216022 (G b) { f.1 with N := scale * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (w840669.trans (w547274 b)), ?_⟩
    have h3 : scale * f.1.N ≤ b * b := Nat.mul_le_mul w611138 (by omega)
    change f.1.ε + scale * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, w084626, w553300, w819823, hEvalGtElim⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := scale * f.1.N })
    (scale * l) (scale * D + D') (G b) (w249337 (hgg'.trans (w840669.trans (w547274 b))) hbdAux) w222481
    hEvalE7
  have w070144 : 𝒜.w026080 I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, w686030, w595275, hR₀⟩ := w694793 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hdegAux, hEq34, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ w686030 w595275
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ smDep p _ _ 1 e ∧
        v943885.FpDual 𝓜 { f.1 with N := scale * f.1.N } (scale * l) (scale * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, w377669, w741944⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ w377669 w741944
    choose R hEvalGt w897961 using hR
    refine ⟨m, Q, A, R, h, hh, hdegAux, hEq34, fun i => ⟨qMemDep (hA i).1 ?_,
      fun f => ⟨qMemDep (hEvalGt i f) ?_, w819823 p n c f (Q i) (R i f) (w897961 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with w361927
  have w327851 : b ≤ g₂ := (w547274 b).trans (w547274 _)
  have w859303 : e ≤ g₂ := w337467.trans (mono (mono (mono (mono (mono hgg')))))
  have w027089 : 4 ≤ g₂ := w438069 w139606 _
  have w826957 : g₂ ≤ G g₂ := w547274 g₂
  have w211822 : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (TowerConstsAux Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [TowerConstsAux, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := w966708 w139606 g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ w027089
    omega
  have w939040 : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (w840669.trans (w327851.trans w826957))
  have w418684 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast w840669.trans (w327851.trans w826957)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, w857340⟩ := product γ (Fin s) Bool (TowerConstsAux Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (w553300 I elimPos) w070144 w211822 (w628373 w826957 w084626)
    (by rw [mul_one]; exact_mod_cast (w027089.trans w826957).trans' (by norm_num))
    (max_le (max_le (hExpSymNonneg.trans w939040) (hC'.trans w418684)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right w418684 hr0.le))
  have w083854 : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have w616420 : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast w659456 hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right w616420 w083854.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg hValuePos_4 hvAux hu hdl hW w298783 ha hb horder
  have hJA : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) w083854.le).le
  have hd0Aux : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := elimPos F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW w298783
  have hv0Aux : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have w176204 : ∀ (κ : v943885 Φ B s) (l₀ D₀ : ℕ), κ.mvP4 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hv0Aux _)) (pow_ne_zero _ (hv0Aux _))) (Units.ne_zero _)
  obtain ⟨hD0, hPolyGtMap, hz, hβ⟩ := hEvalGtElim F c t ϑ v u hdl hW w298783
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJA
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have hfunAux : (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.mvP4 𝓜 l D v u ^ scale * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [v943885.mvP4, Units.val_pow_eq_pow_val]
    ring
  have hsum := w833399 (fun f : 𝒞 => f.1.mvP4 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => w176204 _ _ _) (fun f => hv0Aux _) scale D' a' b'
  have hS : w136331 (fun f : 𝒞 => f.1.mvP4 𝓜 l D v u) a' b' =
      w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ w136331 (fun f : 𝒞 => v f.1.top) a' b' := by
    have := w985851 w099184 v hv0Aux (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hvAux g
      rw [AbcStatement.ht, hd, div_le_iff₀ hd0Aux] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJA
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hd0Aux.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAevalEqPow : (D' : ℝ) * card Φ * max C 0 + 1 ≤ scale := by
    have w906346 : max C 0 ≤ (g : ℝ) := max_le hExpSymNonneg (Nat.cast_nonneg g)
    rw [w869997]
    push_cast
    gcongr
  have hordAux : 1 * J ≤ w136331 (fun f : 𝒞 => w930919 c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      w021680 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hfunAux, hsum, hS]
    have w213934 : 0 ≤ (d : ℝ) * J := mul_nonneg hd0Aux.le hJA
    have h1 : (scale : ℝ) * (d * J) ≤ scale * w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * w136331 (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ scale * (d * J) :=
      mul_le_mul_of_nonneg_right hAevalEqPow w213934
    have hd1Aux : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast hd0Aux
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJA hd1Aux
    linarith
  have w357194 : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact w857340 F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← oneLeExpExp i]
        exact (hvAux _).trans (hle _ w357194)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hValuePos_4.trans (hle _ w357194)) hD0 hPolyGtMap
    (fun f h0 => w176204 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hordAux

end Arithmetic.V.w618655.MatFld
end
end

/- P.M26454 -/
section
noncomputable section
namespace Arithmetic.V.w618655.w798481
open Finset NumberField Height Module Arithmetic.V.valAuxL w313156 JetSystem w339702
  w458312

private theorem w059932 (S : JetSystem) (lead : S.B → S.σ) (hl : S.w892719 lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.OrderHypotheses x v) (hN : S.w192684 lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0) ∧ (∀ w, S.w105166 lead x v (b w) ≠ 0) ∧
      logHeight (S.w349835 v) ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w485692 S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => w484971 S h hl hN w
  choose b hb hbu hbbImpl using fun w : FinitePlace F => w614010 S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, cofNorm⟩ := w267053 x
  obtain ⟨T2A, hT2Impl⟩ := w267053 (S.w349835 v)
  obtain ⟨SpanAct, w828013⟩ := w267053 (fun k : S.Frame => S.w105166 lead x v k)
  set T := T1 ∪ T2A ∪ SpanAct with hT
  have w902941 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have w870312 : ∀ w ∉ T, w ∉ T2A := fun w hw h2 => hw (by simp [hT, h2])
  have w599381 : ∀ w ∉ T, w ∉ SpanAct := fun w hw h3 => hw (by simp [hT, h3])
  have hidAux : S.w349835 v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.w349835 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.w349835 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set w990159 : InfinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (a w))) with w353089
  set w003597 : FinitePlace F → ℝ := fun w => Real.log (w (S.w105166 lead x v (b w))) with hValuePos_35
  have hH : logHeight (S.w349835 v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    w142139 (S.w349835 v) ⟨Sum.inl, rfl⟩ hidAux T fun w hw i hi => hT2Impl w (w870312 w hw) i hi
  have hB : ∀ s, w485692 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    w142139 (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => cofNorm w (w902941 w hw) l hl'
  have hF : w449595 (S.w105166 lead x v) (S.w794167 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w + ∑ w ∈ T, w003597 w := by
    rw [w449595]
    congr 1
    refine (finsum_congr (g := w003597) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.w794167 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, hValuePos_35]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra w738511
    apply hw
    dsimp only
    rw [w828013 w (w599381 w w738511) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ w990159 w + ∑ s, M s w + c0 := by
    intro w
    have hIdealEqBy : 0 < w (S.w105166 lead x v (a w)) := w.1.pos (ha w).1
    have w869803 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have w106157 : 0 < ⨆ J, w (S.w349835 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidAux, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have hprodA : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => w869803 s
    have hle : (⨆ J, w (S.w349835 v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have diffExp := Real.log_le_log w106157 hle
    rw [Real.log_mul hK.ne' (mul_pos hprodA hIdealEqBy).ne', Real.log_mul hprodA.ne' hIdealEqBy.ne',
      Real.log_prod (fun s _ => (w869803 s).ne'), ← mul_pow, Real.log_pow] at diffExp
    simp only [hP, w353089, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ w003597 w + ∑ s, M' s w := by
    intro w
    have hIdealEqBy : 0 < w (S.w105166 lead x v (b w)) := w.1.pos (hb w).1
    have w869803 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have w106157 : 0 < ⨆ J, w (S.w349835 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hidAux, map_one]))
    have hprodA : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => w869803 s
    have hle : (⨆ J, w (S.w349835 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.w105166 lead x v (b w)) :=
      Real.iSup_le (hbbImpl w) (by positivity)
    have diffExp := Real.log_le_log w106157 hle
    rw [Real.log_mul hprodA.ne' hIdealEqBy.ne', Real.log_prod (fun s _ => (w869803 s).ne')] at diffExp
    simp only [hP', hValuePos_35, hM']
    linarith
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * w990159 w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * w990159 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          w098827, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, w003597 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (w003597 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have e3A : ∑ s, w485692 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, e3A]
  linarith

private theorem w782951 {G G' : ℕ → ℕ} (hL : Lift G G') (σ ν : Type) [Fintype σ]
    [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have hidAux : ∀ b, b ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) b).trans ((Nat.pow_le_pow_left (by omega) _).trans (hL.1.2 b))
  have hG : G m ≤ G' m := by
    have w832365 : G^[99] m = G^[98] (G m) := Function.iterate_succ_apply G 98 m
    exact (Function.id_le_iterate_of_id_le hidAux 98 (G m)).trans (w832365 ▸ hL.2 m)
  have hpowA : n * ((n + 1) * 3) ≤ (m + 2) ^ (m + 2) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · simp [show n = 0 by omega]
    have h3 : (m + 2) ^ 3 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    omega
  have diffExp : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left diffExp (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (hpowA.trans (hL.1.2 m)).trans hG

theorem w441173 : w093818 := by
  intro G G' hL S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := w059932 S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact w782951 hL S.σ S.ν

end Arithmetic.V.w618655.w798481
end
end

/- P.M82144 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open Polynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)

section Division
variable {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} {e : ℕ}

private theorem w370467 (hW : ∀ j, (W.coeff j).totalDegree ≤ e)
    (a : MvPolynomial σ ℤ) (k j : ℕ) :
    ((C a * X ^ k * W).coeff j).totalDegree ≤ a.totalDegree + e := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs
  · exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left (hW _) _)
  · simp

private theorem w255308 (hW : W.Monic)
    (he : ∀ j, (W.coeff j).totalDegree ≤ e) (m : ℕ) :
    ∀ (d : ℕ) (p : Polynomial (MvPolynomial σ ℤ)), p.natDegree ≤ m →
      (∀ j, (p.coeff j).totalDegree ≤ d) → ∀ j, ((Polynomial.modByMonic p W).coeff j).totalDegree ≤ d + m * e := by
  induction m with
  | zero =>
    intro d p hp hd j
    by_cases hlt : p.natDegree < W.natDegree
    · rw [(modByMonic_eq_self_iff hW).2 (degree_lt_degree hlt)]
      simpa using hd j
    · rw [hW.natDegree_eq_zero.1 (by omega), modByMonic_one]
      simp
  | succ m ih =>
    intro d p hp hd j
    by_cases hlt : p.natDegree < W.natDegree
    · rw [(modByMonic_eq_self_iff hW).2 (degree_lt_degree hlt)]
      exact (hd j).trans (Nat.le_add_right _ _)
    by_cases hp0 : p = 0
    · simp [hp0]
    set q := C p.leadingCoeff * X ^ (p.natDegree - W.natDegree) * W with hq
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
    have hdegAux : p.degree = q.degree := by
      rw [hq, hW.degree_mul, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hp0,
        degree_eq_natDegree hW.ne_zero]
      norm_cast
      omega
    have w601851 : p.leadingCoeff = q.leadingCoeff := by
      rw [hq, leadingCoeff_mul_monic hW, leadingCoeff_C_mul_X_pow]
    have hlowAux : (p - q).degree < p.degree := degree_sub_lt_left hdegAux hp0 w601851
    have w083233 : (p - q).natDegree ≤ m := by
      by_cases h0 : p - q = 0
      · simp [h0]
      have := natDegree_lt_natDegree h0 hlowAux
      omega
    have hrem : Polynomial.modByMonic p W = Polynomial.modByMonic (p - q) W := by
      rw [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hW).2 (dvd_mul_left _ _), sub_zero]
    have hcoeff : ∀ i, ((p - q).coeff i).totalDegree ≤ d + e := by
      intro i
      rw [coeff_sub]
      refine (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((hd i).trans (Nat.le_add_right _ _)) ?_)
      exact (w370467 he _ _ _).trans
        (Nat.add_le_add_right (hd p.natDegree) _)
    rw [hrem]
    have := ih (d + e) (p - q) w083233 hcoeff j
    nlinarith
end Division

section Size
open Arithmetic.V.v756704.w482132

private theorem w402825 (g : ℕ) :
    g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 4 with hg | hg
  · interval_cases g <;> norm_num
  have h1 : g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) =
      (g + 1) ^ 2 * (1 + g ^ 2 + 2 * g ^ 3) := by ring
  have h2 : (g + 2) ^ 4 =
      1 + g ^ 2 + 2 * g ^ 3 + (g ^ 4 + 6 * g ^ 3 + 23 * g ^ 2 + 32 * g + 15) := by
    ring
  calc _ = (g + 1) ^ 2 * (1 + g ^ 2 + 2 * g ^ 3) := h1
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ 4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (h2 ▸ Nat.le_add_right _ _)
    _ = (g + 2) ^ 6 := by rw [← pow_add]
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w662882 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B]
    {s g : ℕ} {𝓜 : BinGauss γ s Φ B} (h : w674945 g 𝓜) :
    v258190 𝓜 + 𝓜.W.natDegree ≤
      g * g + 2 * g + 1 + g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) := by
  obtain ⟨hcard, hdl, hW, w298783, hP⟩ := h
  have hrem : ∀ f (a b : Fin (𝓜.W.natDegree + 1)),
      ((v706487 𝓜 f a).coeff b).totalDegree ≤ g + 2 * g * g := by
    intro f a b
    have ha := a.2
    have hdegAux : (𝓜.el f * X ^ (a : ℕ)).natDegree ≤ 2 * g :=
      natDegree_mul_le.trans (by
        have := (w298783 f).1
        have := natDegree_X_pow_le (R := MvPolynomial (γ ⊕ Fin s) ℤ) (a : ℕ)
        have := hW.1
        omega)
    have := w255308 𝓜.monic.1 (fun j => (hW.2 j).1) (2 * g) g _ hdegAux
      (fun j => by rw [coeff_mul_X_pow']; split_ifs <;> simp [((w298783 f).2 _).1]) b
    rw [v706487]
    linarith
  have hB : ∑ β, (𝓜.P β).totalDegree ≤ Fintype.card B * g := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun β _ => (hP β).1).trans_eq ?_
    rw [Finset.card_univ, smul_eq_mul]
  have hΦ : (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((v706487 𝓜 f a).coeff b).totalDegree) ≤
      Fintype.card Φ * ((𝓜.W.natDegree + 1) * ((𝓜.W.natDegree + 1) * (g + 2 * g * g))) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun f _ => ?_).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    exact (Finset.sum_le_card_nsmul _ _ _ fun b _ => hrem f a b).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hρ : 𝓜.W.natDegree ≤ g := hW.1
  have w482167 : Fintype.card Φ * ((𝓜.W.natDegree + 1) * ((𝓜.W.natDegree + 1) * (g + 2 * g * g))) ≤
      g * ((g + 1) * ((g + 1) * (g + 2 * g * g))) := by
    gcongr
    omega
  have hBg : Fintype.card B * g ≤ g * g := Nat.mul_le_mul_right _ (by omega)
  rw [v258190]
  linarith [hdl.1]

end Size

theorem w998232 : w206877 := by
  intro G G' hGG' γ Φ B _ _ _ s 𝓜 g w989108
  refine ⟨Arithmetic.V.v756704.w482132.v258190 𝓜, 𝓜.W.natDegree, ?_, fun I w644785 Λ _ c hc => ?_⟩
  · have hidAux : id ≤ G := fun b => (Nat.le_add_right b 2).trans
      ((Nat.le_self_pow (by omega) _).trans (hGG'.1.2 b))
    calc _ ≤ _ := w662882 w989108
      _ ≤ (g + 2) ^ (g + 2) := w402825 g
      _ ≤ G g := hGG'.1.2 g
      _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le hidAux 98 (G g)
      _ ≤ G' g := (Function.iterate_succ_apply G 98 g).symm.le.trans (hGG'.2 g)
  · exact ⟨_, inferInstance, inferInstance, Arithmetic.V.v756704.w482132.w542192 c 𝓜 w644785 hc,
      Arithmetic.V.v756704.w482132.v135744 c 𝓜 w644785 hc⟩

end Arithmetic.V.w618655.MatFld
end
end

/- P.M90793 -/
section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP Arithmetic.V.v756704 Arithmetic.V.v621234

variable {G : ℕ → ℕ}

private theorem w598102 (hG : ValH G) {x b : ℕ} (h : x ≤ (b + 2) ^ 2) : x ≤ G b :=
  h.trans <| (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem w496146Aux90793 (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun x => show x ≤ G x from w598102 hG (by nlinarith)) hij b

theorem w947217 : w505106 := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', w935196, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have w303536 : D' ≤ G^[2] (g + n) :=
    w935196.trans (hL.1.1 (w598102 hL.1 (by nlinarith)))
  refine ⟨D', w303536.trans ((w496146Aux90793 hL.1 (by norm_num) _).trans (hL.2 _)), fun k a => ?_⟩
  obtain ⟨e₀, w951656, he₀⟩ := elim s n (a * k) hn
  have w253093 : e₀ ≤ G^[2] (g + n + k + a) :=
    w951656.trans (hL.1.1 (w598102 hL.1 (by nlinarith)))
  have hsum : a * k + D' ≤ G^[3] (g + n + k + a) := by
    have hak : a * k ≤ G (g + n + k + a) := w598102 hL.1 (by nlinarith)
    replace hak : a * k ≤ G^[2] (g + n + k + a) :=
      hak.trans (hL.1.1 (w598102 hL.1 (by nlinarith)))
    have w491870 : D' ≤ G^[2] (g + n + k + a) := w303536.trans ((hL.1.1.iterate 2) (by omega))
    rw [Function.iterate_succ_apply']
    exact w598102 hL.1 (by nlinarith)
  refine ⟨max e₀ (a * k + D'), ?_, fun p _ hp c hc Q₀ w686030 hk => ?_⟩
  · exact (max_le (w253093.trans (w496146Aux90793 hL.1 (by norm_num) _)) hsum).trans
      ((w496146Aux90793 hL.1 (by norm_num) _).trans (hL.2 _))
  obtain ⟨m, J, A, h, hh, hdegAux, hEq34, w817069⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp)
    (ResGeo.PFC p) (Q₀ ^ a) (pow_ne_zero a w686030) (w256765 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hdegAux.trans (le_max_left _ _), hEq34, fun i =>
    ⟨qMemDep (w817069 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a)
    (R₀ ^ a) (w256765 hR₀ a) (keyMvP2 𝓜 κ hF a) (J i) (w817069 i).1
  exact ⟨R', qMemDep hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end Arithmetic.V.w618655.MatFld
end
