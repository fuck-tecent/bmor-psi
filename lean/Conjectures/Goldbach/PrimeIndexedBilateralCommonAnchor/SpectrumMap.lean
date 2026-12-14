import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLimit
import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.Solenoid
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumWindow
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumSieve

open Filter
namespace BilateralAnchor

variable {d : ℕ → specFrame}

private theorem spec_base_rat {a q b r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : a*r ≡ b*q [MOD q*r]) :
    (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ)) = (((b : ℚ)/r : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨n, hn⟩ := Nat.modEq_iff_dvd.mp h
  have he : (b : ℚ) * q - a * r = (q : ℚ) * r * n := by exact_mod_cast hn
  symm
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  have hq' : (q : ℚ) ≠ 0 := by positivity
  have hr' : (r : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination -he

theorem spec_base_add (hd : specSeq d) (m l : ℤ) (a q b r : ℕ)
    (hq : 0 < q) (hr : 0 < r) :
    specClass d (m • specOne + specRat a q) + specClass d (l • specOne + specRat b r) =
      specClass d ((m+l) • specOne + specRat (a*r+b*q) (q*r)) := by
  rw [← map_add, specClass_eq]
  filter_upwards [hd.2.2.2.1 (q*r) (Nat.mul_pos hq hr)] with k hk
  have h₁ : (d k).M/q = r*((d k).M/(q*r)) := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_right q r) hk), ← mul_assoc,
      Nat.mul_div_cancel' hk]
  have h₂ : (d k).M/r = q*((d k).M/(q*r)) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_left r q) hk), ← mul_assoc, mul_comm r q,
      Nat.mul_div_cancel' hk]
  rw [map_add, specFrame.eval_base, specFrame.eval_base, specFrame.eval_base, h₁, h₂]
  push_cast
  ring

/-- Integer shifts and fixed rational harmonics have simultaneous additive coordinates. -/
theorem spec_base_hom (hd : specSeq d) :
    ∃ φ : specBase d hd →+ ℚ × AddCircle (1 : ℚ),
      ∀ (m : ℤ) (a q : ℕ), 0 < q → ∀ x : specBase d hd,
      (x : specGroup d) = specClass d (m • specOne + specRat a q) →
      φ x = ((m : ℚ), (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) := by
  have hrep : ∀ x : specBase d hd, ∃ (m : ℤ) (a q : ℕ), 0 < q ∧
      (x : specGroup d) = specClass d (m • specOne + specRat a q) :=
    fun x => mem_specBase.mp x.property
  choose M A Q hQ hE using hrep
  let f (x : specBase d hd) : ℚ × AddCircle (1 : ℚ) :=
    ((M x : ℚ), (((A x : ℚ)/Q x : ℚ) : AddCircle (1 : ℚ)))
  have hf (m : ℤ) (a q : ℕ) (hq : 0 < q) (x : specBase d hd)
      (hx : (x : specGroup d) = specClass d (m • specOne + specRat a q)) :
      f x = ((m : ℚ), (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) := by
    obtain ⟨hm, ha⟩ := (spec_base_eq hd _ _ _ _ _ _ (hQ x) hq).mp ((hE x).symm.trans hx)
    exact Prod.ext (congrArg (fun z : ℤ => (z : ℚ)) hm) (spec_base_rat (hQ x) hq ha)
  have hadd (x y : specBase d hd) : f (x+y) = f x + f y := by
    have he := spec_base_add hd (M x) (M y) (A x) (Q x) (A y) (Q y) (hQ x) (hQ y)
    rw [← hE x, ← hE y] at he
    rw [hf _ _ _ (Nat.mul_pos (hQ x) (hQ y)) (x+y) he]
    apply Prod.ext
    · exact Int.cast_add _ _
    · simp only [Prod.snd_add, f]
      rw [← AddCircle.coe_add]
      apply congrArg (fun t : ℚ => (t : AddCircle (1 : ℚ)))
      have hx : (Q x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ x).ne'
      have hy : (Q y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hQ y).ne'
      push_cast
      field_simp
  exact ⟨AddMonoidHom.mk' f hadd, hf⟩

end BilateralAnchor

open scoped nonZeroDivisors
namespace BilateralAnchor

/-- Rationalization embeds a countable torsion-free abelian group in a
countable direct sum of copies of the rationals. -/
theorem spec_embed_countable (G : Type*) [AddCommGroup G] [Countable G]
    (ht : ∀ n : ℕ, 0 < n → ∀ x : G, n • x = 0 → x = 0) :
    ∃ φ : G →+ (ℕ →₀ ℚ), Function.Injective φ := by
  let ι := LocalizedModule.mkLinearMap ℤ⁰ G
  have hι : Function.Injective ι := by
    intro x y he
    change LocalizedModule.mk x (1 : ℤ⁰) = LocalizedModule.mk y (1 : ℤ⁰) at he
    obtain ⟨s, hs⟩ := LocalizedModule.mk_eq.mp he
    rw [one_smul, one_smul] at hs
    have hn := nonZeroDivisors.ne_zero s.property
    have hz : (s : ℤ) • (x-y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hs
    apply sub_eq_zero.mp
    apply ht (s : ℤ).natAbs (Int.natAbs_pos.mpr hn)
    rcases Int.natAbs_eq (s : ℤ) with hp | hp
    · rwa [hp, natCast_zsmul] at hz
    · rwa [hp, neg_smul, natCast_zsmul, neg_eq_zero] at hz
  let : Module ℚ (LocalizedModule ℤ⁰ G) := LocalizedModule.moduleOfIsLocalization
  have hs : Function.Surjective (fun p : G × ℤ⁰ => LocalizedModule.mk p.1 p.2) := by
    intro x
    induction x using LocalizedModule.induction_on with
    | _ m s => exact ⟨(m,s), rfl⟩
  let : Countable (LocalizedModule ℤ⁰ G) := hs.countable
  let B := Module.Free.chooseBasis ℚ (LocalizedModule ℤ⁰ G)
  let : Countable (Module.Free.ChooseBasisIndex ℚ (LocalizedModule ℤ⁰ G)) :=
    B.injective.countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat
    (Module.Free.ChooseBasisIndex ℚ (LocalizedModule ℤ⁰ G))
  refine ⟨(Finsupp.mapDomain.addMonoidHom e).comp
    (B.repr.toLinearMap.toAddMonoidHom.comp ι.toAddMonoidHom), ?_⟩
  exact (Finsupp.mapDomain_injective he).comp (B.repr.injective.comp hι)

theorem spec_embed (d : ℕ → specFrame) (hd : specSeq d) (hs : specStable d) :
    ∃ φ : (specGroup d ⧸ specBase d hd) →+ (ℕ →₀ ℚ), Function.Injective φ := by
  refine spec_embed_countable _ ?_
  intro n hn x hx
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (specBase d hd) x
  rw [← map_nsmul] at hx
  exact (QuotientAddGroup.eq_zero_iff (N := specBase d hd) y).mpr
    (spec_pure d hd hs n hn y ((QuotientAddGroup.eq_zero_iff (N := specBase d hd) _).mp hx))

end BilateralAnchor

namespace BilateralAnchor

/-- Both rational coordinates are divisible groups, so their product has
Baer's extension property over the integers. -/
theorem spec_extend {G : Type*} [AddCommGroup G] (S : AddSubgroup G)
    (f : S →+ (ℚ × AddCircle (1 : ℚ))) :
    ∃ F : G →+ (ℚ × AddCircle (1 : ℚ)), ∀ x : S, F x = f x := by
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible (ℚ × AddCircle (1 : ℚ))).extension_property_addMonoidHom
    S.subtype Subtype.val_injective f
  exact ⟨F, DFunLike.congr_fun hF⟩

end BilateralAnchor

open Finset

namespace BilateralAnchor

private noncomputable def specSoloEval (q : ℕ →₀ ℚ) : (ℕ → Solo) →+ Tone where
  toFun x := q.sum fun i t => soloHom (x i) t
  map_zero' := by simp [Finsupp.sum]
  map_add' x y := by
    change (∑ i ∈ q.support, ((x i).val (q i) + (y i).val (q i))) = _
    exact sum_add_distrib

/-- Finitely supported rational frequencies pair additively with a product of solenoids. -/
noncomputable def specSolo : (ℕ →₀ ℚ) →+ ((ℕ → Solo) →+ Tone) :=
  AddMonoidHom.mk' specSoloEval (by
    intro q r
    apply AddMonoidHom.ext
    intro x
    exact Finsupp.sum_add_index' (h := fun i t => soloHom (x i) t)
      (fun i => map_zero (soloHom (x i))) (fun i => map_add (soloHom (x i))))

theorem specSolo_apply (q : ℕ →₀ ℚ) (x : ℕ → Solo) :
    specSolo q x = ∑ i ∈ q.support, (x i).val (q i) := rfl

theorem specSolo_continuous (q : ℕ →₀ ℚ) : Continuous (specSolo q) := by
  simp_rw [show ⇑(specSolo q) = (fun x => ∑ i ∈ q.support, (x i).val (q i)) from rfl]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply (q i)).comp (continuous_subtype_val.comp (continuous_apply i))

/-- A single nonzero frequency coordinate suffices to attain any circle value. -/
theorem specSolo_surjective {q : ℕ →₀ ℚ} (hq : q ≠ 0) :
    Function.Surjective (specSolo q) := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hq
  have hqi : (q i : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  intro y
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, (r : Tone) = y := QuotientAddGroup.mk_surjective _
  let x (j : ℕ) := if j = i then soloReal (r / q i) else (0 : Solo)
  refine ⟨x, ?_⟩
  rw [specSolo_apply, sum_eq_single_of_mem i hi]
  · simp only [x, ite_true, soloReal_apply, mul_div_cancel₀ _ hqi]
  · intro j _ hji
    rw [show x j = 0 from ite_eq_right hji]
    rfl

theorem specSolo_ne_zero {q : ℕ →₀ ℚ} (hq : q ≠ 0) : specSolo q ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Tone)
  obtain ⟨x, hx⟩ := specSolo_surjective hq y
  intro h
  exact hy (by rw [← hx, h]; rfl)

theorem specSolo_injective : Function.Injective specSolo := by
  intro q r he
  by_contra h
  exact specSolo_ne_zero (sub_ne_zero.mpr h) (by rw [map_sub, he, sub_self])

end BilateralAnchor

namespace BilateralAnchor

private theorem spec_rat_dvd {a q : ℕ} (hq : 0 < q)
    (h : (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ)) = 0) : q ∣ a := by
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one, eq_div_iff (by positivity : (q : ℚ) ≠ 0)] at hn
  apply Int.natCast_dvd_natCast.mp
  refine ⟨n, ?_⟩
  rw [mul_comm]
  exact_mod_cast hn.symm

/-- The first map records integer and rational frequencies on the base. The
second detects the quotient by the base and supplies an onto circle character
for every frequency outside the base. -/
theorem spec_model_map {d : ℕ → specFrame} (hd : specSeq d) (hs : specStable d) :
    ∃ (φ : specGroup d →+ ℚ × AddCircle (1 : ℚ)) (ψ : specGroup d →+ (ℕ →₀ ℚ)),
      (∀ (m : ℤ) (a q : ℕ), 0 < q →
        φ (specClass d (m • specOne + specRat a q)) =
          ((m : ℚ), (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ)))) ∧
      (∀ x, ψ x = 0 ↔ x ∈ specBase d hd) ∧
      Function.Injective (φ.prod ψ) ∧
      ∀ x, x ∉ specBase d hd → Function.Surjective (specSolo (ψ x)) := by
  obtain ⟨f, hf⟩ := spec_base_hom hd
  obtain ⟨φ, hφ⟩ := spec_extend (specBase d hd) f
  obtain ⟨ι, hι⟩ := spec_embed d hd hs
  let ψ := ι.comp (QuotientAddGroup.mk' (specBase d hd))
  have hp (m : ℤ) (a q : ℕ) (hq : 0 < q) :
      φ (specClass d (m • specOne + specRat a q)) =
        ((m : ℚ), (((a : ℚ)/q : ℚ) : AddCircle (1 : ℚ))) := by
    let x : specBase d hd :=
      ⟨specClass d (m • specOne + specRat a q), mem_specBase.mpr ⟨m,a,q,hq,rfl⟩⟩
    exact (hφ x).trans (hf m a q hq x rfl)
  have hψ (x : specGroup d) : ψ x = 0 ↔ x ∈ specBase d hd := by
    unfold ψ
    rw [AddMonoidHom.comp_apply, ← map_zero ι, hι.eq_iff]
    exact QuotientAddGroup.eq_zero_iff (N := specBase d hd) x
  have hker (x : specGroup d) (h₁ : φ x = 0) (h₂ : ψ x = 0) : x = 0 := by
    obtain ⟨m,a,q,hq,rfl⟩ := mem_specBase.mp ((hψ x).mp h₂)
    rw [hp m a q hq] at h₁
    have hm : (m : ℚ) = 0 := congrArg Prod.fst h₁
    exact (spec_base_zero hd m a q hq).mpr
      ⟨by exact_mod_cast hm, spec_rat_dvd hq (congrArg Prod.snd h₁)⟩
  refine ⟨φ, ψ, hp, hψ, ?_, fun x hx => specSolo_surjective (mt (hψ x).mp hx)⟩
  intro x y he
  apply sub_eq_zero.mp
  apply hker
  · rw [map_sub, sub_eq_zero]
    exact congrArg Prod.fst he
  · rw [map_sub, sub_eq_zero]
    exact congrArg Prod.snd he

end BilateralAnchor

open Filter Finset

namespace BilateralAnchor

/-- Off the base, no fixed positive multiple can have a bounded integer
representative along a stable sequence of frames. -/
theorem spec_off_base (d : ℕ → specFrame) (hd : specSeq d) (hs : specStable d)
    (c : specCode) (hc : specClass d c ∉ specBase d hd) (q : ℕ) (hq : 0 < q)
    (B : ℕ) : ∀ᶠ k in atTop, ∀ m : ℤ, m.natAbs ≤ B →
      q • (d k).eval c ≠ (m : ZMod (d k).M) := by
  have ht : ∀ᶠ k in atTop, ∀ m ∈ Icc (-(B : ℤ)) (B : ℤ),
      (d k).eval (q • c) = (d k).eval (m • specOne + specRat 0 1) ↔
        specClass d (q • c) = specClass d (m • specOne + specRat 0 1) :=
    (eventually_all_finset _).mpr fun m _ =>
      hs.eventually_eq (q • c) (m • specOne + specRat 0 1)
  filter_upwards [ht] with k hk
  intro m hm he
  apply hc
  apply spec_pure d hd hs q hq
  refine mem_specBase.mpr ⟨m, 0, 1, by decide, ?_⟩
  rw [← map_nsmul]
  apply (hk m (mem_Icc.mpr (by omega))).mp
  rw [map_nsmul, specFrame.eval_base, zero_mul, Nat.cast_zero, add_zero]
  exact he

/-- Both nonnegative representatives of the signed frequency escape every
fixed finite interval. -/
theorem spec_off_base_min (d : ℕ → specFrame) (hd : specSeq d) (hs : specStable d)
    (c : specCode) (hc : specClass d c ∉ specBase d hd) (q : ℕ) (hq : 0 < q)
    (B : ℕ) : ∀ᶠ k in atTop,
      B < min (q • (d k).eval c).val (-(q • (d k).eval c)).val := by
  filter_upwards [spec_off_base d hd hs c hc q hq B] with k hk
  let y := q • (d k).eval c
  change B < min y.val (-y).val
  refine lt_min (lt_of_not_ge ?_) (lt_of_not_ge ?_)
  · intro h
    apply hk (y.val : ℤ) (by omega)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro h
    apply hk (-((-y).val : ℤ)) (by omega)
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]

end BilateralAnchor

open Finset Filter Topology

namespace BilateralAnchor

section
variable {M : ℕ} [NeZero M]

private theorem specPulse_gap (x : ZMod M) (hx : x ≠ 0) :
    ((min x.val (-x).val : ℕ) : ℝ) ≤ (M : ℝ) * ‖1 - ZMod.stdAddChar x‖ := by
  have : NeZero x := ⟨hx⟩
  suffices h : ∀ a : ℤ, ((min x.val (-x).val : ℕ) : ℤ) ≤ |((1 : ℕ) : ℤ)*x.val - a*M| by
    simpa only [Nat.cast_one, one_mul] using spec_far_raw M _ x 1 h
  intro a
  rw [ZMod.val_neg_of_ne_zero, Nat.cast_one, one_mul]
  rcases le_or_gt a 0 with ha | ha
  · have hm := mul_nonpos_of_nonpos_of_nonneg ha (Int.natCast_nonneg M)
    exact le_trans (by omega) (le_abs_self _)
  · have hm : (M : ℤ) ≤ a * M := le_mul_of_one_le_left (Int.natCast_nonneg M) ha
    have hx' := x.val_lt
    exact le_trans (by omega) (neg_le_abs _)

private theorem specIndicator_sum (x : ZMod M) :
    (∑ y : ZMod M, (specIndicator y : ℂ) * ZMod.stdAddChar (y*x)) =
      ∑ n ∈ range (specWidth M), ZMod.stdAddChar x ^ n := by
  simp only [specIndicator, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    ite_mul, one_mul, zero_mul, ← sum_filter]
  have hw (n : ℕ) (hn : n ∈ range (specWidth M)) : n < M := by
    rw [mem_range, specWidth] at hn
    omega
  refine sum_bij' (fun y _ => y.val) (fun n _ => (n : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hy => mem_range.mpr (mem_filter.mp hy).2
  · intro n hn
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt (hw n hn)]
    exact mem_range.mp hn
  · exact fun _ _ => ZMod.natCast_zmod_val _
  · exact fun n hn => ZMod.val_natCast_of_lt (hw n hn)
  · intro y _
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem specIndicator_decay (x : ZMod M) (hx : x ≠ 0) :
    ‖specHat specIndicator x‖ ≤ 2 / ((min x.val (-x).val : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < ((min x.val (-x).val : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (ZMod.val_pos.mpr hx) (ZMod.val_pos.mpr (neg_ne_zero.mpr hx)))
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hχ : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
  rw [norm_specHat, specIndicator_sum, le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (specPulse_gap x hx) (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hM.ne', norm_sub_rev 1, ← norm_mul, geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, hχ, one_pow, norm_one]
  norm_num

theorem specPulse_decay (x : ZMod M) (hx : x ≠ 0) :
    ‖specHat specPulse x‖ ≤ 2 / ((min x.val (-x).val : ℕ) : ℝ) := by
  have hu : ‖specHat specIndicator x‖ ≤ 1 := by
    refine (norm_specHat_le _ _).trans ((div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))).mpr ?_)
    have hi (n : ZMod M) : |specIndicator n| ≤ 1 := by
      rw [abs_of_nonneg (specIndicator_bounds n).1]
      exact (specIndicator_bounds n).2
    refine (sum_le_sum fun n _ => hi n).trans_eq ?_
    simp [ZMod.card]
  rw [specPulse, norm_specHat_auto, sq]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (specIndicator_decay x hx)

end

theorem specPulse_tendsto {M : ℕ → ℕ} [∀ k, NeZero (M k)]
    (x : ∀ k, ZMod (M k))
    (h : Tendsto (fun k => min (x k).val (-(x k)).val) atTop atTop) :
    Tendsto (fun k => specHat specPulse (x k)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => (2 : ℝ) / ((min (x k).val (-(x k)).val : ℕ) : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.eventually_gt_atTop 0] with k hk
  have hx : x k ≠ 0 := ZMod.val_pos.mp (lt_of_lt_of_le hk (min_le_left _ _))
  exact specPulse_decay _ hx

end BilateralAnchor

open Filter Finset Topology

namespace BilateralAnchor

private theorem spec_gate_gap {M : ℕ} [NeZero M] (r a : ZMod M) (q B : ℕ)
    (hr : ∀ m : ℤ, m.natAbs ≤ q * B → q • r ≠ (m : ZMod M))
    (ha : (q : ZMod M) * (r - a) = 0) :
    B < min a.val (-a).val := by
  rw [mul_sub, sub_eq_zero] at ha
  refine lt_min (lt_of_not_ge ?_) (lt_of_not_ge ?_)
  · intro h
    apply hr ((q * a.val : ℕ) : ℤ)
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul_left q h
    · rw [nsmul_eq_mul, ha, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  · intro h
    apply hr (-((q * (-a).val : ℕ) : ℤ))
    · rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left q h
    · rw [nsmul_eq_mul, ha, Int.cast_neg, Int.cast_natCast, Nat.cast_mul,
        ZMod.natCast_zmod_val, mul_neg, neg_neg]

/-- A periodic factor translates pulse frequencies only by multiples of the
reciprocal period. A gap for the period multiple therefore controls every
contributing term in the convolution. -/
theorem specGate_off_bound {M : ℕ} [NeZero M] (P : ℕ) (hp : specPeriod P ∣ M)
    (r : ZMod M) (B : ℕ) (hb : 0 < B)
    (hr : ∀ m : ℤ, m.natAbs ≤ specPeriod P * B → specPeriod P • r ≠ (m : ZMod M)) :
    ‖specHat (specGate P) r‖ ≤ 2 / (B : ℝ) * specGateCost P := by
  unfold specGate
  rw [specHat_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : ZMod M, (2 / (B : ℝ)) * ‖specHat (specRough P) (r-a)‖ := by
      refine sum_le_sum fun a _ => ?_
      rw [norm_mul]
      by_cases ha : (specPeriod P : ZMod M) * (r-a) = 0
      · have hg := spec_gate_gap r a (specPeriod P) B hr ha
        have hx : a ≠ 0 := ZMod.val_pos.mp ((hb.trans hg).trans_le (min_le_left _ _))
        refine mul_le_mul_of_nonneg_right ((specPulse_decay a hx).trans ?_) (norm_nonneg _)
        exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hb)
          (Nat.cast_le.mpr hg.le)
      · rw [specHat_period_zero _ _ (specRough_period P hp) _ ha, norm_zero, mul_zero, mul_zero]
    _ = 2 / (B : ℝ) * specNorm (specRough (M := M) P) := by
      rw [← mul_sum]
      exact congrArg (2 / (B : ℝ) * ·) (Equiv.sum_comp (Equiv.subLeft r)
        (fun a => ‖specHat (specRough P) a‖))
    _ ≤ _ := mul_le_mul_of_nonneg_left (specNorm_rough P hp) (by positivity)

/-- Every limiting gate is supported on the base subgroup. -/
theorem specRepresents.gate_zero {d : ℕ → specFrame} {A : specData d}
    (ha : specRepresents d A) (hd : specSeq d) (hs : specStable d)
    (P : ℕ) (x : specGroup d) (hx : x ∉ specBase d hd) : A (.inr P) x = 0 := by
  obtain ⟨c, rfl⟩ := specClass_surjective d x
  have ht : Tendsto (fun B : ℕ => (2 : ℝ) / (B : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun B : ℕ => (2 : ℝ) / (B : ℝ) * specGateCost P) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (specGateCost P)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht'
  filter_upwards [eventually_gt_atTop 0] with B hb
  apply le_of_tendsto (ha (.inr P) c).norm
  filter_upwards [hd.2.2.2.1 (specPeriod P) (specPeriod_pos P),
    spec_off_base d hd hs c hx (specPeriod P) (specPeriod_pos P) (specPeriod P * B)] with k hp hr
  exact specGate_off_bound P hp ((d k).eval c) B hb hr

end BilateralAnchor
