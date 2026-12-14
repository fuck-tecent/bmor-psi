import Conjectures.Goldbach.Ogp14SecondUnion13.Part5Defs
import Conjectures.Goldbach.Ogp14SecondUnion13.Part7Shifts
import Conjectures.Goldbach.GrhProgressionError
import Main

-- Adapted for the second curve from Ogp14FirstUnion13 at 25b08373e.

open Finset Real Filter
open scoped Classical
noncomputable section
namespace SecondUnion.Geometry

def smallTorsion (δ : ℝ) (X p : ℕ) : Prop :=
  ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (red p).Δ ≠ 0 ∧ ∃ l ∈ large (Pt p) (cutoff X),
      (l : ℝ) ≤ (X : ℝ) ^ (1/4+δ) ∧ ¬ ∃ f : Pt p →+ ZMod l, chart l f

lemma finite_dichotomy {Q : Type} [AddCommGroup Q] [Finite Q] {l : ℕ} [Fact l.Prime]
    [Module (ZMod l) Q] (h1 : 1 < Nat.card Q) :
    l ^ 2 ≤ Nat.card Q ∨ Nonempty (Q ≃+ ZMod l) := by
  have hl : l.Prime := Fact.out
  have heq : Nat.card Q = l ^ Module.finrank (ZMod l) Q := by
    exact (Module.natCard_eq_pow_finrank (K := ZMod l) (V := Q)).trans
      (congrArg (fun n : ℕ => n ^ Module.finrank (ZMod l) Q) (Nat.card_zmod l))
  rw [heq] at h1 ⊢
  by_cases h : 2 ≤ Module.finrank (ZMod l) Q
  · exact Or.inl (Nat.pow_le_pow_right hl.pos h)
  have hh : Module.finrank (ZMod l) Q = 1 := by
    by_contra hne
    rw [show Module.finrank (ZMod l) Q = 0 by omega, pow_zero] at h1
    omega
  let e := LinearEquiv.ofFinrankEq (R := ZMod l) Q (ZMod l) (by rw [hh,Module.finrank_self])
  exact Or.inr ⟨e.toAddEquiv⟩

lemma torsion_lower {G : Type} [AddCommGroup G] [Finite G] {l : ℕ} (hl : l.Prime)
    (hdiv : l ∣ Nat.card G) (hn : ¬ ∃ f : G →+ ZMod l, chart l f) :
    l ^ 2 ≤ Nat.card (AddSubgroup.torsionBy G (l : ℤ)) := by
  let : Fact l.Prime := ⟨hl⟩
  let f := nsmulAddMonoidHom (α := G) l
  let Q := G ⧸ f.range
  let : Module (ZMod l) Q := QuotientAddGroup.zmodModule (n := l) (H := f.range) fun x => ⟨x,rfl⟩
  have : Finite Q := inferInstanceAs (Finite (G ⧸ f.range))
  have he : f.ker = AddSubgroup.torsionBy G (l : ℤ) := by
    ext
    exact AddSubgroup.torsionBy.nsmul_iff.symm
  have hc : Nat.card f.ker = Nat.card Q := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    rw [AddSubgroup.card_ker_mul_card_range]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have h1 : 1 < Nat.card f.ker := by
    let := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at hdiv
    obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G := G) l hdiv
    have hmem : x ∈ f.ker := by
      change l • x = 0
      rw [← hx, addOrderOf_nsmul_eq_zero]
    have hnz : x ≠ 0 := by
      rintro rfl
      exact hl.ne_one (hx.symm.trans addOrderOf_zero)
    let : Nontrivial f.ker := ⟨⟨⟨x,hmem⟩,0,fun he => hnz (congrArg Subtype.val he)⟩⟩
    exact Finite.one_lt_card
  rw [← he, hc]
  rw [hc] at h1
  rcases finite_dichotomy (l := l) h1 with h | hequiv
  · exact h
  obtain ⟨e⟩ := hequiv
  exfalso
  apply hn
  refine ⟨e.toAddMonoidHom.comp (QuotientAddGroup.mk' f.range),
    e.surjective.comp (QuotientAddGroup.mk'_surjective _),fun x => ?_⟩
  exact e.map_eq_zero_iff.trans (QuotientAddGroup.eq_zero_iff x)

open WeierstrassCurve TauCeti.Isogeny TauCeti.Isogeny.Hom

set_option maxHeartbeats 900000 in
lemma full_det {p l : ℕ} [hp : Fact p.Prime] [Fact l.Prime]
    (C : WeierstrassCurve (ZMod p)) [C.IsElliptic] (hne : l ≠ p)
    (hlo : l ^ 2 ≤ Nat.card (AddSubgroup.torsionBy C.toAffine.Point (l : ℤ))) :
    Nat.card (AddSubgroup.torsionBy C.toAffine.Point (l : ℤ)) = l ^ 2 ∧ l ∣ p - 1 := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hn : (l : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out (Fact.out : l.Prime)).mp h).symm
  have hk : (l : K) ≠ 0 := by rwa [← map_natCast f, map_ne_zero]
  have hc : Nat.card (AddSubgroup.torsionBy (C.map f).toAffine.Point (l : ℤ)) = l ^ 2 := by
    rw [(C.map f).natCard_torsionBy (by rwa [Int.cast_natCast] : ((l : ℤ) : K) ≠ 0),
      Int.natAbs_natCast]
  have hl : l.Prime := Fact.out
  have : Finite (AddSubgroup.torsionBy (C.map f).toAffine.Point (l : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hl.ne_zero)
  have hcard : Nat.card (AddSubgroup.torsionBy C.toAffine.Point (l : ℤ)) = l ^ 2 := by
    apply le_antisymm _ hlo
    rw [← hc]
    exact Nat.card_le_card_of_injective _ (C.torsionMapAlong_injective f (l : ℤ))
  refine ⟨hcard,?_⟩
  have hs := (C.torsionMapAlong_bijective_of_natCard f
    (by rwa [Int.cast_natCast] : ((l : ℤ) : ZMod p) ≠ 0) hcard).2
  have hid : (ofIsogeny (baseChangeFrobenius K C.toAffine)).torsionLinearMap l =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [torsionLinearMap_apply,pointMap_ofIsogeny_baseChangeFrobenius,LinearMap.id_apply]
    apply (Affine.Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange C _).mpr
    obtain ⟨y,hy⟩ := hs x
    refine ⟨y.val,?_⟩
    have he := congrArg Subtype.val hy
    rw [C.coe_torsionMapAlong_apply] at he
    exact (Affine.Point.mapAlong_eq_map (K := K) y.val).symm.trans he
  have hdet := det_torsionLinearMap_ofIsogeny_baseChangeFrobenius C.toAffine hk
  rw [hid,LinearMap.det_id,Nat.card_zmod] at hdet
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.out.one_le, Nat.cast_one, ← hdet, sub_self]


lemma chart_dvd {p l : ℕ} [hp : Fact p.Prime] (_hp5 : 5 ≤ p) (hd : (red p).Δ ≠ 0)
    (hl : l.Prime) (_hl3 : 3 ≤ l) (hdiv : l ∣ Nat.card (Pt p))
    (hn : ¬ ∃ f : Pt p →+ ZMod l, chart l f) : l ^ 2 ∣ Nat.card (Pt p) ∧ l ∣ p - 1 := by
  let C := W.map (Int.castRingHom (ZMod p))
  have : C.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hd⟩
  have : Finite (Pt p) := ptFinite p
  let : Fact l.Prime := ⟨hl⟩
  have hlo := torsion_lower hl hdiv hn
  have hne : l ≠ p := by
    rintro rfl
    have ht := WeierstrassCurve.natCard_torsionBy_le l C
    rw [show (fun a b : ZMod l => Classical.propDecidable (a = b)) = ZMod.decidableEq l from Subsingleton.elim _ _] at ht
    have := hlo.trans ht
    nlinarith [hl.two_le]
  obtain ⟨hc,hdvd⟩ := full_det C hne hlo
  exact ⟨hc ▸ (AddSubgroup.card_addSubgroup_dvd_card _),hdvd⟩

lemma log_square (b C : ℝ) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, C * (log X)^2 ≤ (X : ℝ)^b := by
  filter_upwards [eventually_ge_atTop 2,
    ((tendsto_exp_mul_div_rpow_atTop 2 b hb).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_ge_atTop C)] with X hx h
  have hx' : (1 : ℝ) < X := by exact_mod_cast hx
  have hl := log_pos hx'
  simp only [Function.comp_apply, Real.rpow_two] at h
  rw [Real.rpow_def_of_pos (by linarith : 0 < (X:ℝ)), mul_comm (log _)]
  exact (le_div_iff₀ (by positivity : 0 < (log X)^2)).mp h

open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg) in
set_option maxHeartbeats 700000 in
lemma residue_mass (H : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ l : ℕ, l.Prime → (l : ℝ) ≤ (X : ℝ)^((1 : ℝ)/3) →
      mass H X (fun p => l ∣ p - 1) ≤ 3 * exp H / (l : ℝ) := by
  obtain ⟨C,hC,he⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  filter_upwards [eventually_ge_atTop 2, log_square (1/6) (9*C) (by norm_num)] with X hX hlog
  intro l hl hu
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : 0 < (X : ℝ) := by linarith
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  have hl0 : 0 < (l:ℝ) := by linarith
  have hle : (l:ℝ) ≤ X := hu.trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
  have h1 : log (2 * l * (X:ℝ)) ≤ 3 * log X := by
    rw [log_mul (by positivity) hx0.ne', log_mul (by norm_num) hl0.ne']
    linarith [log_le_log (by norm_num) hx, log_le_log hl0 hle]
  have h2 : 0 ≤ log (2 * l * (X:ℝ)) := log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (by linarith)) (by linarith))
  have herr : C * √(X:ℝ) * (log (2 * l * (X:ℝ)))^2 ≤ (X:ℝ)/l := by
    rw [le_div_iff₀ hl0]
    calc
      _ ≤ C * √(X:ℝ) * (3 * log X)^2 * (X:ℝ)^((1:ℝ)/3) := by
        gcongr
      _ = (9*C * (log X)^2) * (√(X:ℝ) * (X:ℝ)^((1:ℝ)/3)) := by ring
      _ ≤ (X:ℝ)^((1:ℝ)/6) * (√(X:ℝ) * (X:ℝ)^((1:ℝ)/3)) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by
        rw [sqrt_eq_rpow, ← rpow_add hx0, ← rpow_add hx0]
        norm_num
  have hφ : (X:ℝ) / (l.totient : ℝ) ≤ 2 * ((X:ℝ)/l) := by
    rw [Nat.totient_prime hl,Nat.cast_sub hl.one_le,Nat.cast_one, ← mul_div_assoc,
      div_le_div_iff₀ (by linarith) hl0]
    nlinarith
  let A := (range (X + 1)).filter (fun k => Nat.mod k l = Nat.mod 1 l)
  have ha : ∑ k ∈ A, vonMangoldt k ≤ 3 * ((X:ℝ) / l) := by
    have hh := (abs_le.mp (he l 1 X hl.pos (Nat.coprime_one_left _) hX)).2
    change ∑ k ∈ A, vonMangoldt k - (X:ℝ) / l.totient ≤ _ at hh
    linarith only [hh,hφ,herr]
  let S := (window H X).filter fun p => l ∣ p - 1
  have heq : mass H X (fun p => l ∣ p - 1) = ∑ p ∈ S, w p := by
    unfold mass S
    congr 2
  rw [heq]
  have hs : S ⊆ A := by
    intro p hp
    obtain ⟨h,hdiv⟩ := mem_filter.mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp (mem_filter.mp h).1
    refine mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hi).2; omega),?_⟩
    exact (Nat.modEq_iff_dvd' hp'.one_le).mpr hdiv |>.symm
  calc
    _ ≤ ∑ p ∈ S, exp H / (X:ℝ) * vonMangoldt p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp1,hp2⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hpr := (mem_filter.mp hp1).2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      rw [vonMangoldt_apply_prime hpr,w,div_mul_eq_mul_div,div_le_div_iff₀ hp0 hx0]
      have h3 := (div_lt_iff₀ (exp_pos H)).mp hp2
      linarith only [mul_le_mul_of_nonneg_left h3.le (log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hpr.one_le))]
    _ ≤ exp H / (X:ℝ) * (3 * ((X:ℝ) / l)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => vonMangoldt_nonneg)).trans ha) (by positivity)
    _ = _ := by field_simp



open AnalyticNumberTheory.PrimeDistribution

lemma in_band {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ l : ℕ, l.Prime → cutoff X < l →
      (l : ℝ) ≤ (X:ℝ)^(1/4 + δ) →
      l ∈ SixShift.band ((1/4 - δ)*log X) ((1/4 + δ)*log X) := by
  filter_upwards [eventually_ge_atTop 2, log_square δ 1 hδ] with X hX hlog
  intro l hl hcut hhi
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 : 0 < (X:ℝ) := by linarith
  have hl0 : 0 < (l:ℝ) := by exact_mod_cast hl.pos
  have hpos := log_pos hx
  have hlo : (X:ℝ)^(1/4 - δ) < (l:ℝ) := by
    calc
      _ = (X:ℝ)^((1:ℝ)/4) / (X:ℝ)^δ := rpow_sub hx0 _ _
      _ ≤ (X:ℝ)^((1:ℝ)/4) / (log X)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by simpa using hlog)
      _ < _ := Nat.lt_of_floor_lt hcut
  rw [SixShift.mem_band, ← log_rpow hx0, ← log_rpow hx0]
  exact ⟨hl,log_lt_log (by positivity) hlo,log_le_log hl0 hhi⟩

lemma band_residue_bound (H δ : ℝ) (hδ : 0 < δ) (hd : δ < 1/12) :
    ∀ᶠ X : ℕ in atTop,
      ∑ l ∈ SixShift.band ((1/4 - δ)*log X) ((1/4 + δ)*log X),
        mass H X (fun p => l ∣ p - 1) ≤ 72 * exp H * δ := by
  filter_upwards [residue_mass H, eventually_ge_atTop 2,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*mertensOneBound / δ))] with X hres hx hm
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hx
  have hx0 : 0 < (X:ℝ) := by linarith
  have hlog := log_pos hx1
  let a := (1/4 - δ)*log X
  let b := (1/4 + δ)*log X
  have ha : log X / 8 ≤ a := by unfold a; nlinarith
  have hab : a ≤ b := by unfold a b; nlinarith
  have hw : b - a + 2*mertensOneBound ≤ 3*δ*log X := by
    have hm' : 2*mertensOneBound / δ ≤ log X := hm
    unfold a b
    linarith [(div_le_iff₀ hδ).mp hm']
  calc
    _ ≤ ∑ l ∈ SixShift.band a b, (24 * exp H / log X) * (log l / (l:ℝ)) := by
      refine sum_le_sum fun l hl => ?_
      obtain ⟨hp,hla,hlb⟩ := SixShift.mem_band.mp hl
      have hl0 : 0 < (l:ℝ) := by exact_mod_cast hp.pos
      have hu : (l:ℝ) ≤ (X:ℝ)^((1:ℝ)/3) := by
        rw [← log_le_log_iff hl0 (by positivity),log_rpow hx0]
        exact hlb.trans (mul_le_mul_of_nonneg_right (by linarith) hlog.le)
      refine (hres l hp hu).trans ?_
      field_simp
      unfold a at ha
      linarith
    _ ≤ (24 * exp H / log X) * (3*δ*log X) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((SixShift.band_mass (by linarith) hab).trans hw)
        (by positivity)
    _ = _ := by field_simp; norm_num

theorem small_torsion_bound (H : ℝ) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/12 ∧
      ∀ᶠ X : ℕ in atTop, mass H X (smallTorsion δ X) ≤ 0.00025 * H := by
  let δ := min (1/24) (0.00025 * H / (72 * exp H))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1/12 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hcost : 72 * exp H * δ ≤ 0.00025 * H := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,hd,?_⟩
  have hg := tendsto_natCast_atTop_atTop.atTop_div_const (exp_pos H)
  have hL := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [in_band hδ, band_residue_bound H δ hδ hd,
    hg.eventually (eventually_ge_atTop (5:ℝ)),
    hL.eventually (eventually_ge_atTop (log 3 / (1/4 - δ)))] with X hb hm hp5 h3
  refine le_trans ?_ (hm.trans hcost)
  simp only [mass,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have hwp := wpos hp
  split
  next h =>
    obtain ⟨hpr,hdp,l,hl,hup,hn⟩ := h
    let : Fact p.Prime := ⟨hpr⟩
    have hpl := Nat.mem_primeFactors.mp (mem_filter.mp hl).1
    have hmem := hb l hpl.1 (mem_filter.mp hl).2 hup
    have hp' : (5:ℝ) < p := lt_of_le_of_lt hp5 (mem_filter.mp hp).2
    have hl' : (3:ℝ) < l := by
      have h := (div_le_iff₀ (by linarith : 0 < 1/4 - δ)).mp
        (show log 3 / (1/4 - δ) ≤ log X from h3)
      rw [← log_lt_log_iff (by norm_num) (by exact_mod_cast hpl.1.pos)]
      linarith only [h,(SixShift.mem_band.mp hmem).2.1]
    have hv := (chart_dvd (by exact_mod_cast hp'.le) hdp hpl.1
      (by exact_mod_cast hl'.le) hpl.2.1 hn).2
    refine le_trans ?_ (single_le_sum (f := fun t => @ite ℝ (t ∣ p - 1)
      (Classical.propDecidable _) (w p) 0) (fun t _ => by split <;> simp [hwp]) hmem)
    rw [ite_eq_left hv]
  next => exact sum_nonneg fun l _ => by split <;> simp [hwp]

end SecondUnion.Geometry
end
