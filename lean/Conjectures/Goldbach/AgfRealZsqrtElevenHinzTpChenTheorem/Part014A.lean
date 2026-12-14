import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part006
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part000
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part001
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part004
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part013
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Balance

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part014A.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzTypeIICoefficient
open HinzVaughan HinzMobius HinzDivisorEnergy HinzDivisorMoment GoldenTypeI IncidenceAlgebra
open scoped Classical BigOperators

noncomputable def betaCoeff (U : ℝ) (i : Ideal GI) : ℝ :=
  (∑ d∈divs i,if normI d ≤ U then muI d else 0) - if i=1 then 1 else 0

theorem left_divisor_sum (t : GI) [NeZero t] {a b : DivWindow t} (hab : a≤b)
    (F : Ideal GI → ℝ) :
    (∑ k∈Finset.Icc a b,F (quotI a.1 k.1)) = ∑ d∈divs (quotI a.1 b.1), F d := by
  let D := quotI a.1 b.1
  let f (k : DivWindow t) := quotI a.1 k.1
  have hb := window_ne_zero t b
  have ha := window_ne_zero t a
  have hd : a.1=b.1*D := quotI_spec hab
  have hD : D≠0 := by intro e; exact ha (by rw [hd,e,mul_zero])
  have hDiv : ∀ k∈Finset.Icc a b, f k∣D := by
    intro k hk
    obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
    have hef := quotI_spec (show a.1≤k.1 from hak)
    have hek := quotI_spec (show k.1≤b.1 from hkb)
    exact ⟨quotI k.1 b.1,mul_left_cancel₀ hb (calc
      b.1*D = a.1 := hd.symm
      _ = k.1*f k := hef
      _ = (b.1*quotI k.1 b.1)*f k := congrArg (· * f k) hek
      _ = b.1*(f k*quotI k.1 b.1) := by ring)⟩
  have hfin : (Finset.Icc a b).image f = divs D := by
    ext d
    rw [Finset.mem_image,mem_divs hD]
    constructor
    · rintro ⟨k,hk,rfl⟩; exact hDiv k hk
    · rintro ⟨e,he⟩
      have hadd : a.1=(b.1*e)*d := by rw [hd,he]; ring
      have hak : a.1≤b.1*e := Ideal.dvd_iff_le.mp ⟨d,hadd⟩
      have hkb : b.1*e≤b.1 := Ideal.mul_le_left
      let k : DivWindow t := ⟨b.1*e,hak a.2⟩
      refine ⟨k,Finset.mem_Icc.mpr ⟨hak,hkb⟩,?_⟩
      exact mul_left_cancel₀ (window_ne_zero t k) ((quotI_spec hak).symm.trans hadd)
  have hinj : Set.InjOn f (Finset.Icc a b : Finset (DivWindow t)) := by
    intro k hk l hl hkl
    have hk' : a.1=k.1*f k := quotI_spec (Finset.mem_Icc.mp hk).1
    have hl' : a.1=l.1*f l := quotI_spec (Finset.mem_Icc.mp hl).1
    have hf : f k ≠ 0 := by intro e; exact ha (by rw [hk',e,mul_zero])
    apply Subtype.ext
    apply mul_right_cancel₀ hf
    exact hk'.symm.trans (hkl ▸ hl')
  change _ = ∑ d∈divs D,F d
  rw [←hfin,Finset.sum_image hinj]

theorem actual_beta (t : GI) [NeZero t] (U : ℝ) {a b : DivWindow t} (hab : a≤b) :
    (low (windowNorm t) U (mu ℝ) * zeta ℝ - 1 : IA (DivWindow t)) a b =
      betaCoeff U (quotI a.1 b.1) := by
  have hb := window_ne_zero t b
  have hd := quotI_spec (show a.1≤b.1 from hab)
  have heq : quotI a.1 b.1=1 ↔ a=b := by
    constructor
    · intro h; apply Subtype.ext; simpa only [h,mul_one] using hd
    · rintro rfl; exact mul_left_cancel₀ hb (by rw [←hd,mul_one])
  rw [IncidenceAlgebra.sub_apply,IncidenceAlgebra.mul_apply,betaCoeff,
    IncidenceAlgebra.one_apply]
  simp only [heq]
  rw [←left_divisor_sum t hab (fun d=>if normI d≤U then muI d else 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hak,hkb⟩ := Finset.mem_Icc.mp hk
  have hN : normI a.1 = normI k.1 * normI (quotI a.1 k.1) := by
    calc
      _ = normI (k.1*quotI a.1 k.1) := congrArg normI (quotI_spec hak)
      _ = _ := normI_mul _ _
  have hpos : 0<normI k.1 := windowNorm_pos t k
  have hiff : windowNorm t a ≤ U*windowNorm t k ↔ normI (quotI a.1 k.1)≤U := by
    dsimp [windowNorm]; rw [hN,mul_comm U,mul_le_mul_iff_right₀ hpos]
  simp only [low,IncidenceAlgebra.coe_mk,hiff,incidence_mu_eq_scalar,scalarKernel,
    ite_eq_left hak,IncidenceAlgebra.zeta_of_le hkb,mul_one]

theorem beta_abs_le {i : Ideal GI} {U : ℝ} (hU : 1≤U) :
    |betaCoeff U i| ≤ ((divs i).card:ℝ) := by
  have hunit : normI (1:Ideal GI)=1 := by simp [normI]
  by_cases hi : i=1
  · subst i
    have hd : divs (1:Ideal GI)={1} := by
      ext d
      rw [mem_divs (by exact one_ne_zero),Finset.mem_singleton]
      exact ⟨fun hd=>associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hd) |> associated_iff_eq.mp,
        fun h=>h ▸ dvd_rfl⟩
    rw [betaCoeff,hd,Finset.sum_singleton,hunit,ite_eq_left hU]
    have hm : muI (1:Ideal GI)=1 := by
      simp only [muI,UniqueFactorizationMonoid.normalizedFactors_one,Multiset.nodup_zero,ite_true,Multiset.card_zero,pow_zero]
    rw [hm]; simp
  · rw [betaCoeff,ite_eq_right hi,sub_zero]
    calc
      _ ≤ ∑ d∈divs i, |if normI d≤U then muI d else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d∈divs i,(1:ℝ) := Finset.sum_le_sum (by
        intro d _; split_ifs <;> simp [abs_muI_le])
      _ = _ := by simp

theorem beta_energy (o : Bool) {r s W H U : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr1 : 3<r)
    (hW : 0<W) (hH : 0<H) (hX : 1≤W*H) (hU : 1≤U) (S : Finset GI)
    (hS : ∀ z∈S, z≠0 ∧ 0≤σ r z ∧ σ r z≤W ∧ 0≤axis o s z ∧ axis o s z≤H) :
    (∑ z∈S,|betaCoeff U (prin z)|^2) ≤
      2*(W*H)*(8*(3+1/Real.log 2)*(1+Real.log (W*H)))^3 := by
  exact (Finset.sum_le_sum fun z _=>pow_le_pow_left₀ (abs_nonneg _) (beta_abs_le (i:=prin z) hU) 2).trans
    (tau2_element_box o htr hnm hr1 hW hH hX S hS)
end Zsqrt3Chen.HinzTypeIICoefficient

end

section
open Zsqrt3Chen.GoldenTypeI (axis axis_abs_sub axis_zero σ_mul)
namespace Zsqrt3Chen.HinzBilinearAux
open Zsqrt3Chen.HinzBridge
abbrev GI := QuadraticAlgebra ℤ 2 6

noncomputable def emb (r : ℝ) (z : GI) : ℝ := z.re + z.im * r

theorem emb_mul (r : ℝ) (hr : r*r = 2+6*r) (a b : GI) :
    emb r (a*b) = emb r a * emb r b := by
  simp only [emb, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination -((a.im:ℝ)*(b.im:ℝ))*hr

theorem emb_sub (r : ℝ) (a b : GI) : emb r (a-b) = emb r a - emb r b := by
  simp only [emb, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, Int.cast_sub]
  ring

theorem norm_emb (r s : ℝ) (h1 : r+s=6) (h2 : r*s = -2) (z : GI) :
    ((QuadraticAlgebra.norm z : ℤ):ℝ) = emb r z * emb s z := by
  simp only [emb, QuadraticAlgebra.norm_def, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  linear_combination -((z.re:ℝ)*(z.im:ℝ))*h1 - ((z.im:ℝ)*(z.im:ℝ))*h2

theorem one_le_emb_diffs (r s : ℝ) (h1 : r+s=6) (h2 : r*s = -2) {u v : GI}
    (h : u ≠ v) : 1 ≤ |emb r v - emb r u| * |emb s v - emb s u| := by
  have hz := norm_ne_zero (sub_ne_zero.mpr h.symm)
  have hz' : (1:ℤ) ≤ |QuadraticAlgebra.norm (v-u)| := by
    exact Int.add_one_le_iff.mpr (abs_pos.mpr hz)
  have hR : (1:ℝ) ≤ |((QuadraticAlgebra.norm (v-u):ℤ):ℝ)| := by exact_mod_cast hz'
  simpa only [norm_emb r s h1 h2, emb_sub, abs_mul] using hR

def prodOrient (i j : Bool) := if i then !j else j

theorem axis_mul_factor (i j : Bool) (r : ℝ) (hr : r*r=2+6*r) (a b : GI) :
    axis (prodOrient i j) r (a*b) = axis i r a * axis j r b := by
  cases i <;> cases j <;> simp [prodOrient,axis,σ_mul hr]

theorem axis_abs (i : Bool) (r : ℝ) (a : GI) :
    |axis i r a| = |emb r a| := by
  cases i
  · rfl
  · exact abs_neg (emb r a)

theorem log_gap (i j : Bool) (r s : ℝ) (h1 : r+s=6) (h2 : r*s = -2)
    {u v : GI} {B C : ℝ} (hp : 0 < axis i r u) (huv : axis i r u < axis i r v)
    (hv : axis i r v ≤ B) (hother : |axis j s v - axis j s u| ≤ C) :
    1 ≤ (B*C) * (Real.log (axis i r v) - Real.log (axis i r u)) := by
  let x := axis i r u
  let y := axis i r v
  have hx : 0 < x := hp
  have hxy : x < y := huv
  have hy : 0 < y := hx.trans hxy
  have hn : u ≠ v := fun e => (ne_of_lt huv) (congrArg (axis i r) e)
  have hsep := one_le_emb_diffs r s h1 h2 hn
  change 1 ≤ |GoldenTypeI.σ r v-GoldenTypeI.σ r u| * |GoldenTypeI.σ s v-GoldenTypeI.σ s u| at hsep
  rw [←axis_abs_sub i r v u,←axis_abs_sub j s v u,abs_of_pos (sub_pos.mpr huv)] at hsep
  have hb : 1 ≤ (y-x)*C :=
    hsep.trans (mul_le_mul_of_nonneg_left hother (sub_nonneg.mpr huv.le))
  have hc := (abs_nonneg _).trans hother
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have hlog2 : 1 - (Real.log y - Real.log x) ≤ x / y := by linarith
  have hlog3 := (le_div_iff₀ hy).mp hlog2
  have hbd : y-x ≤ y*(Real.log y - Real.log x) := by linarith
  have hmono : 0 ≤ Real.log y - Real.log x :=
    sub_nonneg.mpr (Real.strictMonoOn_log hx hy hxy).le
  calc
    1 ≤ (y-x)*C := hb
    _ ≤ (y*(Real.log y - Real.log x))*C := mul_le_mul_of_nonneg_right hbd hc
    _ ≤ (B*(Real.log y - Real.log x))*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hmono) hc
    _ = _ := by ring

noncomputable def code (H x : ℝ) : ℤ := ⌊H * Real.log x⌋

theorem code_pair_lt (H a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hg : 2 ≤ H*(Real.log (c*d)-Real.log (a*b))) :
    code H a + code H b < code H c + code H d := by
  rw [Real.log_mul hc.ne' hd.ne',Real.log_mul ha.ne' hb.ne'] at hg
  have h1 := Int.floor_le (H*Real.log a)
  have h2 := Int.floor_le (H*Real.log b)
  have h3 := Int.lt_floor_add_one (H*Real.log c)
  have h4 := Int.lt_floor_add_one (H*Real.log d)
  unfold code
  exact_mod_cast (show (⌊H*Real.log a⌋:ℝ) + (⌊H*Real.log b⌋:ℝ) <
      (⌊H*Real.log c⌋:ℝ) + (⌊H*Real.log d⌋:ℝ) by
    linarith [show 2 ≤ H*Real.log c + H*Real.log d - H*Real.log a - H*Real.log b by
      linarith only [hg]])

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux

theorem finite_prefix {ι : Type*} (S : Finset ι) (f : ι → ℤ) (P : ι → Prop)
    (h : ∀ a ∈ S, ∀ b ∈ S, P a → ¬ P b → f a < f b) :
    ∃ K : ℤ, ∀ a ∈ S, P a ↔ f a ≤ K := by
  classical
  let T := S.filter P
  by_cases ht : T.Nonempty
  · refine ⟨T.sup' ht f, ?_⟩
    intro a ha
    constructor
    · intro hp
      exact Finset.le_sup' f (show a ∈ T from Finset.mem_filter.mpr ⟨ha,hp⟩)
    · intro hc
      by_contra hnp
      obtain ⟨b,hb,hmax⟩ := Finset.exists_mem_eq_sup' ht f
      obtain ⟨hbs,hpb⟩ := Finset.mem_filter.mp hb
      exact (not_lt_of_ge (hmax ▸ hc)) (h b hbs a ha hpb hnp)
  · by_cases hs : S.Nonempty
    · refine ⟨S.inf' hs f - 1, ?_⟩
      intro a ha
      have hn : ¬ P a := fun hp => ht ⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩⟩
      have hl := Finset.inf'_le f ha
      simp only [hn, false_iff]
      omega
    · exact ⟨0, fun a ha => (hs ⟨a,ha⟩).elim⟩

theorem exact_place_prefix (i j i₂ j₂ : Bool) (r s B C z : ℝ) (h1 : r+s=6) (h2 : r*s = -2)
    (S : Finset (GI × GI))
    (hbox : ∀ p ∈ S, 0 < axis i r p.1 ∧ 0 < axis j r p.2 ∧
      axis (prodOrient i j) r (p.1*p.2) ≤ B ∧ 0 ≤ axis (prodOrient i₂ j₂) s (p.1*p.2) ∧ axis (prodOrient i₂ j₂) s (p.1*p.2) ≤ C) :
    ∃ k : ℤ, ∀ p ∈ S, axis (prodOrient i j) r (p.1*p.2) ≤ z ↔
      code (2*(B*C)) (axis i r p.1) + code (2*(B*C)) (axis j r p.2) ≤ k := by
  apply finite_prefix
  intro a ha b hb hyes hno
  obtain ⟨ha1,ha2,_,ha4,ha5⟩ := hbox a ha
  obtain ⟨hb1,hb2,hb3,hb4,hb5⟩ := hbox b hb
  have hr : r*r=2+6*r := by linear_combination r*h1-h2
  have ha0 : 0 < axis (prodOrient i j) r (a.1*a.2) := by rw [axis_mul_factor i j r hr]; exact mul_pos ha1 ha2
  have hab : axis (prodOrient i j) r (a.1*a.2) < axis (prodOrient i j) r (b.1*b.2) :=
    lt_of_le_of_lt hyes (lt_of_not_ge hno)
  have hc : |axis (prodOrient i₂ j₂) s (b.1*b.2) - axis (prodOrient i₂ j₂) s (a.1*a.2)| ≤ C :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have hg := log_gap (prodOrient i j) (prodOrient i₂ j₂) r s h1 h2 ha0 hab hb3 hc
  rw [axis_mul_factor i j r hr, axis_mul_factor i j r hr] at hg
  apply code_pair_lt _ _ _ _ _ ha1 ha2 hb1 hb2
  linarith only [hg]

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2*(Real.pi*t) : ℝ) : ℂ))

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem phase_gap {t : ℝ} (ht : |t| ≤ 1/2) : 4*|t| ≤ ‖phase t - 1‖ := by
  have hπ := Real.pi_pos
  have hab : |Real.pi*t| = Real.pi*|t| := by rw [abs_mul, abs_of_pos hπ]
  have h := Real.mul_abs_le_abs_sin (x := Real.pi*t) (by
    rw [hab]; nlinarith [mul_le_mul_of_nonneg_left ht hπ.le])
  have hk : (2 * (Real.pi*t))/2 = Real.pi*t := by ring
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, hk, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [hab] at h
  have hred : (2/Real.pi)*(Real.pi*|t|) = 2*|t| := by field_simp
  rw [hred] at h
  linarith

theorem prefix_fourier_envelope (N j : ℕ) (hN : 0 < N) (h : ℤ)
    (hh : h ≠ 0) (hrange : 2*|(h:ℝ)| ≤ (N:ℝ)) :
    ‖∑ k ∈ Finset.range j, phase ((h:ℝ)/(N:ℝ))^k‖ / (N:ℝ) ≤ 1/(2*|(h:ℝ)|) := by
  let w := phase ((h:ℝ)/(N:ℝ))
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh
  have hhp := abs_pos.mpr hh'
  have he : |(h:ℝ)/(N:ℝ)| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hNp, div_le_iff₀ hNp]
    linarith
  have hw : ‖w‖ = 1 := phase_norm _
  have hgap := phase_gap he
  rw [abs_div, abs_of_pos hNp] at hgap
  have hv := congrArg norm (geom_sum_mul w j)
  rw [norm_mul] at hv
  have hd : ‖∑ k ∈ Finset.range j, w^k‖ * ‖w-1‖ ≤ 2 := by
    rw [hv]
    calc
      _ ≤ ‖w^j‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hw]; norm_num
  have hlow := mul_le_mul_of_nonneg_left hgap (norm_nonneg (∑ k ∈ Finset.range j, w^k))
  change ‖∑ k ∈ Finset.range j, w^k‖ * (4*(|(h:ℝ)|/(N:ℝ))) ≤
      ‖∑ k ∈ Finset.range j, w^k‖ * ‖w-1‖ at hlow
  change ‖∑ k ∈ Finset.range j, w^k‖ / (N:ℝ) ≤ 1/(2*|(h:ℝ)|)
  apply (le_div_iff₀ (mul_pos (by norm_num) hhp)).mpr
  have hlead : ‖∑ k ∈ Finset.range j, w^k‖ * (4*(|(h:ℝ)|/(N:ℝ))) ≤ 2 := hlow.trans hd
  calc
    _ = (‖∑ k ∈ Finset.range j, w^k‖ * (4*(|(h:ℝ)|/(N:ℝ)))) / 2 := by ring
    _ ≤ 1 := by linarith

theorem prefix_zero_frequency (N j : ℕ) (hN : 0<N) (hj : j ≤ N) :
    ‖∑ k ∈ Finset.range j, phase 0 ^ k‖ / (N:ℝ) ≤ 1 := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  rw [div_le_iff₀ hn,one_mul]
  simpa [phase] using (show (j:ℝ) ≤ (N:ℝ) by exact_mod_cast hj)

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux

theorem reciprocal_lower (i j : Bool) (r s C : ℝ) (h1 : r+s=6) (h2 : r*s = -2)
    (u : GI) (hu : 0<axis i r u) (hv : 0<axis j s u) (hC : axis j s u ≤ C) :
    1/C ≤ axis i r u := by
  have hu0 : u ≠ 0 := by
    intro e; simp [e,axis_zero] at hu
  have hsep := one_le_emb_diffs r s h1 h2 hu0.symm
  simp only [emb, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, Int.cast_zero,
    zero_mul, add_zero, sub_zero] at hsep
  change 1 ≤ |emb r u| * |emb s u| at hsep
  rw [←axis_abs i r u,←axis_abs j s u,abs_of_pos hu,abs_of_pos hv] at hsep
  exact (div_le_iff₀ (hv.trans_le hC)).mpr (hsep.trans (mul_le_mul_of_nonneg_left hC hu.le))

theorem no_cyclic_alias (H B C a b : ℝ) (N : ℕ)
    (hH : 0≤H) (hB : 0<B) (hC : 0<C) (ha : 0<a) (hb : 0<b)
    (hlo : 1/C ≤ a*b) (hhi : a*b ≤ B)
    (hN : H*Real.log (B*C)+4 ≤ (N:ℝ)) :
    let L : ℤ := ⌊-H*Real.log C⌋-2
    let d := code H a + code H b - L
    0 ≤ d ∧ d < (N:ℤ) ∧ d % (N:ℤ) = d := by
  dsimp only
  have hap := Real.log_le_log (div_pos one_pos hC) hlo
  rw [one_div, Real.log_inv, Real.log_mul ha.ne' hb.ne'] at hap
  have hbp := Real.log_le_log (mul_pos ha hb) hhi
  rw [Real.log_mul ha.ne' hb.ne'] at hbp
  have hlo' := mul_le_mul_of_nonneg_left hap hH
  have hhi' := mul_le_mul_of_nonneg_left hbp hH
  rw [Real.log_mul hB.ne' hC.ne'] at hN
  have h1 := Int.floor_le (H*Real.log a)
  have h2 := Int.floor_le (H*Real.log b)
  have h3 := Int.lt_floor_add_one (H*Real.log a)
  have h4 := Int.lt_floor_add_one (H*Real.log b)
  have h5 := Int.floor_le (-H*Real.log C)
  have h6 := Int.lt_floor_add_one (-H*Real.log C)
  set d : ℤ := code H a + code H b - (⌊-H*Real.log C⌋-2)
  have hd : (d:ℝ) = (⌊H*Real.log a⌋:ℝ)+(⌊H*Real.log b⌋:ℝ)-((⌊-H*Real.log C⌋:ℝ)-2) := by
    simp [d,code]
  have hd0r : 0≤(d:ℝ) := by linarith only [hd,hlo',h3,h4,h5]
  have hdNr : (d:ℝ)<(N:ℝ) := by linarith only [hd,hhi',h1,h2,h6,hN]
  have hd0 : 0 ≤ d := by exact_mod_cast hd0r
  have hdN : d < (N:ℤ) := by exact_mod_cast hdNr
  exact ⟨hd0, hdN, Int.emod_eq_of_lt hd0 hdN⟩

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

theorem harmonic_succ_bound (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (1:ℝ)/((k:ℝ)+1)) ≤ 1+Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_succ] at *
    have hn : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hm : (0:ℝ)<(n:ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hn hm)
    rw [Real.log_div hn.ne' hm.ne'] at h
    have hid : ((n:ℝ)+1)/((n:ℝ)+1+1) - 1 = -(1/((n:ℝ)+1+1)) := by
      field_simp
      ring
    rw [hid] at h
    linarith

theorem signed_envelope_sum (m : ℕ) :
    1 + 2*(∑ k ∈ Finset.range m, (1:ℝ)/(2*((k:ℝ)+1))) ≤ 2 + Real.log ((m:ℝ)+1) := by
  rw [Finset.mul_sum]
  simp_rw [show ∀ k : ℕ, 2*((1:ℝ)/(2*((k:ℝ)+1))) = 1/((k:ℝ)+1) from fun k => by
    have hp : 0 < (k:ℝ)+1 := by positivity
    field_simp]
  cases m with
  | zero => simp
  | succ k =>
    have h := harmonic_succ_bound k
    have hm := Real.log_le_log (by positivity : 0 < (k:ℝ)+1)
      (by linarith : (k:ℝ)+1 ≤ (k:ℝ)+1+1)
    simp only [Nat.cast_succ] at *
    linarith

theorem cyclic_indicator {N : ℕ} [NeZero N] (ψ : AddChar (ZMod N) ℂ) (hψ : ψ.IsPrimitive)
    (S : Finset (ZMod N)) (x : ZMod N) :
    (∑ h : ZMod N, ((∑ k ∈ S, ψ (-(h*k))) * ψ (h*x))) =
      if x ∈ S then (N:ℂ) else 0 := by
  classical
  simp_rw [Finset.sum_mul, ← ψ.map_add_eq_mul,
    show ∀ h k : ZMod N, -(h*k)+h*x=h*(x-k) from fun h k => by ring]
  rw [Finset.sum_comm]
  simp_rw [fun k => AddChar.sum_mulShift (x-k) hψ]
  simp [ZMod.card, sub_eq_zero]

theorem phase_inversion_root (N : ℕ) [NeZero N] : IsPrimitiveRoot (phase (1/N)) N := by
  have h := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  convert h using 2
  unfold phase
  push_cast
  ring

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

noncomputable def cycleChar (N : ℕ) [NeZero N] : AddChar (ZMod N) ℂ :=
  AddChar.zmodChar N (phase_inversion_root N).pow_eq_one

theorem cycleChar_primitive (N : ℕ) [NeZero N] : (cycleChar N).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root N (phase_inversion_root N)

theorem cycleChar_int (N : ℕ) [NeZero N] (h : ℤ) :
    cycleChar N (h:ZMod N) = phase ((h:ℝ)/N) := by
  have he : (cycleChar N) 1 = phase (1/(N:ℝ)) := by
    simpa only [cycleChar,Nat.cast_one,pow_one] using AddChar.zmodChar_apply'
      (n := N) (phase_inversion_root N).pow_eq_one 1
  have hs : (h:ZMod N) = h • (1:ZMod N) := by simp
  rw [hs, AddChar.map_zsmul_eq_zpow, he]
  unfold phase
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

noncomputable def prefixCoeff (N j : ℕ) [NeZero N] (h : ZMod N) : ℂ :=
  (∑ k ∈ Finset.range j, cycleChar N (-h)^k) / (N:ℂ)

theorem prefixCoeff_envelope (N j : ℕ) [NeZero N] (h : ℤ)
    (hh : h ≠ 0) (hrange : 2*|(h:ℝ)| ≤ (N:ℝ)) :
    ‖prefixCoeff N j (h:ZMod N)‖ ≤ 1/(2*|(h:ℝ)|) := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have h' : (cycleChar N) (-(h:ZMod N)) = phase ((-h:ℝ)/N) := by
    simpa only [Int.cast_neg] using cycleChar_int N (-h)
  simp only [prefixCoeff,h',norm_div,Complex.norm_natCast]
  simpa only [Int.cast_neg,abs_neg] using prefix_fourier_envelope N j hN (-h)
    (neg_ne_zero.mpr hh) (by simpa only [Int.cast_neg,abs_neg] using hrange)

theorem prefixCoeff_zero (N j : ℕ) [NeZero N] (hj : j≤N) :
    ‖prefixCoeff N j 0‖ ≤ 1 := by
  simp only [prefixCoeff,neg_zero,AddChar.map_zero_eq_one,one_pow,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one,norm_div,Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))).mpr
    (by exact_mod_cast hj)

theorem prefixCoeff_expansion (N j : ℕ) [NeZero N] (hj : j≤N) (x : ZMod N) :
    (∑ h : ZMod N, prefixCoeff N j h * (cycleChar N) (h*x)) =
      if x.val < j then 1 else 0 := by
  classical
  let S : Finset (ZMod N) := (Finset.range j).image (fun k : ℕ => (k:ZMod N))
  have hmem : x ∈ S ↔ x.val<j := by
    constructor
    · rintro hx
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      have hkj := Finset.mem_range.mp hk
      rwa [ZMod.val_natCast_of_lt (hkj.trans_le hj)]
    · intro hx
      exact Finset.mem_image.mpr ⟨x.val,Finset.mem_range.mpr hx, ZMod.natCast_zmod_val x⟩
  have hf (h : ZMod N) : (∑ k ∈ S, cycleChar N (-(h*k))) =
      ∑ k ∈ Finset.range j, cycleChar N (-h)^k := by
    dsimp only [S]
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k hk
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      simp only [nsmul_eq_mul]
      ring
    · intro a ha b hb hab
      simpa only [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans_le hj),
        ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans_le hj)] using congrArg ZMod.val hab
  have hi := cyclic_indicator (cycleChar N) (cycleChar_primitive N) S x
  simp_rw [hf] at hi
  simp only [hmem] at hi
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [prefixCoeff, div_mul_eq_mul_div, ← Finset.sum_div, hi]
  split_ifs <;> simp [hN]

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

noncomputable def halfWeight {N : ℕ} (x : ZMod N) : ℝ := 1/(2*(x.val:ℝ))
noncomputable def envelope {N : ℕ} (x : ZMod N) : ℝ :=
  (if x=0 then 1 else 0) + halfWeight x + halfWeight (-x)

theorem envelope_nonneg {N : ℕ} (x : ZMod N) : 0 ≤ envelope x := by
  unfold envelope halfWeight
  split_ifs <;> positivity

theorem prefixCoeff_le_envelope (N j : ℕ) [NeZero N] (hj : j≤N) (x : ZMod N) :
    ‖prefixCoeff N j x‖ ≤ envelope x := by
  by_cases hx : x=0
  · subst x
    simpa [envelope,halfWeight] using prefixCoeff_zero N j hj
  · have : NeZero x := ⟨hx⟩
    have hxv : x.val ≠ 0 := (ZMod.val_eq_zero x).not.mpr hx
    have hxnv : (-x).val ≠ 0 := (ZMod.val_eq_zero (-x)).not.mpr (neg_ne_zero.mpr hx)
    have hplus : 0 ≤ halfWeight x := by unfold halfWeight; positivity
    have hminus : 0 ≤ halfWeight (-x) := by unfold halfWeight; positivity
    simp only [envelope, ite_eq_right hx, zero_add]
    have hxa : |(x.val:ℝ)|=(x.val:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hna : |((-x).val:ℝ)|=((-x).val:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    by_cases hs : 2*x.val ≤ N
    · have h := prefixCoeff_envelope N j (x.val:ℤ) (by exact_mod_cast hxv)
        (by simpa only [Int.cast_natCast,hxa] using (show (2:ℝ)*x.val ≤ (N:ℝ) by exact_mod_cast hs))
      have h' : ‖prefixCoeff N j x‖ ≤ halfWeight x := by simpa only [halfWeight,Int.cast_natCast,ZMod.natCast_zmod_val,hxa] using h
      linarith
    · have hv := ZMod.val_lt x
      have hn : 2*(-x).val ≤ N := by
        rw [ZMod.val_neg_of_ne_zero x]; omega
      have h := prefixCoeff_envelope N j (-((-x).val:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hxnv))
        (by simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,hna] using (show (2:ℝ)*(-x).val ≤ (N:ℝ) by exact_mod_cast hn))
      have h' : ‖prefixCoeff N j x‖ ≤ halfWeight (-x) := by simpa only [halfWeight,Int.cast_neg,abs_neg,Int.cast_natCast,ZMod.natCast_zmod_val,neg_neg,hna] using h
      linarith

theorem sum_envelope_le (N : ℕ) [NeZero N] :
    (∑ x : ZMod N, envelope x) ≤ 2+Real.log (N:ℝ) := by
  classical
  have hre : (∑ x : ZMod N, halfWeight x) =
      ∑ k ∈ Finset.range N, (1:ℝ)/(2*(k:ℝ)) := by
    refine Finset.sum_bij (fun x _ => x.val) (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x)) ?_ ?_ ?_
    · intro a _ b _ hab
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n:ZMod N)) hab
    · intro b hb
      exact ⟨(b:ZMod N),Finset.mem_univ _,ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
    · intro _ _; rfl
  have hneg : (∑ x : ZMod N, halfWeight (-x)) = ∑ x : ZMod N, halfWeight x :=
    Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun _ => rfl)
  simp only [envelope,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hneg,hre]
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, mul_zero,div_zero,add_zero]
    linarith only [signed_envelope_sum m]

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators
abbrev Plane (N : ℕ) := ZMod N × ZMod N

noncomputable def wave {N : ℕ} [NeZero N] (h x : Plane N) : ℂ :=
  (cycleChar N) (h.1*x.1+h.2*x.2)

theorem wave_add {N : ℕ} [NeZero N] (h x y : Plane N) :
    wave h (x+y) = wave h x * wave h y := by
  unfold wave
  rw [← AddChar.map_add_eq_mul]
  congr 1
  change _*(_+_) + _*(_+_) = _
  ring

theorem wave_norm {N : ℕ} [NeZero N] (h x : Plane N) : ‖wave h x‖=1 := by
  let u := h.1*x.1+h.2*x.2
  have he : cycleChar N u = phase ((u.val:ℝ)/N) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using cycleChar_int N (u.val:ℤ)
  change ‖cycleChar N u‖=1
  rw [he,phase_norm]

noncomputable def boxFlag {N : ℕ} (j k : ℕ) (x : Plane N) : ℂ :=
  if x.1.val<j ∧ x.2.val<k then 1 else 0

noncomputable def tensorCoeff {N : ℕ} [NeZero N] (j k : ℕ) (h : Plane N) : ℂ :=
  prefixCoeff N j h.1 * prefixCoeff N k h.2

theorem box_expansion {N j k : ℕ} [NeZero N] (hj : j≤N) (hk : k≤N) (x : Plane N) :
    boxFlag j k x = ∑ h : Plane N, tensorCoeff j k h * wave h x := by
  have hev : boxFlag j k x =
      (if x.1.val<j then (1:ℂ) else 0) * (if x.2.val<k then (1:ℂ) else 0) := by
    unfold boxFlag
    split_ifs <;> simp_all
  rw [hev, ← prefixCoeff_expansion N j hj x.1, ← prefixCoeff_expansion N k hk x.2,
      Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [tensorCoeff,wave,AddChar.map_add_eq_mul]
  ring

noncomputable def linearTwist {α : Type*} {N : ℕ} [NeZero N]
    (A : Finset α) (c : α→ℂ) (U : α→Plane N) (h : Plane N) : ℂ :=
  ∑ a ∈ A, c a * wave h (U a)

theorem bilinear_factorization {α β : Type*} {N j k : ℕ} [NeZero N]
    (hj : j≤N) (hk : k≤N) (A : Finset α) (B : Finset β) (c : α→ℂ) (d : β→ℂ)
    (U : α→Plane N) (V : β→Plane N) :
    (∑ a ∈ A, ∑ b ∈ B, c a * d b * boxFlag j k (U a+V b)) =
      ∑ h : Plane N, tensorCoeff j k h * linearTwist A c U h * linearTwist B d V h := by
  simp_rw [box_expansion hj hk,Finset.mul_sum,wave_add]
  let f (a : α) (b : β) (h : Plane N) :=
    c a * d b * (tensorCoeff j k h * (wave h (U a) * wave h (V b)))
  change (∑ a ∈ A, ∑ b ∈ B, ∑ h, f a b h) = _
  simp_rw [Finset.sum_comm (s := B) (t := Finset.univ)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  unfold linearTwist
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  dsimp [f]
  ring

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

noncomputable def tensorEnv {N : ℕ} (h : Plane N) : ℝ := envelope h.1 * envelope h.2

theorem tensorEnv_nonneg {N : ℕ} (h : Plane N) : 0 ≤ tensorEnv h :=
  mul_nonneg (envelope_nonneg _) (envelope_nonneg _)

theorem tensorCoeff_bound {N j k : ℕ} [NeZero N] (hj : j≤N) (hk : k≤N) (h : Plane N) :
    ‖tensorCoeff j k h‖ ≤ tensorEnv h := by
  rw [tensorCoeff,norm_mul]
  exact mul_le_mul (prefixCoeff_le_envelope N j hj _) (prefixCoeff_le_envelope N k hk _)
    (norm_nonneg _) (envelope_nonneg _)

theorem tensorEnv_mass (N : ℕ) [NeZero N] : (∑ h : Plane N, tensorEnv h) ≤ (2+Real.log N)^2 := by
  rw [Fintype.sum_prod_type]
  simp only [tensorEnv, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]
  exact mul_self_le_mul_self (Finset.sum_nonneg (fun h _ => envelope_nonneg h)) (sum_envelope_le N)

theorem weighted_CS {ι : Type*} (X : Finset ι) (w : ι→ℝ) (hw : ∀ i∈X, 0≤w i)
    (C D : ι→ℂ) {A B : ℝ}
    (hA : (∑ i ∈ X, w i * ‖C i‖^2) ≤ A) (hB : (∑ i ∈ X, w i * ‖D i‖^2) ≤ B) :
    (∑ i ∈ X, w i * ‖C i‖ * ‖D i‖) ≤ Real.sqrt A * Real.sqrt B := by
  let f (i : ι) := Real.sqrt (w i)*‖C i‖
  let g (i : ι) := Real.sqrt (w i)*‖D i‖
  have hprod : ∀ i∈X, w i * ‖C i‖ * ‖D i‖ = f i*g i := by
    intro i hi
    have := Real.sq_sqrt (hw i hi)
    dsimp [f,g]; linear_combination -(‖C i‖*‖D i‖)*this
  have hs (F : ι→ℂ) : (∑ i ∈ X, (Real.sqrt (w i)*‖F i‖)^2) = ∑ i ∈ X, w i * ‖F i‖^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl hprod]
  apply (Real.sum_mul_le_sqrt_mul_sqrt X f g).trans
  unfold f g
  rw [hs,hs]
  exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem varying_cut_tensor_average {ι : Type*} {N : ℕ} [NeZero N]
    (X : Finset ι) (w : ι→ℝ) (hw : ∀ i∈X, 0≤w i)
    (j k : ι→ℕ) (hj : ∀ i∈X, j i≤N) (hk : ∀ i∈X, k i≤N)
    (C D : ι→Plane N→ℂ) (A B : ℝ)
    (hA : ∀ h, (∑ i ∈ X, w i * ‖C i h‖^2) ≤ A)
    (hB : ∀ h, (∑ i ∈ X, w i * ‖D i h‖^2) ≤ B) :
    (∑ i ∈ X, w i * ‖∑ h : Plane N, tensorCoeff (j i) (k i) h * C i h * D i h‖) ≤
      (2+Real.log N)^2 * (Real.sqrt A * Real.sqrt B) := by
  have hp (i : ι) (hi : i∈X) : w i * ‖∑ h : Plane N, tensorCoeff (j i) (k i) h * C i h * D i h‖ ≤
      ∑ h : Plane N, tensorEnv h * (w i * ‖C i h‖ * ‖D i h‖) := by
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw i hi)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    simp only [norm_mul]
    calc
      _ = ‖tensorCoeff (j i) (k i) h‖ * (w i * ‖C i h‖ * ‖D i h‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (tensorCoeff_bound (hj i hi) (hk i hi) h)
        (mul_nonneg (mul_nonneg (hw i hi) (norm_nonneg _)) (norm_nonneg _))
  apply (Finset.sum_le_sum hp).trans
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ h : Plane N, tensorEnv h * (Real.sqrt A * Real.sqrt B) := by
      apply Finset.sum_le_sum
      intro h _
      exact mul_le_mul_of_nonneg_left (weighted_CS X w hw (fun i=>C i h) (fun i=>D i h)
        (hA h) (hB h)) (tensorEnv_nonneg h)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (tensorEnv_mass N)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

theorem twisted_energy {ι α : Type*} {N : ℕ} [NeZero N]
    (X : Finset ι) (w : ι→ℝ) (A : Finset α) (c : α→ℂ)
    (χ : ι→α→ℂ) (U : α→Plane N) (K : ℝ)
    (hK : ∀ f : α→ℂ, (∑ i∈X, w i*‖∑ a∈A, f a*χ i a‖^2) ≤ K*(∑ a∈A, ‖f a‖^2)) (h : Plane N) :
    (∑ i∈X, w i*‖linearTwist A (fun a=>c a*χ i a) U h‖^2) ≤ K*(∑ a∈A, ‖c a‖^2) := by
  let f (a : α) := c a * wave h (U a)
  have hL (i : ι) : linearTwist A (fun a=>c a*χ i a) U h = ∑ a∈A, f a*χ i a := by
    apply Finset.sum_congr rfl
    intro a _; unfold f; ring
  simp_rw [hL]
  have hp := hK f
  simpa only [f,norm_mul,wave_norm,mul_one] using hp

theorem cyclic_bilinear_from_linear {ι α β : Type*} {N : ℕ} [NeZero N]
    (X : Finset ι) (w : ι→ℝ) (hw : ∀ i∈X, 0≤w i)
    (A : Finset α) (B : Finset β) (c : α→ℂ) (d : β→ℂ) (χ : ι→α→ℂ) (η : ι→β→ℂ)
    (U : α→Plane N) (V : β→Plane N) (j k : ι→ℕ)
    (hj : ∀ i∈X, j i≤N) (hk : ∀ i∈X, k i≤N) (K L : ℝ)
    (hK : ∀ f : α→ℂ, (∑ i∈X, w i*‖∑ a∈A, f a*χ i a‖^2) ≤ K*(∑ a∈A, ‖f a‖^2))
    (hL : ∀ g : β→ℂ, (∑ i∈X, w i*‖∑ b∈B, g b*η i b‖^2) ≤ L*(∑ b∈B, ‖g b‖^2)) :
    (∑ i ∈ X, w i * ‖∑ a∈A, ∑ b∈B,
      (c a * χ i a) * (d b * η i b) * boxFlag (j i) (k i) (U a+V b)‖) ≤
      (2+Real.log N)^2 * (Real.sqrt (K*(∑ a∈A, ‖c a‖^2)) * Real.sqrt (L*(∑ b∈B, ‖d b‖^2))) := by
  let C (i : ι) := linearTwist A (fun a=>c a*χ i a) U
  let D (i : ι) := linearTwist B (fun b=>d b*η i b) V
  have H := varying_cut_tensor_average X w hw j k hj hk C D _ _
    (twisted_energy X w A c χ U K hK) (twisted_energy X w B d η V L hL)
  apply le_trans (le_of_eq ?_) H
  apply Finset.sum_congr rfl
  intro i hi
  rw [bilinear_factorization (hj i hi) (hk i hi)]

theorem clamped_cut {N : ℕ} [NeZero N] (L k d : ℤ) (hd0 : 0≤d-L) (hdN : d-L<(N:ℤ)) :
    (d ≤ k) ↔ ((↑(d-L) : ZMod N).val < min N (k-L+1).toNat) := by
  have hv := ZMod.val_intCast (n:=N) (d-L)
  rw [Int.emod_eq_of_lt hd0 hdN] at hv
  omega

set_option maxHeartbeats 600000 in
theorem uniform_place_codes {N : ℕ} [NeZero N] (i j i₂ j₂ : Bool) (r s B C : ℝ) (hB : 0<B) (hC : 0<C)
    (h1 : r+s=6) (h2 : r*s = -2) (S : Finset (GI×GI))
    (hbox : ∀ p∈S, 0<axis i r p.1 ∧ 0<axis j r p.2 ∧ 0<axis i₂ s p.1 ∧ 0<axis j₂ s p.2 ∧
        axis (prodOrient i j) r (p.1*p.2) ≤ B ∧ axis (prodOrient i₂ j₂) s (p.1*p.2) ≤ C)
    (hN : 2*(B*C)*Real.log (B*C)+4 ≤ (N:ℝ)) :
    ∃ U V : GI→ZMod N, ∀ z : ℝ, ∃ k₀ : ℕ, k₀≤N ∧ ∀ p∈S,
      axis (prodOrient i j) r (p.1*p.2) ≤ z ↔ (U p.1+V p.2).val < k₀ := by
  let H := 2*(B*C)
  let L : ℤ := ⌊-H*Real.log C⌋-2
  have hr : r*r=2+6*r := by linear_combination r*h1-h2
  have hs : s*s=2+6*s := by linear_combination s*h1-h2
  have hP (p : GI×GI) (hp : p∈S) : 0<axis (prodOrient i₂ j₂) s (p.1*p.2) := by
    obtain ⟨_,_,a,b,_,_⟩ := hbox p hp
    rw [axis_mul_factor i₂ j₂ s hs]; exact mul_pos a b
  refine ⟨fun a => ((code H (axis i r a)-L : ℤ) : ZMod N),
    fun b => ((code H (axis j r b) : ℤ) : ZMod N), ?_⟩
  intro z
  have hp := exact_place_prefix i j i₂ j₂ r s B C z h1 h2 S (fun p h => by
    obtain ⟨a,b,_,_,c,d⟩ := hbox p h
    exact ⟨a,b,c,(hP p h).le,d⟩)
  obtain ⟨K,hK⟩ := hp
  refine ⟨min N (K-L+1).toNat, min_le_left _ _, ?_⟩
  intro p hp
  obtain ⟨a,b,_,_,c,d⟩ := hbox p hp
  have hrpos : 0<axis (prodOrient i j) r (p.1*p.2) := by rw [axis_mul_factor i j r hr]; exact mul_pos a b
  have hlo := reciprocal_lower (prodOrient i j) (prodOrient i₂ j₂) r s C h1 h2 _ hrpos (hP p hp) d
  rw [axis_mul_factor i j r hr] at hlo c
  have hz := no_cyclic_alias H B C (axis i r p.1) (axis j r p.2) N
    (by dsimp [H]; positivity) hB hC a b hlo c hN
  let d₀ := code H (axis i r p.1)+code H (axis j r p.2)
  have hc := clamped_cut L K d₀ hz.1 hz.2.1
  have he : ((d₀-L : ℤ) : ZMod N) =
      ((code H (axis i r p.1)-L : ℤ) : ZMod N)+((code H (axis j r p.2):ℤ):ZMod N) := by
    dsimp [d₀]; push_cast; ring
  rw [he] at hc
  exact (hK p hp).trans hc

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem golden_bilinear_from_linear {ι : Type*} {N : ℕ} [NeZero N]
    (o₁ o₂ : Bool) (r s B C : ℝ) (hB : 0<B) (hC : 0<C) (h1 : r+s=6) (h2 : r*s = -2)
    (S T : Finset GI)
    (hbox : ∀ a∈S, ∀ b∈T, 0<emb r a ∧ 0<emb r b ∧ 0<axis o₁ s a ∧ 0<axis o₂ s b ∧
      emb r (a*b) ≤ B ∧ axis (prodOrient o₁ o₂) s (a*b) ≤ C)
    (hN : 2*(B*C)*Real.log (B*C)+4 ≤ (N:ℝ))
    (X : Finset ι) (w : ι→ℝ) (hw : ∀ i∈X, 0≤w i)
    (z t : ι→ℝ) (c d : GI→ℂ) (χ : ι→GI→ℂ)
    (hmul : ∀ i∈X, ∀ a∈S, ∀ b∈T, χ i (a*b)=χ i a*χ i b) (K L : ℝ)
    (hK : ∀ f : GI→ℂ, (∑ i∈X, w i*‖∑ a∈S, f a*χ i a‖^2) ≤ K*(∑ a∈S, ‖f a‖^2))
    (hL : ∀ g : GI→ℂ, (∑ i∈X, w i*‖∑ b∈T, g b*χ i b‖^2) ≤ L*(∑ b∈T, ‖g b‖^2)) :
    (∑ i∈X, w i * ‖∑ a∈S,∑ b∈T, if emb r (a*b)≤z i ∧ |emb s (a*b)|≤t i
      then c a*d b*χ i (a*b) else 0‖) ≤
      (2+Real.log N)^2 * (Real.sqrt (K*(∑ a∈S, ‖c a‖^2)) * Real.sqrt (L*(∑ b∈T, ‖d b‖^2))) := by
  classical
  let P := S ×ˢ T
  have hbx (p : GI×GI) (hp : p∈P) := hbox p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  obtain ⟨U₁,V₁,hc₁⟩ := uniform_place_codes false false o₁ o₂ r s B C hB hC h1 h2 P hbx hN
  obtain ⟨U₂,V₂,hc₂⟩ := uniform_place_codes o₁ o₂ false false s r C B hC hB (by linarith) (by rw [mul_comm];exact h2)
    P (fun p hp => by
      obtain ⟨a,b,c,d,e,f⟩ := hbx p hp
      exact ⟨c,d,a,b,f,e⟩) (N:=N) (by simpa only [mul_comm C B] using hN)
  choose j hj hjv using hc₁
  choose k hk hkv using hc₂
  let U (a : GI) : Plane N := (U₁ a,U₂ a)
  let V (b : GI) : Plane N := (V₁ b,V₂ b)
  have H := cyclic_bilinear_from_linear X w hw S T c d χ χ U V (fun i=>j (z i))
    (fun i=>k (t i)) (fun i _=>hj _) (fun i _=>hk _) K L hK hL
  apply (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hp : (a,b)∈P := Finset.mem_product.mpr ⟨ha,hb⟩
  have hA := hjv (z i) (a,b) hp
  have hD := hkv (t i) (a,b) hp
  change (emb r (a*b)≤z i ↔ (U₁ a+V₁ b).val<j (z i)) at hA
  have hsg : s*s=2+6*s := by linear_combination s*h1-h2
  have hp₀ : 0 < axis (prodOrient o₁ o₂) s (a*b) := by
    rw [axis_mul_factor o₁ o₂ s hsg]
    exact mul_pos (hbox a ha b hb).2.2.1 (hbox a ha b hb).2.2.2.1
  change (axis (prodOrient o₁ o₂) s (a*b)≤t i ↔ (U₂ a+V₂ b).val<k (t i)) at hD
  have eq : |emb s (a*b)| = axis (prodOrient o₁ o₂) s (a*b) := by
    rw [←axis_abs (prodOrient o₁ o₂),abs_of_pos hp₀]
  rw [←eq] at hD
  simp only [boxFlag, U,V, Prod.fst_add, Prod.snd_add, ← hA, ← hD]
  split_ifs <;> simp only [mul_one,mul_zero,hmul i hi a ha b hb] <;> ring

end Zsqrt3Chen.HinzBilinearAux

namespace Zsqrt3Chen.HinzBilinearAux
open scoped BigOperators

noncomputable def boxSum (S T : Finset GI) (r s : ℝ) (F : GI→GI→ℂ) (z : ℝ×ℝ) : ℂ :=
  ∑ a∈S, ∑ b∈T, if emb r (a*b)≤z.1 ∧ |emb s (a*b)|≤z.2 then F a b else 0

theorem finite_boxSum_norm (S T : Finset GI) (r s : ℝ) (F : GI→GI→ℂ) :
    (Set.range fun z : ℝ×ℝ => ‖boxSum S T r s F z‖).Finite := by
  classical
  let P := S ×ˢ T
  let v (u : Finset (GI×GI)) : ℝ := ‖∑ p∈u, F p.1 p.2‖
  apply ((P.powerset.finite_toSet).image v).subset
  rintro _ ⟨z,rfl⟩
  let u := P.filter (fun p => emb r (p.1*p.2)≤z.1 ∧ |emb s (p.1*p.2)|≤z.2)
  refine ⟨u,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  dsimp only [v,u,P,boxSum]
  rw [Finset.sum_filter,Finset.sum_product]

theorem weighted_box_max {ι : Type*} (X : Finset ι) (w : ι→ℝ) (S T : Finset GI) (r s : ℝ)
    (F : ι→GI→GI→ℂ) {M : ℝ}
    (h : ∀ z t : ι→ℝ, (∑ i∈X, w i * ‖boxSum S T r s (F i) (z i,t i)‖) ≤ M) :
    (∑ i∈X, w i * (⨆ z : ℝ×ℝ, ‖boxSum S T r s (F i) z‖)) ≤ M := by
  classical
  have him (i : ι) : (⨆ z : ℝ×ℝ, ‖boxSum S T r s (F i) z‖) ∈
      Set.range (fun z : ℝ×ℝ => ‖boxSum S T r s (F i) z‖) :=
    (Set.range_nonempty _).csSup_mem (finite_boxSum_norm S T r s (F i))
  choose u hu using him
  have H := h (fun i => (u i).1) (fun i => (u i).2)
  simpa only [Prod.mk.eta,hu] using H

end Zsqrt3Chen.HinzBilinearAux

end

section
open Zsqrt3Chen.GoldenTypeI (axis)
namespace Zsqrt3Chen.HinzBilinearIdeal
open HinzBilinearAux GoldenMultiplicativeSieve GoldenGauss
open GoldenModulus (GMod)
open scoped Classical BigOperators

structure Family (ι : Type*) [Fintype ι] where
  D : ι→GI
  hd : ∀ i, D i ≠ 0
  hdis : ∀ i j, i≠j → ¬Associated (D i) (D j)
  Q : ℚ
  hQ : 1≤Q
  hN : ∀ i, |((QuadraticAlgebra.norm (D i):ℤ):ℚ)| ≤ Q
  J : ∀ i, Finset (MulChar (GMod (D i)) ℂ)
  hJ : ∀ i, ∀ χ∈J i, PrimitiveOnCongruenceKernels χ

structure Support (r s : ℝ) where
  I : Ideal GI
  hI : I ≠ ⊥
  S : Finset GI
  hmem : ∀ a∈S, a∈I
  X : ℝ
  Y : ℝ
  hx : 0<X
  hy : 0<Y
  o : Bool := false
  inside : ∀ a∈S, 0<emb r a ∧ 0<axis o s a ∧ emb r a≤X ∧ axis o s a≤Y

variable {ι : Type*} [Fintype ι] (F : Family ι)

abbrev Index := (i : ι) × ↥(F.J i)
noncomputable def absNorm (i : ι) : ℝ := (QuadraticAlgebra.norm (F.D i)).natAbs
noncomputable def phi (i : ι) : ℝ := Nat.card (GMod (F.D i))ˣ
noncomputable def weight (p : Index F) : ℝ := absNorm F p.1 / phi F p.1
noncomputable def char (p : Index F) (a : GI) : ℂ := p.2.1 (reduce (F.D p.1) a)
noncomputable def sieveK {r s : ℝ} (A : Support r s) : ℝ :=
  36*((F.Q:ℝ)^2)+7000*(max 1 ⌈50*A.X*A.Y/Nat.card (GI ⧸ A.I)⌉₊ : ℕ)

theorem weight_nonneg (p : Index F) : 0≤weight F p := by
  unfold weight absNorm phi; positivity

theorem ideal_linear {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (A : Support r s) (c : GI→ℂ) :
    (∑ p : Index F, weight F p*‖∑ a∈A.S, c a * char F p a‖^2) ≤
      sieveK F A * (∑ a∈A.S, ‖c a‖^2) := by
  have H := golden_large_sieve_box_ideal F.D F.hd F.hdis F.Q F.hQ F.hN F.J F.hJ
    htr hnm hr A.hx A.hy A.I A.hI A.S A.hmem (fun a ha => by
      obtain ⟨h1,h2,h3,h4⟩ := A.inside a ha
      change |emb r a|≤A.X ∧ |emb s a|≤A.Y
      rw [abs_of_pos h1,←axis_abs A.o,abs_of_pos h2]; exact ⟨h3,h4⟩) c
  rw [Fintype.sum_sigma]
  apply (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_coe_sort (F.J i) (fun χ =>
    (absNorm F i/phi F i)*‖∑ n∈A.S, c n*χ (reduce (F.D i) n)‖^2)

noncomputable def result {r s : ℝ} (A B : Support r s) (c d : GI→ℂ) (N : ℕ) : ℝ :=
  (2+Real.log N)^2 * (Real.sqrt (sieveK F A*(∑ a∈A.S, ‖c a‖^2)) *
    Real.sqrt (sieveK F B*(∑ b∈B.S, ‖d b‖^2)))

noncomputable def hypSum {r s : ℝ} (A B : Support r s) (c d : GI→ℂ) (p : Index F)
    (z : ℝ×ℝ) : ℂ := boxSum A.S B.S r s (fun a b=>c a*d b*char F p (a*b)) z

theorem golden_ideal_bilinear {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (A B : Support r s) (c d : GI→ℂ) (N : ℕ) [NeZero N]
    (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ))
    (z t : Index F → ℝ) :
    (∑ p : Index F, weight F p * ‖hypSum F A B c d p (z p,t p)‖) ≤ result F A B c d N := by
  have hrg : r*r=2+6*r := by linear_combination r*htr-hnm
  have hsg : s*s=2+6*s := by linear_combination s*htr-hnm
  exact golden_bilinear_from_linear (N:=N) A.o B.o r s (A.X*B.X) (A.Y*B.Y)
    (mul_pos A.hx B.hx) (mul_pos A.hy B.hy) htr hnm A.S B.S (fun a ha b hb => by
      obtain ⟨a1,a2,a3,a4⟩ := A.inside a ha
      obtain ⟨b1,b2,b3,b4⟩ := B.inside b hb
      rw [emb_mul r hrg,axis_mul_factor A.o B.o s hsg]
      exact ⟨a1,b1,a2,b2,mul_le_mul a3 b3 b1.le A.hx.le,mul_le_mul a4 b4 b2.le A.hy.le⟩)
    hN Finset.univ (weight F) (fun p _=>weight_nonneg F p) z t c d (char F)
    (fun p _ a _ b _=>by simp only [char,map_mul]) (sieveK F A) (sieveK F B)
    (ideal_linear F htr hnm hr A) (ideal_linear F htr hnm hr B)

theorem golden_ideal_bilinear_max {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (A B : Support r s) (c d : GI→ℂ) (N : ℕ) [NeZero N]
    (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ)) :
    (∑ p : Index F, weight F p * (⨆ z : ℝ×ℝ, ‖hypSum F A B c d p z‖)) ≤ result F A B c d N := by
  exact HinzBilinearAux.weighted_box_max (Finset.univ : Finset (Index F)) (weight F)
    A.S B.S r s (fun (p : Index F) (a b : GI) => c a * d b * char F p (a*b))
    (M := result F A B c d N)
    (fun z t => golden_ideal_bilinear F htr hnm hr A B c d N hN z t)

end Zsqrt3Chen.HinzBilinearIdeal

namespace Zsqrt3Chen.HinzBilinearIdeal
open HinzBilinearAux
open scoped Classical BigOperators
variable {ι : Type*} [Fintype ι] (F : Family ι)

theorem dyadic_ideal_bilinear_max {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (A B : Support r s) (c d : GI→ℂ) (N : ℕ) [NeZero N]
    (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ))
    (P : ℝ) (hP : 0<P) (hband : ∀ i, P≤absNorm F i) :
    (∑ p : Index F, (phi F p.1)⁻¹ * (⨆ z : ℝ×ℝ, ‖hypSum F A B c d p z‖)) ≤
      result F A B c d N / P := by
  apply (le_div_iff₀ hP).mpr
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum ?_).trans (golden_ideal_bilinear_max F htr hnm hr A B c d N hN)
  intro p _
  let v := ⨆ z : ℝ×ℝ, ‖hypSum F A B c d p z‖
  have hf : (Set.range fun z : ℝ×ℝ => ‖hypSum F A B c d p z‖).Finite :=
    finite_boxSum_norm _ _ _ _ _
  have hm : v ∈ Set.range (fun z : ℝ×ℝ => ‖hypSum F A B c d p z‖) :=
    (Set.range_nonempty _).csSup_mem hf
  obtain ⟨z,hz⟩ := hm
  have hv : 0≤v := hz ▸ norm_nonneg _
  have hphi : 0≤phi F p.1 := by unfold phi; positivity
  change ((phi F p.1)⁻¹*v)*P ≤ (absNorm F p.1/phi F p.1)*v
  calc
    _ = (P/phi F p.1)*v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hband p.1) hphi) hv

end Zsqrt3Chen.HinzBilinearIdeal

end

section
namespace Zsqrt3Chen.HinzTypeIIBlock
open HinzVaughan HinzDivisorMoment HinzTypeIICoefficient GoldenTypeI
open HinzBilinearIdeal
open scoped Classical BigOperators

noncomputable def rep {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (j : Ideal GI) : GI :=
  if h : j≠⊥ then (balanced_generator htr hnm hr j h).choose else 0

theorem rep_spec {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) {j : Ideal GI} (hj : j≠⊥) :
    let a:=rep htr hnm hr j
    prin a=j ∧ 0<σ r a ∧ 0 < |σ s a| ∧ σ r a≤5*Real.sqrt (normI j) ∧ |σ s a|≤5*Real.sqrt (normI j) := by
  have h := (balanced_generator htr hnm hr j hj).choose_spec
  simp only [rep,dite_eq_left hj,prin]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,by linarith [Real.sqrt_nonneg (normI j)]⟩

theorem rep_band {r s M : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hM : 0<M)
    {j : Ideal GI} (hj : j≠⊥) (hlo : M/2≤normI j) (hhi : normI j≤M) :
    let a := rep htr hnm hr j
    Real.sqrt M/10 ≤ σ r a ∧ σ r a≤5*Real.sqrt M ∧
      Real.sqrt M/10≤|σ s a| ∧ |σ s a|≤5*Real.sqrt M := by
  let a := rep htr hnm hr j
  obtain ⟨hpr,hrp,hsp,hrb,hsb⟩ := rep_spec htr hnm hr hj
  change prin a=j at hpr
  have hs := Real.sqrt_le_sqrt hhi
  have har : σ r a≤5*Real.sqrt M := hrb.trans (by linarith)
  have has : |σ s a|≤5*Real.sqrt M := hsb.trans (by linarith)
  have hprod : normI j=σ r a*|σ s a| := by rw [←hpr,norm_prin_abs htr hnm a,abs_of_pos hrp]
  have hp : 0<Real.sqrt M := Real.sqrt_pos.mpr hM
  have hsm := Real.mul_self_sqrt hM.le
  refine ⟨?_,har,?_,has⟩
  · apply (le_of_mul_le_mul_right _ hp)
    nlinarith [mul_le_mul_of_nonneg_left has hrp.le]
  · apply (le_of_mul_le_mul_right _ hp)
    nlinarith [mul_le_mul_of_nonneg_right har hsp.le]

noncomputable def aCoeff (a : GI) : ℂ := lambdaI (prin a)
noncomputable def bCoeff (U : ℝ) (b : GI) : ℂ := betaCoeff U (prin b)

theorem a_energy {r s M : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hM : 1≤M)
    (A : Support r s) (hrep : Set.InjOn prin A.S) (hm : ∀ a∈A.S,normI (prin a)≤M) :
    (∑ a∈A.S, ‖aCoeff a‖^2) ≤ (3*M+1)*(Real.log M)^2 := by
  have hh := HinzDivisorEnergy.lambdaI_energy htr hnm hr hM (A.S.image prin) (by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    have hn : a≠0 := by rintro rfl; have h := (A.inside 0 ha).1; simp [HinzBilinearAux.emb] at h
    exact ⟨prin_ne hn,hm a ha⟩)
  rw [Finset.sum_image hrep] at hh
  simpa only [aCoeff,Complex.norm_real,Real.norm_eq_abs] using hh

theorem b_energy {r s U : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r) (hU : 1≤U)
    (B : Support r s) (hB : 1≤B.X*B.Y) :
    (∑ b∈B.S, ‖bCoeff U b‖^2) ≤
    2*(B.X*B.Y)*(8*(3+1/Real.log 2)*(1+Real.log (B.X*B.Y)))^3 := by
  have h := beta_energy B.o htr hnm hr B.hx B.hy hB hU B.S (by
    intro z hz; obtain ⟨a,b,c,d⟩ := B.inside z hz
    have h0 : z≠0 := by rintro rfl; simp [HinzBilinearAux.emb] at a
    exact ⟨h0,a.le,c,b.le,d⟩)
  simpa only [bCoeff,Complex.norm_real,Real.norm_eq_abs] using h

theorem weighed_typeII_block {ι : Type*} [Fintype ι] (F : Family ι)
    {r s M U : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (hM : 1≤M) (hU : 1≤U) (A B : Support r s) (hrep : Set.InjOn prin A.S)
    (hm : ∀ a∈A.S,normI (prin a)≤M) (hB : 1≤B.X*B.Y)
    (N : ℕ) [NeZero N] (hN : let V := (A.X*B.X)*(A.Y*B.Y); 2*V*Real.log V+4 ≤ (N:ℝ))
    (P : ℝ) (hP : 0<P) (hband : ∀ i,P≤absNorm F i) :
    (∑ p : Index F, (phi F p.1)⁻¹ * (⨆ z : ℝ×ℝ,
       ‖hypSum F A B aCoeff (bCoeff U) p z‖)) ≤
    (2+Real.log N)^2 * (Real.sqrt (sieveK F A*((3*M+1)*(Real.log M)^2)) *
      Real.sqrt (sieveK F B*(2*(B.X*B.Y)*(8*(3+1/Real.log 2)*(1+Real.log (B.X*B.Y)))^3))) / P := by
  apply (dyadic_ideal_bilinear_max F htr hnm hr A B aCoeff (bCoeff U) N hN P hP hband).trans
  have hk (T : Support r s) : 0≤sieveK F T := by unfold sieveK; positivity
  have h1 := a_energy htr hnm hr hM A hrep hm
  have h2 := b_energy htr hnm hr hU B hB
  unfold result
  gcongr <;> exact hk _
end Zsqrt3Chen.HinzTypeIIBlock

end

section
namespace Zsqrt3Chen.HinzConductorCases
open HinzFiniteConductor HinzVaughan HinzDivisorMoment HinzTypeIIBlock GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical

variable {R : Type*} [CommRing R]
theorem agrees_units {q d : Ideal R} (h : q≤d) {χ : MulChar (R ⧸ q) ℂ}
    {ψ : MulChar (R ⧸ d) ℂ} (hc : Induces h χ ψ) (u : (R ⧸ q)ˣ) :
    ψ ((ur h u : (R ⧸ d)ˣ):R ⧸ d)=χ (u:R ⧸ q) :=
  congrArg (fun c : (R ⧸ q)ˣ →* ℂˣ=>(c u:ℂ)) hc

theorem descendant_unique {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d)
    {χ : MulChar (R ⧸ q) ℂ} {ψ ψ' : MulChar (R ⧸ d) ℂ}
    (ha : Induces h χ ψ) (hb : Induces h χ ψ') : ψ=ψ' := by
  ext u
  obtain ⟨v,rfl⟩ := ur_surj h u
  exact (agrees_units h ha v).trans (agrees_units h hb v).symm

theorem induces_principal_iff {q d : Ideal R} [Finite (R ⧸ q)] (h : q≤d)
    {χ : MulChar (R ⧸ q) ℂ} {ψ : MulChar (R ⧸ d) ℂ} (hc : Induces h χ ψ) :
    χ=1 ↔ ψ=1 := by
  constructor
  · rintro rfl; ext u
    obtain ⟨v,rfl⟩ := ur_surj h u
    exact (agrees_units h hc v).trans ((MulChar.one_apply_coe _).trans (MulChar.one_apply_coe _).symm)
  · rintro rfl; ext u
    exact (agrees_units h hc u).symm.trans ((MulChar.one_apply_coe _).trans (MulChar.one_apply_coe _).symm)

theorem primitive_principal_iff_top {d : Ideal R} {ψ : MulChar (R ⧸ d) ℂ}
    (hp : GoldenGauss.PrimitiveOnCongruenceKernels ψ) : ψ=1 ↔ d=⊤ := by
  constructor
  · rintro rfl
    by_contra hd
    let : Nontrivial (R ⧸ d) := Ideal.Quotient.nontrivial_iff.mpr hd
    obtain ⟨u,_,hu⟩ := hp ⊤ top_ne_bot
    exact hu (MulChar.one_apply_coe _)
  · rintro rfl; ext u
    have he : u=(1:(R ⧸ (⊤:Ideal R))ˣ) := Subsingleton.elim _ _
    rw [he]
    simp
theorem trivial_modulus_primitive (ψ : MulChar (R ⧸ (⊤:Ideal R)) ℂ) :
    GoldenGauss.PrimitiveOnCongruenceKernels ψ := by
  intro I hI
  exact (hI (Subsingleton.elim _ _)).elim

theorem golden_conductor {r s : ℝ} (htr : r+s=6) (hnm : r*s= -2) (hr : 3<r)
    (q : GI) (hq : q≠0) (χ : MulChar (GMod q) ℂ) :
    ∃ (d : Ideal GI) (hd : prin q≤d) (ψ : MulChar (GI ⧸ d) ℂ),
       d≠⊥ ∧ d∣prin q ∧ Induces hd χ ψ ∧ GoldenGauss.PrimitiveOnCongruenceKernels ψ ∧
       (χ=1 ↔ d=⊤) ∧
       let c:=rep htr hnm hr d
       prin c=d ∧ c∣q ∧ 0<σ r c ∧ 0 < |σ s c| ∧
       σ r c≤5*Real.sqrt (normI d) ∧ |σ s c|≤5*Real.sqrt (normI d) := by
  let : Fintype (GI ⧸ prin q) := GoldenModulus.fintypeGMod hq
  obtain ⟨d,hd,ψ,hc,hp⟩ := exists_primitive_inducing (prin q) χ
  have hd0 : d≠⊥ := by rintro rfl; exact prin_ne hq (le_bot_iff.mp hd)
  have h := rep_spec htr hnm hr hd0
  have hmem : q∈d := (Ideal.span_singleton_le_iff_mem _).mp hd
  have hmem' : q∈prin (rep htr hnm hr d) := h.1.symm ▸ hmem
  exact ⟨d,hd,ψ,hd0,Ideal.dvd_iff_le.mpr hd,hc,hp,
    (induces_principal_iff hd hc).trans (primitive_principal_iff_top hp),h.1,
    Ideal.mem_span_singleton.mp hmem',h.2⟩
end Zsqrt3Chen.HinzConductorCases

end
