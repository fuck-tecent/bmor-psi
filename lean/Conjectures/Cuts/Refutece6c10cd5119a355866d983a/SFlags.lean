import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SMetric
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.SPower
import Conjectures.Erdos.Oai14Beal.JetsPart01

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
abbrev Gauss := CyclotomicField 4 ℚ

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma total_sum (K : Type) [Field K] [NumberField K]
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℝ) (hz : ∀ p ∉ S, f p = 0) :
    Total (fun v : FinPlace K => f v.resPrime.val) (∑ p ∈ S, f p) := by
  let g (p : Nat.Primes) := f p.val
  let R : Finset Nat.Primes := S.subtype Nat.Prime
  have hg : Function.support g ⊆ (R : Set Nat.Primes) := by
    intro p hp
    exact (Finset.mem_subtype (p:=Nat.Prime) (s:=S) (a:=⟨p.val,p.property⟩)).mpr
      (Classical.byContradiction fun hn => hp (hz p.val hn))
  have h := total_resPrime K (f := g) (R.finite_toSet.subset hg)
  rw [finsum_eq_sum_of_support_subset _ hg, show
      ∑ p ∈ R, g p = ∑ p ∈ S, f p from
        Finset.sum_subtype_of_mem f hS] at h
  exact h

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma total_focus (K : Type) [Field K] [NumberField K]
    (a d n : ℕ) (hc : a.Coprime d) :
    Total (fun v : FinPlace K => delta v (fun i => (focus K a d n i : K))) (log n) := by
  have hv (v : FinPlace K) : max (v.abv (a:K)) (v.abv (d:K)) = 1 := by
    have hle (x : ℕ) : v.abv (x:K) ≤ 1 := by simpa using v.abv_le_one (x : 𝓞 K)
    refine (max_le (hle a) (hle d)).antisymm ?_
    by_contra! hx
    rw [max_lt_iff] at hx
    have dvd (j : ℕ) (h : v.abv (j:K) < 1) : v.resPrime.val ∣ j :=
      (v.natCast_mem j).mp ((v.abv_lt_one_iff _).mp (by simpa using h))
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨_,v.resPrime.property,dvd a hx.1,dvd d hx.2⟩) hc
  have hh := (total_log (n:K)).neg
  simp only [map_natCast,Complex.norm_natCast,Finset.expect_const Finset.univ_nonempty,neg_neg] at hh
  apply hh.congr
  intro v
  simp only [delta, focus, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := congrArg (fun z => v.abv (n:K) * z) (hv v)
  rw [mul_one, mul_max_of_nonneg _ _ (v.abv.nonneg _)] at h
  simp [h]

open scoped Classical

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def Balanced (I : Band) (S : Finset ℕ) (F : ℕ → Flag) : Prop :=
  ∃ ρ > I.width, ∀ z : Fin 2 → Gauss, z ≠ 0 →
    ρ ≤ ∑ p ∈ S, if (F p).cross z = 0 then -(F p).w/2 else (F p).w/2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def FitsFocus (a d n : ℕ) (F : ℕ → Flag) : Prop :=
  ∀ v : FinPlace Gauss,
    (F v.resPrime.val).Fits v (fun i => (focus Gauss a d n i : Gauss))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem frame_spectral (hsi : SpectralInequality)
    (a d n : ℕ) (hd : 0 < d) (hn : 2 ≤ n) (hc : a.Coprime d)
    (I : Band) (S : Finset ℕ) (F : ℕ → Flag)
    (hS : ∀ p ∈ S, p.Prime) (hnull : ∀ p ∉ S, (F p).Null)
    (hst : Balanced I S F) (hfits : FitsFocus a d n F) :
    ∑ p ∈ S, ((F p).psi I - (F p).w * (F p).fee (metric n (size a d n))) ≤
      I.width * (2*log ((a:ℝ)+n*d) - log ((n:ℝ)/2) + 2*I.len + 4*theta I) := by
  let hcyc : IsCyclotomicExtension {4} ℚ Gauss := CyclotomicField.isCyclotomicExtension 4 ℚ
  let gal : IsGalois ℚ Gauss := IsCyclotomicExtension.isGalois {4} ℚ Gauss
  let tc : IsTotallyComplex Gauss :=
    IsCyclotomicExtension.Rat.isTotallyComplex (n:=4) Gauss (by norm_num)
  let flags (v : FinPlace Gauss) := F v.resPrime.val
  have st : Stable I flags := by
    obtain ⟨ρ,hρ,h⟩ := hst
    refine ⟨ρ,hρ,fun z hz => ?_⟩
    let f (p : ℕ) := if (F p).cross z = 0 then -(F p).w/2 else (F p).w/2
    have hz' : ∀ p ∉ S, f p = 0 := by
      intro p hp
      simp [f, (hnull p hp).1]
    exact (h z hz).trans_eq (total_sum Gauss hS f hz').eq.symm
  have fin : {v | ¬ (flags v).Null}.Finite := by
    classical
    let f (p : ℕ) : ℝ := if p ∈ S then 1 else 0
    have ft := (total_sum Gauss hS f (by intro p hp; simp [f,hp])).finite
    apply Set.Finite.subset ft
    intro v hv
    have : v.resPrime.val ∈ S := Classical.byContradiction fun he => hv (hnull _ he)
    simp [Function.mem_support, f, this]
  have hx : focus Gauss a d n ≠ 0 := by
    intro h
    have := congrFun h 1
    have hn0 : n ≠ 0 := by omega
    simp [focus,hn0,hd.ne'] at this
  let s : Input Gauss := {
    band := I, x := focus Gauss a d n, x_ne_zero := hx
    flag := flags, fits := hfits, stable := st, finite := fin
    m := frameCount n, L := frame Gauss a d n
    slot := fun _ => firstRow n, slot_eq := frame_first Gauss a d n
    Ldummy := frame_dummy Gauss a d n }
  have hX (σ : Gauss →+* ℂ) : s.Xi σ = metric n (size a d n) := frame_gram Gauss a d n hn σ
  have hj : s.j = log ((n:ℝ) * size a d n) := by
    unfold Input.j
    simp only [hX,metric_det,Complex.norm_of_nonneg (sq_nonneg _),log_pow,
      Finset.expect_const Finset.univ_nonempty]
    norm_num
  have hs (v : FinPlace Gauss) :
      s.S v = (flags v).fee (metric n (size a d n)) := by
    unfold Input.S
    simp only [hX, Finset.expect_const Finset.univ_nonempty]
    rfl
  let f (p : ℕ) := (F p).psi I - (F p).w * (F p).fee (metric n (size a d n))
  have f0 : ∀ p ∉ S, f p = 0 := by
    intro p hp
    obtain ⟨hw,hc',hd'⟩ := hnull p hp
    simp [f, Flag.psi, hw,hc',hd']
  have tot := (total_sum Gauss hS f f0).add ((total_focus Gauss a d n hc).mul (2*I.width))
  have hs' : Total
      (fun v => (s.flag v).psi s.band + 2*s.band.width*s.δ v - (s.flag v).w*s.S v)
      ((∑ p ∈ S, f p) + 2*I.width*log n) := by
    apply tot.congr
    intro v
    rw [hs]
    change (_ - _) + _ = _
    simp only [Input.δ, s, flags]
    ring
  have h := hsi s
  unfold Input.Bound at h
  change wsum (fun v => (s.flag v).psi s.band + 2*s.band.width*s.δ v - (s.flag v).w*s.S v) ≤ _ at h
  rw [hs'.eq,hj] at h
  change (∑ p ∈ S, f p) + 2*I.width*log n ≤ I.width *
    (log ((n:ℝ)*size a d n) + 2*I.len + 4*theta I) at h
  change (∑ p ∈ S, f p) ≤ _
  linarith only [h, mul_le_mul_of_nonneg_left (metric_height a d n hd hn) I.width_pos.le]

end Step672
end

end

section

noncomputable section
namespace Step672
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Weighted
open OAI.NumberTheory.Transcendence.Arith NumberField Real
open scoped Matrix BigOperators

open scoped Classical
open Finset
open OAI.NumberTheory.Beal.Cyclic

namespace AP
variable (P : AP)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def idle : Flag where
  mat := !![(P.a:ℤ), P.d; -P.a.gcdB P.d, P.a.gcdA P.d]
  det := by
    have h := Nat.gcd_eq_gcd_ab P.a P.d
    rw [P.cop.gcd_eq_one, Nat.cast_one] at h
    simp [Matrix.det_fin_two,sub_eq_add_neg,h.symm]
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def mark (b : Bool) (p : ℕ) : Flag :=
  if p ∈ P.base ∧ 2 ≤ P.e p then active b p (P.e p) (P.idx p) else P.idle

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma mark_null (b : Bool) (p : ℕ) (hp : p ∉ P.base) : (P.mark b p).Null := by
  simp [mark,hp,Flag.Null,idle]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
def prim : Fin 2 → Gauss := ![(P.a:Gauss),(P.d:Gauss)]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma prim_smul :
    (fun i => (focus Gauss P.a P.d P.n i : Gauss)) = (P.n:Gauss) • P.prim := by
  funext i
  fin_cases i <;> simp [focus,prim]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma idle_fits (v : FinPlace Gauss) : P.idle.Fits v P.prim := by
  have h : P.prim = fun i => (1:Gauss)*P.idle.α i + (0:Gauss)*P.idle.β i := by
    funext i
    fin_cases i <;> simp [prim,idle,Flag.α]
  rw [h, Flag.Fits, Flag.slope, Flag.pivot_coords, Flag.cross_coords]
  simp [idle,JBound.zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma active_fits (b : Bool) (v : FinPlace Gauss) (hp : v.resPrime.val ∈ P.base)
    (he : 2 ≤ P.e v.resPrime.val) :
    (active b v.resPrime.val (P.e v.resPrime.val) (P.idx v.resPrime.val)).Fits v P.prim := by
  let p := v.resPrime.val
  let i := P.idx p
  let F := active b p (P.e p) i
  have hd : (P.d:Gauss) ≠ 0 := by exact_mod_cast P.hd.ne'
  have hpiv : F.pivot P.prim = P.d := by simp [F,active,Flag.pivot,Flag.β,prim]
  have hcr : F.cross P.prim = -(P.term i:Gauss) := by
    simp [F,active,Flag.cross,Flag.α,prim,term]
    ring
  have hsl : F.slope P.prim = -(P.term i:Gauss)/P.d := by rw [Flag.slope,hpiv,hcr]
  have hpl : 0 < log (p:ℝ) := log_pos (by exact_mod_cast (P.prime p hp).one_lt)
  let _inst : Fact p.Prime := ⟨P.prime p hp⟩
  have hval := ((JExact.natCast (p:=p) (P.term_pos i).ne').neg.div_loss
    (JExact.natCast (p:=p) P.hd.ne')).bound
  rw [padicValNat.eq_zero_of_not_dvd (P.not_dvd_step hp), Nat.cast_zero, sub_zero,
    ← Nat.factorization_def _ (P.prime p hp)] at hval
  change F.Fits v P.prim
  rw [Flag.Fits,hpiv,hsl,map_div₀,map_neg,map_natCast,map_natCast]
  refine ⟨hd, ?_⟩
  apply hval.mono
  · change (P.e p:ℝ)*log p/log p ≤ (P.e p:ℝ)
    rw [mul_div_cancel_right₀ _ hpl.ne']
  · change (P.e p:ℝ)*log p*depth b (P.e p)/log p ≤ (P.e p:ℝ)-1
    rw [mul_right_comm,mul_div_cancel_right₀ _ hpl.ne']
    exact depth_le b he

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
lemma mark_fits (b : Bool) : FitsFocus P.a P.d P.n (P.mark b) := by
  intro v
  rw [P.prim_smul]
  apply Flag.Fits.smul _ (by exact_mod_cast P.n_pos.ne')
  unfold mark
  split
  · next h => exact P.active_fits b v h.1 h.2
  · exact P.idle_fits v

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 100000 in
theorem local_gain (b : Bool) {q : ℕ} (hw : P.IsPower q) (hq : 2 ≤ q)
    (hb : b = true → 3 ≤ q) (p : ℕ) (hp : p ∈ P.base) :
    let F := P.mark b p
    2*(P.wt p - loss b P.n p) ≤
      F.psi (freq (limitT b P.n) (limit_gt b P.hn)) -
        F.w * F.fee (metric P.n (size P.a P.d P.n)) := by
  dsimp only
  unfold mark
  split
  · next h =>
      apply active_gain b h.2 P.hn (P.idx_le p) _ (size_pos ..)
      exact fun hb' he => P.primary_small hw hp (by have := hb hb'; omega)
  · next h =>
      have hu : ¬ 2 ≤ P.e p := fun h' => h ⟨hp,h'⟩
      have he : P.e p = 1 := by have := P.e_pos hp; omega
      have hl := loss_one b (P.primary_small hw hp (by omega)) (fun h' =>
          P.single_small hw hp (hb h') he)
      have hn : P.idle.Null := ⟨rfl,rfl,rfl⟩
      simp only [wt,he,hl, sub_self, hn.psi_eq_zero,hn.1,zero_mul,mul_zero,le_refl]

end AP
end Step672
end

end
