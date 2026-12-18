import Conjectures.Erdos.Oai14Beal.JetBoundsPart02
import Conjectures.Erdos.Oai14Beal.JetBoundsPart04
import Conjectures.Erdos.P364.Covering
import Conjectures.Erdos.P364.SpectralData

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- BranchSet.lean -/
section
namespace OAI.NumberTheory.Beal.Jets

open NumberField Filter ProbeCalculus Cone ProbeCalculus.BProbe
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {b : Budget p} {P : Prism p K} {m j : ℕ}
variable {S : Finset (K →+* ℂ_[p])}

namespace Prism

def part (P : Prism p K) (m : ℕ) (S : Finset (K →+* ℂ_[p])) :=
  ∏ σ ∈ S, P.eta (m,σ)

theorem part_mul (P : Prism p K) (m : ℕ) (S : Finset (K →+* ℂ_[p])) :
    P.part m Sᶜ * P.part m S = P.xi m := by
  rw [part,part,mul_comm,Finset.prod_mul_prod_compl,P.xi_eq_prod]

theorem part_dvd (P : Prism p K) (m : ℕ) (S : Finset (K →+* ℂ_[p])) :
    P.part m S ∣ P.xi m := (P.part_mul m S) ▸ dvd_mul_left _ _

theorem part_cancel {x y : P.R} (he : P.part m S * x = P.part m S * y) : x = y := by
  apply (mul_cancel_left_mem_nonZeroDivisors (P.xi_regular m)).mp
  rw [← P.part_mul m S, mul_assoc, mul_assoc, he]

lemma part_ev_ne {σ : K →+* ℂ_[p]} (h : σ ∉ S) :
    P.ev (m,σ) (P.part m S) ≠ 0 := by
  rw [part,map_prod,Finset.prod_ne_zero_iff]
  intro τ ht
  exact P.ev_eta_ne (fun he => h (show σ ∈ S from (show τ = σ from (congrArg Prod.snd he).symm) ▸ ht))

lemma part_ev_zero {σ : K →+* ℂ_[p]} (h : σ ∈ S) :
    P.ev (m,σ) (P.part m S) = 0 :=
  (P.ker ..).mpr (Finset.dvd_prod_of_mem _ h)

lemma part_divides {x : P.R} (h : ∀ σ ∈ S, P.ev (m,σ) x = 0) :
    P.part m S ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp [part]
  | insert σ S hs ih =>
    obtain ⟨y,rfl⟩ := ih (fun τ ht => h τ (Finset.mem_insert_of_mem ht))
    have hh := h σ (Finset.mem_insert_self ..)
    rw [map_mul] at hh
    have hd := (P.ker ..).mp ((mul_eq_zero.mp hh).resolve_left (part_ev_ne hs))
    rw [part,Finset.prod_insert hs,mul_comm]
    exact mul_dvd_mul_left _ hd

lemma part_sq_divides {x : P.R} (h : ∀ σ ∈ S, P.eta (m,σ) ^ 2 ∣ x) :
    P.part m S ^ 2 ∣ x := by
  have hd := part_divides (P := P) (m := m) (S := S) (x := x)
    (fun σ hσ => (P.ker ..).mpr (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) (h σ hσ)))
  obtain ⟨a,rfl⟩ := hd
  rw [sq]
  refine mul_dvd_mul_left _ (part_divides fun σ hσ => ?_)
  obtain ⟨b,hb⟩ := h σ hσ
  rw [part,← Finset.mul_prod_erase _ _ hσ,mul_assoc,sq,mul_assoc] at hb
  have hc : (P.eta (m,σ)) ∈ nonZeroDivisors _ :=
    mul_mem_nonZeroDivisors.mp (by rw [P.coeta_mul]; exact P.xi_regular m :
      P.coeta (m,σ) * P.eta (m,σ) ∈ nonZeroDivisors _ ) |>.2
  have hb' := (mul_cancel_left_mem_nonZeroDivisors hc).mp hb
  have he := congrArg (P.ev (m,σ)) hb'
  rw [map_mul,map_mul,(P.ker (m,σ) (P.eta (m,σ))).mpr (dvd_refl _),zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (part_ev_ne (m := m) (P := P) (Finset.notMem_erase σ S))

end Prism

namespace Frame

variable (T : Frame L P b) (I : Sector)

def partialBlock (m : ℕ) (S : Finset (K →+* ℂ_[p])) (j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (P.part m Sᶜ ^ j) (T.block I m j g)

theorem stable_partial (m : ℕ) (S : Finset (K →+* ℂ_[p])) (j : ℕ) (g : Strip b) :
    (T.partialBlock I m S j g).Stable :=
  T.C.stable_star (T.stable_block I _ _ _) _

theorem partial_le (m : ℕ) (S : Finset (K →+* ℂ_[p])) (j : ℕ) (g : Strip b) :
    T.partialBlock I m S j g ≤ T.F I g :=
  (T.C.star_le (T.stable_block I _ _ _) _).trans (T.block_le I m j g)

theorem partial_mono (m : ℕ) (S : Finset (K →+* ℂ_[p])) (j : ℕ) :
    Monotone (T.partialBlock I m S j) :=
  fun _ _ h => T.C.star_mono _ (T.block_mono I _ _ h)

theorem partial_cancel (m : ℕ) (S : Finset (K →+* ℂ_[p])) (g : Strip b) :
    T.C.star (P.part m S) (T.partialBlock I m S 2 g) = T.partialBlock I m S 1 g := by
  rw [partialBlock, ← Coeff.star_mul, sq, mul_assoc, P.part_mul, mul_comm,
      Coeff.star_mul, cancel_block, partialBlock, pow_one]

theorem partial_le_two (m : ℕ) (S : Finset (K →+* ℂ_[p])) (g : Strip b) :
    T.partialBlock I m S 1 g ≤ T.partialBlock I m S 2 g := by
  rw [← partial_cancel]
  exact T.C.star_le (T.stable_partial I m S 2 g) _

theorem partial_teich (m : ℕ) (S : Finset (K →+* ℂ_[p])) (j : ℕ) (s : Slot p K)
    {z : P.R} (hz : P.isTeich z) (hn : z ≠ 0) (g : Strip b) :
    T.C.star z (T.partialBlock I m S j g) = T.partialBlock I m S j (g.tilt (P.w s z)) := by
  rw [partialBlock, Coeff.star_swap, T.block_teich I _ _ s hz hn, partialBlock]

theorem partial_eq_ker (S : Finset (K →+* ℂ_[p])) (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.partialBlock I m S j g = T.C.ker (P.part m S ^ j) (T.F I g) := by
  rw [partialBlock, block, ← Coeff.star_mul]
  exact ((T.full I hm g).ker_factor (by have := b.big; omega : 2*j ≤ b.n)
    (by rw [← mul_pow, P.part_mul])).symm

theorem kill_partial (S : Finset (K →+* ℂ_[p])) (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.part m S ^ j) (T.partialBlock I m S j g) = ⊥ := by
  rw [T.partial_eq_ker I S hm hj, Coeff.kill_ker]

theorem kill_partial_one (S : Finset (K →+* ℂ_[p])) (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.part m S) (T.partialBlock I m S 1 g) = ⊥ := by
  simpa using T.kill_partial I S hm (by decide : 1 ≤ 2) g

theorem cap_partial_one (S : Finset (K →+* ℂ_[p])) (hm : m ≤ b.shifts) (g : Strip b) :
    (T.partialBlock I m S 1 g).cap = S.card * g.area := by
  rw [T.partial_eq_ker I S hm (by decide),pow_one,Coeff.cap_ker,Prism.part,
    (T.full I hm g).loss_prod_eq_of_dvd (by have := b.big; omega : 2*1 ≤ b.n)
      _ _ (by rw [pow_one]; exact P.part_dvd m S)]
  simp only [T.loss_eta I (s := (m,_)) hm, Finset.sum_const,nsmul_eq_mul]

theorem cap_partials (S : Finset (K →+* ℂ_[p])) (hm : m ≤ b.shifts) {g h : Strip b} (hle : h ≤ g) :
    (T.partialBlock I m S 1 g ⊔ T.partialBlock I m S 2 h).cap = S.card * (g.area + h.area) := by
  have he := T.partial_eq_ker I S hm (by decide : 1 ≤ 2) g
  rw [pow_one] at he
  rw [← T.C.cap_add (P.part m S), T.C.ker_interval (he.symm.trans_le le_sup_left) ?_,
    ← he, Coeff.star_sup, T.kill_partial_one I S hm, partial_cancel, bot_sup_eq,
    T.cap_partial_one I S hm, T.cap_partial_one I S hm, add_comm, mul_add]
  exact sup_le (T.partial_le I m S _ _) ((T.partial_le I m S _ _).trans (T.F_mono I hle))

end Frame
end
end OAI.NumberTheory.Beal.Jets
end

/- RelativeTangent.lean -/
section
namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped Classical
noncomputable section

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
  {P : Prism p K} {m : ℕ} {S : Finset (K →+* ℂ_[p])}

namespace Prism

def scaledJet (P : Prism p K) {u : ℂ_[p]} (hu : ‖u‖ ≤ 1) : Jet p.val where
  D x := u * P.D x
  add x y := by
    rw [show ((x+y:PadicAlgCl p):ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y,
        ← mul_sub, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (by simpa using! P.D_add x y)
  mul x y := by
    rw [show ((x*y:PadicAlgCl p):ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y,
      mul_left_comm (x:ℂ_[p]) u, mul_left_comm (y:ℂ_[p]) u, ← mul_sub, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (by simpa using! P.D_mul x y)

structure Adjustment (P : Prism p K) (m : ℕ) (S : Finset (K →+* ℂ_[p])) (r : ℂ_[p]) where
  u : ℂ_[p]
  small : ‖u‖ ≤ 1
  deriv : ‖u * P.D r‖ ≤ 1
  a : P.R
  factorization : ∀ σ ∈ S, P.ev (m,σ) (P.part m Sᶜ) = P.ev (m,σ) a * u

theorem adjust (P : Prism p K) (m : ℕ) {r : ℂ_[p]} (b : 𝓞 K)
    (hr : ‖r‖ ≤ 1) (he : ∀ σ ∈ S, σ b = r) : Nonempty (P.Adjustment m S r) := by
  by_cases h : ‖P.D r‖ ≤ 1
  · exact ⟨⟨1,by simp,by simpa using h,P.part m Sᶜ,fun _ _ => by rw [mul_one]⟩⟩
  let u := (P.D r)⁻¹
  have hu : ‖u‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.mp h).le
  have h1 : u * P.D r = 1 := inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans (not_le.mp h)))
  have h2 : ‖u * P.D r‖ ≤ 1 := by rw [h1,norm_one]
  have hv : P.part m S ∣ P.of b - P.teich m r := by
    apply part_divides
    intro σ hσ
    rw [map_sub,ev_of,he σ hσ,ev_teich _ _ _ _ hr,sub_self]
  obtain ⟨a,ha⟩ := hv
  refine ⟨⟨u,hu,h2,a,?_⟩⟩
  have hj : P.part m S ^ 2 ∣
      P.teich m u * (P.of b - P.teich m r) - P.xi m * P.teich m (u * P.D r) := by
    apply part_sq_divides
    intro σ hσ
    have hc := P.clear (m,σ) 1 b r u hr hu h2 (by simpa using he σ hσ)
    rw [map_one,one_mul,← sub_sub,← mul_sub] at hc
    exact hc
  rw [ha,sq,← P.part_mul m S,mul_left_comm (P.teich m u),
    mul_comm (P.part m Sᶜ) (P.part m S),mul_assoc (P.part m S),
    ← mul_sub] at hj
  obtain ⟨d,hd⟩ := hj
  rw [mul_assoc (P.part m S) (P.part m S) d] at hd
  have hk := part_cancel hd
  intro σ hσ
  have hv := congrArg (P.ev (m,σ)) hk
  rw [map_sub,map_mul,map_mul,map_mul,part_ev_zero hσ,zero_mul,ev_teich _ _ _ _ hu,
    ev_teich _ _ _ _ h2,h1,mul_one,sub_eq_zero,mul_comm] at hv
  exact hv.symm

theorem Adjustment.compensate {r : ℂ_[p]} (a : P.Adjustment m S r) {t : ℂ_[p]}
    (ht : ‖t‖ ≤ 1) :
    P.part m S ∣ P.part m Sᶜ * P.teich m t - P.teich m (a.u * t) * a.a := by
  apply part_divides
  intro σ hσ
  have hs : ‖a.u * t‖ ≤ 1 := (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) a.small).trans ht)
  rw [map_sub,map_mul,map_mul,ev_teich _ _ _ _ ht,ev_teich _ _ _ _ hs,a.factorization σ hσ]
  ring

end Prism
end
end OAI.NumberTheory.Beal.Jets
end

/- QClear.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open scoped Classical
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : QInput K}
variable {b : Budget v.resPrime}

def qHot (s : QInput K) (v : FinPlace K) (τ : s.B.H) : 𝓞 K :=
  (s.flag v).pivot (s.L (s.slot τ))

def qCold (s : QInput K) (v : FinPlace K) (τ : s.B.H) : 𝓞 K :=
  (s.flag v).cross (s.L (s.slot τ))

structure QClearing (s : QInput K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + (s.flag v).d

  a : P.R
  a_ne σ : P.ev (m,σ) a ≠ 0
  a_w σ : P.w (m,σ) a = (Z + s.δ v) / factor v.resPrime m

  z : P.R
  teich : P.isTeich z
  ne : z ≠ 0
  w i : P.w i z = Z / factor v.resPrime m

  t₀ : P.R
  t₁ : P.R
  value : P.AtLeast t₀ ((Z + (s.flag v).c) / factor v.resPrime m)
  deriv : ∃ u a : P.R, P.AtLeast u ((Z + (s.flag v).d) / factor v.resPrime m) ∧
    P.part m (s.B.selected v) ∣ P.part m (s.B.selected v)ᶜ * t₁ - u * a
  alpha (τ : s.B.H) : P.eta (branch v m τ.val) ^ 2 ∣ z^2 * P.of (qHot s v τ) - a*z
  beta (τ : s.B.H) : P.eta (branch v m τ.val) ^ 2 ∣
    z^2 * P.of (qCold s v τ) - a*(t₀ + P.xi m * t₁)

namespace QClearing
open Real

private theorem row (s : QInput K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ)
    (A : P.Adjustment m (s.B.selected v) (emb v 1 (s.B.root:K))) :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ exp (-(s.flag v).c) ∧ ‖A.u * P.D x‖ ≤ exp (-(s.flag v).d) ∧
      (∀ τ : s.B.H, emb v τ.val (qHot s v τ) = r) ∧
      ∀ τ : s.B.H, emb v τ.val (qCold s v τ) = r*x := by
  obtain ⟨hn,he,x,hc,hx,hj⟩ := s.fits v
  let f := s.flag v
  let e := emb v 1
  have norm_e (x : K) : ‖e x‖ = v.abv x := by simp [e, emb_apply]
  have k (τ : s.B.H) (i) : emb v τ.val (s.L (s.slot τ) i) = e (s.x i) := by
    rw [s.slot_eq]
    simp [emb_apply, e]
  have fix (τ : s.B.H) i j : emb v τ.val ((f.mat i j):K) = e (f.mat i j) := by
    rw [emb_apply]
    simp only [f,show τ.val⁻¹ (((s.flag v).mat i j):K) = _ from s.fixed v τ⁻¹ i j]
    simp [e,emb_apply]
  have mul_e : e (f.cross s.x) = e (f.pivot s.x) * (x : ℂ_[v.resPrime]) := by
    change (v.embedding (f.cross s.x) : ℂ_[v.resPrime]) = (v.embedding (f.pivot s.x) : ℂ_[v.resPrime]) * _
    rw [show v.embedding (f.cross s.x) = _ from hc]
    exact map_mul (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]) _ _
  refine ⟨e (f.pivot s.x),x, (map_ne_zero e).mpr (by exact_mod_cast hn),?_,?_,?_,?_,?_,?_⟩
  · rw [norm_e]; exact v.abv_le_one _
  · rw [norm_e,he]; rfl
  · simpa using! hx
  · exact hj (P.scaledJet A.small) A.deriv
  · intro τ
    simp only [qHot,QFlag.pivot,QFlag.β,
      map_sub,map_mul,k,f,fix]
  · intro τ
    rw [← mul_e]
    simp only [qCold,QFlag.cross,QFlag.α,
      map_sub,map_mul,k,f,fix]

private theorem atLeast {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (m : ℕ) (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (m,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (m,σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le

theorem exists_clearing (s : QInput K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) :
    Nonempty (QClearing s v P m) := by
  have hs : ‖emb v 1 (s.B.root:K)‖ ≤ 1 := by
    rw [emb_norm,inv_one]; exact v.abv_le_one _
  obtain ⟨A⟩ := P.adjust m s.B.root hs (S := s.B.selected v) (fun _ h => s.B.root_mem v h)
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := row s v P m A
  have hx' : ‖x‖ ≤ 1 := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    (lt_min (exp_pos (s.flag v).d) (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ + ‖P.D x‖ from by positivity)))
  have ⟨hys, hyr⟩ := le_min_iff.mp hy.le
  let Z := -log ‖y‖
  have hy' : ‖y‖ ≤ 1 := hyr.trans (div_le_self zero_le_one (by have := norm_nonneg (P.D r); have := norm_nonneg (P.D x); linarith))
  have ey : ‖y‖ = exp (-Z) := by rw [show -Z = log ‖y‖ from neg_neg _, exp_log hp]
  rw [ey, exp_le_exp] at hys
  have shift : 0 ≤ Z + (s.flag v).d := by linarith only [hys]
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ exp (-c)) :
      ‖y*a‖ ≤ exp (-(Z+c)) := by
    rw [norm_mul, neg_add, exp_add, ← ey]
    exact mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ?_ hp.le).trans ((le_div_iff₀ (by positivity)).mp hyr)
    linarith [norm_nonneg (P.D r)]
  have hry : ‖y * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ?_ hp.le).trans ((le_div_iff₀ (by positivity)).mp hyr)
    linarith [norm_nonneg (P.D x)]
  let z := P.teich m y
  have ez σ : P.ev (m,σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich m r + P.xi m * P.teich m (y * P.D r)
  have ea σ : P.ev (m,σ) a = y*r := by
    have e : P.ev (m,σ) (P.xi m) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
  have dv (τ : s.B.H) : P.eta (branch v m τ.val)^2 ∣ z * P.of (qHot s v τ) - a := by
    have he : emb v τ.val (qHot s v τ) = emb v τ.val (1 : 𝓞 K) * r := by simp [er]
    have := P.clear (branch v m τ.val) 1 _ r y hr hy' hry he
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich m x
  let t₁ := P.teich m (y * P.D x)
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have tz := P.isTeich_teich m y
  refine ⟨⟨Z, neg_nonneg.mpr (log_nonpos hp.le hy'), shift, a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nr, ?_, z, tz, ?_, ?_, t₀, t₁, ?_, ?_, ?_, ?_⟩⟩
  · intro ρ
    rw [Prism.w, ea, norm_mul, log_mul hp.ne' (norm_ne_zero_iff.mpr nr), neg_add, wr]
    rfl
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (m,σ), Prism.w, ez]
    rfl
  · refine atLeast _ (P.teich_mul tz (P.isTeich_teich ..)) m σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine ⟨_,_,?_,A.compensate hxy⟩
    refine atLeast _ (P.isTeich_teich ..) m σ ?_
    rw [P.ev_teich _ _ _ ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) A.small).trans hxy)),
      mul_left_comm]
    exact sm hdx
  · intro τ
    rw [sq z, mul_assoc, mul_comm a, ← mul_sub]
    exact dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    let t := t₀ + P.xi m * t₁
    have h : P.eta (branch v m τ.val)^2 ∣ z * P.of (qCold s v τ) - P.of (qHot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (qHot s v τ)), sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this

end QClearing
end OAI.NumberTheory.Beal.Jets

end
end
end
end

/- RelativeDet.lean -/
section
namespace OAI.NumberTheory.Beal.QuadraticBase
open NumberField OAI.NumberTheory.Transcendence.Arith Jets Matrix Real
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (B : QuadraticBase K) (v : FinPlace K)
  {P : Prism v.resPrime K}

private lemma branch_det (hP : P.Transfer) (m : ℕ) (x : B.H → P.R) :
    ‖(Matrix.of fun i j : B.H => P.ev (m,emb v i.val) (x j)).det‖ ^ 4 *
      (v.abv 12) ^ Fintype.card B.H ≤ v.abv (discr K) := by
  let e := B.index v
  let u := emb v 1 (B.root:K)
  let z := P.of B.root - P.teich m u
  have hh : ‖u‖ ≤ 1 := by
    unfold u
    rw [emb_norm,inv_one]
    exact v.abv_le_one _
  have hu (σ) : P.ev (m,σ) (P.teich m u) = u := P.ev_teich m σ _ hh
  have ha (i : B.H) : P.ev (m,e (.inl i)) z = 0 := by
    dsimp only [z]
    rw [map_sub,P.ev_of,hu]
    exact sub_eq_zero.mpr (B.root_image v i)
  have hb (i : B.H) : P.ev (m,e (.inr i)) z = -2*u := by
    dsimp only [z,e]
    rw [map_sub,P.ev_of,hu,B.root_other]
    unfold u
    ring
  choose y hy using (fun j => hP.shift m B.flip (x j))
  have hy' (i j : B.H) : P.ev (m,e (.inr i)) (y j) = P.ev (m,emb v i.val) (x j) := by
    have hcomp : (e (.inr i)).comp B.flip.toRingHom = emb v i.val := by
      ext t
      change (e (.inr i)) (B.flip t) = emb v i.val t
      dsimp only [e]
      rw [B.index_inr]
      change emb v i.val (B.flip.symm (B.flip t)) = _
      rw [AlgEquiv.symm_apply_apply]
    rw [hy,hcomp]
  let X : (B.H ⊕ B.H) → P.R := Sum.elim x (fun j => z * y j)
  let M := Matrix.of fun σ τ => P.ev (m,σ) (X (e.symm τ))
  let A := Matrix.of fun i j : B.H => P.ev (m,emb v i.val) (x j)
  let C := Matrix.of fun i j : B.H => P.ev (m,e (.inr i)) (x j)
  have hm : M.submatrix e e = Matrix.fromBlocks A 0 C ((-2*u) • A) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [M,submatrix_apply,X,A,C,ha,hb,hy']
    all_goals rfl
  have hz : ‖-2*u‖^2 = v.abv 12 := by
    have h : (-2*u)^2 = emb v 1 12 := by
      unfold u
      rw [mul_pow,← map_pow,B.square,map_ofNat,map_ofNat]
      norm_num
    rw [← norm_pow,h,emb_norm,inv_one]
    rfl
  have hd : ‖M.det‖^2 ≤ ‖(discr K : ℂ_[v.resPrime])‖ := hP.det m _
  rw [← det_submatrix_equiv_self e,hm,det_fromBlocks_zero₁₂,det_smul,
    norm_mul,norm_mul,norm_pow,discr_norm] at hd
  change ‖A.det‖^4 * _ ≤ _
  rw [← hz,← pow_mul,mul_comm 2,pow_mul]
  convert hd using 1
  ring

variable [LinearOrder B.H]

private def upper (m : ℕ) (P : Prism v.resPrime K) (j : B.H) : P.R :=
  ∏ i ∈ Finset.univ.filter (· < j), P.eta (m,emb v i.val)

private def mat (m : ℕ) (P : Prism v.resPrime K) :=
  Matrix.of fun i j : B.H => P.ev (m,emb v i.val) (B.upper v m P j)

omit [IsGalois ℚ K] in
private lemma diag_det (m : ℕ) :
    (B.mat v m P).det = ∏ i, (B.mat v m P) i i := by
  apply Matrix.det_of_isLowerTriangular
  intro i j h
  change P.ev _ (∏ k ∈ Finset.univ.filter (· < j), P.eta (m,emb v k.val)) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
    ((P.ker ..).mpr (dvd_refl _))

private lemma dpos (m : ℕ) (i : B.H) : 0 < ‖(B.mat v m P) i i‖ := by
  rw [mat,of_apply,upper,map_prod,norm_prod]
  refine Finset.prod_pos fun j hj => norm_pos_iff.mpr (P.ev_eta_ne ?_)
  intro he
  exact (Finset.mem_filter.mp hj).2.ne' (B.slot_injective v (congrArg Prod.snd he))

theorem relative_contact (hP : P.Transfer) (m : ℕ) :
    (-log (v.abv (discr K)) + Fintype.card B.H * log (v.abv 12)) / factor v.resPrime m ≤
      4 * P.contacts Finset.univ (fun τ : B.H => (m,emb v τ.val)) := by
  have hlog : 0 < v.abv 12 := v.abv.pos (by norm_num)
  have hd : 0 < ‖(B.mat v m P).det‖ := by
    rw [diag_det,norm_prod]
    exact Finset.prod_pos fun i _ => B.dpos v m i
  have h := Real.log_le_log (mul_pos (pow_pos hd 4) (pow_pos hlog _))
    (B.branch_det v hP m (B.upper v m P))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  have he : P.contacts Finset.univ (fun τ : B.H => (m,emb v τ.val)) =
      -log ‖(B.mat v m P).det‖ / factor v.resPrime m := by
    rw [diag_det,norm_prod,log_prod (fun i _ => (B.dpos v (P := P) m i).ne'),
      ← Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [mat,of_apply,upper,map_prod,norm_prod,log_prod]
    · rw [← Finset.sum_neg_distrib,Finset.sum_div]
      rfl
    intro j hj
    exact norm_ne_zero_iff.mpr (P.ev_eta_ne fun hh =>
      (Finset.mem_filter.mp hj).2.ne' (B.slot_injective v (congrArg Prod.snd hh)))
  rw [he,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (factor_pos ..).le
  push_cast at h
  linarith

end
end OAI.NumberTheory.Beal.QuadraticBase
end

/- QEnvelope.lean -/
section
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : QInput K}
variable {b : Budget v.resPrime}
variable {m : ℕ} (c : QClearing s v P m)
variable (T : Frame L P b) (I : Sector)

namespace Frame

def qEnvelope (g : Strip b) : BProbe L I T.X :=
  T.C.star c.a (T.joint I 2 Finset.univ (fun τ : s.B.H => (m,emb v τ.val)) g)

theorem qLe_envelope (g : Strip b) (τ : s.B.H) :
    T.C.star c.a (T.jet I (m,emb v τ.val) 2 g) ≤ T.qEnvelope c I g :=
  T.C.star_mono _ (Finset.le_sup (f := fun i : s.B.H => T.jet I (m,emb v i.val) 2 g)
    (Finset.mem_univ τ))

end Frame

namespace QClearing

theorem contains :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) (g : Strip b),
      T.partialBlock I m (s.B.selected v) 2 (g.tilt B) ≤ T.qEnvelope c I g := by
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout m c.a c.a_ne 2 (by decide)
  let i := branch v m 1
  refine ⟨P.w i z, P.w_nonneg .., ?_⟩
  intro b hm ι u L T I g
  have hd' := dvd_trans (pow_dvd_pow_of_dvd (P.part_dvd m (s.B.selected v)) 2) hd
  rw [← T.partial_teich I _ _ _ _ hz hn, T.C.star_congr
    (T.C.kill_dvd (T.kill_partial I _ hm le_rfl g) hd')]
  refine (T.C.star_sum _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  by_cases hh : σ ∈ s.B.selected v
  · obtain ⟨τ,_,rfl⟩ := Finset.mem_image.mp hh
    refine le_trans ?_ (T.qLe_envelope c I g τ)
    rw [Frame.jet, ← Coeff.star_mul]
    refine (T.C.star_mono _ (T.C.star_le (T.stable_block I m 2 g) _)).trans ?_
    exact T.C.star_anti (T.stable_block I m 2 g) (dvd_mul_right ..)
  · have hc : P.part m (s.B.selected v) ∣ P.coeta (m,σ) := by
      apply Prism.part_divides
      intro τ hτ
      exact P.ev_coeta_other (by rintro rfl; exact hh hτ) m
    rw [T.C.kill_dvd (T.kill_partial I (s.B.selected v) hm le_rfl g)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc 2) c.a) x)]
    exact bot_le

theorem discount [IsGalois ℚ K] (hP : P.Transfer) :
    ∃ H : ℝ,
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band},
      g.High D H →
      (T.qEnvelope c I g).cap ≤
        s.k * (2*g.area - 2*((c.Z + s.δ v) / factor v.resPrime m) * D.width)
          + (s.rel v / factor v.resPrime m) * D.width := by
  let : LinearOrder s.B.H := IsWellOrder.linearOrder WellOrderingRel
  let e (τ : s.B.H) := (m,emb v τ.val)
  refine ⟨((2:ℕ):ℝ)^2 * P.contacts Finset.univ e +
    P.charge 2 Finset.univ e c.a, ?_⟩
  intro b hm ι u L T I g D hg
  have hi : Function.Injective e := fun _ _ h => s.B.slot_injective v (congrArg Prod.snd h)
  rw [Frame.qEnvelope, T.cap_star_joint I (σ := e) (fun _ _ => hm)
    hi.injOn (by decide) le_rfl (fun _ _ => c.a_ne _) hg]
  simp only [Prism.charge, e, c.a_w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have he := s.B.relative_contact v hP m
  have := D.width_pos
  unfold QInput.rel QInput.k
  linear_combination D.width * he

end QClearing
end
end OAI.NumberTheory.Beal.Jets
end

/- QSavings.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open scoped Classical
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : QInput K}
variable {b : Budget v.resPrime}

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}

namespace Frame
variable (T : Frame L P b)

theorem tilt_partial (I : Sector) (m : ℕ) (S : Finset (K →+* ℂ_[v.resPrime]))
    (j : ℕ) (g : Strip b) {x : P.R} {t : ℝ} (h : P.AtLeast x t) :
    T.C.star x (T.partialBlock I m S j g) ≤ T.partialBlock I m S j (g.tilt t) := by
  by_cases hx : x = 0
  · rw [hx,Coeff.star_zero]; exact bot_le
  let i := branch v m 1
  rw [T.partial_teich I m S j i h.1 hx]
  apply T.partial_mono
  refine Strip.le_of_pos fun r hr => ?_
  simp only [Strip.tilt,Strip.lower]
  gcongr
  exact h.2 hx _

theorem ceil_partial (I : Sector) (m : ℕ) (S : Finset (K →+* ℂ_[v.resPrime]))
    (j : ℕ) {g : Strip b} {t : ℝ} (h : g.Ceil t) :
    (T.partialBlock I m S j g).Ceil t :=
  (T.ceil_F I g h).of_le (T.partial_le I m S j g)

variable (α β : ∀ i, Y i →+ T.X i)

def qRequests (I : Sector) (s : QInput K) (D : Band) (m : ℕ) (U : ℝ) : BProbe L I Y :=
  Finset.univ.sup fun τ : s.B.H =>
    (T.jet I (branch v m τ.val) 2 (Strip.rect b D U)).pull
      (T.C.row α β (P.of (qHot s v τ)) (P.of (qCold s v τ)))

variable {m : ℕ} {D : Band} {A U H B : ℝ} (c : QClearing s v P m)

def qCommon := T.C.row α β c.z (c.t₀ + P.xi m * c.t₁)

theorem qCleared (hm : m ≤ b.shifts) (R : Design b D m (s.flag v).numbers A U c.Z H B) :
    T.qRequests α β I s D m U ≤
      (T.qEnvelope c I R.g).pull (T.qCommon α β c) := by
  apply Finset.sup_le
  intro τ _
  let i := branch v m τ.val
  have ene : c.z ^ 2 ≠ 0 := by
    intro he
    have := congrArg (P.ev i) he
    rw [map_pow, map_zero] at this
    exact pow_ne_zero _ (P.teich_ne c.teich c.ne _) this
  have ht : T.jet I i 2 (Strip.rect b D U) ≤ T.C.star (c.z^2) (T.jet I i 2 R.g) := by
    rw [T.jet_teich I _ _ (P.teich_pow c.teich _) ene, Prism.w_pow, c.w, Nat.cast_ofNat,
        ← mul_div_assoc]
    exact T.jet_mono I _ _ R.target
  refine (pull_mono _ ht).trans (le_trans ?_ (pull_mono _ (T.qLe_envelope c I _ τ)))
  rw [qCommon, Coeff.row_star, Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I (s := i) hm le_rfl _) (c.alpha τ) (c.beta τ)

variable {α β} {G : BProbe L I Y}
variable (R : Design b D m (s.flag v).numbers A U c.Z H B)

def qExtra (β : ∀ i, Y i →+ T.X i) : BProbe L I Y :=
  (T.partialBlock I m (s.B.selected v) 1 R.extra).pull β

def qShorter : BProbe L I T.X :=
  T.partialBlock I m (s.B.selected v) 1 R.h₁ ⊔ T.partialBlock I m (s.B.selected v) 2 R.h₂

theorem qShorterPull (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2)) :
    (T.qShorter c R).pull (T.qCommon α β c) ≤ T.qExtra c R β ⊔ G := by
  unfold qShorter qCommon qExtra
  refine (T.C.row_le _ _ _ _ _).trans (sup_le ?_ ?_)
  · apply le_sup_of_le_right
    have hz : T.C.star c.z (T.partialBlock I m (s.B.selected v) 2 R.h₁) ≤
        T.partialBlock I m (s.B.selected v) 2 (R.h₁.tilt (c.Z / factor v.resPrime m)) :=
      T.tilt_partial I _ _ _ _ ⟨c.teich, fun _ i => (c.w i).ge⟩
    apply ha
    refine ((T.ceil_partial I m (s.B.selected v) 2 R.alpha).of_le hz).of_le (T.C.star_mono _ ?_)
    exact sup_le (T.partial_le_two _ _ _ _) (T.partial_mono I _ _ _ R.order)
  refine (pull_mono _ (T.C.star_add _ _ _)).trans ?_
  let S := s.B.selected v
  rw [pull_sup, ← P.part_mul m S, mul_assoc (P.part m Sᶜ),
      mul_left_comm (P.part m Sᶜ) (P.part m S), Coeff.star_mul, Coeff.star_sup _ (P.part m S),
      T.kill_partial_one I S hm, bot_sup_eq, T.partial_cancel]
  obtain ⟨d,a,hd,he⟩ := c.deriv
  refine sup_le ?_ (le_sup_of_le_left (pull_mono _ ?_))
  · rw [Coeff.star_sup,pull_sup]
    refine sup_le_sup ?_ ?_
    · exact pull_mono _ ((T.tilt_partial I _ _ _ _ c.value).trans (T.partial_mono I _ _ _ R.beta₁))
    · exact hb _ ((T.ceil_partial I _ _ _ R.beta₂).of_le (T.tilt_partial I _ _ _ _ c.value))
  rw [T.C.star_congr (T.C.kill_dvd (T.kill_partial_one I S hm R.h₂) he)]
  exact (T.C.star_anti (T.stable_partial I m S 1 R.h₂) (dvd_mul_right d a)).trans
    ((T.tilt_partial I _ _ _ _ hd).trans (T.partial_mono I _ _ _ R.deriv))

theorem qSavings [IsGalois ℚ K] (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2))
    (h : T.partialBlock I m (s.B.selected v) 2 (R.g.tilt B) ≤ T.qEnvelope c I R.g) :
    (T.qRequests α β I s D m U).defect G ≤
      ((T.qEnvelope c I R.g).cap - s.k * (R.h₁.area + R.h₂.area))
       + s.k * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (T.qExtra c R β ⊔ G) _).trans (add_le_add ?_ ?_)
  · refine (defect_mono (T.qCleared α β c hm R)
      (T.qShorterPull c R hm ha hb)).trans ((defect_pull_le ..).trans ?_)
    rw [qShorter, defect_of_ge, T.cap_partials I _ hm R.order,s.B.card_selected v]
    refine (sup_le ?_ ?_).trans h
    · exact (T.partial_le_two _ _ _ _).trans (T.partial_mono I _ _ _ R.shorter)
    · exact T.partial_mono I _ _ _ (R.order.trans R.shorter)
  · have free := hb _ (T.ceil_partial I m (s.B.selected v) 1 R.cold)
    rw [defect, sup_right_idem, ← defect]
    refine (defect_mono le_rfl free).trans ((defect_pull_le ..).trans ?_)
    rw [defect_of_ge (T.partial_mono I _ _ _ R.free_le), T.cap_partial_one I _ hm,
      T.cap_partial_one I _ hm, s.B.card_selected v,mul_sub]

end Frame

def qRemainder (s : QInput K) (v : FinPlace K) (A U : ℝ) (D : Band) : ℝ :=
  s.k * (2*(U-A)*D.len - (s.flag v).psi D - 2 * s.δ v * D.width)
    + s.rel v * D.width

theorem qSum_remainder (s : QInput K) (v : FinPlace K) {I : Band}
    (F : Fold v.resPrime I) (A U : ℝ) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, qRemainder s v A U (tile v.resPrime D m) =
      qRemainder s v A U I := by
  simp only [qRemainder, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    F.sum_len, F.sum_width, QFlag.psi,F.sum_psi]

def QPriced (s : QInput K) (v : FinPlace K) (P : Prism v.resPrime K)
    (b : Budget v.resPrime) (A U : ℝ) (D : Band) (m : ℕ) : Prop :=
  ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b)
    {I : Sector} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {α β : ∀ i, Y i →+ T.X i} {G : BProbe L I Y},
    T.Covers α G (A+(s.flag v).w/2) →
    T.Covers β G (A-(s.flag v).w/2) →
    (T.qRequests α β I s D m U).defect G ≤ qRemainder s v A U (tile v.resPrime D m)

theorem qEventually_priced [IsGalois ℚ K] (s : QInput K) (v : FinPlace K) (P : Prism v.resPrime K) (hP : P.Transfer)
    {A : ℝ} (hA : (s.flag v).w/2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, QPriced s v P b A U D m := by
  obtain ⟨c⟩ := QClearing.exists_clearing s v P m
  obtain ⟨H, discount⟩ := c.discount hP
  obtain ⟨B, hB, contains⟩ := c.contains
  filter_upwards [Design.eventually v.resPrime D m (s.flag v).numbers hA c.nonneg c.shift H hB] with U h
  filter_upwards [h, ample_shifts v.resPrime m] with b hd hm
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  refine (T.qSavings c R hm ha hb (contains hm T I R.g)).trans ?_
  refine (add_le_add (sub_le_sub_right (discount hm T I R.high) _) le_rfl).trans_eq ?_
  have net := R.net
  rw [qRemainder, tile, Band.len_scale, Band.width_scale]
  unfold tile at net
  unfold QFlag.psi
  linear_combination (s.k : ℝ) * net

end OAI.NumberTheory.Beal.Jets

end
end
end
end
