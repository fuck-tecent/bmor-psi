import Mathlib
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Costs
import Conjectures.Goldbach.AntoImagZnegThirtythreeAllplaneIrreducibleConjecture.Counting

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Scope.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Covers (f : Idl → ℝ) (σ r b B : ℝ) : Prop :=
  ∀ ⦃M⦄, 0 < M → ∀ ⦃s⦄, s ⊆ band B M → ∀ ⦃y t : ℝ⦄, 0 ≤ y → r*M ≤ t →
    ∀ (a : Weight R) (m : Idl → R → Prop), Control a m f ell s y t σ b

def Bound (f : Idl → ℝ) (σ r b : ℝ) := ∀ᶠ B in atTop, Covers f σ r b B

theorem switch_set (hs : s ⊆ band B M) {M' : ℝ} :
    s \ (s ∩ band B M') ⊆ band M' M := by
  intro p hp
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_band.mp (hs hp)
  exact mem_band.mpr ⟨h₁,lt_of_not_ge (fun h =>
    hn (mem_inter.mpr ⟨hp,mem_band.mpr ⟨h₁,h₂,h⟩⟩)),h₃⟩

theorem shrink_ratio (h : Dimension f k) {M' ρ : ℝ} (hb : 2 ≤ B) (hm : 2 ≤ M')
    (hs : s ⊆ band B M) (hr : (V f (band M' M))⁻¹ ≤ ρ) :
    V f (s ∩ band B M') ≤ V f s * ρ := by
  have hv := ((h.regular hb M).sub hs).V_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left hr hv.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (h.regular hm M).V_pos]
  have hp : 0 < V f (s ∩ band B M') := ((h.regular hb M).sub (inter_subset_left.trans hs)).V_pos
  have he : V f (s \ (s ∩ band B M')) * V f (s ∩ band B M') = V f s :=
    prod_sdiff inter_subset_left
  exact (mul_le_mul_of_nonneg_left ((h.regular hm M).V_le (switch_set hs)) hp.le).trans_eq
    ((mul_comm ..).trans he)

theorem base_upper (h : Dimension f k) (v : Valid f P)
    (hr : 0 ≤ r) (hb : 0 ≤ b) (n : ℕ) (hn : n ≤ 4000)
    (hx : ((n:ℝ)+39)*2 ≤ 615*r) (hP : 1 ≤ probLow P n * (1+b)) : Bound f 1 r b := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ)]
    with B h₁ h₂ M hm s hs y t hy ht a m
  have ht₀ := (mul_nonneg hr hm.le).trans ht
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ht₀ (by norm_num) hb
  have hs₂ := hs.trans (band_subset h₂ le_rfl)
  refine upper ((h.regular h₂ M).sub hs) (fun p hp => weights_nn B M _ (hs hp)) hy
    (u:=t/2) (by positivity) (by linarith) (hP.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans _ (cdf_sub (h.regular le_rfl M) (weights_nn 2 M) hs₂ (t/2))
  exact hT M (by linarith) n hn (t/2) (by linarith [mul_le_mul_of_nonneg_right hx hm.le])

theorem trivial_lower (h : Dimension f k) (_hr : 0 ≤ r) (hb : 1 ≤ b) :
    Bound f (-1) r b := by
  filter_upwards [eventually_ge_atTop (2:ℝ)] with B hB M hm s hs y t hy ht a m
  have hn := a.nonneg (fun x => bit (safe m s x)) (fun _ => bit_nonneg _)
  change 0 ≤ screened a m s at hn
  have hv := ((h.regular hB M).sub hs).V_pos
  have hc := cap_nonneg a m f ell s y t
  unfold Control
  linarith [le_mul_of_one_le_right (mul_nonneg hy hv.le) hb]

theorem via_step (h : Dimension f k) {b' : ℝ} (hσ : |σ| ≤ 1) (hr : 1 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ b')
    (h' : Bound f σ (r+1/50) b) (hchild : Bound f (-σ) (r-1) c)
    (hlt : ((r+1/50)/r)^k * (b+c) < b'+c) : Bound f σ r b' := by
  let α := r/(r+1/50)
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r+1/50 := by linarith
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1 := (div_le_one hr₁).mpr (by linarith)
  have he : 1/α = (r+1/50)/r := by unfold α;field_simp
  have ht := (h.ratio ha ha').mul_const (b+c)
  rw [he] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually_lt_const hlt)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),h',hchild,
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (2:ℝ))]
    with B h₀ hB hC hD hA M hm s hs y t hy hy' a m
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy ((mul_pos hr₀ hm).le.trans hy') hσ hu
  have hm' : 2 ≤ α*M := le_trans hA (mul_le_mul_of_nonneg_left (le_of_not_ge hM) ha.le)
  have hv := (h.regular hB M).sub hs
  have hh : (r+1/50)*(α*M) ≤ t := by unfold α;field_simp;exact hy'
  refine step hv hy inter_subset_left (hC (by positivity) inter_subset_right hy hh a m) ?_
    (shrink_ratio h hB hm' hs le_rfl) (add_nonneg hb hc) (hT M (by linarith)).le
  intro i hi e he _
  exact hD hm (he.trans hs) (mul_nonneg hy (hv i hi).1)
    (by linarith [(mem_band.mp (hs hi)).2.2]) _ _

end Sieve
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Geometric.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Decay (f : Idl → ℝ) (b B : ℝ) : Prop :=
  ∀ n : ℕ, Covers f 1 (12 + 2*n) (b*(1/3)^n) B

theorem geometric (h : Dimension f k) (hb : 2 ≤ B) (hm : 0 < M) (hs : s ⊆ band B M)
    (hw : (∑ p ∈ band B M, ell p * g p) ≤ 201/100 * M) (n : ℕ) :
    1 - cdf f ell s ((6+n)*M) ≤ (1 - cdf f ell s (6*M))*(1/3)^n := by
  have he := (h.regular hb M).sub hs
  have hr (n : ℕ) := tail_recur he (fun i hi => weights_nn _ _ _ (hs hi))
    M ((6+n)*M) (fun i hi => (mem_band.mp (hs hi)).2.2)
  have hs' : (∑ p ∈ s, ell p * f p) ≤ 201/100 * M := by
    apply le_trans _ hw
    refine le_trans (b:=∑ p ∈ s, ell p * g p) (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h.dominated hb M _ (hs hi)).2 (weights_nn _ _ _ (hs hi))) ?_
    exact sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
      mul_nonneg (weights_nn B M i hi) (reg hb M i hi).1
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : 0 ≤ 1-cdf f ell s ((6+n)*M) := sub_nonneg.mpr (cdf_le_one he _ _)
    have hu : 0 ≤ 1-cdf f ell s ((6+n)*M+M) := sub_nonneg.mpr (cdf_le_one he _ _)
    rw [Nat.cast_succ,← add_assoc,add_mul,one_mul,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/3))
    apply (mul_le_mul_iff_right₀ hm).mp
    have he' := (hr n).trans (mul_le_mul_of_nonneg_right hs' hl)
    have hw' := mul_le_mul_of_nonneg_right (show (201:ℝ)/100*3*M ≤ (6+n)*M+M by
      nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]) hu
    linarith

theorem decay (h : Dimension f k) (v : Valid f P) (hb : 0 ≤ b)
    (hp : 1 ≤ probLow P 3651 * (1+b)) : ∀ᶠ B in atTop, Decay f b B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),weighted_all]
    with B h₁ h₂ h₃ n M hm s hs y t hy ht a m
  have ht' : 2*((6+(n:ℝ))*M) ≤ t := by linarith
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy (le_trans (by positivity) ht) (by norm_num) (by positivity)
  have hsub := hs.trans (band_subset h₂ le_rfl)
  have hu : 1 ≤ cdf f ell s (6*M) * (1+b) := by
    apply hp.trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply le_trans _ (cdf_sub (h.regular le_rfl M) (weights_nn 2 M) hsub _)
    exact hT M (by linarith) 3651 (by norm_num) _ (by push_cast;linarith)
  have hw := h₃ M
  rw [max_eq_left hm.le] at hw
  have he := geometric h h₂ hm hs hw n
  have hv := (h.regular h₂ M).sub hs
  have hw' : ∀ p ∈ s, 0 ≤ ell p := fun _ hx => weights_nn B M _ (hs hx)
  have hc := cdf_mono hv ell (show 6*M ≤ (6+n)*M from
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hm.le)
  refine upper hv hw' hy (by positivity) ht' ?_
  have hi : 1 - cdf f ell s (6*M) ≤ cdf f ell s ((6+n)*M) * b := by
    linarith [mul_le_mul_of_nonneg_right hc hb]
  linarith [he.trans (mul_le_mul_of_nonneg_right hi (by positivity))]

theorem tail_lower (h : Dimension f k) (hB : 10 ≤ B) (hb : 0 ≤ b)
    (hd : Decay f b B) (hr : ∀ M > B, (V f (band (13/15*M) M))⁻¹ ≤ 27/20)
    (N : ℕ) (hN : M ≤ N) (hm : 0 < M) (hs : s ⊆ band B M)
    (n : ℕ) (hy : 0 ≤ y) (ht : (13+2*n)*M ≤ t) :
    Control a m f ell s y t (-1) (b*(1/3)^n) := by
  induction N generalizing M s n with
  | zero => simp only [Nat.cast_zero] at hN;linarith
  | succ N ih =>
    by_cases hM : M ≤ B
    · rw [band_empty hM,subset_empty] at hs
      rw [hs]
      exact empty a m f ell hy (le_trans (by positivity) ht) (by norm_num) (by positivity)
    have hb' : 2 ≤ B := by linarith
    have hv := (h.regular hb' M).sub hs
    have hn : 13/15*M ≤ (N:ℝ) := by push_cast at hN;linarith
    have hh : (13+2*((n+1:ℕ):ℝ))*(13/15*M) ≤ t := by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hs' : s ∩ band B (13/15*M) ⊆ band B (13/15*M) := inter_subset_right
    have hl := ih hn (by positivity) hs' (n+1) hh
    refine step (c:=b*(1/3)^n) hv hy inter_subset_left hl ?_
      (shrink_ratio h hb' (by linarith) hs (hr M (by linarith))) (by positivity) ?_
    · intro i hi e he _
      rw [neg_neg]
      exact hd n hm (he.trans hs) (mul_nonneg hy (hv i hi).1)
        (by linarith [(mem_band.mp (hs hi)).2.2]) _ _
    · rw [pow_succ]
      linarith [show 0 ≤ b*(1/3)^n by positivity]

theorem top_lower (h : Dimension f k) (v : Valid f P) (hb : 0 ≤ b)
    (hp : 1 ≤ probLow P 3651 * (1+b))
    (hk : ((1:ℝ)/(13/15))^k < 27/20) : Bound f (-1) 13 b := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h.ratio (a:=13/15)
    (by norm_num) (by norm_num)).eventually_lt_const hk)
  filter_upwards [decay h v hb hp,eventually_ge_atTop T,eventually_ge_atTop (10:ℝ)]
    with B hd h₁ h₂ M hm s hs y t hy ht a m
  simpa using tail_lower (a:=a) (m:=m) h h₂ hb hd
    (fun L hl => (hT L (by linarith)).le) ⌈M⌉₊ (Nat.le_ceil _) hm hs 0 hy (by simpa using ht)

end Sieve
end Irred33
end
end

section
-- Adapted for the field of discriminant -132 from andrewli06, ed5f9ad1f, Pricing.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred33

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


open SieveCertificate

def passage (i : ℕ) : ℝ := ((i:ℝ)+50)/50
def charge (n : ℕ) : ℝ := n/100000000
def costAt (i : ℕ) := (i+50)*615/100-39
def pays (P : ℕ → ℕ) (n j : ℕ) : Bool :=
  Nat.ble (10000000000000000*100000000 + 1000000000000*(100000000+n)) (P (j+1)*(100000000+n))

theorem pays_spec {n j : ℕ} (h : pays P n j = true) :
    1 ≤ probLow P j * (1+charge n) := by
  unfold pays at h
  rw [Nat.ble_eq] at h
  have he : (10000000000000000:ℝ)*100000000 + 1000000000000*(100000000+n) ≤
      (P (j+1):ℝ)*(100000000+n) := by exact_mod_cast h
  unfold probLow charge
  linarith

theorem price_good (h : Dimension f k) (v : Valid f P) {i n : ℕ} (hi : i ≤ 600)
    (hp : pays P n (costAt i) = true) : Bound f 1 (passage i) (charge n) := by
  apply base_upper h v (by unfold passage;positivity) (by unfold charge;positivity)
    (costAt i) (by unfold costAt;omega) _ (pays_spec hp)
  have he : (costAt i + 39) * 100 ≤ 615 * (i+50) := by unfold costAt;omega
  have hc : ((costAt i:ℝ)+39)*100 ≤ 615*((i:ℝ)+50) := by exact_mod_cast he
  unfold passage
  linarith

def sign (l : Bool) : ℝ := if l then -1 else 1

def Grid (f : Idl → ℝ) (l : Bool) (T : ℕ → ℕ) : Prop :=
  ∀ i ≤ 600, Bound f (sign l) (passage i) (charge (T i))

theorem start_grid (h : Dimension f k) : Grid f true (fun _ => 100000000) := by
  exact fun i _ => trivial_lower h (by unfold passage;positivity) (by norm_num [charge])

def advance (k i n m c : ℕ) :=
  Nat.ble 50 i && Nat.blt ((i+51)^k * (m+c)) ((i+50)^k * (n+c))

theorem jump {i n j q : ℕ} (hp : advance k i n j q = true) :
    ((passage i+1/50)/passage i)^k * (charge j + charge q) <
      charge n + charge q := by
  simp only [advance,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
  have he : ((i:ℝ)+51)^k * ((j:ℝ)+q) < ((i:ℝ)+50)^k * ((n:ℝ)+q) := by
    exact_mod_cast hp.2
  have hv : (passage i+1/50)/passage i = ((i:ℝ)+51)/((i:ℝ)+50) := by
    unfold passage
    field_simp
    ring
  rw [hv,div_pow,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  unfold charge
  linarith

variable {C T : ℕ → ℕ} {l : Bool}

theorem climb (h : Dimension f k) (hc : Grid f (!l) C)
    {i : ℕ} (hi : i < 600)
    (hp : advance k i (T i) (T (i+1)) (C (i-50)) = true)
    (hh : Bound f (sign l) (passage (i+1)) (charge (T (i+1)))) :
    Bound f (sign l) (passage i) (charge (T i)) := by
  have hj := jump hp
  simp only [advance,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hp
  have he := hc (i-50) (by omega)
  rw [show passage (i+1) = passage i + 1/50 by unfold passage;push_cast;ring] at hh
  rw [show passage (i-50) = passage i - 1 by unfold passage;rw [Nat.cast_sub hp.1];push_cast;ring,
      show sign (!l) = -sign l by cases l <;> norm_num [sign]] at he
  exact via_step h (by cases l <;> norm_num [sign]) (by unfold passage;linarith [Nat.cast_nonneg (α:=ℝ) i])
    (by unfold charge;positivity) (by unfold charge;positivity) (by unfold charge;positivity)
    hh he hj


def plain (P : ℕ → ℕ) (l : Bool) (i n : ℕ) :=
  if l then Nat.ble 100000000 n else pays P n (costAt i)

def inspect (k : ℕ) (P : ℕ → ℕ) (l : Bool) (C T : ℕ → ℕ) (i : ℕ) :=
  plain P l i (T i) || advance k i (T i) (T (i+1)) (C (i-50))

def passageCheck (k : ℕ) (P : ℕ → ℕ) (l : Bool) (C T : ℕ → ℕ) : Bool :=
  (if l then pays P (T 600) 3651 else pays P (T 600) (costAt 600)) &&
    everyBelow (inspect k P l C T) 600

theorem next_grid (h : Dimension f k) (v : Valid f P)
    (hk : ((1:ℝ)/(13/15))^k < 27/20) (hc : Grid f (!l) C)
    (hp : passageCheck k P l C T = true) : Grid f l T := by
  rw [passageCheck,Bool.and_eq_true] at hp
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    cases l with
    | false => exact price_good h v le_rfl hp.1
    | true =>
      rw [show passage 600 = 13 by norm_num [passage]]
      exact top_lower h v (by unfold charge;positivity) (pays_spec hp.1) hk
  | of_succ i hi ih =>
    have he := everyBelow_spec hp.2 i hi
    rw [inspect,Bool.or_eq_true] at he
    rcases he with he | he
    · cases l with
      | false => exact price_good h v hi.le he
      | true =>
        simp only [plain,ite_true,Nat.ble_eq] at he
        refine trivial_lower h (by unfold passage;positivity) ?_
        unfold charge
        have hu : (100000000:ℝ) ≤ T i := by exact_mod_cast he
        linarith
    · exact climb h hc hi he ih

theorem Grid.result {d u : ℝ} (hg : Grid f l T) (h : Dimension f k)
    (i : ℕ) (hi : i ≤ 600) (hr : passage i ≤ d) (hu : charge (T i) ≤ u) :
    Bound f (sign l) d u := by
  filter_upwards [hg i hi,eventually_ge_atTop (2:ℝ)] with B hB hb M hm s hs y t hy ht a m
  exact (hB hm hs hy ((mul_le_mul_of_nonneg_right hr hm.le).trans ht) a m).enlarge hy
    ((h.regular hb M).sub hs) hu

end Sieve
end Irred33
end
end
