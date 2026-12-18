import Conjectures.Goldbach.FfsumOdd.LayerBounds

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFCutGrowth in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFEdgeActual

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}


theorem scaled_rating (hh : Goal n d j) (hn : 1 ≤ n) (hq : 0 < Q) (ht : monicAt n F)
    (he : EdgeAt n Q F) (hf : ScalarBound f) (hg : ScalarBound g) (hs : EdgeBand f g)
    (h₁ : discard n Q (n/Q) 1 1 ≤ 1/Q) (h₂ : discard n Q (n/Q) 2 2 ≤ 1/Q) :
    |sampleValue (n/Q) n d j F (signed (scalar (normDeg d) f)) (signed (scalar (normDeg j) g))| ≤
      25/(Q:ℝ) := by
  obtain ⟨l,h⟩ := adj hh
  obtain ⟨r,hr⟩ := adj (reverse hh)
  have h₀ := (sample_error h ht (scale_lift _ _ _ f) (scale_lift _ _ _ g)
    (scale_bounded hf _ _) (scale_bounded hg _ _) (by norm_num) (by norm_num)
    (factor_capacity hq h.range.2.1) (factor_capacity hq h.range.2.2.2.1)).trans h₂
  have h₃ := weighted (scale_sheet hh he hf hg hs) n F
  rw [mul_left_comm _ (4:ℝ),mul_add (unitWeight n F),mul_add (unitWeight n F)] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (weight_rate hh hn hq F) ((block_total h ht hq).trans h₁))
      ((block_total hr ht hq).trans h₁)) (by norm_num : (0:ℝ) ≤ 4))
  exact (add_error h₄ h₀).trans_eq (by ring)

def EdgeActual (n Q : ℕ) (F : Poly) : Prop :=
  ∀ d j, Goal n d j → ∀ f g : ℝ → ℝ, ScalarBound f → ScalarBound g → EdgeBand f g →
    |sampleValue (n/Q) n d j F (signed (scalar (normDeg d) f)) (signed (scalar (normDeg j) g))| ≤
      rowError/2

theorem half_pos : 0 < rowError / 2 := by norm_num [rowError,epsilon]

theorem scaled_uniform (hs : EdgeEstimate 1) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → EdgeActual n Q F := by
  filter_upwards [edge_at hs,inv_limit half_pos 25,eventually_ge_atTop 1]
    with Q he hQ hq
  have hh : (0:ℝ) < 1/Q := by positivity
  filter_upwards [he,discard_small hq 1 1 hh,discard_small hq 2 2 hh,eventually_ge_atTop 1]
    with n hn h₁ h₂ hp F ht d j hd f g hf hg hs
  exact (scaled_rating hd hp hq ht (hn F ht) hf hg hs h₁ h₂).trans hQ

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeActual

section FFEdgeTransfer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

open Reciprocal
variable {f g : ℝ → ℝ}


theorem scalar_local (hf : ScalarBound f) (d : ℕ) :
    LocalSmall d (scalar (normDeg d) f) := by
  intro S hs
  rw [scalar,abs_mul,show |sign S| = 1 by simp [sign,abs_pow],one_mul]
  exact hf _ hs

theorem scalar_short (he : EdgeBand f g) (d j : ℕ) :
    Short d j (scalar (normDeg d) f) (scalar (normDeg j) g) := by
  intro S T hS hT hs ht
  have hp := he _ hS _ hT (right_ne_zero_of_mul hs) (right_ne_zero_of_mul ht)
  obtain ⟨hx,hy⟩ := max_le_iff.mp hp.2.1
  exact ⟨hx.trans (by norm_num),hy.trans (by norm_num)⟩

theorem combine_halves {s r : ℝ} (hs : |s| ≤ rowError/2)
    (hr : |r| ≤ rowError/2) : |s-r| ≤ rowError :=
  (abs_sub s r).trans ((add_le_add hs hr).trans_eq (by ring))

theorem edge_transfer (he : EdgeEstimate 1) (hm : ModelEstimate) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → ∀ o, Edge o Q n F := by
  filter_upwards [scaled_uniform he,hm 1,inv_limit half_pos 1,eventually_ge_atTop 1]
    with Q ha hb hc hd
  filter_upwards [ha,hb,eventually_ge_atTop 2] with n h₁ h₂ hn F hf o f g hp hq hs
  rw [signed_oriented]
  have hh := goal_of o n
  exact combine_halves (h₁ F hf _ _ hh f g hp hq hs)
    ((small_both hn hh h₂ hd (scalar_local hp _) (scalar_local hq _)
      (scalar_short hs _ _)).trans hc)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEdgeTransfer

section FFDirectTransfer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}


theorem Control.direct_cell (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (ho : OriginAt Q n K F) (hv : v ≤ d) (hu : u ≤ j)
    (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) (hs : DirectBand d j a b) :
    |layer Q n d j F (twist F a) (twist F b) v u| ≤ fee Q n K v u := by
  by_cases hn : v ≠ 0 ∨ u ≠ 0
  · exact p.nonempty_cell hh hf hv hu hn ha hb hs
  · push Not at hn
    rw [hn.1,hn.2,twist_sep,twist_sep]
    exact null_bound hh (by have := p.nPos; omega) hf ho (coeff_unit ha) (coeff_unit hb)

theorem Control.direct_major (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (ho : OriginAt Q n K F) (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1)
    (hs : DirectBand d j a b) :
    |unitWeight n F * sheet (n/Q) d j F (twist F a) (twist F b)| ≤ 49/(Q:ℝ)^K := by
  rw [layer_total]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (p.charges d j hh))
  refine sum_le_sum fun v hv => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  exact p.direct_cell hh hf ho (Nat.le_of_lt_succ (mem_range.mp hv))
    (Nat.le_of_lt_succ (mem_range.mp hu)) ha hb hs

theorem Control.direct_actual (p : Control Q n 1) (hh : Goal n d j) (hf : monicAt n F)
    (ho : OriginAt Q n 1 F) (ha : ∀ S, |a S| ≤ 1) (hb : ∀ S, |b S| ≤ 1)
    (hs : DirectBand d j a b) (ht : discard n Q (n/Q) 1 1 ≤ 1/Q) :
    |sampleValue (n/Q) n d j F (signed a) (signed b)| ≤ 50/(Q:ℝ) := by
  obtain ⟨l,h⟩ := adj hh
  have he := (sample_error h hf (twist_lift _ _ _ a) (twist_lift _ _ _ b)
    (twist_bounded ha _ _ _) (twist_bounded hb _ _ _) zero_le_one zero_le_one
    (factor_capacity p.q h.range.2.1) (factor_capacity p.q h.range.2.2.2.1)).trans ht
  exact (add_error (p.direct_major hh hf ho ha hb hs) he).trans_eq (by ring)

theorem direct_transfer (hrw : RowExtension) (he : OriginEstimate) (hm : ModelEstimate) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F → ∀ o, Direct o Q n F := by
  filter_upwards [control hrw 1,he 1,hm 1,inv_limit half_pos 50,inv_limit half_pos 1,
    eventually_ge_atTop 1] with Q hc hp hq hx hy hQ
  filter_upwards [hc,hp,hq,discard_small hQ 1 1 (by positivity : (0:ℝ) < 1/Q)]
    with n p ho hu ht F hf o a b _ _ ha hb hs
  rw [signed_oriented]
  have hh := goal_of o n
  exact combine_halves ((p.direct_actual hh hf (ho F hf) ha hb hs ht).trans hx)
    ((small_both p.nPos hh hu hQ (local_one _ ha) (local_one _ hb) (direct_short hs)).trans hy)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFDirectTransfer

section FFTinyFactors

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

theorem degree_map (hg : ByDegree G) (S : Finset Poly) (f : Poly ↪ Poly)
    (h : ∀ P : Poly, P.natDegree = (f P).natDegree) :
    G S = G (S.map f) := by
  let e := (Fintype.equivFin (↥S)).symm
  let x : Fin (Fintype.card (↥S)) ↪ Poly :=
    ⟨fun i => (e i).1,fun i j h => e.injective (Subtype.ext h)⟩
  have hx : univ.map x = S := by
    ext P
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (e i).2
    · intro hp
      obtain ⟨i,hi⟩ := e.surjective ⟨P,hp⟩
      exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have hv := hg _ x (x.trans f) (fun i => h (x i)) univ
  rwa [← Finset.map_map,hx] at hv

theorem degree_insert (hg : ByDegree G) (hp : P ∉ S) (he : E ∉ S)
    (hd : P.natDegree = E.natDegree) :
    G (insert P S) = G (insert E S) := by
  let f := (Equiv.swap P E).toEmbedding
  have hf (Z : Poly) : Z.natDegree = (f Z).natDegree := by
    change _ = (Equiv.swap P E Z).natDegree
    by_cases h₁ : Z=P
    · rw [h₁,Equiv.swap_apply_left,hd]
    by_cases h₂ : Z=E
    · rw [h₂,Equiv.swap_apply_right,hd]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hs : S.map f = S := by
    have ht (Z : Poly) (hz : Z ∈ S) : f Z = Z :=
      Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ hz)) (fun h => he (h ▸ hz))
    ext Z
    rw [Finset.mem_map]
    exact ⟨fun ⟨V,hv,h⟩ => ((ht V hv).symm.trans h) ▸ hv,
      fun hz => ⟨Z,hz,ht Z hz⟩⟩
  rw [degree_map hg _ f hf,Finset.map_insert,hs,show f P = E from Equiv.swap_apply_left P E]

def tiny (d : ℕ) (r : ℝ) (S : Finset Poly) := S.filter fun P => normDeg d P < r

def share (d : ℕ) (r : ℝ) (G : Test Poly) (v : ℕ) (X : Poly) : ℝ :=
  if h : ∃ P : Poly, P.natDegree=v ∧ P ∉ factors X then
    G (insert h.choose (factors X)) / ((tiny d r (factors X)).card+1:ℝ)
  else 0

theorem share_eq (d : ℕ) (r : ℝ) (hg : ByDegree G) (he : E ∉ factors X) :
    share d r G E.natDegree X =
      G (insert E (factors X)) / ((tiny d r (factors X)).card+1:ℝ) := by
  have h : ∃ P : Poly, P.natDegree=E.natDegree ∧ P ∉ factors X := ⟨E,rfl,he⟩
  rw [share,dite_eq_left h,degree_insert hg h.choose_spec.2 he h.choose_spec.1]

theorem share_bound (d : ℕ) (r : ℝ) (hg : ∀ S, |G S| ≤ 1) (v : ℕ) :
    Unit (share d r G v) := by
  intro X
  unfold share
  split
  · rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < (tiny d r (factors X)).card+1)]
    exact div_le_one_of_le₀ ((hg _).trans (by simp)) (by positivity)
  · norm_num

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFTinyFactors

section FFPluck

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


def primeCut (d : ℕ) (r : ℝ) (E : Poly) : ℝ :=
  if Irreducible E ∧ normDeg d E < r then 1 else 0

def pluck (F : Poly) (d : ℕ) (r : ℝ) (G : Test Poly) : Kernel :=
  fun E X => sep F (primeCut d r) (share d r G E.natDegree) E X

theorem cut_unit (d : ℕ) (r : ℝ) : Unit (primeCut d r) := by
  intro E
  unfold primeCut
  split <;> norm_num

theorem sep_le (hc : Unit c) (hw : Unit W) (E X F : Poly) : |sep F c W E X| ≤ 1 := by
  rw [sep,abs_mul]
  split
  · exact (mul_le_of_le_one_left (abs_nonneg _) (hc E)).trans (hw X)
  · norm_num

theorem pluck_bounded (hg : ∀ S, |G S| ≤ 1) (y d : ℕ) (F : Poly) (r : ℝ) :
    Bounded y d (pluck F d r G) 1 :=
  fun E _ X _ => sep_le (cut_unit d r) (share_bound d r hg _) E X F

theorem valid_divisor (hz : Z ∈ modelSet y d) (hc : IsCoprime F Z)
    (he : E.Monic) (hd : E ∣ Z) : E ∈ validSet y E.natDegree F := by
  obtain ⟨X,rfl⟩ := hd
  have hx := he.of_mul_monic_left (mem_modelSet.mp hz).1
  exact mem_filter.mpr ⟨(pair_info (mem_pairs.mpr ⟨he,hx,hz⟩)).2.1,
    (hc.of_isCoprime_of_dvd_right (dvd_mul_right E X)).symm⟩

theorem factor_prime (he : E.Monic) (hi : Irreducible E) : factors E = {E} := by
  rw [factors,normalizedFactors_irreducible hi,he.normalize_eq_self]
  simp

theorem pluck_share (hz : E*X ∈ modelSet y d) (hc : IsCoprime F (E*X))
    (hg : ByDegree G) (he : E.Monic) (hi : Irreducible E) (hr : normDeg d E < r) :
    pluck F d r G E X =
      G (factors (E*X)) / ((tiny d r (factors (E*X))).card:ℝ) := by
  have hv := valid_divisor hz hc he (dvd_mul_right E X)
  have hx := he.of_mul_monic_left (mem_modelSet.mp hz).1
  have ht := (pair_info (mem_pairs.mpr ⟨he,hx,hz⟩)).2.2.2
  have hl : E ∉ factors X := disjoint_left.mp ht (by rw [factor_prime he hi];simp)
  have heq : factors (E*X) = insert E (factors X) := by
    rw [factors_mul he hx,factor_prime he hi,singleton_union]
  have hh : tiny d r (factors (E*X)) = insert E (tiny d r (factors X)) := by
    rw [heq,tiny,tiny,filter_insert,ite_eq_left hr]
  rw [pluck,sep_valid hv,primeCut,ite_eq_left ⟨hi,hr⟩,one_mul,share_eq d r hg hl,
    hh,card_insert_of_notMem (show E ∉ tiny d r (factors X) from fun h => hl (mem_filter.mp h).1),Nat.cast_add,Nat.cast_one,heq]

theorem tiny_sum (d : ℕ) (r : ℝ) (G : Test Poly) (S : Finset Poly) :
    (∑ _ ∈ tiny d r S, G S / ((tiny d r S).card : ℝ)) =
      deleted (normDeg d) r G S := by
  rw [deleted,sum_const,nsmul_eq_mul]
  split
  next hl =>
    have hh : tiny d r S = ∅ := eq_empty_iff_forall_notMem.mpr fun E he =>
      (not_lt_of_ge (hl _ (mem_filter.mp he).1)) (mem_filter.mp he).2
    rw [hh,card_empty,Nat.cast_zero,zero_mul]
  next hl =>
    have hp : (tiny d r S).Nonempty := by
      unfold Large at hl
      push Not at hl
      obtain ⟨E,he,ht⟩ := hl
      exact ⟨E,mem_filter.mpr ⟨he,ht⟩⟩
    have h₁ : ((tiny d r S).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hp).ne'
    field_simp

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFPluck

section FFPluckLift

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


theorem pluck_lift (hg : ByDegree G) (y d : ℕ) (F : Poly) (r : ℝ) :
    Represents y d F (deleted (normDeg d) r G) (pluck F d r G) := by
  intro Z hz hc
  have hm := (mem_modelSet.mp hz).1
  have hs : tiny d r (factors Z) ⊆ (roughBox y d).filter (· ∣ Z) := by
    intro E he
    obtain ⟨hE,_,hd⟩ := (mem_factors hm.ne_zero).mp (mem_filter.mp he).1
    exact mem_filter.mpr ⟨divisor_box (mem_filter.mp hz).1 hE hd,hd⟩
  rw [lift,← tiny_sum]
  rw [← sum_subset hs (fun E he hn => by
    have he' := (mem_roughBox.mp (mem_filter.mp he).1).2.1
    have hd := (mem_filter.mp he).2
    have hp : ¬ (Irreducible E ∧ normDeg d E < r) :=
      fun h => hn (mem_filter.mpr ⟨(mem_factors hm.ne_zero).mpr ⟨he',h.1,hd⟩,h.2⟩)
    rw [pluck,sep_valid (valid_divisor hz hc he' hd),primeCut,ite_eq_right hp,zero_mul])]
  refine sum_congr rfl fun E he => ?_
  obtain ⟨he₀,hr⟩ := mem_filter.mp he
  obtain ⟨hE,hi,⟨X,rfl⟩⟩ := (mem_factors hm.ne_zero).mp he₀
  rw [mul_divByMonic_cancel_left X hE]
  exact pluck_share hz hc hg hE hi hr

theorem pluck_cell (Q n d j : ℕ) (F : Poly) (r : ℝ) (G b : Test Poly) (v u : ℕ) :
    layer Q n d j F (pluck F d r G) (twist F b) v u =
    layer Q n d j F (sep F (primeCut d r) (share d r G v)) (sep F (coeff b) μ) v u := by
  rw [layer,layer,twist_sep]
  refine congrArg (unitWeight n F * ·) ?_
  unfold cell
  refine sum_congr rfl fun E he => ?_
  have hs := (mem_monics.mp (mem_filter.mp he).1).2
  simp only [pluck,hs]

def EraseBand (j : ℕ) (r : ℝ) (b : Test Poly) : Prop :=
  ∀ S, b S ≠ 0 → 4*r+margin ≤ 1+mass (normDeg j) S ∧
    r+2*mass (normDeg j) S+margin ≤ 1

theorem hit_degree (h₀ : layer Q n d j F (pluck F d r G) (twist F b) v u ≠ 0) :
    ∃ E ∈ validSet (n/Q) v F, ∃ J ∈ validSet (n/Q) u F,
      n/Q < v ∧ (v/(d:ℝ)) < r ∧ b (factors J) ≠ 0 := by
  rw [pluck_cell] at h₀
  obtain ⟨E,he,J,hj,h₁,h₂⟩ := layer_hit h₀
  refine ⟨E,he,J,hj,?_⟩
  obtain ⟨hm,hd⟩ := (mem_valid.mp he).1
  unfold primeCut at h₁
  split at h₁
  next h =>
    exact ⟨valid_min he (by rw [← hd];exact prime_deg_pos hm h.1),
      by rw [← hd];exact h.2,coeff_ne h₂⟩
  · contradiction

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFPluckLift

section FFCutGrowth

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}

theorem moment_bound (hh : Dominates Γ) (hp : Γ (colors C) (colors C) ≤ Z₀)
    (ha : Growth C L a) (hb : Growth C M b) (hl : 0 ≤ L) (hm : 0 ≤ M) :
    |Γ a b| ≤ L*M*Z₀ := by
  have hs := hh (F := L • colors C) (G := M • colors C) ha hb
  rw [map_smul Γ,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hp (mul_nonneg hl hm))

theorem deleted_growth (ha : Growth C L a) (d : ℕ) (r : ℝ) :
    Growth C L (deleted (normDeg d) r a) := by
  intro S
  unfold deleted
  split
  · rw [abs_zero];exact (abs_nonneg _).trans (ha S)
  · exact ha S

def clip (Z₀ : ℝ) (a : Test Poly) : Test Poly := fun S =>
  if |a S| ≤ Z₀ then a S else 0

def shrink (Z₀ : ℝ) (a : Test Poly) : Test Poly := fun S => clip Z₀ a S / Z₀

theorem shrink_degree (ha : ByDegree a) (Z₀ : ℝ) : ByDegree (shrink Z₀ a) :=
  ha.comp (fun t => (if |t| ≤ Z₀ then t else 0) / Z₀)

theorem shrink_le (hz : 0 < Z₀) (a : Test Poly) (S : Finset Poly) :
    |shrink Z₀ a S| ≤ 1 := by
  rw [shrink,abs_div,abs_of_pos hz,div_le_iff₀ hz,one_mul,clip]
  split
  · assumption
  · simpa using hz.le

theorem shrink_band (hs : EraseBand j r b) (Z₀ : ℝ) : EraseBand j r (shrink Z₀ b) :=
  fun S h => hs S (by intro he;apply h;simp [shrink,clip,he])

theorem clip_growth (ha : Growth C L a) (Z₀ : ℝ) : Growth C L (clip Z₀ a) := by
  intro S
  unfold clip
  split
  · exact ha S
  · rw [abs_zero]; exact (abs_nonneg _).trans (ha S)

theorem clip_error (ha : Growth C L a) (hz : 0 < Z₀) :
    Growth (C^2) (L^2/Z₀) (a - clip Z₀ a) := by
  intro S
  rw [Pi.sub_apply,clip]
  split
  · rw [sub_self,abs_zero];unfold colors; positivity
  next ht =>
    rw [sub_zero,div_mul_eq_mul_div,le_div_iff₀ hz]
    calc
      _ ≤ |a S| * |a S| := mul_le_mul_of_nonneg_left (le_of_not_ge ht) (abs_nonneg _)
      _ ≤ L * colors C S * (L * colors C S) :=
        mul_self_le_mul_self (abs_nonneg _) (ha S)
      _ = _ := by rw [← sq,mul_pow,colors,colors,Nat.cast_pow,← pow_mul,← pow_mul,mul_comm S.card]

theorem clip_scale (hz : 0 < Z₀) (a : Test Poly) :
    clip Z₀ a = Z₀ • shrink Z₀ a := by
  ext S
  rw [Pi.smul_apply,smul_eq_mul,shrink,mul_div_cancel₀ _ hz.ne']

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFCutGrowth
