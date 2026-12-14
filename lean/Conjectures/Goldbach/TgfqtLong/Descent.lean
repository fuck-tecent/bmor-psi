import Conjectures.Goldbach.TgfqtLong.SplitBound

/-!
# Descent for trace moments over arbitrary finite fields

Base change separates the embeddings of each residue field. The moment matrix
becomes a matrix of powers, allowing repeated nodes. Frobenius invariance descends
the product of affine forms. Norms and traces recover the original characters.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

open Submodule
variable {α : J → K} {b : K}

def powers {R : Type} [CommRing R] (α : J → R) (n : ℕ) (j : J) (i : Fin n) := α j ^ i.val

theorem powers_full (α : J → K) (n : ℕ) (T : Finset J) :
    flat K (powers α n) T = ⊤ ↔ n ≤ (T.image α).card := by
  let U := T.image α
  let η : U → K := Subtype.val
  have he : flat K (powers α n) T = span K (Set.range (powers η n)) := by
    rw [flat]; congr 1
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨α i,mem_image_of_mem _ hi⟩,rfl⟩
    rintro ⟨⟨y,hy⟩,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨i,hi,rfl⟩
  rw [he]
  constructor
  · intro h
    simpa [U] using covers_dim (v:=powers η n) h
  intro hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [U] using hc : Fintype.card (Fin n) ≤ Fintype.card U)
  have ht : covers (vandermonde (η ∘ f)).row := by
    rw [inj_cols,mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,
      det_vandermonde_ne_zero_iff]
    exact Subtype.val_injective.comp f.injective
  change span K (Set.range (vandermonde (η ∘ f)).row) = ⊤ at ht
  apply top_unique
  rw [← ht];apply span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨f i,?_⟩
  funext j
  exact (vandermonde_apply (η ∘ f) i j).symm

theorem powers_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    (α : J → R) (n : ℕ) : rows σ (powers α n) = powers (σ ∘ α) n := by
  funext j i;simp [powers,rows]

theorem powers_rep (ι : K →+* Resid p) (α : J → K) (n : ℕ) :
    representable ι (powers α n) := by
  choose w hw using fun x => red_onto p (ι x)
  refine ⟨powers (w ∘ α) n,?_,fun T ht => ?_⟩
  · rw [powers_map,powers_map];congr 1;exact funext fun i => hw (α i)
  rw [powers_map,powers_full] at ht
  rw [powers_full]
  apply ht.trans
  rw [← Function.comp_assoc,← Finset.image_image]
  exact card_image_le

def lower (K : Type) [Field K] (n : ℕ) : (Fin (n+1) → K) →ₗ[K] (Fin (n+1) → K) :=
  LinearMap.pi (fun i => Fin.lastCases 0 (fun j => LinearMap.proj (R:=K) j.succ) i)

theorem lower_single (j : Fin n) : lower K n (Pi.single j.succ 1) = Pi.single j.castSucc 1 := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [lower,Pi.single_apply,Fin.ext_iff];omega
  | cast i => simp [lower,Pi.single_apply]

theorem lower_row (α : J → K) (j : J) :
    lower K n (powers α (n+1) j) = α j • powers α (n+1) j -
      (α j ^ (n+1)) • Pi.single (Fin.last n) 1 := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [lower,powers,pow_succ']
  | cast i => simp [lower,powers,pow_succ']

theorem end_flat (hl : Pi.single (Fin.last n) 1 ∈ flat K (powers α (n+1)) T) :
    flat K (powers α (n+1)) T = ⊤ := by
  let M := flat K (powers α (n+1)) T
  have he : M ≤ M.comap (lower K n) := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,lower_row]
    exact M.sub_mem (M.smul_mem _ (subset_span (Set.mem_image_of_mem _ hj))) (M.smul_mem _ hl)
  apply top_unique
  rw [← (Pi.basisFun K (Fin (n+1))).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply,SetLike.mem_coe]
  induction i using Fin.reverseInduction with
  | last => exact hl
  | cast i ih => rw [← lower_single];exact he ih

theorem last_angle (hb : b ≠ 0) (α : J → K) (d : ℕ) :
    transverse (powers α d) (Fourier.rhs d b) := by
  intro T h
  cases d with
  | zero => exact flat_full.mpr (fun x _ => Subsingleton.elim _ _)
  | succ n =>
    apply end_flat
    have he : Fourier.rhs (n+1) b = (-b) • Pi.single (Fin.last n) 1 := by
      funext i
      simp [Fourier.rhs,Fourier.target,Pi.single_apply,Fin.ext_iff,eq_comm];split <;> simp
    rw [he] at h
    exact ((flat K (powers α (n+1)) T).smul_mem_iff (neg_ne_zero.mpr hb)).mp h

theorem last_map (b : K) (d : ℕ) :
    σ ∘ Fourier.rhs d b = Fourier.rhs d (σ b) := by
  funext i
  simp [Fourier.rhs,Fourier.target,apply_ite σ]

variable [Fintype J]

theorem powers_hit {c : J → K} {a : Fin d → K}
    (ha : transverse (powers α d) a) (hc : c ᵥ* Matrix.of (powers α d) = a) :
    covers (powers α d) := by
  have hh := ha univ (by rw [← hc];exact vec_member _ (by simp))
  simpa only [flat,covers,coe_univ,Set.image_univ] using hh

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

open Sign

theorem flight_norm (ho : Odd p) (hd : 0 < d) (hn : 0 < n) (e : Gale v w)
    (b : J → FF p d 1) (hc : c ᵥ* Matrix.of v = -a) :
    (((p^(d*n):ℕ):ℝ)) ^ Fintype.card I * ‖flight w c (b ᵥ* Matrix.of w) n‖ =
      ‖flight v b a n‖ * rootScale (p^(d*n)) (Fintype.card J) := by
  have h := congrArg norm (flight_dual ho hd hn e b hc)
  have hg : ‖gauss p d n‖ = Real.sqrt (p^(d*n):ℕ) := by
    rw [← card_fqSubfield p d n hd hn]
    exact Fourier.gauss_product (odd_ff ho d n) (psi_prim ..)
  simp only [norm_mul,norm_pow,hg,AddChar.norm_apply,one_pow,mul_one,Complex.norm_natCast] at h
  rw [Nat.cast_pow,pow_mul];exact h.symm

theorem flip_scale {x : ℝ} {q i j l : ℕ} (h : i+l=j) :
    (x * rootScale q i) * rootScale q j = (q:ℝ)^i * (x * rootScale q l) := by
  rw [← root_square,← h,rootScale,rootScale,rootScale,pow_add];ring

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

omit [Fintype I] in
theorem transport_eval {R S K L : Type} [Field R] [Field S] [Field K] [Field L]
    (τ : R →+* S) (μ : R →+* K) (ν : S →+* L) (e : K →+* L)
    (he : ∀ t, ν (τ t) = e (μ t)) (x : I → K) (f : MvPolynomial I R) :
    eval₂Hom ν (e ∘ x) (MvPolynomial.map τ f) = e (eval₂Hom μ x f) := by
  rw [map_eval₂Hom]
  change eval₂ ν (e ∘ x) (MvPolynomial.map τ f) = eval₂ _ _ _
  rw [eval₂_map]
  exact eval₂Hom_congr (RingHom.ext he) rfl rfl

open Sign

theorem multiples {s : ℕ → ℂ} (ht : Traces s m) {r : ℕ} (hr : 0 < r)
    {C x : ℝ} (hx : 0 < x) (h : ∀ n, 0 < n → ‖s (r*n)‖ ≤ C * x^(r*n)) :
    ‖s 1‖ ≤ m * x := by
  obtain ⟨k,hk,z,hz⟩ := ht
  have hb : ∀ i, ‖z i‖ ≤ x := by
    apply Euler.descend (z:=z) (C:=C) hr hx
    intro n hn
    rw [← hz _ (Nat.mul_pos hr hn)]
    exact h n hn
  rw [hz 1 (by decide),Euler.tracePow]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => x) (fun i _ => by rw [pow_one];exact hb i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hx.le

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

open Sign

theorem flip_bound [Nonempty U] (ho : Odd p) (hd : 0 < d) (hn : 0 < n)
    (hv : representable (subFF p d 1) v) (e : Gale v w)
    (hc : transverse v (c ᵥ* Matrix.of v)) (g : U → FF p d 1) :
    ‖flight w c g n‖ ≤ ((Fintype.card J).choose (Fintype.card U):ℝ) *
      rootScale (p^(d*n)) (Fintype.card U) := by
  obtain ⟨b,rfl⟩ := row_preimage e.tgt g
  have hu : 0 < Fintype.card U := Fintype.card_pos
  have hdim := e.dim
  have hj : Fintype.card I < Fintype.card J := by omega
  have ht := sharp ho hd hn hj (v:=v) (a:=-(c ᵥ* Matrix.of v))
    ⟨e.src,hv,transverse_neg.mpr hc⟩ b
  rw [show Fintype.card J - Fintype.card I = Fintype.card U by omega] at ht
  have hp := (Fact.out : p.Prime).pos
  apply le_of_mul_le_mul_left _
    (by positivity : (0:ℝ) < ((p^(d*n):ℕ):ℝ)^Fintype.card I)
  rw [flight_norm ho hd hn e b (neg_neg _).symm,← flip_scale hdim]
  exact mul_le_mul_of_nonneg_right ht (by unfold rootScale;positivity)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

theorem gale_back (h : Gale (rows σ v) (rows σ w)) : Gale v w := by
  refine ⟨h.dim,(carry_span σ).mp h.src,(carry_span σ).mp h.tgt,?_⟩
  have he : (Matrix.of v).transpose.map σ * (Matrix.of w).map σ = 0 := h.kill
  rw [← Matrix.map_mul] at he
  ext i j;apply σ.injective
  simpa only [Matrix.map_apply,Matrix.zero_apply,map_zero] using congrFun (congrFun he i) j

theorem back_phase {c : J → K}
    (h : transverse (rows σ v) ((σ ∘ c) ᵥ* Matrix.of (rows σ v))) :
    transverse v (c ᵥ* Matrix.of v) := by
  rw [← carry_transverse σ,vm_map]
  exact h

theorem include_pair {v : J → I → Pool p} {w : J → U → Pool p} {c : J → Pool p}
    (hd : 0 < d) :
    ∃ l : ℕ, 0 < l ∧ ∃ (y : J → I → FF p (d*l) 1) (z : J → U → FF p (d*l) 1)
      (b : J → FF p (d*l) 1),
      rows (jet p (d*l) 1) y = v ∧ rows (jet p (d*l) 1) z = w ∧ jet p (d*l) 1 ∘ b = c := by
  obtain ⟨l,hl,u,b,hu,hb⟩ := pool_pair hd (fun j => Sum.elim (v j) (w j)) c
  exact ⟨l,hl,fun j i => u j (.inl i),fun j i => u j (.inr i),b,
    funext (fun j => funext fun i => congrFun (congrFun hu j) (.inl i)),
    funext (fun j => funext fun i => congrFun (congrFun hu j) (.inr i)),hb⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

theorem joint_stair {l : ℕ} (hd : 0 < d) (hl : 0 < l) (hn : 0 < n)
    (f : MvPolynomial I (FF p d 1)) (g : I → FF p d 1) :
    joint (MvPolynomial.map (stair p hd hl) f) (stair p hd hl ∘ g) n =
      joint f g (l*n) := by
  obtain ⟨e,he,hψ⟩ := match_ff p hd (Nat.mul_pos hd hl) (Nat.mul_pos hl hn) hn
    (Nat.mul_assoc ..).symm
  have hf (x : FF p d 1) : fqSubfieldIncl p (d*l) n (stair p hd hl x) =
      e (fqSubfieldIncl p d (l*n) x) :=
    (jet p (d*l) n).injective (by rw [he];rfl)
  rw [joint,joint]
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => e.toEquiv))
  intro x
  have hx : (∑ i, fqSubfieldIncl p (d*l) n (stair p hd hl (g i)) * e (x i)) =
      e (∑ i, fqSubfieldIncl p d (l*n) (g i) * x i) := by simp only [map_sum,map_mul,hf]
  have h1 := transport_eval (stair p hd hl) (fqSubfieldIncl p d (l*n))
    (fqSubfieldIncl p (d*l) n) e.toRingHom hf x f
  change _ = (chi (eval₂Hom (fqSubfieldIncl p (d*l) n) (e ∘ x)
    (MvPolynomial.map (stair p hd hl) f)):ℂ) * psi p (d*l) n
      (∑ i, fqSubfieldIncl p (d*l) n (stair p hd hl (g i)) * e (x i))
  rw [hx,hψ]
  change eval₂Hom _ (e ∘ x) _ = e _ at h1
  rw [h1,chi_equiv]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]

variable {v : J → I → Pool p} {w : J → U → Pool p} {c : J → Pool p}
open Sign

theorem joint_bound [Nonempty U] (ho : Odd p) (hd : 0 < d)
    (hv : representable (padicResidueLift p) v) (e : Gale v w)
    (hc : transverse v (c ᵥ* Matrix.of v))
    {f : MvPolynomial U (FF p d 1)} (hf : MvPolynomial.map (jet p d 1) f = fabric w c)
    (g : U → FF p d 1) :
    ‖joint f g 1‖ ≤ ((Fintype.card J).choose (Fintype.card U):ℝ) *
      rootScale (p^d) (Fintype.card U) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ht := dual_series (jet p d 1) rfl hd ho hv e hc (b:=c) rfl hf g
  obtain ⟨l,hl,y,z,b,rfl,rfl,rfl⟩ := include_pair (v:=v) (w:=w) (c:=c) hd
  let σ := jet p (d*l) 1
  have he : MvPolynomial.map (stair p hd hl) f = fabric z b := by
    apply MvPolynomial.map_injective σ σ.injective
    rw [MvPolynomial.map_map,fabric_map]
    exact hf
  have ha (n : ℕ) (hn : 0 < n) :
      ‖(-1:ℂ)^Fintype.card U * joint f g (l*n)‖ ≤
      ((Fintype.card J).choose (Fintype.card U):ℝ) * rootScale (p^d) (Fintype.card U)^(l*n) := by
    rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      ← joint_stair hd hl hn,he,← flight_joint,← rootScale_pow,← pow_mul,← mul_assoc]
    exact flip_bound ho (Nat.mul_pos hd hl) hn
      ((rep_change σ (ξ:=padicResidueLift p)).mp hv) (gale_back σ e) (back_phase σ hc) _
  simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] using
    multiples ht hl (by unfold rootScale;positivity) ha

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

abbrev StarSet (L : Type) [Field L] [Algebra K L] := Σ i, ((C i).E →ₐ[K] L)

def nodes (j : StarSet C L) := j.2 (C j.1).α
def offsets (y : Fiber C) (j : StarSet C L) := j.2 (y j.1)
def beams (j : StarSet C L) (u : U) := j.2 (Y u j.1)

theorem stars_card : Fintype.card (StarSet C L) = Fourier.dim C := by
  rw [Fintype.card_sigma,Fourier.dim]
  exact sum_congr rfl fun i _ => AlgHom.card K (C i).E L

theorem offsets_moment (y : Fiber C) (n : ℕ) :
    (offsets C y) ᵥ* Matrix.of (powers (nodes C (L:=L)) n) =
      algebraMap K L ∘ momentMap C n y := by
  funext t
  change (∑ j : StarSet C L, j.2 (y j.1) * j.2 (C j.1).α ^ t.val) =
    algebraMap K L (moment C y t.val)
  rw [Fintype.sum_sigma,moment,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [trace_eq_sum_embeddings]
  exact sum_congr rfl (fun τ _ => by simp [mul_comm])

theorem offsets_prod (y : Fiber C) :
    (∏ j : StarSet C L, offsets C y j) = algebraMap K L (∏ i, Algebra.norm K (y i)) := by
  rw [Fintype.prod_sigma,map_prod]
  exact prod_congr rfl (fun i _ => (Algebra.norm_eq_prod_embeddings K L (y i)).symm)

abbrev LocalSet := Σ i, (C i).E

def localRow (j : LocalSet C) (u : U) := Algebra.trace K (C j.1).E (Y u j.1 * j.2)

theorem local_cover (hY : LinearIndependent K Y) : covers (localRow C Y) := by
  apply covers_iff.mpr
  intro x hx
  have he : ∑ u, x u • Y u = 0 := by
    funext i
    apply (traceForm_nondegenerate K (C i).E).1
    intro z
    rw [Algebra.traceForm_apply]
    have hh : localRow C Y ⟨i,z⟩ ⬝ᵥ x = 0 := hx _
    rw [dotProduct_comm] at hh
    simp only [Finset.sum_apply,Pi.smul_apply,sum_mul,smul_mul_assoc,map_sum,map_smul,
      smul_eq_mul]
    exact hh
  exact funext (Fintype.linearIndependent_iff.mp hY x he)

omit [Fintype ι] [Fintype U] in
theorem beams_trace (i : ι) (z : (C i).E) :
    algebraMap K L ∘ localRow C Y ⟨i,z⟩ =
      ∑ τ : (C i).E →ₐ[K] L, τ z • beams C Y ⟨i,τ⟩ := by
  funext u
  rw [Function.comp_apply,localRow,trace_eq_sum_embeddings]
  simp [beams,mul_comm]

theorem beams_cover (hY : LinearIndependent K Y) : covers (beams C Y (L:=L)) := by
  apply top_unique
  rw [← (carry_span (algebraMap K L)).mpr (local_cover C Y hY)]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,z⟩,rfl⟩
  change algebraMap K L ∘ localRow C Y ⟨i,z⟩ ∈
    Submodule.span L (Set.range (beams C Y))
  rw [beams_trace]
  exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i,τ⟩,rfl⟩)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

variable {b : K} {y : Fiber C}

theorem offsets_phase (hb : b ≠ 0) (h : matchMoments C n b y) :
    transverse (powers (nodes C (L:=L)) n)
      (offsets C y ᵥ* Matrix.of (powers (nodes C) n)) := by
  rw [offsets_moment,(match_iff ..).mp h,last_map]
  exact last_angle ((map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hb) _ _

theorem beams_gale (hb : b ≠ 0) (h : matchMoments C n b y)
    (hr : n + Fintype.card U = Fourier.dim C)
    (hY : LinearIndependent K Y) (hz : ∀ u, momentMap C n (Y u) = 0) :
    Gale (powers (nodes C (L:=L)) n) (beams C Y) := by
  refine ⟨by rw [Fintype.card_fin,stars_card,hr], powers_hit (offsets_phase C hb h) rfl,
    beams_cover C Y hY,?_⟩
  ext i u
  have he := offsets_moment (L:=L) C (Y u) n
  rw [hz] at he
  have hh := congrFun he i
  simp only [Function.comp_apply,Pi.zero_apply,map_zero] at hh
  rw [Matrix.mul_apply,Matrix.zero_apply]
  refine Eq.trans ?_ hh
  rw [Matrix.vecMul_apply,dotProduct_comm]
  rfl

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

def canvas (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (y : Fiber C) :=
  fabric (beams C Y (L:=L)) (offsets C y)

def spin (φ : L →ₐ[K] L) (j : StarSet C L) : StarSet C L := ⟨j.1, φ.comp j.2⟩

omit [Fintype ι] [Fintype K] [IsAlgClosed L] in
theorem spin_inj (φ : L →ₐ[K] L) : Function.Injective (spin C φ) := by
  rintro ⟨i,g⟩ ⟨j,h⟩ he
  have h' : i = j := congrArg Sigma.fst he
  subst j
  have hh : φ.comp g = φ.comp h := (Sigma.mk.inj he).2.eq
  have e : g = h := by ext z;exact φ.injective (DFunLike.congr_fun hh z)
  rw [e]

omit [Fintype K] in
theorem spin_canvas (φ : L →ₐ[K] L) (y : Fiber C) :
    MvPolynomial.map φ.toRingHom (canvas C Y L y) = canvas C Y L y := by
  rw [canvas,fabric_map,fabric,fabric]
  let e := Equiv.ofBijective (spin C φ) (Finite.injective_iff_bijective.mp (spin_inj C φ))
  exact Fintype.prod_equiv e _ _ (fun j => rfl)

omit [Fintype U] in
theorem pool_coeff (hd : 0 < d)
    (F : MvPolynomial U (Pool p)) (h : MvPolynomial.map (iterateFrobenius (Pool p) p d) F = F) :
    ∃ f : MvPolynomial U (FF p d 1), MvPolynomial.map (jet p d 1) f = F := by
  apply (MvPolynomial.mem_range_map_iff_coeffs_subset).mpr
  intro x hx
  obtain ⟨i,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
  have he := congrArg (fun P : MvPolynomial U (Pool p) => P.coeff i) h
  simp only [coeff_map] at he
  exact ⟨⟨_,(fixed_field hd (by decide)).mpr (by rw [mul_one];exact he)⟩,rfl⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

variable [Algebra K (Pool p)] (e : K ≃+* FF p d 1)
  (he : ∀ x : K, algebraMap K (Pool p) x = jet p d 1 (e x))
  {y : Fiber C} {f : MvPolynomial U (FF p d 1)}

include he in
omit [Fintype K] in
theorem canvas_over (hd : 0 < d) (y : Fiber C) :
    ∃ f : MvPolynomial U (FF p d 1), MvPolynomial.map (jet p d 1) f = canvas C Y (Pool p) y := by
  let φ : Pool p →ₐ[K] Pool p := {
    iterateFrobenius (Pool p) p d with
    commutes' := fun x => by
      change (algebraMap K (Pool p) x)^(p^d) = _
      rw [he]
      have hx := (fixed_field (p:=p) hd (by decide : 0 < 1)).mp (e x).property
      rw [mul_one] at hx;exact hx }
  exact pool_coeff hd _ (spin_canvas C Y φ y)

def blend (x : U → K) := ∑ u, x u • Y u

omit [Fintype ι] [Fintype K] [IsAlgClosed L] in
theorem blend_at (x : U → K) (y : Fiber C) (j : StarSet C L) :
    offsets C (blend C Y x + y) j =
      offsets C y j + beams C Y j ⬝ᵥ (algebraMap K L ∘ x) := by
  simp [offsets,blend,beams,dotProduct,Algebra.smul_def,mul_comm,add_comm]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

variable [Algebra K (Pool p)] (e : K ≃+* FF p d 1)
  (he : ∀ x : K, algebraMap K (Pool p) x = jet p d 1 (e x))
  {y : Fiber C} {f : MvPolynomial U (FF p d 1)}

include he in
theorem norm_eval (hf : MvPolynomial.map (jet p d 1) f = canvas C Y (Pool p) y)
    (x : U → K) :
    eval₂Hom (fqSubfieldIncl p d 1) (e ∘ x) f =
      e (∏ i, Algebra.norm K ((blend C Y x + y) i)) := by
  apply (jet p d 1).injective
  rw [← he,← offsets_prod,map_eval₂Hom]
  have hx : (fun i => jet p d 1 ((e ∘ x) i)) = algebraMap K (Pool p) ∘ x :=
    funext fun i => (he (x i)).symm
  rw [hx]
  have ht := fabric_eval (RingHom.id (Pool p)) (v:=beams C Y (L:=Pool p))
    (offsets C y) (algebraMap K (Pool p) ∘ x)
  change eval₂ (RingHom.id (Pool p)) _ (canvas C Y _ y) = _ at ht
  rw [← hf,eval₂_map] at ht
  refine Eq.trans ht ?_
  exact prod_congr rfl fun j _ => (blend_at C Y x y j).symm

theorem product_sig [DecidableEq K] (ho : Odd (Fintype.card K)) (y : Fiber C) :
    (chi (∏ i, Algebra.norm K (y i)):ℂ) = mulSig C y := by
  rw [mulSig,chi,map_prod,Int.cast_prod,Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => by rw [FqtPellet.norm_character ho];rfl

include he in
theorem canvas_sig (ho : Odd (Fintype.card K))
    (hf : MvPolynomial.map (jet p d 1) f = canvas C Y (Pool p) y) (x : U → K) :
    (chi (eval₂Hom (fqSubfieldIncl p d 1) (e ∘ x) f):ℂ) =
      mulSig C (blend C Y x + y) := by
  rw [norm_eval C Y e he hf,chi_equiv]
  exact product_sig C ho _

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

variable [Algebra K (Pool p)] (e : K ≃+* FF p d 1)
  (he : ∀ x : K, algebraMap K (Pool p) x = jet p d 1 (e x))
  {y : Fiber C} {f : MvPolynomial U (FF p d 1)}

theorem shift_injective {φ : AddChar K ℂ} (hp : φ.IsPrimitive) :
    Function.Injective φ.mulShift := by
  intro x y h
  by_contra he
  apply hp (sub_ne_zero.mpr he)
  ext t
  have ht : φ (x*t) = φ (y*t) := DFunLike.congr_fun h t
  have hz : φ (y*t) ≠ 0 := norm_pos_iff.mp (by simp)
  rw [AddChar.mulShift_apply,sub_mul,AddChar.map_sub_eq_div,ht,div_self hz]
  rfl

omit [Fintype K] [Algebra K (Pool p)] in
theorem char_act (ψ : AddChar K ℂ) :
    ∃ t : FF p d 1, ∀ x, ψ x = psi p d 1 (t * e x) := by
  have hs : Function.Bijective (psi p d 1).mulShift :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨shift_injective (psi_prim ..),AddChar.card_eq.symm⟩
  obtain ⟨t,ht⟩ := hs.surjective (ψ.compAddMonoidHom e.symm.toRingHom.toAddMonoidHom)
  refine ⟨t,fun x => ?_⟩
  change _ = (psi p d 1).mulShift t (e x)
  rw [ht,AddChar.compAddMonoidHom_apply]
  exact congrArg ψ (e.symm_apply_apply x).symm

omit [Fintype K] in
theorem linear_blend (x : U → K) (y : Fiber C) :
    Fourier.linear C (blend C Y x + y) =
      (∑ u, x u * Fourier.linear C (Y u)) + Fourier.linear C y := by
  simp only [Fourier.linear,blend,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    mul_add,map_add,sum_add_distrib,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  rw [sum_comm]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

omit [Fintype K] in
theorem choose_basis {y : Fiber C} {b : K}
    (hb : b ≠ 0) (h : matchMoments C n b y) (hr : n + Fintype.card U = Fourier.dim C) :
    ∃ (Y : U → Fiber C) (τ : (U → K) ≃ Solutions C n b), LinearIndependent K Y ∧
      (∀ u, momentMap C n (Y u) = 0) ∧ ∀ x, (τ x).val = blend C Y x + y := by
  let V := LinearMap.ker (momentMap C n)
  have he : Module.finrank K (U → K) = Module.finrank K V := by
    rw [Module.finrank_pi]; exact Nat.add_left_cancel (hr.trans (fiber_rank hb h).symm)
  let e := LinearEquiv.ofFinrankEq _ _ he
  let φ : (U → K) →ₗ[K] Fiber C := V.subtype.comp e.toLinearMap
  let b' := Pi.basisFun K U
  have hi : Function.Injective φ := Subtype.val_injective.comp e.injective
  refine ⟨φ ∘ b',e.toEquiv.trans (translate h),
    b'.linearIndependent.map' φ (LinearMap.ker_eq_bot.mpr hi), fun u => (e (b' u)).property,
    fun x => ?_⟩
  have hh : (∑ i, x i • b' i) = x := by simpa [b'] using b'.sum_repr x
  have hh' := congrArg φ hh
  rw [map_sum] at hh'
  simp only [map_smul] at hh'
  exact congrArg (· + y) hh'.symm

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

variable [Algebra K (Pool p)] (e : K ≃+* FF p d 1)
  (he : ∀ x : K, algebraMap K (Pool p) x = jet p d 1 (e x))
  {y : Fiber C} {f : MvPolynomial U (FF p d 1)}

omit [Fintype K] [Algebra K (Pool p)] in
theorem make_phase (ψ : AddChar K ℂ) (y : Fiber C) :
    ∃ g : U → FF p d 1, ∀ x, ψ (Fourier.linear C (blend C Y x + y)) =
      psi p d 1 (∑ i, fqSubfieldIncl p d 1 (g i) * e (x i)) * ψ (Fourier.linear C y) := by
  obtain ⟨t,ht⟩ := char_act e ψ
  refine ⟨fun i => t * e (Fourier.linear C (Y i)),fun x => ?_⟩
  rw [linear_blend,AddChar.map_add_eq_mul,ht,map_sum,mul_sum]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]
  change t * (e (x i) * e (Fourier.linear C (Y i))) =
    t * e (Fourier.linear C (Y i)) * e (x i)
  ring

include he in
theorem dual_as_joint (ψ : AddChar K ℂ) (ho : Odd (Fintype.card K))
    (hf : MvPolynomial.map (jet p d 1) f = canvas C Y (Pool p) y) {b : K}
    (τ : (U → K) ≃ Solutions C n b) (ht : ∀ x, (τ x).val = blend C Y x + y) :
    ∃ g : U → FF p d 1, ‖Fourier.dual C ψ n b‖ = ‖joint f g 1‖ := by
  obtain ⟨g,hg⟩ := make_phase C Y e ψ y
  have hx : Fourier.dual C ψ n b = joint f g 1 * ψ (Fourier.linear C y) := by
    rw [as_fiber,← Equiv.sum_comp τ,joint,sum_mul]
    apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => e.toEquiv))
    intro x
    change mulSig C (τ x).val * ψ (Fourier.linear C (τ x).val) =
      (chi (eval₂Hom (fqSubfieldIncl p d 1) (e ∘ x) f):ℂ) *
      psi p d 1 (∑ i, fqSubfieldIncl p d 1 (g i) * e (x i)) * _
    rw [ht,canvas_sig C Y e he ho hf,hg,mul_assoc]
  exact ⟨g,by rw [hx,norm_mul,AddChar.norm_apply,mul_one]⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]

open TgfqtLongProof.Fourier
variable {ι : Type} [Fintype ι] [Fintype K] [Algebra K L] [IsAlgClosed L]
variable (C : ι → Fourier.Factor K)
variable [Fintype U] (Y : U → Fiber C)

variable [Algebra K (Pool p)] (e : K ≃+* FF p d 1)
  (he : ∀ x : K, algebraMap K (Pool p) x = jet p d 1 (e x))
  {y : Fiber C} {f : MvPolynomial U (FF p d 1)}

include he in
theorem joint_finish (ψ : AddChar K ℂ) (ho : Odd p) (hd : 0 < d)
    (hq : Fintype.card K = p^d) {b : K} (hb : b ≠ 0) (hn : n < Fourier.dim C)
    (hy : matchMoments C n b y) :
    ‖Fourier.dual C ψ n b‖ ≤ ((Fourier.dim C).choose n:ℝ) *
      Real.sqrt (Fintype.card K)^(Fourier.dim C - n) := by
  let U' := Fin (Fourier.dim C - n)
  have hc : Fintype.card U' = Fourier.dim C - n := Fintype.card_fin _
  let : Nonempty U' := ⟨⟨0,Nat.sub_pos_of_lt hn⟩⟩
  have hr : n + Fintype.card U' = Fourier.dim C := by omega
  obtain ⟨Z,τ,hZ,hz,ht⟩ := choose_basis C hb hy hr
  obtain ⟨f,hf⟩ := canvas_over C Z e he hd y
  obtain ⟨g,hg⟩ := dual_as_joint C Z e he ψ (by rw [hq]; exact ho.pow) hf τ ht
  have h := joint_bound ho hd (powers_rep _ _ _) (beams_gale C Z hb hy hr hZ hz)
    (offsets_phase C hb hy) hf g
  rw [stars_card,hc,Nat.choose_symm hn.le,Sign.rootScale,← hq] at h
  exact hg.trans_le h

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

open Submodule
variable {α : J → K} {b : K}

variable [Fintype K]

theorem nonempty_bound (ho : Odd (Fintype.card K)) :
    Fourier.NonemptyBound K := by
  intro ι _ C ψ n b _ hb _ hn h
  obtain ⟨y,hy⟩ := h
  let p := ringChar K
  obtain ⟨d,hp,hq⟩ := FiniteField.card K p
  let : Fact p.Prime := ⟨hp⟩
  have hd : 0 < d.val := d.property
  let e : K ≃+* FF p d.val 1 := FiniteField.ringEquivOfCardEq
    (by rw [card_fqSubfield p d.val 1 hd (by decide),mul_one,hq])
  let : Algebra K (Pool p) := ((jet p d.val 1).comp e.toRingHom).toAlgebra
  exact joint_finish C e (fun _ => rfl) ψ (hp.odd_of_ne_two (charNotTwo ho)) hd hq hb hn hy

theorem comparison : ShortInput :=
  Fourier.all_long fun _ _ _ ho _ => nonempty_bound ho

end Glass

end Forms

end TgfqtLongProof.Polar
end
