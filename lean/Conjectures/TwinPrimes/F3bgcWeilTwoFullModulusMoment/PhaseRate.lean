import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Ranks
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Rate
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SignedSurface

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} {k d : ℕ} {ι : Type} [Fintype ι]

def Near3 (P Q : MvPolynomial I K) := ∀ m, ‖(P-Q).coeff m‖ ≤ (3:ℝ)⁻¹

namespace Near3
variable {P Q A B : MvPolynomial I K}

lemma refl (P : MvPolynomial I K) : Near3 P P := by
  intro m
  simp

lemma add (h : Near3 P Q) (g : Near3 A B) : Near3 (P+A) (Q+B) := by
  intro m
  rw [show P + A - (Q + B) = (P - Q) + (A - B) by abel]
  change ‖(P-Q).coeff m + (A-B).coeff m‖ ≤ (3:ℝ)⁻¹
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h m) (g m))

lemma sum {P Q : J → MvPolynomial I K} (s : Finset J) (h : ∀ j ∈ s, Near3 (P j) (Q j)) :
    Near3 (∑ j ∈ s, P j) (∑ j ∈ s, Q j) := by
  induction s using Finset.induction_on with
  | empty => simp [Near3]
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma rename (h : Near3 P Q) (f : I → J) (hf : Function.Injective f) :
    Near3 (MvPolynomial.rename f P) (MvPolynomial.rename f Q) := by
  intro m
  rw [← map_sub]
  by_cases hz : (MvPolynomial.rename f (P-Q)).coeff m = 0
  · rw [hz, norm_zero]; exact by norm_num
  obtain ⟨b,rfl,_⟩ := MvPolynomial.coeff_rename_ne_zero f (P-Q) m hz
  rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact h b

lemma Xmul (h : Near3 P Q) (i : I) :
    Near3 (MvPolynomial.X i * P) (MvPolynomial.X i * Q) := by
  intro m
  rw [← mul_sub, MvPolynomial.coeff_X_mul']
  split
  · exact h _
  simp


end Near3

theorem near3_chain (b : ι → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1) :
    Near3 (fullChainForm k ((1:K) • fullSixForm b Δ) ((1:K) • edgeOver K k M)
      (1 * lift 3 d 1 c))
      (phaseForm (fun j => lift 3 d 1 (chainSplitCoeffs c k M b Δ j))
        (chainSplitIndices k M b Δ)) := by
  have hP : Near3 (fullSixForm b Δ) (teichPoly 1 (sixPoly b Δ)) := by
    have hh := int_teich_bound 1
      (sixOver (fun i => intRepresentative (b i)) (intRepresentative Δ))
    simp only [modPoly, sixOver_map, intRepresentative_mod] at hh
    exact hh
  have hE : Near3 (edgeOver K k M) (teichPoly d (chainEdgePoly k M)) := by
    have hh := int_teich_bound d (edgeOver ℤ k M)
    simp only [intPoly, modPoly, edgeOver_map] at hh
    exact hh
  rw [chain_phaseForm,one_smul,one_smul,one_mul]
  unfold fullChainForm
  exact (Near3.sum univ (fun i _ => hP.rename _ (blockLoc_inj i))).add
    (((Near3.refl _).add (hE.rename _ (Option.some_injective _))).Xmul _)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical Pointwise
noncomputable section

variable {I J A R : Type} [Fintype I] [CommRing R] {w : I → ℕ} {a b : ℕ}


def Thin (w : I → ℕ) (a : ℕ) (P : MvPolynomial I R) :=
  ∀ m ∈ P.support, wt w m ≤ a

namespace Thin
variable {P Q : MvPolynomial I R}

lemma mono (h : Thin w a P) (ha : a ≤ b) : Thin w b P :=
  fun m hm => (h m hm).trans ha

lemma add (h : Thin w a P) (g : Thin w a Q) : Thin w a (P+Q) := by
  intro m hm
  exact (mem_union.mp (MvPolynomial.support_add hm)).elim (h m) (g m)

lemma sub (h : Thin w a P) (g : Thin w a Q) : Thin w a (P-Q) := by
  intro m hm
  exact (mem_union.mp (MvPolynomial.support_sub I P Q hm)).elim (h m) (g m)

lemma mul (h : Thin w a P) (g : Thin w b Q) : Thin w (a+b) (P*Q) := by
  intro m hm
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  change wt w ((x : Index I) + (y : Index I)) ≤ _
  rw [wt_add]
  exact Nat.add_le_add (h x hx) (g y hy)

lemma sum {s : Finset J} {F : J → MvPolynomial I R}
    (h : ∀ i ∈ s, Thin w a (F i)) : Thin w a (∑ i ∈ s, F i) := by
  intro m hm
  obtain ⟨i,hi,hmi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact h i hi m hmi

lemma constant (w : I → ℕ) (c : R) : Thin w 0 (MvPolynomial.C c) := by
  intro m hm
  have h : m = 0 := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  simp [h, wt]

lemma one (w : I → ℕ) : Thin w 0 (1 : MvPolynomial I R) := by
  simpa using constant w (1:R)

lemma prod {s : Finset J} {F : J → MvPolynomial I R} {b : J → ℕ}
    (h : ∀ i ∈ s, Thin w (b i) (F i)) : Thin w (∑ i ∈ s, b i) (∏ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one (R := R) w
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma powX [Nontrivial R] (w : I → ℕ) (i : I) (n : ℕ) :
    Thin w (w i * n) ((MvPolynomial.X i : MvPolynomial I R)^n) := by
  intro m hm
  rw [MvPolynomial.support_X_pow,mem_singleton] at hm
  subst m
  simp [wt,Finsupp.single_apply]

lemma var [Nontrivial R] (w : I → ℕ) (i : I) :
    Thin w (w i) (MvPolynomial.X i : MvPolynomial I R) := by
  simpa using powX (R:=R) w i 1

lemma aeval [Nontrivial R] (w : I → ℕ) (i : I) (hi : w i = 1) (P : Polynomial R) :
    Thin w P.natDegree (Polynomial.aeval (MvPolynomial.X i : MvPolynomial I R) P) := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply sum
  intro j hj
  rw [map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
  change Thin w _ (MvPolynomial.C (P.coeff j) * MvPolynomial.X i ^ j)
  exact ((constant _ _).mul (powX _ _ _)).mono (by
    rw [hi,one_mul,zero_add]
    exact Nat.le_of_lt_succ (mem_range.mp hj))

lemma rename [Fintype J] (h : Thin w a P) (v : J → ℕ) (f : I → J)
    (hf : Function.Injective f) (hv : ∀ i, v (f i) = w i) :
    Thin v a (MvPolynomial.rename f P) := by
  intro m hm
  obtain ⟨x,rfl,hx⟩ := MvPolynomial.coeff_rename_ne_zero f P m
    (MvPolynomial.mem_support_iff.mp hm)
  refine le_trans ?_ (h x (MvPolynomial.mem_support_iff.mpr hx))
  have ha : ∀ j ∉ univ.image f, v j * (Finsupp.mapDomain f x) j = 0 := by
    intro j hj
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hj),mul_zero]
  rw [wt, ← sum_subset (subset_univ (univ.image f)) (fun j _ => ha j),
    sum_image hf.injOn]
  exact le_of_eq (sum_congr rfl fun i _ => by
    rw [Finsupp.mapDomain_apply' Set.univ x (Set.subset_univ _) hf.injOn (Set.mem_univ i),hv])

end Thin
end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical Pointwise
noncomputable section

variable {I J A R : Type} [Fintype I] [CommRing R] {w : I → ℕ} {a b : ℕ}

variable {ι : Type} [Fintype ι] {k d : ℕ}

def blockCost (X Y V M : ℕ) : Fin 6 → ℕ := ![1,X,Y,1,1,M+V]

def chainCost (k : ℕ) (c : Fin 6 → ℕ) : Option (ChainBlock k) → ℕ
  | none => 1
  | some t => c t.2

def overhead (X Y V : ℕ) (B : ι → Poly) (D : Poly) :=
  3 + Y + (∑ i, max X (B i).natDegree) + V + D.natDegree

lemma six_thin [Nontrivial R] (X Y V M L : ℕ) (B : ι → Polynomial R) (D : Polynomial R)
    (hY : Y + (∑ i, max X (B i).natDegree) ≤ L)
    (hV : M+V + (1 + D.natDegree) ≤ L) :
    Thin (blockCost X Y V M) L (sixOver B D) := by
  let w := blockCost X Y V M
  have hB : Thin w (∑ i, max X (B i).natDegree)
      (∏ i, (MvPolynomial.X (R:=R) 1 + Polynomial.aeval (MvPolynomial.X (0 : Fin 6)) (B i))) := by
    apply Thin.prod
    intro i _
    exact ((Thin.var w 1).mono (le_max_left _ _)).add
      ((Thin.aeval w 0 rfl (B i)).mono (le_max_right _ _))
  have hD : Thin w (1+D.natDegree)
      (MvPolynomial.X (R:=R) 4 * Polynomial.aeval (MvPolynomial.X (0 : Fin 6)) D - 1) :=
    ((Thin.var w 4).mul (Thin.aeval w 0 rfl D)).sub ((Thin.one w).mono (Nat.zero_le _))
  have hz : w 3 ≤ L := by change 1 ≤ L; omega
  exact ((((Thin.var w 2).mul hB).mono hY).sub ((Thin.var w 3).mono hz)).add
    (((Thin.var w 5).mul hD).mono hV)

lemma edge_thin [Nontrivial R] (k M : ℕ) (v : Fin 6 → ℕ) (ht : v 0 = 1) (hw : v 4 = 1) :
    Thin (fun i : ChainBlock k => v i.2) (M+2) (edgeOver R k M) := by
  apply Thin.add
  · apply Thin.sum
    intro i _
    apply Thin.add
    · exact (Thin.powX _ _ _).mono (by simp [ht])
    · exact (Thin.powX _ _ _).mono (by simp [hw])
  · cases k with
    | zero =>
      intro m hm
      simp [chainAdjacent] at hm
    | succ k =>
      rw [chainAdjacent]
      apply Thin.sum
      intro i _
      exact ((Thin.var _ _).mul (Thin.var _ _)).mono (by simp [ht])

lemma block_idx_wt (v : Fin 6 → ℕ) (i : Fin k) (m : Index (Fin 6)) :
    wt (chainCost k v) (chainEmbIdx i m) = wt v m := by
  simp [wt,Fintype.sum_option,Fintype.sum_prod_type,chainCost,chainEmbIdx,
    mul_ite, Finset.sum_ite_irrel]

lemma edge_idx_wt (v : Fin 6 → ℕ) (m : Index (ChainBlock k)) :
    wt (chainCost k v) (chainHEdge m) = 1 + wt (fun i => v i.2) m := by
  simp [wt,Fintype.sum_option,chainCost,chainHEdge]

lemma chain_idx_thin (X Y V M k : ℕ) (B : ι → Poly) (D : Poly)
    (j : ChainTerms k M B D) :
    wt (chainCost k (blockCost X Y V M)) (chainSplitIndices k M B D j) ≤
      M + overhead X Y V B D := by
  unfold overhead
  rcases j with ⟨i,x⟩ | (_|x)
  · rw [chainSplitIndices, block_idx_wt]
    exact six_thin X Y V M _ B D (by omega) (by omega) x.val x.property
  · rw [chainSplitIndices, edge_idx_wt]
    simp only [wt,Pi.zero_apply,mul_zero,sum_const_zero]
    omega
  · rw [chainSplitIndices,edge_idx_wt]
    have h := edge_thin (R:=ZMod 3) k M (blockCost X Y V M) rfl rfl x.val x.property
    exact (Nat.add_le_add_left h 1).trans (by omega)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical Pointwise
noncomputable section

variable {I J A R : Type} [Fintype I] [CommRing R] {w : I → ℕ} {a b : ℕ}

open Action
variable {d : ℕ} {q : ℝ} [Fintype J]

lemma Thin.phase {x : J → K} {W : J → Index I} (h : ∀ j, wt w (W j) ≤ a) :
    Thin w a (phaseForm x W) := by
  apply Thin.sum
  intro j _ m hm
  have ht : m = Finsupp.equivFunOnFinite.symm (W j) :=
    mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  subst m
  exact h j

lemma dist3_le : maxDist 3 ≤ 3 := by
  unfold maxDist
  push_cast
  exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

lemma pad_rate {hd : 0 < d} {x : J → FF 3 d 1} {W : J → Index I}
    {P : MvPolynomial I K} {r : Radius}
    (Z : PaddedReal hd x W P r) (T : Finset I) (h : I) (hb : PaddedNear x W P r)
    (hW : ∀ j, wt w (W j) ≤ a) (hP : Thin w a P)
    (hc : Near3 P (phaseForm (fun j => lift 3 d 1 (x j)) W))
    (hq : 1 ≤ q) (hw : q^a ≤ maxDist 3) :
    Forms.HasRate w q (Z.logConjugated T h hb) := by
  have hi : ∀ j, q ^ wt w (padIndex x W P j) ≤ maxDist 3 := by
    intro j
    refine le_trans (pow_le_pow_right₀ hq ?_) hw
    rcases j with j | j
    · exact hW j
    · exact (hP.sub (Thin.phase hW)) j.val j.property
  have he : ∀ j, ‖lift 3 d 1 (padCoeff x W P j) - padTarget x W P j‖ *
      q ^ wt w (padIndex x W P j) ≤ 1 := by
    intro j
    refine le_trans (mul_le_mul ?_ ((hi j).trans dist3_le)
      (by positivity) (by norm_num : (0:ℝ) ≤ 3⁻¹)) (by norm_num)
    rcases j with j | j
    · simp [padTarget,padCoeff,padA,extraCoeffs]
    · change ‖lift 3 d 1 0 - (padDiff x W P).coeff j.val‖ ≤ _
      rw [map_zero,zero_sub,norm_neg]
      exact hc j.val
  intro A z k hs S f hf
  exact Z.fast_spectral T h S hb hq hi he (hs S) hf

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical Pointwise
noncomputable section

variable {I J A R : Type} [Fintype I] [CommRing R] {w : I → ℕ} {a b : ℕ}

variable {ι : Type} [Fintype ι] {k d : ℕ}

lemma full_six_thin (X Y V M : ℕ) (B : ι → Poly) (D : Poly) :
    Thin (blockCost X Y V M) (M + overhead X Y V B D) (fullSixForm B D) := by
  intro m hm
  have he := MvPolynomial.support_map_subset (Int.castRingHom K) _ hm
  have h := six_thin X Y V M (M + overhead X Y V B D)
    (fun i => intRepresentative (B i)) (intRepresentative D)
    (by simp only [intRepresentative_degree,overhead]; omega)
    (by simp only [intRepresentative_degree,overhead]; omega)
  exact h m he

variable {r M : ℕ} {B : Fin (2*r) → Poly} {D : Poly} {c : FF 3 d 1}
    {hd : 0 < d} {ρ : Radius}

lemma log_thin (X Y V : ℕ) :
    Thin (chainCost k (blockCost X Y V M)) (M + overhead X Y V B D)
      (logPolynomial B D 1 k M c) := by
  let v := blockCost X Y V M
  let w := chainCost k v
  unfold logPolynomial fullChainForm sixPolynomial
  rw [one_smul,one_mul]
  simp only [one_smul]
  apply Thin.add
  · apply Thin.sum
    intro i _
    exact (full_six_thin _ _ _ _ _ _).rename w (blockLoc i) (blockLoc_inj i) (fun _ => rfl)
  · have he := (edge_thin (R:=K) k M v rfl rfl).rename w some
      (Option.some_injective _) (fun _ => rfl)
    have ha := ((Thin.constant w (lift 3 d 1 c)).mono (Nat.zero_le (M+2))).add he
    exact ((Thin.var w none).mul ha).mono (by
      change 1 + (M+2) ≤ _
      unfold overhead
      omega)

theorem section_rate (X Y V : ℕ)
    (Z : PaddedSplitReal B D k M c (logPolynomial B D 1 k M c) hd ρ)
    (hz : splitNear B D k M c (logPolynomial B D 1 k M c) ρ)
    {q : ℝ} (hq : 1 ≤ q) (hw : q^(M+overhead X Y V B D) ≤ Action.maxDist 3) :
    Forms.HasRate (chainCost k (blockCost X Y V M)) q
      (Z.logConjugated (chainPlusMask k) none hz) :=
  pad_rate Z _ _ hz (chain_idx_thin X Y V M k B D) (log_thin X Y V)
    (near3_chain B D k M c) hq hw

end
end FullMoment.Germ

namespace FullMoment.Germ
open Dwork Finset TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius} {d m : ℕ} {z : K}
    {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I}
    {P : MvPolynomial I K} {e : Forms.Order I}
    (B : PaddedReal hd a W P r) (T : Finset I) (h : I)
    (hb : PaddedNear a W P r)

lemma fast_padded_sign {q : ℝ} {w : I → ℕ} (hn : Fintype.card I = m+1) (hz : z ≠ 0) (hh : h ∉ T)
    (hr : Forms.HasRate w q (B.logConjugated T h hb))
    (hc : Forms.ClearFast w q T {h} (padTarget a W P) (padIndex a W P) e (m+1)) :
    0 ≤ (-1:ℤ)^(m+1) * wedgeWeight (B.logConjugated T h hb) z ∧
      (DirWitness (B.trim.logOp T h univ)
        (fun i => Realization.logDir h i (Action.deriv r T (Realization.liftA a) W i)) z →
        0 < (-1:ℤ)^(m+1) * wedgeWeight (B.logConjugated T h hb) z) := by
  obtain ⟨hnn,hp⟩ := (B.logConjugated_compatible T h hb hh e).fast_sign
    (B.logConjugated_gains T h hb) (B.logConjugated_nuclear T h hb) hz hn hr hc
  refine ⟨hnn,fun hw => hp ((log_dirs B T h hb hn hh).mpr ?_)⟩
  have he : Action.deriv r T (Realization.liftA (padCoeff a W P)) (padIndex a W P) =
      Action.deriv r T (Realization.liftA a) W :=
    funext fun i => pad_deriv a W (extraIndices (padDiff a W P)) r T i
  rw [he]
  exact hw


end
end FullMoment.Germ

namespace FullMoment.Forms
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I} {a : A → K} {V : A → Index I}
    {d : ℕ} {w : I → ℕ} {q : ℝ}

lemma ClearFast.transport (h : ClearFast w q T R b W e d) (he : phaseForm a V = phaseForm b W) :
    ClearFast w q T R a V e d := by
  intro n hn x
  rw [daggerCycles_eq he, daggerBoundaries_eq he]
  exact h n hn x

end
end FullMoment.Forms
