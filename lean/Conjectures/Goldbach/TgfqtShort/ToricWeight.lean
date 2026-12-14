import Conjectures.Goldbach.TgfqtShort.ToricTrace
import Conjectures.Goldbach.TgfqtShort.Progressions

/-
Square root cancellation on a nondegenerate homogeneous torus.

Projection to a face intertwines the finite operators. Apply this to products
of independent copies, adding one axis and a quadratic term along a path of
copies. Orthogonality bounds the resulting sums. Taking arbitrarily long paths
removes the factor coming from the added axis. In odd characteristic one can
choose the quadratic coefficients algebraically generically and specialize.
-/

noncomputable section
namespace TgfqtShortProof

section
open Finset
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

/- A face gives a quotient map on the finite models. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Fintype J]

structure Face (F : Fan I S) (H : Fan J (S ⊕ T)) where
  ins : F.cone →+ H.cone
  inj : Function.Injective ins
  level : ∀ x, H.degree (ins x) = F.degree x
  enter : ∀ e, H.point (.inl e) = ins (F.point e)
  edge : H.cone →+ ℕ
  low : ∀ x, edge x = 0 ↔ x ∈ Set.range ins
  high : ∀ t, 0 < edge (H.point (.inr t))
  axis : ∀ j, (∀ m, H.coord j (ins m) = 0) ∨ ∃ i, ∀ m, H.coord j (ins m) = F.coord i m

variable {F : Fan I S} {H : Fan J (S ⊕ T)}
namespace Face
variable (C : Face F H)

def project (p : ℕ) [Fact p.Prime] (r : PosReal) :
    CW p r H.degree →L[ℂ_[p]] CW p r F.degree :=
  pull C.ins C.inj (fun m => by rw [weights,weights,C.level])

theorem project_pt (r : PosReal) (x : F.cone) :
    C.project p r (pt _ (C.ins x)) = pt _ x := pull_pt _ _ _ _

theorem project_zero (r : PosReal) {x : H.cone} (hx : C.edge x ≠ 0) :
    C.project p r (pt _ x) = 0 := pull_miss _ _ _ (fun h => hx ((C.low x).mpr h))

theorem surj (p : ℕ) [Fact p.Prime] (r : PosReal) : Function.Surjective (C.project p r) := by
  let f (x : F.cone) := pt (p:=p) (weights r H.degree) (C.ins x)
  have h (x : F.cone) : ‖f x‖ ≤ 1 * (weights r F.degree x).val := by
    unfold f
    rw [one_mul,pt_norm,weights,weights,C.level]
  let L := WeightedC0.mkCLM f 1 zero_le_one h
  have he : (C.project p r).comp L = ContinuousLinearMap.id ℂ_[p] (CW p r F.degree) := by
    apply eq_points
    intro i
    rw [ContinuousLinearMap.comp_apply,mk_points]
    exact C.project_pt _ _
  exact fun x => ⟨L x,DFunLike.congr_fun he x⟩

theorem shift_keep (r : PosReal) (e : S) (x) :
    C.project p r (shift p r H.degree (H.point (.inl e)) x) =
      shift p r F.degree (F.point e) (C.project p r x) := by
  apply carry_pt
  intro j
  rw [shift_pt,C.enter]
  by_cases hj : C.edge j = 0
  · obtain ⟨m,rfl⟩ := (C.low j).mp hj
    rw [← map_add,project_pt,project_pt,shift_pt]
  · rw [C.project_zero r hj,map_zero,C.project_zero]
    rw [map_add]
    exact Nat.ne_of_gt (Nat.add_pos_right _ (Nat.pos_of_ne_zero hj))

end Face

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Fintype J]
variable {F : Fan I S} {H : Fan J (S ⊕ T)}
namespace Face
variable (C : Face F H)

variable (t : T) (c : padicValSubring p)

theorem term_drop (r : PosReal) {n : ℕ} (hn : 0 < n) (x) :
    C.project p r (term r H.degree (H.point (.inr t)) c n x) = 0 := by
  have he : (C.project p r).comp (term r H.degree (H.point (.inr t)) c n) = 0 := by
    apply eq_points
    intro j
    rw [ContinuousLinearMap.comp_apply,term,smul_apply,map_smul,shift_pt,C.project_zero,smul_zero]
    · rfl
    rw [map_add,map_nsmul,smul_eq_mul]
    exact Nat.ne_of_gt (Nat.add_pos_left (Nat.mul_pos hn (C.high t)) _)
  exact DFunLike.congr_fun he x

theorem eta_drop (x) :
    C.project p (mainR p) (eta (mainR p) H.degree (H.point (.inr t)) c x) = 0 := by
  have h := applied_sum (eta_summable (mainR p) H.degree _ c (H.degree_point (.inr t))
    le_rfl).hasSum x
  have g := h.map (C.project p (mainR p)) (C.project p _).continuous
  refine g.tsum_eq.symm.trans ?_
  refine (tsum_congr (g:=fun _ => 0) ?_).trans tsum_zero
  intro k
  simp only [Function.comp_apply,etaTerm,smul_apply,map_smul,
    C.term_drop t c _ (pow_pos (Fact.out : p.Prime).pos k),smul_zero]

theorem th_drop (x) :
    C.project p (auxR p) (theta H.degree (H.point (.inr t)) c x) = C.project p (auxR p) x := by
  have h := applied_sum (th_series H.degree _ c (H.degree_point (.inr t))).of_norm.hasSum x
  have g := h.map (C.project p (auxR p)) (C.project p _).continuous
  refine g.tsum_eq.symm.trans ?_
  rw [tsum_eq_single 0]
  · simp only [Function.comp_apply,thTerm,smul_apply,thCoeff,term,artinHasseCoeff_zero,
      Rat.cast_one,pow_zero,one_mul,zero_smul,shift_zero,one_apply_eq_self,one_smul]
  intro k hk
  simp only [Function.comp_apply,thTerm,smul_apply,map_smul,C.term_drop t c _ (Nat.pos_of_ne_zero hk),
    smul_zero]
end Face

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Fintype J]
variable {F : Fan I S} {H : Fan J (S ⊕ T)}
namespace Face
variable (C : Face F H)

variable (c : S ⊕ T → padicValSubring p)

theorem product_drop (L : List T) (x) :
    C.project p (auxR p) (multiplier H.degree H.point c (L.map Sum.inr) x) =
      C.project p (auxR p) x := by
  induction L with
  | nil => simp [multiplier]
  | cons t L ih =>
    simp only [multiplier,List.map_cons,List.prod_cons,mul_apply_eq_comp] at ih ⊢
    rw [C.th_drop,ih]

theorem product_keep (L : List S) (x) :
    C.project p (auxR p) (multiplier H.degree H.point c (L.map Sum.inl) x) =
      multiplier F.degree F.point (c ∘ Sum.inl) L (C.project p (auxR p) x) := by
  induction L with
  | nil => simp [multiplier]
  | cons e L ih =>
    simp only [multiplier,List.map_cons,List.prod_cons,mul_apply_eq_comp] at ih ⊢
    rw [carry_theta (C.project p _) (H.degree_point (.inl e)) (F.degree_point e)
      (c (.inl e)) (C.shift_keep _ e),ih]
    rfl

variable [Fintype S] [Fintype T]

theorem listed :
    ((univ.toList.map Sum.inl ++ univ.toList.map Sum.inr) : List (S ⊕ T)).Perm univ.toList := by
  apply (List.perm_ext_iff_of_nodup _ (nodup_toList _)).mpr
  · intro x
    cases x <;> simp
  · rw [List.nodup_append]
    exact ⟨(nodup_toList _).map Sum.inl_injective,
      (nodup_toList _).map Sum.inr_injective,by
        intro x hx y hy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨v,_,he⟩ := List.mem_map.mp hy
        subst y
        exact fun h => by cases h⟩

theorem split_project (x) :
    C.project p (auxR p) (splitOp H.degree H.point c x) =
      splitOp F.degree F.point (c ∘ Sum.inl) (C.project p (auxR p) x) := by
  rw [splitOp,← multiplier_perm _ _ listed,multiplier,List.map_append,List.prod_append,
    mul_apply_eq_comp]
  exact (C.product_keep c _ _).trans (congrArg (splitOp _ _ _) (C.product_drop c _ x))

end Face

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Fintype J]
variable {F : Fan I S} {H : Fan J (S ⊕ T)}
namespace Face
variable (C : Face F H)

theorem euler_project (r : PosReal) (f : H.cone →+ ℤ) (x) :
    C.project p r (euler p r H.degree f x) =
      euler p r F.degree (f.comp C.ins) (C.project p r x) := by
  apply carry_pt
  intro j
  rw [euler_pt,map_smul]
  by_cases hj : C.edge j = 0
  · obtain ⟨m,rfl⟩ := (C.low j).mp hj
    rw [C.project_pt,euler_pt,AddMonoidHom.comp_apply]
  · rw [C.project_zero r hj,map_zero,smul_zero]

variable [Fintype S] [Fintype T] (c : S ⊕ T → padicValSubring p)

theorem connection_pass (f : H.cone →+ ℤ) (x) :
    C.project p (mainR p) (connection (mainR p) H.degree H.point c f x) =
      connection (mainR p) F.degree F.point (c ∘ Sum.inl) (f.comp C.ins)
        (C.project p (mainR p) x) := by
  simp only [connection,twisted,corrector,smul_apply,add_apply,sum_apply,map_smul,
    map_add,map_sum,C.euler_project]
  rw [Fintype.sum_sum_type]
  simp only [C.eta_drop,smul_zero,sum_const_zero,add_zero]
  congr 2
  refine sum_congr rfl fun e _ => ?_
  rw [carry_eta (C.project p _) (H.degree_point _) (F.degree_point e)
    le_rfl le_rfl (c (.inl e)) (C.shift_keep _ e),C.enter,AddMonoidHom.comp_apply,Function.comp_apply]

omit [Fintype T] in
theorem zero_connection (x) :
    connection (mainR p) F.degree F.point (c ∘ Sum.inl) 0 x = 0 := by
  have he : euler p (mainR p) F.degree 0 = 0 := by
    apply eq_points
    intro m
    rw [euler_pt,AddMonoidHom.zero_apply,Int.cast_zero,zero_smul]
    rfl
  simp [connection,twisted,corrector,he]

theorem kill {A : Type} (Q : Model (F.D (c ∘ Sum.inl)) A) (j : J) (x) :
    Q.project (C.project p (mainR p) ((H.D c).act j x)) = 0 := by
  change Q.project (C.project p (mainR p) (connection (mainR p) H.degree H.point c (H.coord j) x)) = 0
  rw [C.connection_pass]
  rcases C.axis j with h|⟨i,hi⟩
  · have he : (H.coord j).comp C.ins = 0 := AddMonoidHom.ext h
    rw [he,zero_connection,map_zero]
  · have he : (H.coord j).comp C.ins = F.coord i := AddMonoidHom.ext hi
    rw [he]
    exact Q.kill i _
end Face

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Fintype J]
variable {F : Fan I S} {H : Fan J (S ⊕ T)}
namespace Face
variable (C : Face F H)
variable [Fintype S] [Fintype T] (c : S ⊕ T → padicValSubring p)

theorem alpha_pass (x) :
    C.project p (mainR p) (H.alpha c x) =
      F.alpha (c ∘ Sum.inl) (C.project p (mainR p) x) := by
  apply WeightedC0.ext
  intro m
  have h := DFunLike.congr_fun (C.split_project c (H.shrink p x)) (p • m)
  have e : C.project p (auxR p) (H.shrink p x) =
      F.shrink p (C.project p (mainR p) x) := by
    apply WeightedC0.ext
    intro i
    rfl
  rw [e] at h
  change splitOp H.degree H.point c (H.shrink p x) (C.ins (p • m)) = _ at h
  rw [map_nsmul] at h
  exact h

theorem iterate_pass (d : ℕ) (x) :
    C.project p (mainR p) (H.iterate c d x) =
      F.iterate (c ∘ Sum.inl) d (C.project p (mainR p) x) := by
  induction d with
  | zero => rw [Fan.iterate,Fan.iterate,one_apply_eq_self,one_apply_eq_self]
  | succ d ih =>
    rw [Fan.iterate,Fan.iterate,mul_apply_eq_comp,mul_apply_eq_comp,alpha_pass,ih]
    rfl

include C in
theorem projection {d : ℕ} (hc : c^(p^d) = c) {A B : Type} [Fintype A] [Fintype B]
    (N : Model (H.D c) B) (Q : Model (F.D (c ∘ Sum.inl)) A) :
    ∃ π : (B → ℂ_[p]) →ₗ[ℂ_[p]] (A → ℂ_[p]), Function.Surjective π ∧
      ∀ x, π ((Spin.neutral H).matrix c N d x) =
        (Spin.neutral F).matrix (c ∘ Sum.inl) Q d (π x) := by
  have hh : (Spin.neutral H).consistent c d := by
    rw [Spin.consistent,hc]
    rfl
  have hf : (Spin.neutral F).consistent (c ∘ Sum.inl) d := by
    funext i
    exact congrFun hc (.inl i)
  refine N.trace_cover Q (C.project p (mainR p))
    ((Spin.neutral H).transport _ hh) ((Spin.neutral F).transport _ hf)
    (C.kill c Q) (C.surj _ _) (fun x => ?_)
  have hid (y : CW p (mainR p) H.degree) : (Spin.neutral H).roll p (mainR p) y = y := by
    apply WeightedC0.ext
    intro j
    rfl
  have fid (y : CW p (mainR p) F.degree) : (Spin.neutral F).roll p (mainR p) y = y := by
    apply WeightedC0.ext
    intro j
    rfl
  rw [Spin.operator,Spin.operator,mul_apply_eq_comp,mul_apply_eq_comp,hid,fid,iterate_pass]

end Face

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {K : Type} [CommRing K]

def pad (I : Type) (K : Type) [CommRing K] : (I → K) →ₗ[K] Option I → K where
  toFun x i := i.elim 0 x
  map_add' x y := by funext i;cases i <;> simp
  map_smul' s x := by funext i;cases i <;> simp

def strip (I : Type) (K : Type) [CommRing K] : (Option I → K) →ₗ[K] I → K where
  toFun x i := x (some i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def top (I : Type) (K : Type) [CommRing K] (i : Option I) : K := i.elim 1 (fun _ => 0)

def attach (x : I → K) (r : K) := pad I K x + r • top I K

theorem attach_at (x : I → K) (r : K) :
    attach x r none = r ∧ ∀ i, attach x r (some i) = x i := by
  simp [attach,top,pad]

theorem reconstruct (x : Option I → K) : attach (strip I K x) (x none) = x := by
  funext i
  cases i with
  | none => exact (attach_at _ _).1
  | some i => exact (attach_at _ _).2 i

theorem pad_eq {x : Option I → K} (hx : x none = 0) : pad I K (strip I K x) = x := by
  simpa [attach,hx] using reconstruct x

theorem strip_pad (x : I → K) : strip I K (pad I K x) = x := rfl

theorem pad_cast (x : I → ℤ) : castQ (Option I) (pad I ℤ x) = pad I ℚ (castQ I x) := by
  funext i
  cases i <;> simp [pad,coord_cast]

theorem attach_cast (x : I → ℤ) :
    castQ (Option I) (attach x 1) = attach (castQ I x) 1 := by
  funext i
  cases i <;> simp [attach,top,pad,coord_cast]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)

def combo (t : T) := F.ray (u t) + F.ray (v t)
def enlarged : S ⊕ T → Option I → ℤ :=
  Sum.elim (pad I ℤ ∘ F.ray) (fun t => attach (F.combo u v t) 1)

theorem enlarged_left (s : S) :
    F.enlarged u v (.inl s) = pad I ℤ (F.ray s) := rfl
theorem enlarged_right (t : T) :
    F.enlarged u v (.inr t) = attach (F.combo u v t) 1 := rfl

theorem enlarged_unit (e : S ⊕ T) :
    ∑ i, (attach F.linear (-1) i) * F.enlarged u v e i = 1 := by
  rw [Fintype.sum_option]
  cases e with
  | inl s =>
    rw [enlarged_left]
    simp only [(attach_at _ _).1,(attach_at _ _).2]
    change (-1:ℤ)*0 + ∑ i, F.linear i * F.ray s i = 1
    rw [F.unit,mul_zero,zero_add]
  | inr t =>
    rw [enlarged_right]
    simp only [(attach_at _ _).1,(attach_at _ _).2,combo,Pi.add_apply,mul_add,sum_add_distrib,F.unit]
    norm_num

theorem enlarged_full [Nonempty T] :
    Submodule.span ℚ (Set.range (castQ (Option I) ∘ F.enlarged u v)) = ⊤ := by
  let W := Submodule.span ℚ (Set.range (castQ (Option I) ∘ F.enlarged u v))
  have h₁ (x : I → ℚ) : pad I ℚ x ∈ W := by
    have hW : ⊤ ≤ W.comap (pad I ℚ) := by
      rw [← F.full,Submodule.span_le]
      rintro _ ⟨s,rfl⟩
      change pad I ℚ (castQ I (F.ray s)) ∈ W
      rw [← pad_cast,← F.enlarged_left u v]
      exact Submodule.subset_span ⟨Sum.inl s,rfl⟩
    exact hW (Submodule.mem_top (x:=x))
  have h₂ : top I ℚ ∈ W := by
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    have ht : castQ (Option I) (F.enlarged u v (.inr t)) ∈ W :=
      Submodule.subset_span ⟨Sum.inr t,rfl⟩
    rw [enlarged_right,attach_cast,attach,one_smul] at ht
    exact (W.add_mem_iff_right (h₁ _)).mp ht
  refine top_unique fun x _ => ?_
  rw [← reconstruct x,attach]
  exact W.add_mem (h₁ _) (W.smul_mem _ h₂)

def raise [Nonempty T] : Fan (Option I) (S ⊕ T) where
  ray := F.enlarged u v
  linear := attach F.linear (-1)
  unit := F.enlarged_unit u v
  full := F.enlarged_full u v
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)
variable [Nonempty T]

theorem pad_in_cone (x : F.cone) : pad I ℤ x.val ∈ (F.raise u v).cone := by
  intro f hf
  rw [pad_cast]
  refine x.property (f.comp (pad I ℚ)) (fun s => ?_)
  have h := hf (Sum.inl s)
  change 0 ≤ f (castQ (Option I) (pad I ℤ (F.ray s))) at h
  rw [pad_cast] at h
  exact h

theorem strip_in_cone (x : (F.raise u v).cone) : strip I ℤ x.val ∈ F.cone := by
  intro f hf
  have he : castQ I (strip I ℤ x.val) = strip I ℚ (castQ (Option I) x.val) := rfl
  rw [he]
  apply x.property (f.comp (strip I ℚ))
  intro e
  change 0 ≤ f (strip I ℚ (castQ (Option I) (F.enlarged u v e)))
  cases e with
  | inl e => rw [enlarged_left,pad_cast,strip_pad];exact hf e
  | inr t =>
    have ht : strip I ℚ (top I ℚ) = 0 := rfl
    rw [enlarged_right,attach_cast,attach,one_smul,map_add,ht,add_zero,strip_pad,combo,
       map_add,map_add]
    exact add_nonneg (hf _) (hf _)

theorem none_pos (x : (F.raise u v).cone) : 0 ≤ x.val none := by
  have h (e : S ⊕ T) : (0:ℚ) ≤ castQ (Option I) (F.enlarged u v e) none := by
    rw [coord_cast]
    cases e with
    | inl e =>
      rw [enlarged_left]
      change (0:ℚ) ≤ ((0:ℤ):ℚ)
      norm_num
    | inr t => rw [enlarged_right,(attach_at _ _).1];norm_num
  have hh := x.property (LinearMap.proj none) h
  change (0:ℚ) ≤ (x.val none:ℚ) at hh
  exact_mod_cast hh

def raiseIns : F.cone →+ (F.raise u v).cone where
  toFun x := ⟨pad I ℤ x.val,F.pad_in_cone u v x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

def edgeN : (F.raise u v).cone →+ ℕ where
  toFun x := (x.val none).toNat
  map_zero' := rfl
  map_add' x y := Int.toNat_add (F.none_pos u v x) (F.none_pos u v y)
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] (F : Fan I S)
namespace Fan
variable (u v : T → S)
variable [Nonempty T]

theorem raiseIns_val (x : F.cone) : (F.raiseIns u v x).val = pad I ℤ x.val := rfl

theorem raiseIns_degree (x : F.cone) :
    (F.raise u v).degree (F.raiseIns u v x) = F.degree x := by
  apply Nat.cast_injective (R:=ℤ)
  rw [cast_degree,cast_degree,raiseIns_val]
  change (∑ i, attach F.linear (-1) i * pad I ℤ x.val i) = _
  rw [Fintype.sum_option]
  simp only [(attach_at _ _).1,(attach_at _ _).2]
  change (-1:ℤ)*0 + F.height x.val = F.height x.val
  rw [mul_zero,zero_add]

theorem edge_zero (x : (F.raise u v).cone) :
    F.edgeN u v x = 0 ↔ x ∈ Set.range (F.raiseIns u v) := by
  constructor
  · intro h
    have he : x.val none = 0 := by
      have hh : (x.val none).toNat = 0 := h
      have := F.none_pos u v x
      omega
    exact ⟨⟨_,F.strip_in_cone u v x⟩,Subtype.ext (pad_eq he)⟩
  · rintro ⟨y,rfl⟩
    rfl

def baseFace : Face F (F.raise u v) where
  ins := F.raiseIns u v
  inj := by
    intro x y h
    exact Subtype.ext (congrArg (strip I ℤ) (congrArg Subtype.val h))
  level := F.raiseIns_degree u v
  enter _ := rfl
  edge := F.edgeN u v
  low := F.edge_zero u v
  high t := by
    change 0 < (attach (F.combo u v t) 1 none).toNat
    rw [(attach_at _ _).1]
    decide
  axis j := by
    cases j with
    | none => exact Or.inl fun _ => rfl
    | some i => exact Or.inr ⟨i,fun _ => rfl⟩
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {A K : Type} [CommRing K]

def send (I : Type) (K : Type) [CommRing K] (i : A) : (I → K) →ₗ[K] A × I → K where
  toFun x j := if i = j.1 then x j.2 else 0
  map_add' x y := by funext j;split <;> simp_all
  map_smul' s x := by funext j;split <;> simp_all

def takeAt (I : Type) (K : Type) [CommRing K] (i : A) : (A × I → K) →ₗ[K] I → K where
  toFun x j := x (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem send_at (i : A) (x : I → K) (j : A × I) :
    send I K i x j = if i = j.1 then x j.2 else 0 := rfl

theorem send_cast (i : A) (x : I → ℤ) :
    castQ (A × I) (send I ℤ i x) = send I ℚ i (castQ I x) := by
  funext j
  rw [coord_cast,send_at,send_at]
  split <;> simp [coord_cast]

theorem send_take (x : I → K) (i j : A) :
    takeAt I K j (send I K i x) = if i = j then x else 0 := by
  funext k
  simp [takeAt,send_at,ite_apply]

theorem send_total [Fintype A] (x : A × I → K) :
    (∑ i : A, send I K i (takeAt I K i x)) = x := by
  funext j
  simp [send_at,takeAt]

theorem send_degree [Fintype A] [Fintype I] (w x : I → K) (i : A) :
    (∑ j : A × I, w j.2 * send I K i x j) = ∑ j, w j * x j := by
  rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun j _ => by simp [send_at]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S A : Type} [Fintype I] [Fintype A]
namespace Fan
variable (F : Fan I S)

def spreadRay (e : A × S) := send I ℤ e.1 (F.ray e.2)

theorem spread_full :
    Submodule.span ℚ (Set.range (castQ (A × I) ∘ F.spreadRay)) = ⊤ := by
  let W := Submodule.span ℚ (Set.range (castQ (A × I) ∘ F.spreadRay))
  have h (i : A) (x : I → ℚ) : send I ℚ i x ∈ W := by
    have ht : ⊤ ≤ W.comap (send I ℚ i) := by
      rw [← F.full,Submodule.span_le]
      rintro _ ⟨s,rfl⟩
      change send I ℚ i (castQ I (F.ray s)) ∈ W
      rw [← send_cast]
      exact Submodule.subset_span ⟨(i,s),rfl⟩
    exact ht (Submodule.mem_top (x:=x))
  apply top_unique
  intro x _
  rw [← send_total x]
  exact W.sum_mem (fun i _ => h _ _)

def spread (A : Type) [Fintype A] : Fan (A × I) (A × S) where
  ray := F.spreadRay
  linear j := F.linear j.2
  unit e := (send_degree F.linear _ e.1).trans (F.unit e.2)
  full := F.spread_full

theorem spread_at (i : A) (s : S) (j : A × I) :
    (F.spread A).ray (i,s) j = if i = j.1 then F.ray s j.2 else 0 := rfl

theorem send_cone (i : A) (x : F.cone) : send I ℤ i x.val ∈ (F.spread A).cone := by
  intro f hf
  rw [send_cast]
  apply x.property (f.comp (send I ℚ i))
  intro s
  have h := hf (i,s)
  change 0 ≤ f (castQ (A × I) (send I ℤ i (F.ray s))) at h
  rw [send_cast] at h
  exact h

def includeAt (i : A) : F.cone →+ (F.spread A).cone where
  toFun x := ⟨send I ℤ i x.val,F.send_cone i x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem include_point (i : A) (s : S) :
    F.includeAt i (F.point s) = (F.spread A).point (i,s) := rfl

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S A : Type} [Fintype I] [Fintype A]
namespace Fan
variable (F : Fan I S)

variable [Fintype S] {K : Type} [Field K] (b : S → K)

def replicate (A : Type) (b : S → K) (e : A × S) := b e.2

theorem spread_grad (χ : (F.spread A).cone → K) (i : A) (j : I) :
    (∑ e, (((F.spread A).ray e (i,j) : K) * replicate A b e) *
      χ ((F.spread A).point e)) =
      ∑ s, ((F.ray s j : K) * b s) * χ (F.includeAt i (F.point s)) := by
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single i]
  · rw [spread_at,ite_eq_left rfl,include_point]
    rfl
  · intro t _ ht
    rw [spread_at,ite_eq_right ht,Int.cast_zero,zero_mul,zero_mul]
  · simp

theorem spread_nd (h : F.ND b) : (F.spread A).ND (replicate A b) := by
  intro χ h₀ h₁ hg e
  let φ (x : F.cone) := χ (F.includeAt e.1 x)
  have hp : φ 0 = 1 := by unfold φ;rw [map_zero,h₀]
  have hm (x y) : φ (x+y) = φ x * φ y := by unfold φ;rw [map_add,h₁]
  exact h φ hp hm (fun j => (F.spread_grad b χ e.1 j).symm.trans (hg (e.1,j))) e.2

theorem spread_residue (b : S → Bar p) (h : F.ND (residue (ink b))) :
    (F.spread A).ND (residue (ink (replicate A b))) :=
  F.spread_nd _ h
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
namespace Spin
variable (R : Spin F)
variable {q d s : ℕ} (b : S → Bar p)

def fixed (b : S → Bar p) (q : ℕ) : Prop := ∀ e, b e ^ q = b e

theorem fixed_pow (h : fixed b q) (s : ℕ) : fixed b (q^s) := by
  intro e
  induction s with
  | zero => simp
  | succ s ih => rw [pow_succ,pow_mul,ih,h]

variable [Fintype S]

def fieldCoeff (hd : 1 ≤ d) (hs : 1 ≤ s) (h : fixed b (p^d)) (e : S) : Ext p d s :=
  ⟨b e,(mem_fqSubfield_of_pos hd hs).mpr (by rw [pow_mul]; exact fixed_pow b h s e)⟩

def fieldVal (F : Fan I S) (hd : 1 ≤ d) (hs : 1 ≤ s) (h : fixed b (p^d))
    (x : Tor I p d s) : Ext p d s :=
  ∑ e, fieldCoeff b hd hs h e * monom x (F.ray e)

theorem fieldVal_eq (hd : 1 ≤ d) (hs : 1 ≤ s) (h : fixed b (p^d)) (x : Tor I p d s) :
    (fieldVal b F hd hs h x).val = splitValue (F:=F) b x := by
  change (FqSubfield p d s).subtype (∑ e, fieldCoeff b hd hs h e * monom x (F.ray e)) = _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => rfl

variable (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B] (N : Model (F.D (ink b)) B)

include ι in
theorem neutral_trace (hd : 1 ≤ d) (hs : 1 ≤ s) (h : fixed b (p^d)) :
    LinearMap.trace ℂ_[p] _ ((neutral F).matrix (ink b) N d ^ s) =
      (-1:ℂ_[p])^Fintype.card I * ∑ x, phaseChar p d s (fieldVal b F hd hs h x) := by
  have he : (neutral F).l ^ s = 1 := one_pow _
  exact (neutral F).trace_sum b ι N hd hs h he _ (fieldVal_eq b hd hs h)

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S A : Type} [Fintype I] [Fintype A] {F : Fan I S}
variable [Fintype S] {d s : ℕ}
namespace Spin

theorem mono_send {K : Type} [Field K] (x : A → I → Kˣ) (a : A) (m : I → ℤ) :
    monom (Function.uncurry x) (send I ℤ a m) = monom (x a) m := by
  change (∏ j : A × I, (x j.1 j.2:K) ^ (send I ℤ a m j)) = ∏ i, (x a i:K) ^ (m i)
  rw [Fintype.prod_prod_type_right]
  refine prod_congr rfl fun i _ => ?_
  simp [send_at]

variable (b : S → Bar p)

omit [Fintype S] [Fintype A] in
theorem rep_fixed {q : ℕ} (h : fixed b q) : fixed (Fan.replicate A b) q := fun e => h e.2

theorem field_spread (hd : 1 ≤ d) (hs : 1 ≤ s) (h : fixed b (p^d)) (x : A → Tor I p d s) :
    fieldVal (Fan.replicate A b) (F.spread A) hd hs (rep_fixed b h) (Function.uncurry x) =
      ∑ i, fieldVal b F hd hs h (x i) := by
  rw [fieldVal,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun e _ => ?_
  change fieldCoeff b hd hs h e * monom (Function.uncurry x) (send I ℤ i (F.ray e)) = _
  rw [mono_send]

theorem sum_spread (F : Fan I S) (A : Type) [Fintype A] (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed b (p^d)) :
    (∑ x, phaseChar p d s (fieldVal (Fan.replicate A b) (F.spread A) hd hs (rep_fixed b h) x)) =
      (∑ x, phaseChar p d s (fieldVal b F hd hs h x)) ^ Fintype.card A := by
  rw [← (Equiv.curry A I (Ext p d s)ˣ).symm.sum_comp]
  have he (x : A → Tor I p d s) :
      phaseChar p d s (fieldVal (Fan.replicate A b) (F.spread A) hd hs (rep_fixed b h)
        ((Equiv.curry A I (Ext p d s)ˣ).symm x)) =
        ∏ i, phaseChar p d s (fieldVal b F hd hs h (x i)) := by
    rw [← basis_sum,← field_spread]
    rfl
  simp only [he]
  rw [← Fintype.prod_sum (fun (_ : A) (x : Tor I p d s) => phaseChar p d s (fieldVal b F hd hs h x))]
  simp

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S A : Type} [Fintype I] [Fintype A] {F : Fan I S}
variable [Fintype S] {d s : ℕ}
namespace Spin

variable (b : S → Bar p) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B] (N : Model (F.D (ink b)) B)
variable {B' : Type} [Fintype B'] (Q : Model ((F.spread A).D (ink (Fan.replicate A b))) B')

include ι in
theorem trace_spread (hd : 1 ≤ d) (hs : 1 ≤ s) (h : fixed b (p^d)) :
    LinearMap.trace ℂ_[p] _ ((neutral (F.spread A)).matrix _ Q d ^ s) =
      (LinearMap.trace ℂ_[p] _ ((neutral F).matrix _ N d ^ s)) ^ Fintype.card A := by
  rw [neutral_trace _ ι Q hd hs (rep_fixed b h),neutral_trace _ ι N hd hs h,
    Fintype.card_prod,mul_pow,← pow_mul,mul_comm (Fintype.card I)]
  congr 1
  convert sum_spread b F A hd hs h using 1
  congr!

variable (R : Spin F) {m : ℕ}

theorem mat_split (h : R.valid b (p^d)) (hl : R.l ^ m = 1) :
    R.matrix (ink b) N d ^ m = (neutral F).matrix (ink b) N (d*m) := by
  rw [R.mat_pow _ _ (R.ink_good b h),matrix,matrix,operator,operator]
  have he : (R.power m).roll p (mainR p) = (neutral F).roll p (mainR p) := by
    apply ContinuousLinearMap.ext
    intro x
    apply WeightedC0.ext
    intro j
    rw [roll_coord,roll_coord]
    apply congrArg
    apply Subtype.ext
    rw [turn_val,turn_val,show (R.power m).l = 1 from hl]
    rfl
  rw [he]

include ι in
theorem mat_spread (hd : 1 ≤ d) (hm : 1 ≤ m) (hs : 1 ≤ s)
    (h : R.valid b (p^d)) (hl : R.l^m = 1) (hc : fixed b (p^(d*m))) :
    LinearMap.trace ℂ_[p] _ ((neutral (F.spread A)).matrix _ Q (d*m) ^ s) =
      (LinearMap.trace ℂ_[p] _ (R.matrix _ N d ^ (m*s))) ^ Fintype.card A := by
  rw [pow_mul,R.mat_split b N h hl,trace_spread b ι N Q (Nat.mul_pos hd hm) hs hc]
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S A : Type} [Fintype I] [Fintype A] {F : Fan I S}
variable [Fintype S] {d s : ℕ}
namespace Spin

theorem exists_fixed (b : S → Bar p) (d : ℕ) : ∃ m, 1 ≤ m ∧ fixed b (p^(d*m)) := by
  choose u hu he using fun e => exists_pow_eq_self_algClosure (b e)
  let v := ∏ e, u e
  have hv : 0 < v := prod_pos fun i _ => hu i
  refine ⟨v,hv,fun e => ?_⟩
  have hd : u e ∣ d*v := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ e)) d
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_mul]
  clear hk
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_mul,ih,he]

theorem fixed_common {U : Type} [Fintype U] (R : Spin F) (b : S → Bar p)
    (a : U → Bar p) (d : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ R.l ^ m = 1 ∧ fixed b (p^(d*m)) ∧ fixed a (p^(d*m)) := by
  obtain ⟨r,hr,h⟩ := exists_fixed (Sum.elim b a) (d*orderOf R.e)
  rw [mul_assoc] at h
  exact ⟨_,Nat.mul_pos (orderOf_pos R.e) hr,by rw [pow_mul,R.periodic,one_pow],
    fun e => h (.inl e),fun e => h (.inr e)⟩

omit [Fintype S] in
theorem ink_period (b : S → Bar p) (h : fixed b (p^d)) :
    (ink b)^(p^d) = ink b := by
  funext e
  apply Subtype.ext
  rw [Pi.pow_apply,Subring.coe_pow]
  exact (teichLift_pow _ _).symm.trans (congrArg (teichLift p) (h e))

end Spin

end

end Toric

end

section
open Finset Filter
open scoped Classical Topology BigOperators

/- Estimate the quadratic interaction between successive copies. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}

def energy (f : A → ℂ) : ℝ := ∑ a, ‖f a‖^2

def transform (M : A → U → ℂ) (f : A → ℂ) (x : U) := ∑ a, f a * M a x

def orth (M : A → U → ℂ) : Prop :=
  ∀ a b, (∑ x, M a x * conj (M b x)) = if a = b then (Fintype.card U:ℂ) else 0

theorem expanded (f : A → ℂ) :
    (energy f:ℂ) = ∑ a, f a * conj (f a) := by
  simp [energy,Complex.mul_conj,Complex.normSq_eq_norm_sq]

omit [Fintype A] in
theorem diag_sum {M : A → U → ℂ} (hM : orth M) (f : A → ℂ) (a b : A) :
    (∑ x, (f a * M a x) * conj (f b * M b x)) =
      if a = b then (Fintype.card U:ℂ) * (f a * conj (f a)) else 0 := by
  have he (x) : (f a * M a x) * conj (f b * M b x) =
      f a * conj (f b) * (M a x * conj (M b x)) := by rw [map_mul]; ring
  simp_rw [he]
  rw [← mul_sum,hM a b]
  split
  · next h => rw [h,mul_comm]
  · rw [mul_zero]

theorem plancherel {M : A → U → ℂ} (hM : orth M) (f : A → ℂ) :
    energy (transform M f) = Fintype.card U * energy f := by
  apply Complex.ofReal_injective
  rw [expanded,Complex.ofReal_mul,expanded,Complex.ofReal_natCast]
  simp only [transform,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [diag_sum hM f]
  simp

theorem restrict_energy {x : A → U} (hx : Function.Injective x) (f : U → ℂ) :
    energy (fun a => f (x a)) ≤ energy f := by
  unfold energy
  rw [← Finset.sum_image (f:=fun t => ‖f t‖^2) hx.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem sum_norm_sq (f : A → ℂ) :
    ‖∑ a, f a‖^2 ≤ Fintype.card A * energy f := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (fun a => ‖f a‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa [energy] using h

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}

def term (f : Fin (k+1) → A → ℂ) (M : A → A → ℂ) (z : Fin (k+1) → A) :=
  (∏ i, f i (z i)) * ∏ i : Fin k, M (z i.castSucc) (z i.succ)

def path (f : Fin (k+1) → A → ℂ) (M : A → A → ℂ) : ℂ :=
  ∑ z, term f M z

def next (f : Fin (k+2) → A → ℂ) (M : A → A → ℂ) (i : Fin (k+1)) (a : A) :=
  f i.succ a * (if i = 0 then transform M (f 0) a else 1)

omit [Fintype A] in
theorem step_term (f : Fin (k+2) → A → ℂ) (M : A → A → ℂ) (z : Fin (k+1) → A) (a : A) :
    term f M (Fin.cons a z) = f 0 a * M a (z 0) * term (fun i => f i.succ) M z := by
  unfold term
  conv_lhs =>
    lhs; rw [Fin.prod_univ_succ]
  conv_lhs =>
    rhs; rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_castSucc]
  ring

theorem step_path (f : Fin (k+2) → A → ℂ) (M : A → A → ℂ) :
    path f M = path (next f M) M := by
  unfold path
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+2) => A)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  change ∑ a, term f M (Fin.cons a z) = _
  simp_rw [step_term]
  rw [← sum_mul]
  unfold term next
  rw [prod_mul_distrib,Fintype.prod_eq_single 0 (f:=fun i : Fin (k+1) =>
    if i = 0 then transform M (f 0) (z i) else 1) (fun i hi => ite_eq_right hi)]
  simp only [↓reduceIte,transform]
  ring

theorem path_zero (f : Fin 1 → A → ℂ) (M : A → A → ℂ) :
    path f M = ∑ a, f 0 a := by
  unfold path
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => A)), Fintype.sum_prod_type]
  simp [term]

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}

theorem norm_recurrence {M : A → U → ℂ} (hM : orth M)
    {x : A → U} (hx : Function.Injective x) (f : Fin (k+1) → A → ℂ)
    (hf : ∀ i, i ≠ 0 → ∀ a, ‖f i a‖ ≤ 1) :
    ‖path f (fun a b => M a (x b))‖^2 ≤
      (Fintype.card A:ℝ) * ((Fintype.card U:ℝ)^k * energy (f 0)) := by
  induction k with
  | zero =>
    rw [path_zero, pow_zero,one_mul]
    exact sum_norm_sq _
  | succ k ih =>
    let T := fun a b => M a (x b)
    have he : energy (next f T 0) ≤ Fintype.card U * energy (f 0) := by
      rw [← plancherel hM]
      refine le_trans ?_ (restrict_energy hx _)
      apply Finset.sum_le_sum
      intro a _
      apply pow_le_pow_left₀ (norm_nonneg _)
      simp only [next,↓reduceIte,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hf _ (Fin.succ_ne_zero _) _)
    have hg (i : Fin (k+1)) (hi : i ≠ 0) (a : A) : ‖next f T i a‖ ≤ 1 := by
      rw [next, ite_eq_right hi,mul_one]
      exact hf _ (Fin.succ_ne_zero _) _
    rw [step_path,pow_succ _ k,mul_assoc (_^k:ℝ)]
    exact (ih (next f T) hg).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))

theorem norm_path {M : A → U → ℂ} (hM : orth M)
    {x : A → U} (hx : Function.Injective x) (f : Fin (k+1) → A → ℂ)
    (hf : ∀ i a, ‖f i a‖ ≤ 1) :
    ‖path f (fun a b => M a (x b))‖ ≤ Real.sqrt (Fintype.card U)^(k+2) := by
  have ha : (Fintype.card A:ℝ) ≤ Fintype.card U :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective _ hx)
  have he : energy (f 0) ≤ (Fintype.card U:ℝ) := by
    refine le_trans ?_ ha
    unfold energy
    refine (sum_le_card_nsmul _ _ 1 (fun a _ =>
      pow_le_one₀ (norm_nonneg _) (hf 0 a))).trans ?_
    simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  refine (norm_recurrence hM hx f (fun i _ => hf i)).trans ?_
  have h0 : 0 ≤ energy (f 0) := sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    (by positivity)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}
variable {K I : Type} [Field K] [Fintype K] [Fintype I] {ψ : AddChar K ℂ}

omit [Fintype A] [Fintype K] in
theorem on_sum (ψ : AddChar K ℂ) (s : Finset A) (f : A → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,ψ.map_add_eq_mul,ih]

omit [Fintype A] in
theorem shift_zero (hψ : ψ ≠ 1) {h : K} (hh : h ≠ 0) {x : I → K} (hx : x ≠ 0) :
    ∑ y : I → K, ψ (h*(x ⬝ᵥ y)) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := not_forall.mp (fun H => hx (funext H))
  obtain ⟨a,ha⟩ : ∃ a, ψ a ≠ 1 := not_forall.mp (fun H => hψ (AddChar.ext _ _ H))
  let u : I → K := Pi.single i (a/(h*x i))
  have hu : h*(x ⬝ᵥ u) = a := by
    rw [dotProduct_single, ← mul_assoc,mul_div_cancel₀ _ (mul_ne_zero hh hi)]
  let f := fun y => ψ (h * (x ⬝ᵥ y))
  have ht : ψ a * ∑ y, f y = ∑ y, f y := by
    rw [mul_sum]
    refine Fintype.sum_bijective (fun y => u + y) (AddGroup.addLeft_bijective _) _ _ ?_
    intro y
    unfold f
    rw [dotProduct_add,mul_add,hu,ψ.map_add_eq_mul]
  exact (mul_eq_zero.mp (show (ψ a - 1) * ∑ y, f y = 0 by
    rw [sub_mul,one_mul,ht,sub_self])).resolve_left (sub_ne_zero.mpr ha)

omit [Fintype A] in
theorem dot_orth (hψ : ψ ≠ 1) {h : K} (hh : h ≠ 0)
    {x : A → I → K} (hx : Function.Injective x) :
    orth (fun a y => ψ (h * (x a ⬝ᵥ y))) := by
  intro a b
  have he (y : I → K) : ψ (h*(x a ⬝ᵥ y)) * conj (ψ (h*(x b ⬝ᵥ y))) =
      ψ (h*((x a-x b) ⬝ᵥ y)) := by
    rw [sub_dotProduct,mul_sub,sub_eq_add_neg,ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
  simp_rw [he]
  split
  · next h => simp [h]
  · next h => exact shift_zero hψ hh (sub_ne_zero.mpr (hx.ne h))

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open scoped ComplexConjugate

namespace PhasePath
variable {A U : Type} [Fintype A] [Fintype U] {k : ℕ}
variable {K I : Type} [Field K] [Fintype K] [Fintype I] {ψ : AddChar K ℂ}

def chain (x : A → I → K) (z : Fin (k+1) → A) :=
  ∑ i : Fin k, x (z i.castSucc) ⬝ᵥ x (z i.succ)

def combined (F D : Fin (k+1) → A → K) (x : A → I → K) (z : Fin (k+1) → A) (h : K) :=
  (∑ i, F i (z i)) + h * ((∑ i, D i (z i)) + chain x z)

theorem phase_bound (hψ : ψ ≠ 1) {h : K} (hh : h ≠ 0)
    {x : A → I → K} (hx : Function.Injective x) (F D : Fin (k+1) → A → K) :
    ‖∑ z, ψ (combined F D x z h)‖ ≤ (Real.sqrt (Fintype.card K)^Fintype.card I)^(k+2) := by
  let f := fun (i : Fin (k+1)) a => ψ (F i a + h*D i a)
  have he : (∑ z, ψ (combined F D x z h)) =
      path f (fun a b => ψ (h*(x a ⬝ᵥ x b))) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold term f combined chain
    rw [mul_add,← add_assoc,mul_sum,← sum_add_distrib,mul_sum,ψ.map_add_eq_mul,on_sum,on_sum]
  have hq : Real.sqrt (Fintype.card (I → K)) =
      Real.sqrt (Fintype.card K)^Fintype.card I := by
    rw [Fintype.card_fun,Nat.cast_pow]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (Fintype.card K)^Fintype.card I),
      ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  rw [he,← hq]
  exact norm_path (dot_orth hψ hh hx) hx f fun _ _ => (AddChar.norm_apply _ _).le

theorem combined_bound (hψ : ψ ≠ 1)
    {x : A → I → K} (hx : Function.Injective x) (F D : Fin (k+1) → A → K) :
    ‖∑ h : Kˣ, ∑ z, ψ (combined F D x z h)‖ ≤
      (Fintype.card K:ℝ) * (Real.sqrt (Fintype.card K)^Fintype.card I)^(k+2) := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun h _ => phase_bound hψ h.ne_zero hx F D)).trans ?_
  rw [nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Fintype.card_le_of_injective _ Units.val_injective)) (by positivity)

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Cardinal

theorem dense_size {A B : Type} [MetricSpace B] {f : A → B} (hd : DenseRange f)
    (ha : Cardinal.mk A ≤ continuum) : Cardinal.mk B ≤ continuum := by
  have hex (b : B) : ∃ u : ℕ → A, Tendsto (f ∘ u) atTop (𝓝 b) := by
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (hd b)
    choose u hu using hx
    exact ⟨u, (show f ∘ u = x from funext hu).symm ▸ ht⟩
  choose u hu using hex
  have hi : Function.Injective u := by
    intro b c he
    have ht := hu b
    rw [he] at ht
    exact tendsto_nhds_unique ht (hu c)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right ha).trans_eq continuum_power_aleph0

theorem cp_card (p : ℕ) [Fact p.Prime] : Cardinal.mk ℂ_[p] = continuum := by
  have hq : Cardinal.mk ℚ_[p] ≤ continuum :=
    dense_size (Padic.denseRange_ratCast _) (mk_le_aleph0.trans aleph0_le_continuum)
  have ha : Cardinal.mk (PadicAlgCl p) ≤ continuum :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le hq aleph0_le_continuum)
  exact le_antisymm (dense_size UniformSpace.Completion.denseRange_coe ha)
    (continuum_le_cardinal_of_nontriviallyNormedField _)

theorem cp_equiv (p : ℕ) [Fact p.Prime] : Nonempty (ℂ_[p] ≃+* ℂ) := by
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [cp_card]
    exact aleph0_lt_continuum
  · rw [← Cardinal.eq,cp_card,Cardinal.mk_complex]

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
variable {q k N d r : ℕ} {z : ℂ}

def phased (k N Q : ℕ) (w : ℂ) : Prop :=
  ∃ (K A I : Type) (_ : Field K) (_ : Fintype K) (_ : Fintype A) (_ : Fintype I)
    (ψ : AddChar K ℂ) (x : A → I → K) (F D : Fin (k+1) → A → K),
    Fintype.card K = Q ∧ Fintype.card I = N ∧ ψ ≠ 1 ∧ Function.Injective x ∧
    ‖w‖ = ‖∑ h : Kˣ, ∑ u, ψ (combined F D x u h)‖

theorem phased.bound {Q : ℕ} (h : phased k N Q z) :
    ‖z‖ ≤ (Q:ℝ) * (Real.sqrt Q^N)^(k+2) := by
  obtain ⟨K,A,I,_,_,_,_,ψ,x,F,D,rfl,rfl,hψ,hx,he⟩ := h
  rw [he]
  exact combined_bound hψ hx F D

def captures (q N k : ℕ) (z : ℂ) : Prop :=
  ∃ d r : ℕ, 0 < d ∧ ∃ (eig : Fin r → ℂ) (i : Fin r), eig i = z^((k+1)*d) ∧
    ∀ s : ℕ, 1 ≤ s → phased k N (q^(d*s)) (powers eig s)

theorem sqrt_pow (q : ℝ) (e : ℕ) (hq : 0 ≤ q) :
    Real.sqrt (q^e) = (Real.sqrt q)^e := by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← pow_mul, Nat.mul_comm, pow_mul,Real.sq_sqrt hq]

theorem rearrange (q : ℝ) (hq : 0 ≤ q) (d N k : ℕ) :
    q^d * (Real.sqrt (q^d)^N)^(k+2) = (q * (Real.sqrt q^N)^(k+2))^d := by
  rw [sqrt_pow _ _ hq,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  congr 2
  ring

theorem captures.bound (hq : 0 < q) (h : captures q N k z) :
    ‖z‖^(k+1) ≤ q * (Real.sqrt q^N)^(k+2) := by
  obtain ⟨d,r,hd,eig,i,hi,ht⟩ := h
  have hh (s : ℕ) (hs : 1 ≤ s) :
      ‖powers eig s‖ ≤ 1 * (((q:ℝ)*(Real.sqrt q^N)^(k+2))^d)^s := by
    rw [one_mul,← pow_mul,← rearrange q (by positivity)]
    simpa only [Nat.cast_pow] using (ht s hs).bound
  have hw := positive_poles (by norm_num) (by positivity) hh i
  rw [hi,norm_pow,pow_mul] at hw
  exact le_of_pow_le_pow_left₀ hd.ne' (by positivity) hw

theorem tensor_bound (hq : 0 < q) (h : ∀ k, captures q N k z) :
    ‖z‖ ≤ Real.sqrt q^N := by
  by_contra! hh
  have hw := one_lt_div (show 0 < Real.sqrt q^N by positivity) |>.2 hh
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((q:ℝ)*Real.sqrt q^N) hw
  have he := hk.trans_le (pow_le_pow_right₀ hw.le (Nat.le_succ k))
  rw [div_pow,lt_div_iff₀ (by positivity)] at he
  have hb := (h k).bound hq
  rw [show k+2 = 1+(k+1) by omega, pow_add _ 1, pow_one,← mul_assoc] at hb
  exact he.not_ge hb

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Module
open scoped QuotientGroup

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable {T : Module.End K V} {S : Module.End K W}

theorem shifted {a : K} :
    T.HasEigenvalue a ↔ ¬Function.Injective ((T - a • LinearMap.id) : Module.End K V) := by
  rw [← LinearMap.ker_eq_bot,Module.End.hasEigenvalue_iff,Module.End.eigenspace_def]
  rfl

theorem eigen_up [FiniteDimensional K V] [FiniteDimensional K W]
    (π : V →ₗ[K] W) (hp : Function.Surjective π)
    (h : ∀ x, π (T x) = S (π x)) {a : K} (ha : S.HasEigenvalue a) : T.HasEigenvalue a := by
  rw [shifted,LinearMap.injective_iff_surjective] at ha ⊢
  intro ht
  apply ha
  intro w
  obtain ⟨x,rfl⟩ := hp w
  obtain ⟨y,hy⟩ := ht x
  refine ⟨π y, ?_⟩
  have he := congrArg π hy
  simpa only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,h] using he

theorem powers_up (π : V →ₗ[K] W) (h : ∀ x, π (T x) = S (π x)) (n : ℕ) (x : V) :
    π ((T^n) x) = (S^n) (π x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,ih]

theorem trace_split [FiniteDimensional K V] [FiniteDimensional K W]
    (π : V →ₗ[K] W) (hp : Function.Surjective π)
    (h : ∀ x, π (T x) = S (π x)) {a : K}
    (he : ∀ x, π x = 0 → T x = a • x) (m : ℕ) :
    LinearMap.trace K V (T^m) = (a^m) * (finrank K V - (finrank K W:K)) +
      LinearMap.trace K W (S^m) := by
  obtain ⟨i,hi⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hi' (w) : π (i w) = w := DFunLike.congr_fun hi w
  have hx (x) (hx : π x = 0) : (T^m) x = a^m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,he x hx,pow_succ,mul_smul]
  have hd : T^m = (a^m) • LinearMap.id - (a^m) • i.comp π + (T^m).comp (i.comp π) := by
    ext x
    have hu := hx (x - i (π x)) (by rw [map_sub,hi',sub_self])
    simp only [map_sub,smul_sub] at hu
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.id_apply,LinearMap.comp_apply]
    exact (sub_eq_iff_eq_add.mp hu)
  have hc : π.comp ((T^m).comp i) = S^m := by
    ext x
    simp only [LinearMap.comp_apply,powers_up π h,hi']
  rw [hd,map_add,map_sub,map_smul,map_smul,LinearMap.trace_id,
    LinearMap.trace_comp_comm' π i,hi,LinearMap.trace_id,
    ← LinearMap.comp_assoc,LinearMap.trace_comp_comm' π _,hc,smul_eq_mul,smul_eq_mul,mul_sub]

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Module
open scoped QuotientGroup

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem log_spectrum [IsAlgClosed K] (n : ℕ) :
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (_ : finrank K E = n) (T : Module.End K E),
    ∃ α : Fin n → K, (∀ a, T.HasEigenvalue a ↔ ∃ i, α i = a) ∧
      ∀ m : ℕ, LinearMap.trace K E (T^m) = ∑ i, α i ^ m := by
  induction n with
  | zero =>
    intro E _ _ _ he T
    have : Subsingleton E := Module.finrank_zero_iff.mp he
    refine ⟨Fin.elim0,fun a => ?_,fun m => ?_⟩
    · rw [shifted]
      simp
      exact fun _ _ _ => Subsingleton.elim _ _
    · have hx : T^m = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
      simp [hx]
  | succ n ih =>
    intro E _ _ _ he T
    have : Nontrivial E := Module.finrank_pos_iff.mp (show 0 < finrank K E by omega)
    obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v,hv,hv'⟩ := ha.exists_hasEigenvector
    have hvT : T v = a • v := Module.End.mem_eigenspace_iff.mp hv
    let L : Submodule K E := Submodule.span K {v}
    have hl (x : E) (hx : x ∈ L) : T x = a • x := by
      obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul,hvT,smul_comm]
    have hL : L ≤ L.comap T := fun x hx => show T x ∈ L by rw [hl x hx]; exact L.smul_mem a hx
    let π := L.mkQ
    have hs : Function.Surjective π := L.mkQ_surjective
    let S : Module.End K (E ⧸ L) := L.mapQ L T hL
    have hS (x : E) : π (T x) = S (π x) := rfl
    have hdim : finrank K (E ⧸ L) = n := by
      have hn := L.finrank_quotient_add_finrank
      have hv1 : finrank K L = 1 := finrank_span_singleton hv'
      omega
    obtain ⟨β,hβ,ht⟩ := ih (E ⧸ L) hdim S
    have hk (x : E) (hx : π x = 0) : T x = a • x := hl x (Submodule.Quotient.mk_eq_zero L |>.mp hx)
    refine ⟨Fin.cons a β,fun b => ⟨?_,?_⟩,fun m => ?_⟩
    · intro hb
      obtain ⟨x,hx,hx'⟩ := hb.exists_hasEigenvector
      have hxT : T x = b • x := Module.End.mem_eigenspace_iff.mp hx
      by_cases hpx : π x = 0
      · exact ⟨0, by rw [Fin.cons_zero]; exact smul_left_injective K hx' ((hk x hpx).symm.trans hxT)⟩
      have hsb : S.HasEigenvalue b := by
        rw [Module.End.hasEigenvalue_iff]
        intro h0
        have hvx : π x ∈ S.eigenspace b := Module.End.mem_eigenspace_iff.mpr
          (by rw [← hS,hxT,map_smul])
        rw [h0,Submodule.mem_bot] at hvx
        exact hpx hvx
      obtain ⟨i,hi⟩ := (hβ b).mp hsb
      exact ⟨i.succ,by rw [Fin.cons_succ,hi]⟩
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero]; exact ha
      | succ i =>
        rw [Fin.cons_succ]
        exact eigen_up π hs hS ((hβ _).mpr ⟨i,rfl⟩)
    · rw [trace_split π hs hS hk,he,hdim,ht,Fin.sum_univ_succ]
      simp

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Module
open scoped QuotientGroup

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Polynomial

variable {A B : Type} [Fintype A] [Fintype B] {x : A → K} {y : B → K}

theorem eval_equal (h : ∀ s : ℕ, 1 ≤ s → (∑ i, x i ^ s) = ∑ j, y j ^ s) (P : K[X]) :
    (∑ i, x i * P.eval (x i)) = ∑ j, y j * P.eval (y j) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [eval_add,mul_add,sum_add_distrib,hp,hq]
  | monomial n a =>
    have he (z : K) : z * (monomial n a).eval z = a*z^(n+1) := by
      rw [eval_monomial,pow_succ]
      ring
    simp_rw [he]
    rw [← mul_sum,← mul_sum,h _ (by omega)]

theorem sum_contains [CharZero K] (h : ∀ s : ℕ, 1 ≤ s → (∑ i, x i ^ s) = ∑ j, y j ^ s)
    (i : A) (hi : x i ≠ 0) : ∃ j, y j = x i := by
  by_contra! hn
  let s := (univ.image x ∪ univ.image y).erase (x i)
  let P := ∏ a ∈ s, (X - C a)
  have hp (z : K) (hz : z ∈ s) : P.eval z = 0 := by
    unfold P
    rw [eval_prod]
    exact prod_eq_zero hz (by simp)
  have hy (j : B) : P.eval (y j) = 0 :=
    hp _ (mem_erase.mpr ⟨hn j, mem_union_right _ (mem_image_of_mem _ (mem_univ _))⟩)
  have hx (l : A) : x l * P.eval (x l) =
      if x l = x i then x i * P.eval (x i) else 0 := by
    split
    · next h => rw [h]
    · next h => rw [hp _ (mem_erase.mpr
        ⟨h, mem_union_left _ (mem_image_of_mem _ (mem_univ _))⟩),mul_zero]
  have hc := eval_equal h P
  rw [Finset.sum_congr rfl (fun i _ => hx i)] at hc
  simp only [hy,mul_zero,sum_const_zero,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul] at hc
  have hc' : (univ.filter fun l => x l = x i).card ≠ 0 :=
    card_ne_zero.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hne : P.eval (x i) ≠ 0 := by
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun z hz => ?_
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (mem_erase.mp hz).1.symm
  exact mul_ne_zero (by exact_mod_cast hc') (mul_ne_zero hi hne) hc

theorem power_contains [CharZero K] {k : ℕ}
    (h : ∀ s : ℕ, 1 ≤ s → (∑ i, x i ^ s)^k = ∑ j, y j ^ s)
    (i : A) (hi : x i ≠ 0) : ∃ j, y j = x i ^ k := by
  let f (v : Fin k → A) := ∏ i, x (v i)
  have hf (s : ℕ) (hs : 1 ≤ s) : (∑ v, f v ^ s) = ∑ j, y j ^ s := by
    rw [← h s hs]
    have ht := Fintype.prod_sum (fun (_ : Fin k) (i : A) => x i ^ s)
    rw [prod_const,card_univ,Fintype.card_fin] at ht
    rw [ht]
    exact Finset.sum_congr rfl fun v _ => by rw [← prod_pow]
  simpa [f] using sum_contains hf (fun _ => i) (prod_ne_zero_iff.mpr (fun _ _ => hi))

end PhasePath

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

namespace PhasePath
open Module
open scoped QuotientGroup

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable [IsAlgClosed K] [CharZero K]
variable [FiniteDimensional K V] [FiniteDimensional K W]
variable {T : Module.End K V} {S : Module.End K W} {a : K} {q N k d : ℕ}

theorem tensor_eigen (ha : T.HasEigenvalue a) (h0 : a ≠ 0)
    (he : ∀ s : ℕ, 1 ≤ s → LinearMap.trace K W (S^s) =
      (LinearMap.trace K V (T^(d*s)))^(k+1)) :
    S.HasEigenvalue (a^((k+1)*d)) := by
  obtain ⟨α,hα,ht⟩ := log_spectrum _ V rfl (T^d)
  obtain ⟨β,hβ,hs⟩ := log_spectrum _ W rfl S
  obtain ⟨i,hi⟩ := (hα _).mp (ha.pow d)
  have h (s : ℕ) (h1 : 1 ≤ s) : (∑ i, α i ^ s)^(k+1) = ∑ j, β j ^ s := by
    rw [← ht,← hs,he s h1,pow_mul]
  have hu := power_contains h i (hi.symm ▸ pow_ne_zero d h0)
  rw [hi,← pow_mul,Nat.mul_comm] at hu
  exact (hβ _).mpr hu

def link (ι : K →+* ℂ) (q N k : ℕ) (T : Module.End K V) : Prop :=
  ∃ d : ℕ, 0 < d ∧
  ∃ (U W : Type) (_ : AddCommGroup U) (_ : AddCommGroup W) (_ : Module K U)
    (_ : Module K W) (_ : FiniteDimensional K U) (_ : FiniteDimensional K W)
    (R : Module.End K U) (S : Module.End K W) (π : U →ₗ[K] W),
    Function.Surjective π ∧ (∀ x, π (R x) = S (π x)) ∧
    (∀ s : ℕ, 1 ≤ s → LinearMap.trace K W (S^s) =
      (LinearMap.trace K V (T^(d*s)))^(k+1)) ∧
    ∀ s : ℕ, 1 ≤ s → phased k N (q^(d*s)) (ι (LinearMap.trace K U (R^s)))

theorem link.capture {ι : K →+* ℂ} (h : link ι q N k T) (ha : T.HasEigenvalue a) (h0 : a ≠ 0) :
    captures q N k (ι a) := by
  obtain ⟨d,hd,U,E,_,_,_,_,_,_,R,S,π,hp,hr,ht,hs⟩ := h
  have hm := eigen_up π hp hr (tensor_eigen ha h0 ht)
  obtain ⟨α,hα,he⟩ := log_spectrum _ U rfl R
  obtain ⟨i,hi⟩ := (hα _).mp hm
  refine ⟨d,finrank K U,hd,(fun i => ι (α i)),i,by simp only [hi,map_pow],?_⟩
  intro s h1
  have hu : powers (fun i => ι (α i)) s = -ι (LinearMap.trace K U (R^s)) := by
    rw [he,map_sum,← sum_neg_distrib]
    simp only [powers,map_pow]
  obtain ⟨A,B,I,_,_,_,_,ψ,x,F,D,hq,hN,hψ,hx,hc⟩ := hs s h1
  exact ⟨A,B,I,_,_,_,_,ψ,x,F,D,hq,hN,hψ,hx,by rw [hu,norm_neg,hc]⟩

theorem linked_bound (ι : K →+* ℂ) (hq : 0 < q) (h : ∀ k, link ι q N k T) :
    ‖ι (LinearMap.trace K V T)‖ ≤ (finrank K V:ℝ) * Real.sqrt q^N := by
  obtain ⟨α,hα,he⟩ := log_spectrum _ V rfl T
  have ht := he 1
  simp only [pow_one] at ht
  rw [ht,map_sum]
  have hβ (i) : ‖ι (α i)‖ ≤ Real.sqrt q^N := by
    by_cases hz : α i = 0
    · rw [hz,map_zero,norm_zero]; positivity
    exact tensor_bound hq fun k => (h k).capture ((hα _).mpr ⟨i,rfl⟩) hz
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => hβ i)).trans_eq
    (by rw [nsmul_eq_mul,card_univ,Fintype.card_fin]))

end PhasePath

end

end

section
open Finset
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S]
namespace Fan
variable (F : Fan I S) (a : I → S) (k : ℕ)

abbrev Copies (S : Type) (k : ℕ) := Fin (k+1) × S
abbrev Links (I S : Type) (k : ℕ) := Copies S k ⊕ Fin k × I
abbrev Pieces (I S : Type) (k : ℕ) := Copies S k ⊕ Links I S k

def left (a : I → S) (k : ℕ) : Links I S k → Copies S k :=
  Sum.elim id (fun t => (t.1.castSucc,a t.2))

def right (a : I → S) (k : ℕ) : Links I S k → Copies S k :=
  Sum.elim id (fun t => (t.1.succ,a t.2))

instance link_nonempty [Nonempty S] : Nonempty (Links I S k) := ⟨.inl (0,Classical.arbitrary S)⟩

def stack [Nonempty S] : Fan (Option (Fin (k+1) × I)) (Pieces I S k) :=
  (F.spread (Fin (k+1))).raise (left a k) (right a k)

def stackFace [Nonempty S] : Face (F.spread (Fin (k+1))) (F.stack a k) :=
  (F.spread (Fin (k+1))).baseFace (left a k) (right a k)

def paint (I : Type) (b : S → Bar p) (c : Copies S k → Bar p) : Pieces I S k → Bar p :=
  Sum.elim (replicate _ b) (Sum.elim c (fun _ => 1))

def marking (F : Fan I S) (a : I → S) : Prop :=
  ∀ (x y : AddChar (I → ℤ) (Bar p)), (∀ i, x (F.ray (a i)) = y (F.ray (a i))) → x = y

def goodPath [Nonempty S] (b : S → Bar p) : Prop :=
  ∀ k : ℕ, ∃ c : Copies S k → Bar p, (F.stack a k).ND (residue (ink (paint k I b c)))

end Fan

end

/- Adjoin the quadratic terms with a single common auxiliary coordinate. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {K : Type} [Field K]

def capTor (h : Kˣ) (x : I → Kˣ) (i : Option I) := i.elim h x

def glueTor (A I K : Type) [Field K] : (Kˣ × (A → I → Kˣ)) ≃ (Option (A × I) → Kˣ) where
  toFun z := capTor z.1 (Function.uncurry z.2)
  invFun x := (x none,fun i j => x (some (i,j)))
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

variable [Fintype I]

theorem cap_monom (h : Kˣ) (x : I → Kˣ) (m : I → ℤ) (r : ℤ) :
    monom (capTor h x) (attach m r) = (h:K)^r * monom x m := by
  change (∏ j : Option I, (capTor h x j:K) ^ (attach m r j)) = _
  rw [Fintype.prod_option]
  simp only [(attach_at m r).1,(attach_at m r).2]
  rfl

theorem cap_pad (h : Kˣ) (x : I → Kˣ) (m : I → ℤ) :
    monom (capTor h x) (pad I ℤ m) = monom x m := by
  simpa only [attach,zero_smul,add_zero,zpow_zero,one_mul] using cap_monom h x m 0

theorem cap_quad (h : Kˣ) (x : I → Kˣ) (m n : I → ℤ) :
    monom (capTor h x) (attach (m+n) 1) = (h:K) * (monom x m * monom x n) := by
  rw [cap_monom,zpow_one,AddChar.map_add_eq_mul]

variable {S : Type} (F : Fan I S) (a : I → S) {d s : ℕ}

def markCoord (x : Tor I p d s) (i : I) := monom x (F.ray (a i))

theorem mark_inj (ha : Fan.marking (p:=p) F a) :
    Function.Injective (markCoord (p:=p) (d:=d) (s:=s) F a) := by
  intro x y h
  apply torChar_inj
  exact ha _ _ (fun i => congrArg Subtype.val (congrFun h i))

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

omit [Fintype S] [Nonempty S] [Fintype I] in
theorem color_fixed (h : fixed (paint k I b c) (p^d)) : fixed b (p^d) :=
  fun e => h (.inl (0,e))

def squares (i : Fin (k+1)) (x : Tor I p d s) : Ext p d s :=
  ∑ e, fieldCoeff (paint k I b c) hd hs h (.inr (.inl (i,e))) * monom x (F.ray e) ^ 2

def weightedRay (x : Tor (Option (Fin (k+1) × I)) p d s) (e : Pieces I S k) :=
  fieldCoeff (paint k I b c) hd hs h e * monom x ((F.stack a k).ray e)

variable (z : (Ext p d s)ˣ) (x : Fin (k+1) → Tor I p d s)

omit [Fintype S] in
theorem old_part (i : Fin (k+1)) (e : S) :
    weightedRay F a b c hd hs h (capTor z (Function.uncurry x)) (.inl (i,e)) =
      fieldCoeff b hd hs (color_fixed b c h) e * monom (x i) (F.ray e) := by
  change fieldCoeff b hd hs (color_fixed b c h) e *
    monom (capTor z (Function.uncurry x)) (pad _ ℤ (send I ℤ i (F.ray e))) = _
  rw [cap_pad,mono_send]

omit [Fintype S] in
theorem square_part (i : Fin (k+1)) (e : S) :
    weightedRay F a b c hd hs h (capTor z (Function.uncurry x)) (.inr (.inl (i,e))) =
      z.val * (fieldCoeff (paint k I b c) hd hs h (.inr (.inl (i,e))) * monom (x i) (F.ray e) ^ 2) := by
  rw [weightedRay]
  change _ * monom (capTor z (Function.uncurry x))
    (attach (send I ℤ i (F.ray e) + send I ℤ i (F.ray e)) 1) = _
  rw [cap_quad,mono_send,sq,mul_left_comm]

omit [Fintype S] in
theorem cross_part (i : Fin k) (j : I) :
    weightedRay F a b c hd hs h (capTor z (Function.uncurry x)) (.inr (.inr (i,j))) =
      z.val * (markCoord F a (x i.castSucc) j * markCoord F a (x i.succ) j) := by
  have he : fieldCoeff (paint k I b c) hd hs h (.inr (.inr (i,j))) = 1 := Subtype.ext rfl
  rw [weightedRay,he,one_mul]
  change monom (capTor z (Function.uncurry x))
    (attach (send I ℤ i.castSucc (F.ray (a j)) + send I ℤ i.succ (F.ray (a j))) 1) = _
  rw [cap_quad,mono_send,mono_send]
  rfl
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

theorem evaluation (z : (Ext p d s)ˣ) (x : Fin (k+1) → Tor I p d s) :
    fieldVal (paint k I b c) (F.stack a k) hd hs h (capTor z (Function.uncurry x)) =
      combined (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h))
      (squares F b c hd hs h) (markCoord F a) x z := by
  change (∑ e, weightedRay F a b c hd hs h (capTor z (Function.uncurry x)) e) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type,old_part,square_part,cross_part,combined,squares,chain,
    dotProduct,mul_add,Finset.mul_sum,fieldVal]

def castPhase (ι : ℂ_[p] ≃+* ℂ) (d s : ℕ) :
    AddChar (Ext p d s) ℂ where
  toFun x := ι (phaseChar p d s x)
  map_zero_eq_one' := by rw [AddChar.map_zero_eq_one,map_one]
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul,map_mul]

theorem nontriv (ι : ℂ_[p] ≃+* ℂ) (d s : ℕ) : castPhase ι d s ≠ 1 := by
  intro he
  have hn : phaseChar p d s ≠ 1 := canonicalAddChar_ne_one _ _ _ _ dworkTheta_one_ne_one
  refine hn (AddChar.ext _ _ (fun x => ι.injective ?_))
  have hx : ι (phaseChar p d s x) = 1 := DFunLike.congr_fun he x
  rw [hx]
  exact (map_one ι).symm

end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {d s k : ℕ} (F : Fan I S) (a : I → S) (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (c : Copies S k → Bar p) (hd : 1 ≤ d) (hs : 1 ≤ s)
    (h : fixed (paint k I b c) (p^d))

variable (ι : ℂ_[p] ≃+* ℂ)

theorem stack_sum :
    ι (∑ x, phaseChar p d s (fieldVal (paint k I b c) (F.stack a k) hd hs h x)) =
      ∑ z : (Ext p d s)ˣ, ∑ x, castPhase ι d s
        (combined (fun _ : Fin (k+1) => fieldVal b F hd hs (color_fixed b c h))
          (squares F b c hd hs h) (markCoord F a) x z) := by
  rw [map_sum,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_bijective _ (glueTor (Fin (k+1)) I (Ext p d s)).bijective
  rintro ⟨z,x⟩
  exact congrArg (fun y => ι (phaseChar p d s y)) (evaluation F a b c hd hs h z x).symm

include hd hs h in
theorem phased_trace (ha : F.marking (p:=p) a) {B : Type} [Fintype B]
    (N : Model ((F.stack a k).D (ink (paint k I b c))) B) :
    phased k (Fintype.card I) (p^(d*s)) (ι (LinearMap.trace ℂ_[p] _
      ((neutral (F.stack a k)).matrix _ N d ^ s))) := by
  refine ⟨Ext p d s,Tor I p d s,I,inferInstance,inferInstance,inferInstance,inferInstance,
    castPhase ι d s,markCoord F a,(fun _ => fieldVal b F hd hs (color_fixed b c h)),
    squares F b c hd hs h,card_fqSubfield p d s hd hs,rfl,nontriv ι d s,mark_inj F a ha,?_⟩
  rw [neutral_trace _ ι N hd hs h,map_mul,map_pow,map_neg,map_one,
    norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  congr 1
  convert stack_sum F a b c hd hs h ι using 1
  all_goals congr!
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem stack_link (hd : 1 ≤ d) (h : R.valid b (p^d))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodPath a b) (k : ℕ) :
    link ι.toRingHom (p^d) (Fintype.card I) k (R.matrix _ N d) := by
  obtain ⟨c,hc⟩ := hc k
  obtain ⟨m,hm,hl,hb,hf⟩ := fixed_common R b (paint k I b c) d
  obtain ⟨B₁,h₁,_,⟨P⟩⟩ := (F.stack a k).model (ink (paint k I b c)) hc
  obtain ⟨B₂,h₂,_,⟨Q⟩⟩ := (F.spread (Fin (k+1))).model (ink (replicate (Fin (k+1)) b))
    (F.spread_residue b hn)
  obtain ⟨π,hπ,he⟩ := (F.stackFace a k).projection (ink (paint k I b c)) (ink_period _ hf) P Q
  refine ⟨m,hm,(B₁ → ℂ_[p]),(B₂ → ℂ_[p]),inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,(neutral (F.stack a k)).matrix _ P (d*m),
    (neutral (F.spread (Fin (k+1)))).matrix _ Q (d*m),π,hπ,he,?_,?_⟩
  · intro s hs
    have ht := mat_spread b ι N Q R hd hm hs h hl hb
    rwa [Fintype.card_fin] at ht
  · intro s hs
    rw [← pow_mul,← mul_assoc]
    exact phased_trace F a b c (Nat.mul_pos hd hm) hs hf ι ha P
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem weight_model (hd : 1 ≤ d) (h : R.valid b (p^d))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodPath a b) :
    ‖ι (LinearMap.trace ℂ_[p] _ (R.matrix _ N d))‖ ≤
      Fintype.card B * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card I := by
  have ht := linked_bound ι.toRingHom (pow_pos (Fact.out : p.Prime).pos d)
    (R.stack_link b ι N hd h hn ha hc)
  rw [Module.finrank_pi] at ht
  exact ht

theorem weight (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a)
    (hc : F.goodPath a b) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I := by
  obtain ⟨B,hB,hsize,⟨N⟩⟩ := F.model _ hn
  rw [R.phase_norm b ι N hd hs h]
  exact (R.weight_model b ι N (Nat.mul_pos hd hs) h hn ha hc).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity))
end Spin

end

/- Choose coefficients for which the enlarged system stays nondegenerate. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

open AlgebraicIndependent

omit [Field L] in
theorem range_rank [Fintype I] (u : I → L) :
    (Set.range u).encard ≤ (Fintype.card I : ℕ∞) := by
  rw [← (Set.finite_range u).cast_ncard_eq]
  have h := Set.ncard_image_le (f:=u) (s:=Set.univ)
  rw [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card] at h
  exact_mod_cast h

theorem rank_indep [Fintype I] {u : I → L} (hu : AlgebraicIndependent k u) :
    (matroid k L).eRk (Set.range u) = Fintype.card I := by
  have hi : (matroid k L).Indep (Set.range u) := hu.coe_range
  rw [hi.eRk_eq_encard,← (Set.finite_range u).cast_ncard_eq,
    Set.ncard_range_of_injective hu.injective,Nat.card_eq_fintype_card]

theorem rank_compare {u : I → L} {v : J → L}
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range v)) (u i)) :
    (matroid k L).eRk (Set.range u) ≤ (matroid k L).eRk (Set.range v) := by
  rw [← Matroid.eRk_closure_eq _ (Set.range v)]
  apply Matroid.eRk_mono
  rw [matroid_closure_eq]
  rintro _ ⟨i,rfl⟩
  exact IntermediateField.isAlgebraic_adjoin_iff.mp (h i)

theorem algebra_size [Fintype I] [Fintype J] {u : I → L} (hu : AlgebraicIndependent k u)
    {v : J → L} (h : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range v)) (u i)) :
    Fintype.card I ≤ Fintype.card J := by
  have he := (rank_compare h).trans ((Matroid.eRk_le_encard _ _).trans (range_rank v))
  rw [rank_indep hu] at he
  exact_mod_cast he

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

open AlgebraicIndependent

theorem algebra_exchange [Fintype I] {u : I → L} (hu : AlgebraicIndependent k u)
    {v : I → L} (h : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range v)) (u i)) :
    AlgebraicIndependent k v := by
  have h₁ := rank_compare h
  rw [rank_indep hu] at h₁
  have h₂ := (matroid k L).eRk_le_encard (Set.range v)
  have h₃ := range_rank v
  have he : (Set.range v).encard = Fintype.card I := le_antisymm h₃ (h₁.trans h₂)
  have hi : Function.Injective v := by
    rw [← Set.injOn_univ]
    apply Set.injOn_of_ncard_image_eq
    rw [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card,Set.ncard_def,he,ENat.toNat_natCast]
    exact Set.finite_univ
  apply (algebraicIndependent_subtype_range hi).mp
  have he' := le_antisymm h₂ (h₃.trans h₁)
  exact (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range v)).mpr he'

def acl (k : Type) [Field k] {L : Type} [Field L] [Algebra k L] (v : I → L) :
    IntermediateField k L :=
  (algebraicClosure (IntermediateField.adjoin k (Set.range v)) L).restrictScalars k

theorem mem_acl {v : I → L} {x : L} :
    x ∈ acl k v ↔ IsAlgebraic (IntermediateField.adjoin k (Set.range v)) x :=
  mem_algebraicClosure_iff

theorem acl_self (v : I → L) (i : I) : v i ∈ acl k v := by
  have h : v i ∈ IntermediateField.adjoin k (Set.range v) :=
    IntermediateField.subset_adjoin k _ ⟨i,rfl⟩
  exact (algebraicClosure (IntermediateField.adjoin k (Set.range v)) L).algebraMap_mem ⟨v i,h⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

structure Mask (M : Type) [AddCommMonoid M] where
  onFace : M → Prop
  zero : onFace 0
  add : ∀ x y, onFace (x+y) ↔ onFace x ∧ onFace y

def Mask.pullback {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (P : Mask N)
    (f : M →+ N) : Mask M where
  onFace x := P.onFace (f x)
  zero := by rw [map_zero];exact P.zero
  add x y := by rw [map_add,P.add]

def live {M K : Type} [AddCommMonoid M] [Field K] (χ : AddChar M K) : Mask M where
  onFace x := χ x ≠ 0
  zero := by rw [χ.map_zero_eq_one];exact one_ne_zero
  add x y := by rw [χ.map_add_eq_mul,mul_ne_zero_iff]

variable {S : Type} [Fintype I]

structure IntegralFace (F : Fan I S) (P : Mask F.cone) where
  box : Finset S
  dual : S → (I → ℤ) →+ ℤ
  supported : ∀ i ∈ box, P.onFace (F.point i)
  unit : ∀ i ∈ box, ∀ j ∈ box, dual i (F.ray j) = if i = j then 1 else 0
  recover : ∀ j, P.onFace (F.point j) →
    (∑ i ∈ box, (dual i (F.ray j)) • F.ray i) = F.ray j

def Fan.unimod (F : Fan I S) : Prop := ∀ P : Mask F.cone, Nonempty (IntegralFace F P)

variable {F : Fan I S} {P : Mask F.cone}

theorem IntegralFace.has_index (D : IntegralFace F P) {j : S} (hj : P.onFace (F.point j)) :
    D.box.Nonempty := by
  by_contra h
  have he := D.recover j hj
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
  have hh := F.height_ray j
  rw [← he,map_zero] at hh
  contradiction

theorem IntegralFace.separate (D : IntegralFace F P) {i j : S}
    (hi : P.onFace (F.point i)) (hj : P.onFace (F.point j))
    (h : ∀ k ∈ D.box, D.dual k (F.ray i) = D.dual k (F.ray j)) : F.ray i = F.ray j := by
  refine (D.recover i hi).symm.trans (Eq.trans ?_ (D.recover j hj))
  exact sum_congr rfl fun k hk => by rw [h k hk]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
variable {A : Type} [Fintype S] [Fintype A] (P : Mask (F.spread A).cone)
variable (D : ∀ i, IntegralFace F (P.pullback (F.includeAt i)))

def multiBox : Finset (A × S) := univ.filter (fun i => i.2 ∈ (D i.1).box)

def multiDual (i : A × S) : (A × I → ℤ) →+ ℤ :=
  ((D i.1).dual i.2).comp (takeAt I ℤ i.1).toAddMonoidHom

omit [Fintype S] in
theorem dual_ray (i j : A) (s t : S) :
    multiDual P D (i,s) ((F.spread A).ray (j,t)) =
      if j = i then (D i).dual s (F.ray t) else 0 := by
  change (D i).dual s (takeAt I ℤ i (send I ℤ j (F.ray t))) = _
  rw [send_take]
  split <;> simp

theorem multi_sum (a : A) (t : S) (ht : P.onFace ((F.spread A).point (a,t))) :
    (∑ i ∈ multiBox P D, (multiDual P D i ((F.spread A).ray (a,t))) •
      (F.spread A).ray i) = (F.spread A).ray (a,t) := by
  rw [multiBox,sum_filter,Fintype.sum_prod_type,sum_eq_single a]
  · have he := congrArg (send I ℤ a) ((D a).recover t ht)
    rw [map_sum] at he
    conv_rhs => rw [← show (send I ℤ a) (F.ray t) = (F.spread A).ray (a,t) from rfl,← he]
    rw [← sum_filter,show univ.filter (fun j => (a,j).2 ∈ (D (a,j).1).box) = (D a).box by ext; simp]
    exact sum_congr rfl fun j _ => by rw [dual_ray,ite_eq_left rfl,map_zsmul];rfl
  · intro b _ hb
    apply sum_eq_zero
    intro i _
    rw [dual_ray,ite_eq_right (Ne.symm hb),zero_smul]
    simp
  · simp

theorem Fan.unimod_spread (h : F.unimod) (A : Type) [Fintype A] : (F.spread A).unimod := by
  intro Q
  let D := fun i => Classical.choice (h (Q.pullback (F.includeAt i)))
  refine ⟨⟨multiBox Q D,multiDual Q D,?_,?_,?_⟩⟩
  · rintro ⟨a,i⟩ hi
    exact (D a).supported i (mem_filter.mp hi).2
  · rintro ⟨a,i⟩ hi ⟨b,j⟩ hj
    rw [dual_ray]
    by_cases hab : b = a
    · subst b
      rw [ite_eq_left rfl,(D a).unit i (mem_filter.mp hi).2 j (mem_filter.mp hj).2]
      simp
    · rw [ite_eq_right hab,ite_eq_right (fun he => hab (congrArg Prod.fst he.symm))]
  · rintro ⟨a,j⟩ hj
    exact multi_sum Q D _ _ hj

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

open MvPolynomial

variable [Fintype I] [Fintype J] {u : I → L}

theorem poly_indep (hu : AlgebraicIndependent k u) {v : J → I → ℕ}
    (hv : Function.Injective v) (b : J → k)
    (h : (∑ j, algebraMap k L (b j) * ∏ i, u i ^ v j i) = 0) (j : J) :
    b j = 0 := by
  let a (e) := Finsupp.equivFunOnFinite.symm (v e)
  have ha : Function.Injective a := Finsupp.equivFunOnFinite.symm.injective.comp hv
  have he : (∑ e, monomial (a e) (b e)) = 0 := by
    apply (algebraicIndependent_iff.mp hu)
    rw [map_sum]
    refine Eq.trans ?_ h
    exact sum_congr rfl fun e _ => by
      rw [aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rfl
  have hc := congrArg (fun P : MvPolynomial I k => P.coeff (a j)) he
  rw [MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero,sum_eq_single j,coeff_monomial,ite_eq_left rfl] at hc
  · exact hc
  · intro i _ hi
    rw [coeff_monomial,ite_eq_right (ha.ne hi)]
  · simp

theorem laurent_indep (hu : AlgebraicIndependent k u) {v : J → I → ℤ}
    (hv : Function.Injective v) (b : J → k)
    (h : (∑ j, algebraMap k L (b j) * ∏ i, u i ^ v j i) = 0) (j : J) :
    b j = 0 := by
  let m (i : I) := ∑ j, |v j i|
  have hp (e i) : 0 ≤ v e i + m i :=
    neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans
      (single_le_sum (f:=fun j => |v j i|) (fun _ _ => abs_nonneg _) (mem_univ e)))
  let w (e : J) (i : I) := (v e i + m i).toNat
  have hw (e i) : (w e i : ℤ) = v e i + m i := Int.toNat_of_nonneg (hp _ _)
  have hi : Function.Injective w := by
    intro e f he
    apply hv
    funext i
    exact add_right_cancel (by rw [← hw,← hw,he] : v e i + m i = v f i + m i)
  have hn (i) : u i ≠ 0 := hu.linearIndependent.ne_zero i
  refine poly_indep hu hi b ?_ j
  have he := congrArg (fun z => z * ∏ i, u i ^ m i) h
  simp only [sum_mul,zero_mul] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun e _ => ?_
  rw [mul_assoc,← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun i _ => by rw [← zpow_add₀ (hn i),← hw,zpow_natCast])

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}

variable {K : Type} [Field K]

theorem char_relation {B : Finset S} (χ : AddChar F.cone K) (i : S)
    (r : S → ℤ) (hn : ∀ j ∈ B, χ (F.point j) ≠ 0)
    (hr : ∑ j ∈ B, r j • F.ray j = F.ray i) :
    χ (F.point i) = ∏ j ∈ B, χ (F.point j) ^ (r j) := by
  let v (j) := (r j).toNat
  let w (j) := (-(r j)).toNat
  have eq (j) : r j = (v j:ℤ) - (w j:ℤ) := by unfold v w;omega
  have he : (∑ j ∈ B, v j • F.point j) = F.point i + ∑ j ∈ B, w j • F.point j := by
    apply Subtype.ext
    change F.cone.subtype (∑ j ∈ B, v j • F.point j) =
      F.cone.subtype (F.point i + ∑ j ∈ B, w j • F.point j)
    simp only [map_sum,map_add,map_nsmul]
    change ∑ j ∈ B, v j • F.ray j = F.ray i + ∑ j ∈ B, w j • F.ray j
    rw [← sub_eq_iff_eq_add,← sum_sub_distrib]
    exact (sum_congr rfl fun j _ => by rw [eq j,sub_smul,natCast_zsmul,natCast_zsmul]).trans hr
  have hh := congrArg χ he
  rw [basis_sum,AddChar.map_add_eq_mul,basis_sum] at hh
  have heq : (∏ j ∈ B, χ (F.point j) ^ r j) =
      (∏ j ∈ B, χ (v j • F.point j)) / (∏ j ∈ B, χ (w j • F.point j)) := by
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j hj => by
      rw [eq j,zpow_sub₀ (hn j hj),zpow_natCast,zpow_natCast,AddChar.map_nsmul_eq_pow,
        AddChar.map_nsmul_eq_pow]
  rw [heq,eq_div_iff]
  · exact hh.symm
  · exact prod_ne_zero_iff.mpr (fun j hj => by
      rw [AddChar.map_nsmul_eq_pow]
      exact pow_ne_zero _ (hn _ hj))

def scaled (F : Fan I S) (χ : AddChar F.cone K) (a : K) : AddChar F.cone K where
  toFun x := χ x * a ^ F.degree x
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul,map_add,pow_add]; ring

theorem scaled_pt (F : Fan I S) (χ : AddChar F.cone K) (a : K) (i : S) :
    scaled F χ a (F.point i) = χ (F.point i) * a := by
  change χ _ * a ^ F.degree (F.point i) = _
  rw [F.degree_point,pow_one]

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}
variable {k L : Type} [Field k] [Field L] [Algebra k L]

namespace IntegralFace
variable {P : Mask F.cone} (D : IntegralFace F P) (χ : AddChar F.cone L)
variable (hχ : ∀ j, P.onFace (F.point j) ↔ χ (F.point j) ≠ 0)

include hχ in
theorem evaluate (i : S) (hi : P.onFace (F.point i)) :
    χ (F.point i) = ∏ j ∈ D.box, χ (F.point j) ^ D.dual j (F.ray i) :=
  char_relation χ i _ (fun j hj => (hχ j).mp (D.supported j hj)) (D.recover i hi)

include hχ D in
theorem in_field (A : IntermediateField k L)
    (h : ∀ j ∈ D.box, χ (F.point j) ∈ A) (i : S) : χ (F.point i) ∈ A := by
  by_cases hi : P.onFace (F.point i)
  · rw [D.evaluate χ hχ i hi]
    exact A.prod_mem (fun j hj => A.pow_mem (h j hj) _)
  · rw [not_iff_not.mpr (hχ i),not_not] at hi
    rw [hi];exact A.zero_mem

def vector (i : S) (j : ↥D.box) : ℤ := D.dual j.val (F.ray i)

omit [Algebra k L] in
theorem vector_injective (hi : Function.Injective F.ray) {x y : S}
    (hx : P.onFace (F.point x)) (hy : P.onFace (F.point y))
    (he : D.vector x = D.vector y) : x = y :=
  hi (D.separate hx hy fun j hj => congrFun he ⟨j,hj⟩)

variable [Fintype S]
include hχ D in
theorem independent_no_zero (hi : Function.Injective F.ray) (b : S → k) (hb : ∀ i, b i ≠ 0)
    (hj : ∃ j, P.onFace (F.point j))
    (hu : AlgebraicIndependent k (fun j : ↥D.box => χ (F.point j.val))) :
    (∑ i, algebraMap k L (b i) * χ (F.point i)) ≠ 0 := by
  intro he
  let t := univ.filter fun j => P.onFace (F.point j)
  let v (j : ↥t) := D.vector j.val
  have hv : Function.Injective v := fun i j he' => Subtype.ext (D.vector_injective hi
    (mem_filter.mp i.property).2 (mem_filter.mp j.property).2 he')
  have hs : (∑ j ∈ t, algebraMap k L (b j) * χ (F.point j)) = 0 := by
    refine (sum_subset (subset_univ t) ?_).trans he
    intro i _ hh
    have h0 : ¬ P.onFace (F.point i) := fun h' => hh (mem_filter.mpr ⟨mem_univ _,h'⟩)
    rw [not_iff_not.mpr (hχ i),not_not] at h0
    rw [h0,mul_zero]
  obtain ⟨j,hj⟩ := hj
  apply hb j
  refine laurent_indep hu hv (fun i => b i.val) ?_ ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  rw [← sum_attach] at hs
  refine Eq.trans ?_ hs
  refine sum_congr rfl fun i _ => ?_
  rw [D.evaluate χ hχ i.val (mem_filter.mp i.property).2,← prod_attach D.box]
  rfl

end IntegralFace

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem acl_power {v : I → L} {n : ℕ} (hn : 0 < n) {x : L}
    (h : x^n ∈ acl k v) : x ∈ acl k v :=
  mem_acl.mpr (IsAlgebraic.of_pow hn (mem_acl.mp h))

theorem acl_exchange [Fintype I] {u : I → L} (hu : AlgebraicIndependent k u)
    {v : I → L} (h : ∀ i, u i ∈ acl k v) : AlgebraicIndependent k v :=
  algebra_exchange hu (fun i => mem_acl.mp (h i))

theorem independent_not_one {u : I → L} (hu : AlgebraicIndependent k u) (i : I) : u i ≠ 1 := by
  intro e
  have h := hu.transcendental i
  rw [e] at h
  exact h (isIntegral_one.isAlgebraic)

theorem mem_solve {x y t : L} {A : IntermediateField k L} (hx : x ∈ A) (hn : x ≠ 0)
    (ht : t ∈ A) (h : x*y+t = 0) : y ∈ A := by
  have he : y = -t / x := (eq_div_iff hn).mpr ((mul_comm y x).trans (eq_neg_of_add_eq_zero_left h))
  rw [he]
  exact A.div_mem (A.neg_mem ht) hx

theorem acl_decide [Fintype I] {u : I → L} (hu : AlgebraicIndependent k u) (B : Finset I)
    (x : I → L) (h : ∀ A : IntermediateField k L,
      (∀ i ∈ B, x i ∈ A) → (∀ i ∉ B, u i ∈ A) →
      (∀ z : L, z^2 ∈ A → z ∈ A) → ∀ i ∈ B, u i ∈ A) :
    AlgebraicIndependent k (fun i : ↥B => x i.val) := by
  let v (i) := if i ∈ B then x i else u i
  have hx (i) (hi : i ∈ B) : x i ∈ acl k v := by simpa [v,hi] using acl_self (k:=k) v i
  have hy (i) (hi : i ∉ B) : u i ∈ acl k v := by simpa [v,hi] using acl_self (k:=k) v i
  have hall := h (acl k v) hx hy (fun _ => acl_power (by decide))
  have hw : AlgebraicIndependent k v :=
    acl_exchange hu fun i => if hi : i ∈ B then hall i hi else hy i hi
  have he : v ∘ (Subtype.val : ↥B → I) = fun i : ↥B => x i.val :=
    funext fun i => ite_eq_left i.property
  rw [← he]
  exact hw.comp _ Subtype.val_injective

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}

def gradient (F : Fan I S) (u v : T → S) (b c X Y : S → L) (Z : T → L)
    (f : (I → ℤ) →+ ℤ) :=
  (∑ i, ((f (F.ray i) : L) * (2 * X i)) * c i) +
  ((∑ i, ((f (F.ray i) : L) * b i) * Y i) +
   ∑ t, (f (F.combo u v t) : L) * Z t)

def agrees (F : Fan I S) (x : S → L) :=
  ∃ χ : AddChar F.cone L, ∀ i, χ (F.point i) = x i

structure Bad (F : Fan I S) (u v : T → S) (b c : S → L) where
  X : S → L
  Y : S → L
  Z : T → L
  xGood : agrees F X
  yGood : agrees F Y
  nz : ∃ i, X i ≠ 0
  cross : ∀ t, Z t ^ 2 = X (u t) * X (v t)
  mixed : ∀ i j, Y i ^ 2 * X j = Y j ^ 2 * X i
  base : (∑ i, b i * Y i) = 0
  vanishes : ∀ f, gradient F u v b c X Y Z f = 0

omit [Fintype S] [Fintype T] in
theorem agrees_smul {x : S → L} (h : agrees F x) (a : L) :
    agrees F (fun i => x i * a) := by
  obtain ⟨χ,hχ⟩ := h
  exact ⟨scaled F χ a,fun i => by rw [scaled_pt,hχ]⟩

namespace Bad
variable (D : Bad F u v b c)

def dilate (a : L) (ha : a ≠ 0) : Bad F u v b c where
  X i := D.X i * a
  Y i := D.Y i * a
  Z t := D.Z t * a
  xGood := agrees_smul D.xGood _
  yGood := agrees_smul D.yGood _
  nz := by obtain ⟨i,h⟩ := D.nz;exact ⟨i,mul_ne_zero h ha⟩
  cross t := by rw [mul_pow,D.cross];ring
  mixed i j := by rw [mul_pow,mul_pow];linear_combination a^3 * D.mixed i j
  base := by simp only [← mul_assoc,← sum_mul,D.base,zero_mul]
  vanishes f := by
    have he := congrArg (· * a) (D.vanishes f)
    simp only [gradient,add_mul,sum_mul,zero_mul,mul_assoc,mul_comm a] at he ⊢
    exact he
end Bad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace Bad
variable (D : Bad F u v (algebraMap k L ∘ β) c)

theorem solve (h2 : (2:L) ≠ 0) {P : Mask F.cone} (E : IntegralFace F P)
    (hn : ∀ i ∈ E.box, D.X i ≠ 0) (A : IntermediateField k L)
    (hx : ∀ i, D.X i ∈ A) (hy : ∀ i, D.Y i ∈ A) (hs : ∀ z : L, z^2 ∈ A → z ∈ A)
    (hc : ∀ i ∉ E.box, c i ∈ A) (i : S) (hi : i ∈ E.box) : c i ∈ A := by
  have hz (t) : D.Z t ∈ A := hs _ (by rw [D.cross]; exact A.mul_mem (hx _) (hx _))
  let f := E.dual i
  let g (j : S) := ((f (F.ray j) : L) * (2 * D.X j)) * c j
  have he : ∑ j ∈ E.box, g j = 2 * D.X i * c i := by
    rw [sum_eq_single_of_mem i hi]
    · unfold g f
      rw [E.unit i hi i hi,ite_eq_left rfl,Int.cast_one,one_mul]
    intro j hj hji
    unfold g f
    rw [E.unit i hi j hj,ite_eq_right (Ne.symm hji),Int.cast_zero,zero_mul,zero_mul]
  have hu := D.vanishes f
  rw [gradient,← sum_add_sum_compl E.box g,he,add_assoc] at hu
  have h₂ : (2:L) ∈ A := by simp
  refine mem_solve (A.mul_mem h₂ (hx i)) (mul_ne_zero h2 (hn i hi)) ?_ hu
  refine A.add_mem (A.sum_mem fun j hj => ?_) (A.add_mem (A.sum_mem fun j _ => ?_)
    (A.sum_mem fun t _ => ?_))
  · exact A.mul_mem (A.mul_mem (intCast_mem _ _) (A.mul_mem h₂ (hx j))) (hc j (mem_compl.mp hj))
  · exact A.mul_mem (A.mul_mem (intCast_mem _ _) (A.algebraMap_mem _)) (hy j)
  · exact A.mul_mem (intCast_mem _ _) (hz t)

theorem both {i j : S} (hi : D.X i ≠ 0) (hj : D.Y j ≠ 0) :
    D.Y i ≠ 0 ∧ D.X j ≠ 0 := by
  have he : D.Y i ^ 2 * D.X j ≠ 0 := by
    rw [D.mixed]
    exact mul_ne_zero (pow_ne_zero 2 hj) hi
  exact ⟨fun h => he (by rw [h,zero_pow (by decide : 2 ≠ 0),zero_mul]),
    (mul_ne_zero_iff.mp he).2⟩
end Bad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace Bad
variable (D : Bad F u v (algebraMap k L ∘ β) c)

variable {P : Mask F.cone} (E : IntegralFace F P)
variable (hX : ∀ i, P.onFace (F.point i) ↔ D.X i ≠ 0)
variable (h2 : (2:L) ≠ 0) (hc : AlgebraicIndependent k c)

include hX h2 hc in
theorem dead (hy : ∀ i, D.Y i = 0) (a : S) (ha : a ∈ E.box) (hx : D.X a = 1) :
    False := by
  obtain ⟨χ,hχ⟩ := D.xGood
  have hp (j) : P.onFace (F.point j) ↔ χ (F.point j) ≠ 0 := by rw [hχ];exact hX j
  have hn (i) (hi : i ∈ E.box) := (hX i).mp (E.supported i hi)
  have hi : AlgebraicIndependent k (fun i : ↥E.box => D.X i.val) := by
    refine acl_decide hc E.box D.X (fun A H H' H'' => D.solve h2 E hn A ?_ ?_ H'' H')
    · intro i
      rw [← hχ]
      exact E.in_field χ hp A (fun j hj => by rw [hχ]; exact H j hj) i
    · intro i
      rw [hy]
      exact A.zero_mem
  exact independent_not_one hi ⟨a,ha⟩ hx

include hX h2 hc in
theorem alive (hi : Function.Injective F.ray) (hb : ∀ i, β i ≠ 0)
    (j : S) (hj : D.Y j ≠ 0) (a : S) (ha : a ∈ E.box) (hx : D.X a = 1) : False := by
  obtain ⟨χ,hχ⟩ := D.yGood
  have hp (i) : P.onFace (F.point i) ↔ χ (F.point i) ≠ 0 := by
    rw [hχ,hX]
    exact ⟨fun he => (D.both he hj).1,fun he => (D.both (one_ne_zero ∘ (hx.symm.trans ·)) he).2⟩
  have hn (i) (hi : i ∈ E.box) := (hX i).mp (E.supported i hi)
  have h₁ := (D.both (hn a ha) hj).1
  have ht : AlgebraicIndependent k (fun i : ↥E.box => χ (F.point i.val)) := by
    refine acl_decide hc E.box (fun i => χ (F.point i)) (fun A H H' H'' => ?_)
    have hm (i) : D.Y i ∈ A := by rw [← hχ]; exact E.in_field χ hp A H i
    refine D.solve h2 E hn A (fun i => ?_) hm H'' H'
    have hmul := D.mixed i a
    rw [hx,mul_one] at hmul
    rw [show D.X i = (D.Y i)^2 / (D.Y a)^2 from
      (eq_div_iff (pow_ne_zero _ h₁)).mpr ((mul_comm _ _).trans hmul.symm),sq,sq]
    exact A.div_mem (A.mul_mem (hm _) (hm _)) (A.mul_mem (hm _) (hm _))
  apply E.independent_no_zero χ hp hi β hb ⟨a,E.supported a ha⟩ ht
  simp only [hχ]
  exact D.base
end Bad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}
variable {k : Type} [Field k] [Algebra k L] {β : S → k}
namespace Bad
variable (D : Bad F u v (algebraMap k L ∘ β) c)

include D in
theorem impossible (h2 : (2:L) ≠ 0) (hc : AlgebraicIndependent k c)
    (hF : F.unimod) (hi : Function.Injective F.ray) (hb : ∀ i, β i ≠ 0) : False := by
  obtain ⟨χ,hχ⟩ := D.xGood
  let P := live χ
  have hp (i) : P.onFace (F.point i) ↔ D.X i ≠ 0 := by
    change χ _ ≠ 0 ↔ _
    rw [hχ]
  obtain ⟨E⟩ := hF P
  obtain ⟨j,hj⟩ := D.nz
  obtain ⟨a,ha⟩ := E.has_index ((hp j).mpr hj)
  have hz := (hp a).mp (E.supported a ha)
  let G := D.dilate (D.X a)⁻¹ (inv_ne_zero hz)
  have hX (i) : P.onFace (F.point i) ↔ G.X i ≠ 0 := by
    change _ ↔ D.X i * (D.X a)⁻¹ ≠ 0
    rw [hp,mul_ne_zero_iff,and_iff_left (inv_ne_zero hz)]
  have hx : G.X a = 1 := mul_inv_cancel₀ hz
  by_cases hy : ∀ i, G.Y i = 0
  · exact G.dead E hX h2 hc hy a ha hx
  · obtain ⟨e,he⟩ := not_forall.mp hy
    exact G.alive E hX h2 hc hi hb e he a ha hx
end Bad

def stationary (F : Fan I S) (b : S → L) (χ : AddChar F.cone L) : Prop :=
  ∀ i, ∑ e, ((F.ray e i : L) * b e) * χ (F.point e) = 0

omit [Fintype T] in
theorem stationary_along {χ : AddChar F.cone L} (h : stationary F b χ)
    (f : (I → ℤ) →+ ℤ) : (∑ e, ((f (F.ray e) : L) * b e) * χ (F.point e)) = 0 := by
  have he (m : I → ℤ) : (f m:L) = ∑ i, (m i:L) * (f (singleZ i):L) := by
    conv_lhs => rw [← z_expansion m,map_sum,Int.cast_sum]
    exact sum_congr rfl fun i _ => by rw [map_zsmul,zsmul_eq_mul,Int.cast_mul,Int.cast_id]
  have hg (e : S) := he (F.ray e)
  simp only [hg,Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have hr := congrArg (fun z => (f (singleZ i):L)*z) (h i)
  simp only [Finset.mul_sum,mul_zero] at hr
  refine Eq.trans ?_ hr
  exact sum_congr rfl fun _ _ => by ring

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)

def addSquare (u : T → S) : S ⊕ T → S := Sum.elim id u

abbrev quadratic := F.raise (addSquare u) (addSquare v)

def lowRay := F.raiseIns (addSquare u) (addSquare v)

def sqMap (x : F.cone) : Option I → ℤ := attach (x.val + x.val) (F.height x.val)

def sqMapQ : (I → ℚ) →ₗ[ℚ] Option I → ℚ where
  toFun x := attach (x+x) (F.realDeg x)
  map_add' x y := by
    simp only [attach,map_add,add_smul];abel
  map_smul' a x := by
    simp only [RingHom.id_apply,attach,map_smul,smul_eq_mul,smul_add,map_add,mul_smul]

omit [Nonempty S] in
theorem sqMap_cast (x : F.cone) :
    castQ _ (F.sqMap x) = F.sqMapQ (castQ _ x.val) := by
  change castQ _ (F.sqMap x) = attach _ _
  rw [F.real_height]
  funext j
  rw [coord_cast,sqMap]
  cases j with
  | none => rw [(attach_at _ _).1,(attach_at _ _).1]
  | some j => rw [(attach_at _ _).2,(attach_at _ _).2];simp [coord_cast]

theorem sqMap_mem (x : F.cone) : F.sqMap x ∈ (F.quadratic u v).cone := by
  intro f hf
  rw [sqMap_cast]
  apply x.property (f.comp F.sqMapQ)
  intro e
  have h := hf (Sum.inr (Sum.inl e))
  rw [LinearMap.comp_apply]
  change 0 ≤ f (F.sqMapQ (castQ _ (F.point e).val))
  rw [← sqMap_cast,sqMap,show F.height (F.point e).val = 1 from F.height_ray e]
  exact h

def diagonal : F.cone →+ (F.quadratic u v).cone where
  toFun x := ⟨F.sqMap x,F.sqMap_mem u v x⟩
  map_zero' := by apply Subtype.ext;change F.sqMap 0 = 0;simp [sqMap,attach]
  map_add' x y := by
    apply Subtype.ext
    change F.sqMap (x+y) = F.sqMap x + F.sqMap y
    simp only [sqMap,attach,AddSubmonoid.coe_add,map_add,add_smul];abel

theorem diagonal_pt (i : S) :
    F.diagonal u v (F.point i) = (F.quadratic u v).point (.inr (.inl i)) := by
  apply Subtype.ext
  change F.sqMap (F.point i) = _
  rw [sqMap,show F.height (F.point i).val = 1 from F.height_ray i]
  rfl

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.quadratic u v).cone L)

def valX (i : S) := χ ((F.quadratic u v).point (.inr (.inl i)))
def valY (i : S) := χ ((F.quadratic u v).point (.inl i))
def valZ (t : T) := χ ((F.quadratic u v).point (.inr (.inr t)))

theorem valX_good : agrees F (F.valX u v χ) :=
  ⟨χ.compAddMonoidHom (F.diagonal u v),fun i => congrArg χ (F.diagonal_pt u v i)⟩

theorem valY_good : agrees F (F.valY u v χ) :=
  ⟨χ.compAddMonoidHom (F.lowRay u v),fun _ => rfl⟩

theorem val_cross (t : T) : F.valZ u v χ t ^ 2 =
    F.valX u v χ (u t) * F.valX u v χ (v t) := by
  rw [valZ,valX,valX,sq,← χ.map_add_eq_mul,← χ.map_add_eq_mul]
  apply congrArg χ
  apply Subtype.ext
  let x := F.ray (u t)
  let y := F.ray (v t)
  change attach (x+y) 1 + attach (x+y) 1 = attach (x+x) 1 + attach (y+y) 1
  simp only [attach,map_add,one_smul]
  abel

theorem val_mixed (i j : S) : F.valY u v χ i ^ 2 * F.valX u v χ j =
    F.valY u v χ j ^ 2 * F.valX u v χ i := by
  simp only [valY,valX,sq,← AddChar.map_add_eq_mul]
  apply congrArg χ
  apply Subtype.ext
  let x := F.ray i
  let y := F.ray j
  change pad I ℤ x + pad I ℤ x + attach (y+y) 1 = pad I ℤ y + pad I ℤ y + attach (x+x) 1
  simp only [attach,map_add,one_smul]
  abel

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.quadratic u v).cone L)
variable [Fintype S] [Fintype T] (b c : S → L)

def qCoeff (T : Type) (b c : S → L) : S ⊕ S ⊕ T → L :=
  Sum.elim b (Sum.elim c (fun _ => 1))

theorem q_grad (h : stationary (F.quadratic u v) (qCoeff T b c) χ)
    (f : (I → ℤ) →+ ℤ) :
    gradient F u v b c (F.valX u v χ) (F.valY u v χ) (F.valZ u v χ) f = 0 := by
  have e := stationary_along h (f.comp (strip I ℤ).toAddMonoidHom)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  have hh (x : I → ℤ) : strip I ℤ (attach x 1) = x := funext (attach_at x 1).2
  simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,quadratic,raise,enlarged,
    Sum.elim_inl,Sum.elim_inr,Function.comp_apply,strip_pad,hh] at e
  change (∑ i, ((f (F.ray i):L) * b i) * F.valY u v χ i) +
    ((∑ i, ((f (F.ray i + F.ray i):L) * c i) * F.valX u v χ i) +
    ∑ t, ((f (F.combo u v t):L) * 1) * F.valZ u v χ t) = 0 at e
  rw [gradient,add_left_comm]
  refine Eq.trans ?_ e
  simp only [map_add,Int.cast_add,mul_one]
  congr 2
  exact sum_congr rfl fun i _ => by ring

def testLow : (Option I → ℤ) →+ ℤ :=
  F.height.comp (strip I ℤ).toAddMonoidHom - 2 • (LinearMap.proj (R:=ℤ) none).toAddMonoidHom

omit [Nonempty S] [Fintype S] [Fintype T] in
theorem test_low (e : S) : F.testLow (pad I ℤ (F.ray e)) = 1 := by
  change F.height (F.ray e) - 2 • (0:ℤ) = 1
  simp [F.height_ray]

omit [Nonempty S] [Fintype S] [Fintype T] in
theorem test_high (e j : S) : F.testLow (attach (F.ray e + F.ray j) 1) = 0 := by
  change F.height (strip I ℤ (attach (F.ray e + F.ray j) 1)) -
    (2:ℕ) • (attach (F.ray e + F.ray j) 1 none) = 0
  rw [(attach_at _ _).1]
  have hh (x : I → ℤ) : strip I ℤ (attach x 1) = x := funext (attach_at x 1).2
  rw [hh,map_add,F.height_ray,F.height_ray]
  norm_num

theorem q_base (h : stationary (F.quadratic u v) (qCoeff T b c) χ) :
    (∑ i, b i * F.valY u v χ i) = 0 := by
  have e := stationary_along h F.testLow
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at e
  simp only [quadratic,raise,enlarged,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    qCoeff,combo,test_high,test_low,Int.cast_one,Int.cast_zero,one_mul,zero_mul,
    sum_const_zero,add_zero] at e
  exact e

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T : Type} [Fintype I] [Nonempty S]
namespace Fan
variable (F : Fan I S) (u v : T → S)
variable {L : Type} [Field L] (χ : AddChar (F.quadratic u v).cone L)
variable [Fintype S] [Fintype T] (b c : S → L)

theorem base_forces (h : stationary (F.quadratic u v) (qCoeff T b c) χ)
    (hn : F.ND b) (hx : ∀ i, F.valX u v χ i = 0) (e : S ⊕ S ⊕ T) :
    χ ((F.quadratic u v).point e) = 0 := by
  have hz (t) : F.valZ u v χ t = 0 := by
    have he := F.val_cross u v χ t
    rw [hx,zero_mul,sq] at he
    exact eq_zero_of_mul_self_eq_zero he
  have hy (i) : F.valY u v χ i = 0 := by
    obtain ⟨φ,hφ⟩ := F.valY_good u v χ
    rw [← hφ]
    refine hn φ φ.map_zero_eq_one φ.map_add_eq_mul ?_ i
    intro j
    have he := F.q_grad u v χ b c h (LinearMap.proj (R:=ℤ) j).toAddMonoidHom
    simp only [gradient,hx,hz,mul_zero,zero_mul,sum_const_zero,zero_add,add_zero] at he
    simp only [hφ]
    exact he
  rcases e with i|i|t
  · exact hy i
  · exact hx i
  · exact hz t

theorem obstruct (hn : F.ND b) (h : ¬ (F.quadratic u v).ND (qCoeff T b c)) :
    Nonempty (Bad F u v b c) := by
  unfold ND at h
  push Not at h
  obtain ⟨x,h0,hm,hg,e,he⟩ := h
  let φ : AddChar (F.quadratic u v).cone L := ⟨x,h0,hm⟩
  have hh : stationary (F.quadratic u v) (qCoeff T b c) φ := hg
  refine ⟨⟨F.valX u v φ,F.valY u v φ,F.valZ u v φ,F.valX_good u v φ,F.valY_good u v φ,
    ?_,F.val_cross u v φ,F.val_mixed u v φ,F.q_base u v φ b c hh,F.q_grad u v φ b c hh⟩⟩
  by_contra! h'
  exact he (F.base_forces u v φ b c hh hn h' e)
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

open MvPolynomial

variable {k K : Type} [Field k] [Field K] {S : Type}

theorem simultaneous [Infinite k] (t : Finset (MvPolynomial S k)) :
    ∃ x : S → k, ∀ P ∈ t, P ≠ 0 → eval x P ≠ 0 := by
  let a := t.erase 0
  have h₀ : ∏ P ∈ a, P ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_erase.mp h).1
  have hn : ∃ x : S → k, eval x (∏ P ∈ a, P) ≠ 0 := by
    by_contra! he
    exact h₀ (MvPolynomial.funext fun x => by rw [he,map_zero])
  obtain ⟨x,hx⟩ := hn
  rw [map_prod] at hx
  exact ⟨x,fun P hp h => prod_ne_zero_iff.mp hx _ (mem_erase.mpr ⟨h,hp⟩)⟩

abbrev Tests (S k : Type) [Field k] := Finset (MvPolynomial S k)
abbrev ultra (U : Ultrafilter M) (K : Type) := Germ (U : Filter M) K

def collect (U : Ultrafilter M) : (M → K) →+* ultra U K where
  toFun f := ↑f
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

theorem collect_eq (U : Ultrafilter M) (f g : M → K) :
    collect U f = collect U g ↔ ∀ᶠ j in (U : Filter M), f j = g j := Germ.coe_eq

theorem collect_zero (U : Ultrafilter M) (f : M → K) :
    collect U f = 0 ↔ ∀ᶠ j in (U : Filter M), f j = 0 := Germ.coe_eq

def constantMap (U : Ultrafilter M) (i : k →+* K) : k →+* ultra U K :=
  (collect U).comp ((Pi.constRingHom M K).comp i)

theorem constantMap_apply (U : Ultrafilter M) (i : k →+* K) (x : k) :
    constantMap U i x = collect U (fun _ => i x) := rfl

theorem collect_sum (U : Ultrafilter M) (f : S → M → K) (a : Finset S) :
    (∑ j ∈ a, collect U (f j)) = collect U (fun m => ∑ j ∈ a, f j m) := by
  rw [← map_sum]
  exact congrArg _ (funext fun _ => Finset.sum_apply _ _ _)

end

/- Pass from algebraic independence to coefficients in the algebraic closure. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

open MvPolynomial

variable {k K : Type} [Field k] [Field K] {S : Type}
variable (U : Ultrafilter M) (i : k →+* K)

theorem collect_eval [Algebra k (ultra U K)] (h : algebraMap k (ultra U K) = constantMap U i)
    (x : M → S → k) (P : MvPolynomial S k) :
    aeval (fun e => collect U (fun m => i (x m e))) P =
      collect U (fun m => i (eval (x m) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C,h,constantMap_apply]; simp only [eval_C]
  | add P Q hP hQ =>
    simp only [map_add,hP,hQ]
    rfl
  | mul_X P j hP =>
    simp only [map_mul,hP,aeval_X,eval_X]
    rfl

theorem collect_independent [Algebra k (ultra U K)] (h : algebraMap k (ultra U K) = constantMap U i)
    (x : M → S → k)
    (hx : ∀ P : MvPolynomial S k, P ≠ 0 → ∀ᶠ m in (U : Filter M), eval (x m) P ≠ 0) :
    AlgebraicIndependent k (fun e => collect U (fun m => i (x m e))) := by
  refine algebraicIndependent_iff.mpr fun P he => ?_
  rw [collect_eval U i h,collect_zero] at he
  by_contra hp
  obtain ⟨m,hm,h₀⟩ := ((hx P hp).and he).exists
  exact hm (i.injective (h₀.trans (map_zero i).symm))

def testFilter (S k : Type) [Field k] : Ultrafilter (Tests S k) := Ultrafilter.of atTop

theorem generic_coord [Infinite k] (S : Type) (i : k →+* K)
    [Algebra k (ultra (testFilter S k) K)]
    (h : algebraMap k (ultra (testFilter S k) K) = constantMap (testFilter S k) i) :
    ∃ x : Tests S k → S → k, AlgebraicIndependent k
      (fun e => collect (testFilter S k) (fun m => i (x m e))) := by
  choose x hx using fun t : Tests S k => simultaneous t
  refine ⟨x,collect_independent _ i h x (fun P hp => ?_)⟩
  apply Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop ({P} : Tests S k)] with t ht
  exact hx t P (ht (mem_singleton_self _)) hp

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {K : Type} [Field K] {S : Type} (U : Ultrafilter M)

theorem collect_integer (n : ℤ) :
    (n : ultra U K) = collect U (fun _ => (n:K)) := by
  rw [← map_intCast (collect (K:=K) U)]
  exact congrArg _ (funext fun m => Pi.intCast_apply _ _)

theorem collect_eq_of_all {f g : M → K} (h : ∀ m, f m = g m) : collect U f = collect U g :=
  congrArg _ (funext h)

theorem collect_nz [Finite S] {f : M → S → K} (h : ∀ m, ∃ i, f m i ≠ 0) :
    ∃ i, collect U (fun m => f m i) ≠ 0 := by
  by_contra! he
  have ht : ∀ᶠ m in (U : Filter M), ∀ i, f m i = 0 :=
    eventually_all.mpr fun i => (collect_zero U _).mp (he i)
  obtain ⟨m,hm⟩ := ht.exists
  obtain ⟨i,hi⟩ := h m
  exact hi (hm i)

variable [Fintype I] {F : Fan I S}

theorem collect_agrees {x : M → S → K} (h : ∀ m, agrees F (x m)) :
    agrees F (fun e => collect U (fun m => x m e)) := by
  unfold agrees at h
  choose χ hχ using h
  let φ : AddChar F.cone (ultra U K) := {
    toFun y := collect U (fun m => χ m y)
    map_zero_eq_one' := by simp only [AddChar.map_zero_eq_one];rfl
    map_add_eq_mul' a b := by simp only [AddChar.map_add_eq_mul];rfl }
  exact ⟨φ,fun e => collect_eq_of_all U (fun m => hχ m e)⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T L : Type} [Field L] [Fintype I] [Fintype S] [Fintype T]
variable {F : Fan I S} {u v : T → S} {b c : S → L}

namespace Bad
variable (U : Ultrafilter M) {g : M → S → L} (D : ∀ m, Bad F u v b (g m))

def ultraBad : Bad F u v (fun i => collect U (fun _ => b i))
    (fun i => collect U (fun m => g m i)) where
  X i := collect U (fun m => (D m).X i)
  Y i := collect U (fun m => (D m).Y i)
  Z t := collect U (fun m => (D m).Z t)
  xGood := collect_agrees U (x:=fun m => (D m).X) (fun m => (D m).xGood)
  yGood := collect_agrees U (x:=fun m => (D m).Y) (fun m => (D m).yGood)
  nz := collect_nz U (f:=fun m => (D m).X) (fun m => (D m).nz)
  cross t := by
    rw [← map_pow,← map_mul,collect_eq]
    exact Eventually.of_forall (fun m => (D m).cross t)
  mixed i j := by
    rw [← map_pow,← map_pow,← map_mul,← map_mul,collect_eq]
    exact Eventually.of_forall (fun m => (D m).mixed i j)
  base := by
    simp only [← map_mul,collect_sum,collect_zero]
    exact Eventually.of_forall (fun m => (D m).base)
  vanishes f := by
    have h2 : (2:ultra U L) = collect U (fun _ => (2:L)) := by
      simpa using collect_integer (K:=L) U 2
    simp only [gradient,h2,collect_integer U,← map_mul,collect_sum,← map_add,collect_zero]
    exact Eventually.of_forall (fun m => (D m).vanishes f)
end Bad

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S T k L : Type} [Fintype I] [Fintype S] [Fintype T] [Nonempty S]
variable [Field k] [Field L] [Infinite k] (i : k →+* L)
namespace Fan
variable (F : Fan I S) (u v : T → S) (β : S → k)

theorem good_square (h2 : (2:k) ≠ 0) (hF : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, β e ≠ 0) (hn : F.ND (i ∘ β)) :
    ∃ c : S → k, (F.quadratic u v).ND (qCoeff T (i ∘ β) (i ∘ c)) := by
  by_contra! h
  let U := testFilter S k
  let _ : Algebra k (ultra U L) := (constantMap U i).toAlgebra
  obtain ⟨x,hx⟩ := generic_coord S i rfl
  have H (m : Tests S k) : Nonempty (Bad F u v (i ∘ β) (i ∘ x m)) :=
    F.obstruct u v _ _ hn (h _)
  let D := fun m => Classical.choice (H m)
  have ht : (2:ultra U L) ≠ 0 := by
    simpa only [map_ofNat] using ((map_ne_zero (algebraMap k (ultra U L))).mpr h2)
  exact Bad.impossible (β:=β) (k:=k) (Bad.ultraBad U D) ht hx hF hi hb

omit [Fintype S] [Nonempty S] in
theorem spread_inj (A : Type) [Fintype A] (hi : Function.Injective F.ray) :
    Function.Injective (F.spread A).ray := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have h := congrArg (takeAt I ℤ a) he
  change takeAt I ℤ a (send I ℤ a (F.ray i)) =
    takeAt I ℤ a (send I ℤ b (F.ray j)) at h
  rw [send_take,send_take,ite_eq_left rfl] at h
  by_cases ha : b = a
  · rw [ite_eq_left ha] at h
    exact Prod.ext ha.symm (hi h)
  rw [ite_eq_right ha] at h
  have hh := F.height_ray i
  rw [h,map_zero] at hh
  contradiction

end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] {F : Fan I S}

theorem two_bar (ho : Odd p) : (2:Bar p) ≠ 0 := by
  have hn : ¬ p ∣ 2 := by
    have hg := (Fact.out : p.Prime).two_le
    intro h
    have hl := Nat.le_of_dvd (by decide : 0 < 2) h
    obtain ⟨m,hm⟩ := ho
    omega
  simpa only [Nat.cast_ofNat] using mt (CharP.cast_eq_zero_iff (Bar p) p 2).mp hn

namespace Fan
variable [Fintype S] [Nonempty S] (b : S → Bar p)

omit [Fintype S] [Nonempty S] in
theorem res_map :
    residue (ink b) = padicResidueLift p ∘ b := funext (residue_ink b)

theorem unimod_path (a : I → S) (ho : Odd p) (hF : F.unimod)
    (hi : Function.Injective F.ray) (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) :
    F.goodPath a b := by
  intro k
  let A := Fin (k+1)
  let u (e : Fin k × I) := (e.1.castSucc,a e.2)
  let v (e : Fin k × I) := (e.1.succ,a e.2)
  have hs : (F.spread A).ND (padicResidueLift p ∘ replicate A b) := by
    rw [← res_map]
    exact F.spread_residue b hn
  obtain ⟨c,hc⟩ := (F.spread A).good_square (padicResidueLift p) u v (replicate A b)
    (two_bar ho) (unimod_spread hF A) (F.spread_inj A hi) (fun e => hb e.2) hs
  refine ⟨c,?_⟩
  have he : padicResidueLift p ∘ paint k I b c =
      qCoeff (Fin k × I) (padicResidueLift p ∘ replicate A b) (padicResidueLift p ∘ c) := by
    funext e
    rcases e with i | i | t
    · rfl
    · rfl
    · exact map_one _
  rw [res_map,he]
  exact hc
end Fan

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] [Nonempty S]
variable {F : Fan I S} {a : I → S} {d k : ℕ} (b : S → Bar p)
namespace Spin
open Fan PhasePath

variable (R : Spin F) (ι : ℂ_[p] ≃+* ℂ) {B : Type} [Fintype B]
    (N : Model (F.D (ink b)) B)

theorem bound (hd : 1 ≤ d) {s : ℕ} (hs : 1 ≤ s) (h : R.valid b (p^(d*s)))
    (ho : Odd p) (hu : F.unimod) (hi : Function.Injective F.ray)
    (hb : ∀ e, b e ≠ 0) (hn : F.ND (residue (ink b))) (ha : F.marking (p:=p) a) :
    ‖ι (R.phaseSum b hd hs h)‖ ≤
      F.bound * Real.sqrt ((p^(d*s):ℕ):ℝ) ^ Fintype.card I :=
  R.weight b ι hd hs h hn ha (unimod_path b a ho hu hi hb hn)
end Spin

end

end Toric

end

end TgfqtShortProof
