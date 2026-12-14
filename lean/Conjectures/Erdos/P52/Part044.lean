import Mathlib
import Conjectures.Erdos.P52.Part033
import Conjectures.Erdos.P52.Part036
import Conjectures.Erdos.P52.Part037
import Conjectures.Erdos.P52.Part043

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ModularTests
noncomputable section
open Classical Finset MvPolynomial ScaledRows

variable {ι J K R : Type} [Field K] [CommRing R] {B p : ℕ}

def Exp (ι : Type) (B : ℕ) := {x : ι →₀ ℕ // x.degree ≤ B}
instance [Finite ι] : Fintype (Exp ι B) := (Finsupp.finite_of_degree_le B).fintype

variable [Finite ι]

def form (w : Exp ι B → R) : MvPolynomial ι R := ∑ e, monomial e.val (w e)
def vector (B : ℕ) (f : MvPolynomial ι R) : Exp ι B → R := fun e => f.coeff e.val

set_option maxHeartbeats 4000000 in
lemma vector_form (w : Exp ι B → R) : vector B (form w) = w := by
  funext e
  rw [vector,form,coeff_sum,sum_eq_single e,coeff_monomial,ite_eq_left rfl]
  · intro a _ h
    rw [coeff_monomial,ite_eq_right (fun he => h (Subtype.ext he))]
  simp

omit [Finite ι] in
set_option maxHeartbeats 4000000 in
lemma exp_degree (e : Exp ι B) : (e.val.sum (fun _ n => n)) ≤ B := by
  have h := e.property
  rwa [Finsupp.degree_apply] at h

set_option maxHeartbeats 4000000 in
lemma form_degree (w : Exp ι B → R) : (form w).totalDegree ≤ B := by
  refine totalDegree_finsetSum_le ?_
  intro e _
  by_cases hz : w e = 0
  · simp [hz]
  rw [totalDegree_monomial _ hz]
  exact exp_degree e

set_option maxHeartbeats 4000000 in
lemma form_vector {f : MvPolynomial ι R} (hd : f.totalDegree ≤ B) :
    form (vector B f) = f := by
  apply MvPolynomial.ext
  intro e
  by_cases h : e.degree ≤ B
  · exact congrFun (vector_form (vector B f)) (⟨e,h⟩ : Exp ι B)
  have hn : e ∉ f.support := by
    intro he
    apply h
    rw [Finsupp.degree_apply]
    exact (le_totalDegree he).trans hd
  rw [notMem_support_iff.mp hn,form,coeff_sum]
  exact sum_eq_zero fun i _ => by
    rw [coeff_monomial,ite_eq_right (fun he : i.val = e => h (he ▸ i.property))]

def sample (B : ℕ) (x : J → ι → ℤ) : Matrix J (Exp ι B) ℤ :=
  Matrix.of fun i e => e.val.prod (fun j d => (x i j)^d)

set_option maxHeartbeats 4000000 in
lemma sample_form (x : J → ι → ℤ) (w : Exp ι B → R) (i : J) :
    ((sample B x).map (Int.castRingHom R)).mulVec w i =
      eval (fun j => ↑(x i j)) (form w) := by
  simp only [Matrix.mulVec,dotProduct,form,map_sum,eval_monomial,sample,
    Matrix.map_apply,Matrix.of_apply,Finsupp.prod,map_prod,map_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

section
variable {I : Type} [Fintype I] [Fintype J]
def gram (M : Matrix J I ℤ) := M.transpose * M

set_option maxHeartbeats 4000000 in
lemma cast_gram (M : Matrix J I ℤ) :
    (Int.castRingHom R).mapMatrix (gram M) =
      (M.map (Int.castRingHom R)).transpose * (M.map (Int.castRingHom R)) := by
  ext i j
  simp [gram,Matrix.mul_apply]

set_option maxHeartbeats 4000000 in
lemma gram_ne_zero (M : Matrix J I ℤ)
    (h : ∀ v, (M.map (Int.castRingHom ℚ)).mulVec v = 0 → v = 0) : (gram M).det ≠ 0 := by
  let Q := M.map (Int.castRingHom ℚ)
  have he : LinearMap.ker Q.mulVecLin = ⊥ := LinearMap.ker_eq_bot'.mpr h
  have hi : Function.Injective (Q.transpose * Q).mulVec :=
    LinearMap.ker_eq_bot.mp ((Matrix.ker_mulVecLin_transpose_mul_self Q).trans he)
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  intro h0
  have hc := (Int.castRingHom ℚ).map_det (gram M)
  rw [h0,map_zero,cast_gram] at hc
  exact hn.ne_zero hc.symm

set_option maxHeartbeats 4000000 in
lemma preserve [CharP K p] (M : Matrix J I ℤ)
    (h : ∀ v, (M.map (Int.castRingHom ℚ)).mulVec v = 0 → v = 0)
    (hp : (gram M).det.natAbs < p) (v : I → K)
    (hv : (M.map (Int.castRingHom K)).mulVec v = 0) : v = 0 := by
  have hn : ((Int.castRingHom K).mapMatrix (gram M)).det ≠ 0 := by
    rw [← RingHom.map_det,Int.coe_castRingHom,ne_eq,CharP.intCast_eq_zero_iff K p,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact fun hd => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (gram_ne_zero M h)) hd)
  apply Matrix.eq_zero_of_mulVec_eq_zero hn
  rw [cast_gram,← Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero]
end

set_option maxHeartbeats 4000000 in
theorem transfer [Fintype J] (x : J → ι → ℤ)
    (h : Tests (fun y => y ∈ Set.range x) B) :
    ∃ d : ℕ, ∀ (p : ℕ), d < p → ∀ (K : Type) [Field K] [CharP K p]
      (f : MvPolynomial ι K), f.totalDegree ≤ B →
      (∀ i, eval (fun j => ↑(x i j)) f = 0) → f = 0 := by
  let M := sample B x
  have he (v : Exp ι B → ℚ) (hv : (M.map (Int.castRingHom ℚ)).mulVec v = 0) :
      v = 0 := by
    have ht : form v = 0 := by
      apply h _ (form_degree v)
      rintro _ ⟨i,rfl⟩
      rw [← sample_form]
      exact congrFun hv i
    rw [← vector_form v,ht]
    ext
    simp [vector]
  refine ⟨(gram M).det.natAbs,?_⟩
  intro p hp K _ _ f hf hz
  have hh : vector B f = 0 := by
    apply preserve M he hp
    funext i
    rw [show M = sample B x from rfl,sample_form,form_vector hf]
    exact hz i
  rw [← form_vector hf,hh]
  simp [form]

omit [Finite ι] in
set_option maxHeartbeats 4000000 in
lemma each_le (e : Exp ι B) (i : ι) : e.val i ≤ B := by
  by_cases h : e.val i = 0
  · simp [h]
  exact le_trans (single_le_sum (f := fun j => e.val j) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr h)) (exp_degree e)

section
variable [Fintype J]
set_option maxHeartbeats 4000000 in
lemma card_le : Fintype.card (Exp J B) ≤ (B+1)^Fintype.card J := by
  let L : Exp J B → J → Fin (B+1) := fun e i => ⟨e.val i,Nat.lt_succ_of_le (each_le _ _)⟩
  have hL : Function.Injective L := fun _ _ h =>
    Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective L hL

set_option maxHeartbeats 4000000 in
lemma card_ge {r : ℕ} (hr : Fintype.card J*r ≤ B) :
    (r+1)^Fintype.card J ≤ Fintype.card (Exp J B) := by
  let f (u : J → Fin (r+1)) := Finsupp.equivFunOnFinite.symm fun i => (u i).val
  have h (u : J → Fin (r+1)) : (f u).degree ≤ B := by
    rw [Finsupp.degree_apply]
    apply le_trans _ hr
    calc
      _ ≤ ∑ i ∈ (f u).support, r :=
        sum_le_sum fun i _ => Nat.le_of_lt_succ (u i).isLt
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_univ _)
  let L : (J → Fin (r+1)) → Exp J B := fun u => ⟨f u,h u⟩
  have hL : Function.Injective L := by
    intro a b he
    have ht : f a = f b := congrArg Subtype.val he
    exact funext fun i => Fin.ext (DFunLike.congr_fun ht i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective L hL
end
end
end ModularTests
end

section
namespace TaylorProbes
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations BasePowers
open ModularTests (Exp exp_degree)

variable {α K L I R : Type} [Field K] [CommRing R]
variable {s p J E d : ℕ} {x : α → ℤ}

def entry (x : α → ℤ) (H : ZPoly α) (i q : α →₀ ℕ) : ℤ :=
  (plain x (monomial i 1 * H)).coeff q

abbrev Row (α : Type) (D : L → ℕ) := Σ l, Exp α (D l)

def probes (D : L → ℕ) (J : ℕ) (H : L → ZPoly α) (x : α → ℤ) (l : L) :
    Matrix (Row α D) (Exp α J) ℤ :=
  Matrix.of fun i q => if i.1 = l then entry x (H l) i.2.val q.val else 0

def rows (D : L → ℕ) (B : L → Pair α s K) : Row α D → Scalar α s K :=
  fun i => (B i.1).coeff i.2.val

set_option maxHeartbeats 4000000 in
lemma atom_entry (x : α → ℤ) (H : ZPoly α) (i q : α →₀ ℕ) (a : Scalar α s K) :
    a * (entry x H i q : Scalar α s K) = (plain x (monomial i a * ordinary s K H)).coeff q := by
  have he : monomial i a * ordinary s K H = C a * ordinary s K (monomial i 1 * H) := by
    rw [ordinary,map_mul,map_monomial,map_one,← mul_assoc,C_mul_monomial,mul_one]
  rw [he,map_mul,plain_C,coeff_C_mul,ordinary,plain_map,coeff_map]
  rfl

variable [Fintype α]

set_option maxHeartbeats 4000000 in
lemma decode (x : α → ℤ) (H : ZPoly α) (F : Pair α s K) (hd : F.totalDegree ≤ d)
    (q : α →₀ ℕ) :
    ∑ i : Exp α d, F.coeff i.val * (entry x H i.val q : Scalar α s K) =
      (plain x (F * ordinary s K H)).coeff q := by
  have ht : F * ordinary s K H =
      ∑ i : Exp α d, monomial i.val (F.coeff i.val) * ordinary s K H := by
    rw [← sum_mul]
    exact congrArg (· * ordinary s K H) (ModularTests.form_vector hd).symm
  rw [ht,map_sum,coeff_sum]
  exact sum_congr rfl fun i _ => atom_entry x H i.val q _

variable [Fintype L]

set_option maxHeartbeats 4000000 in
lemma decode_block (x : α → ℤ) (D : L → ℕ) (H : L → ZPoly α) (B : L → Pair α s K)
    (l : L) (hd : (B l).totalDegree ≤ D l) (q : Exp α J) :
    ∑ i, rows D B i * (probes D J H x l i q : Scalar α s K) =
      (plain x (B l * ordinary s K (H l))).coeff q.val := by
  rw [← decode _ _ _ hd,Fintype.sum_sigma,sum_eq_single_of_mem l (mem_univ _)]
  · simp [rows,probes]
  intro b _ h
  simp [rows,probes,h]

omit [Fintype α] [Fintype L] in
set_option maxHeartbeats 4000000 in
lemma row_degree (D : L → ℕ) {B : L → Pair α s K} (h : ∀ l, Zdeg p d (B l))
    (i : Row α D) : Bound (deg p) d (rows D B i) := (h _).coeff _

omit [Fintype α] [Fintype L] in
set_option maxHeartbeats 4000000 in
lemma disjoint (D : L → ℕ) (x : α → ℤ) (H : L → ZPoly α)
    {l k : L} (hl : l ≠ k) (i : Row α D) (q r : Exp α J) :
    probes D J H x l i q * probes D J H x k i r = 0 := by
  by_cases h : i.1 = l
  · simp [probes,h,hl]
  simp [probes,h]

def response {β γ : Type} [Fintype β] (w : β → R) (M : Matrix β γ ℤ) (q : γ) : R :=
  ∑ i, w i * (M i q : R)

variable [Fact p.Prime]
def Certified {β γ : Type} [Fintype β] (x : I → α → ℤ) (M : I → L → Matrix β γ ℤ)
    (s N D p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  ∀ (t : I) (r : γ), ∃ w : β → Scalar α s K,
    (∀ i, Bound (deg p) D (w i)) ∧
    (∀ i l k q, High (pointZ p s K (x i)) ((N:ℤ)+1)
      (response w (M i l) q - response w (M i k) q)) ∧
    (∀ l q, High (pointZ p s K (x t)) ((N:ℤ)+1)
      (response w (M t l) q - if r = q then 1 else 0))

omit [Fintype α] [Fintype L] in
set_option maxHeartbeats 4000000 in
lemma remove_joint {F : Pair α s K} {x : α → ℤ}
    (h : Near p x (2*J*p^s+1) F) (q : Exp α J) :
    High (pointZ p s K x) (((J*p^s:ℕ):ℤ)+1) ((plain x F).coeff q.val) := by
  apply (h.take q.val).mono
  have he : (q.val.degree:ℤ) ≤ J := by exact_mod_cast q.property
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ (p:ℤ)^s by positivity)
  push_cast
  linarith

omit [Fintype α] [Fintype L] in
set_option maxHeartbeats 4000000 in
lemma swap_diag {A F : Scalar α s K} {x : α → ℤ}
    (h : High (pointZ p s K x) (((J*p^s:ℕ):ℤ)+1) (A*F-1))
    (i q : Exp α J) :
    High (pointZ p s K x) (((J*p^s:ℕ):ℤ)+1)
      ((plain x (C A * ordinary s K (plain (-x) (monomial i.val 1)) * C F)).coeff q.val -
        if i = q then 1 else 0) := by
  rw [map_mul,map_mul,plain_C,plain_C,ordinary,plain_map,plain_undo,map_monomial,map_one,
    mul_right_comm,← map_mul,coeff_C_mul,coeff_monomial]
  by_cases he : i = q
  · subst i
    simpa using h
  have hh : i.val ≠ q.val := fun hi => he (Subtype.ext hi)
  simp only [ite_eq_right hh,ite_eq_right he,mul_zero,sub_zero,High,map_zero]
  exact Bound.zero _ _

variable [CharP K p] [Infinite K]

set_option maxHeartbeats 4000000 in
theorem certify {D : L → ℕ} {W : ℕ} {x : I → α → ℤ} {H : L → ZPoly α}
    (h : ∀ t : I, ∃ F : Scalar α s K, ∃ B : L → Pair α s K,
      WittEvaluation.run (RingHom.id K) (pointZ p s K (x t)) F ≠ 0 ∧
      (∀ l, Zdeg p W (B l)) ∧
      (∀ l, J+(B l).totalDegree ≤ D l) ∧
      ∀ i l, Near p (x i) (2*J*p^s+1) (C F - ordinary s K (H l) * B l)) :
    Certified x (fun i => probes D J H (x i)) s (J*p^s) (J*p^s+W) p K := by
  intro t r
  obtain ⟨F,B,hf,hb,hd,hc⟩ := h t
  obtain ⟨A,ha,ha'⟩ := LocalInverse.inverse (J*p^s) hf
  let Q : ZPoly α := plain (-(x t)) (monomial r.val 1)
  let V := C A * ordinary s K Q
  let W' := fun l => V*B l
  have hv : Zdeg p (J*p^s) V := by
    exact ((Zdeg.scalar ha).mul (ordinary_z _)).mono (by omega)
  have ht : V.totalDegree ≤ J := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C,zero_add]
    exact (ordinary_t Q).trans ((plain_degree ..).trans
      ((totalDegree_monomial _ one_ne_zero).trans_le (exp_degree r)))
  have hw (l) : (W' l).totalDegree ≤ D l :=
    (totalDegree_mul ..).trans ((Nat.add_le_add_right ht _).trans (hd l))
  let w := rows D W'
  have hh (i : I) (l : L) (q : Exp α J) :
      High (pointZ p s K (x i)) (((J*p^s:ℕ):ℤ)+1)
        ((plain (x i) (V*C F)).coeff q.val - response w (probes D J H (x i) l) q) := by
    have hn := (Near.all p (x i) V).mul (hc i l)
    rw [zero_add,mul_sub,mul_left_comm V, mul_comm (ordinary _ _ _)] at hn
    have hm := remove_joint hn q
    rw [map_sub,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply] at hm
    unfold response w
    rw [decode_block _ _ _ W' _ (hw l)]
    exact hm
  refine ⟨w,row_degree D (fun l => hv.mul (hb l)),?_,?_⟩
  · intro i l k q
    have he := (hh i k q).sub (hh i l q)
    rw [sub_sub_sub_cancel_left] at he
    exact he
  intro l q
  have he := (swap_diag ha' r q).sub (hh t l q)
  change High _ _ ((plain (x t) (V*C F)).coeff q.val - _ - _) at he
  rw [sub_sub_sub_cancel_left] at he
  exact he

omit [Fintype α] [Fintype L] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Certified.mono {β γ : Type} [Fintype β] {x : I → α → ℤ} {M : I → L → Matrix β γ ℤ}
    {N D N' D' : ℕ} (h : Certified x M s N D p K) (hn : N' ≤ N) (hd : D ≤ D') :
    Certified x M s N' D' p K := by
  intro t r
  obtain ⟨w,hw,hc,ht⟩ := h t r
  exact ⟨w,fun i => (hw i).mono (by omega),
    fun i l k q => (hc i l k q).mono (by omega),fun l q => (ht l q).mono (by omega)⟩

end
end TaylorProbes
end

section
namespace QuotientStep
noncomputable section
open Function

variable {R : Type} [CommRing R] {D E L : R → R} {f h : R} {p n : ℕ}

structure Leibniz (D : R → R) : Prop where
  zero : D 0 = 0
  sub : ∀ x y, D (x-y) = D x - D y
  mul : ∀ x y, D (x*y) = x*D y + D x*y

def bracket (D : R → R) (h f : R) := h * D f - D h * f

set_option maxHeartbeats 4000000 in
lemma Leibniz.kill (hL : Leibniz L) (hd : Leibniz D) (hD : Function.Commute L D)
    (hh : L h = 0) (hf : L f = 0) : L (bracket D h f) = 0 := by
  rw [bracket,hL.sub,hL.mul,hL.mul,hD _,hD _,hh,hf,hd.zero]
  simp

set_option maxHeartbeats 4000000 in
lemma Leibniz.lower (hE : Leibniz E) (hd : Leibniz D) (hD : Function.Commute E D) (hh : E h = 0)
    (hn : E^[n] f = h) : E^[n] (bracket D h f) = 0 := by
  have he (r : ℕ) : E^[r] (bracket D h f) = bracket D h (E^[r] f) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [iterate_succ_apply',ih,iterate_succ_apply',bracket,bracket,hE.sub,hE.mul,hE.mul,
        hD _,hD _,hh,hd.zero]
      simp
  rw [he,hn,bracket,mul_comm,sub_self]

variable [IsDomain R]

set_option maxHeartbeats 4000000 in
lemma Leibniz.ratio (hD : Leibniz D) (hh : h ≠ 0) (h₁ : h * D f = D h * f)
    (n : ℕ) : h * D^[n] f = D^[n] h * f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := congrArg D ih
    rw [hD.mul,hD.mul] at hd
    rw [iterate_succ_apply',iterate_succ_apply']
    apply mul_left_cancel₀ hh
    linear_combination h * hd - D h * ih + D^[n] h * h₁

set_option maxHeartbeats 4000000 in
lemma Leibniz.nonzero (hD : Leibniz D) (he : D^[p] = E) (hh : h ≠ 0)
    (hk : E h = 0) (hf : E f ≠ 0) : bracket D h f ≠ 0 := by
  intro h0
  have h1 := hD.ratio hh (sub_eq_zero.mp h0) p
  rw [he,hk,zero_mul] at h1
  exact mul_ne_zero hh hf h1

omit [IsDomain R] in
set_option maxHeartbeats 4000000 in
lemma maximal (hf : f ≠ 0) (h0 : E^[n+1] f = 0) :
    ∃ r ≤ n, E^[r] f ≠ 0 ∧ E (E^[r] f) = 0 := by
  induction n with
  | zero => exact ⟨0,le_rfl,hf,h0⟩
  | succ n ih =>
    by_cases h : E^[n+1] f = 0
    · obtain ⟨r,hr,hs⟩ := ih h
      exact ⟨r,hr.trans (Nat.le_succ n),hs⟩
    exact ⟨n+1,le_rfl,h,by rwa [iterate_succ_apply'] at h0⟩
end
end QuotientStep
end

section
namespace JetElimination
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open WittTangents RootJets QuotientStep

variable {ι K : Type} [Field K] {p s n a : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e b : ℤ} {Y : Set (Slot ι s)}
variable {z : Points ι p s K} {S : Set (Points ι p s K)} {k l : Fin (s+1)} {i : ι}

def Killed (p : ℕ) [Fact p.Prime] (Y : Set (Slot ι s)) (f : Scalar ι s K) :=
  ∀ u ∈ Y, T p u f = 0

set_option maxHeartbeats 4000000 in
lemma Killed.mono (h : Killed p Y f) {Z} (hz : Z ⊆ Y) : Killed p Z f :=
  fun u hu => h u (hz hu)

set_option maxHeartbeats 4000000 in
lemma Killed.insert (h : Killed p Y f) {u} (hu : T p u f = 0) : Killed p (insert u Y) f := by
  rintro v (rfl | hv)
  · exact hu
  exact h v hv

variable [Infinite K]
set_option maxHeartbeats 4000000 in
lemma law (u : Slot ι s) : Leibniz (T p u (K := K)) :=
  ⟨T_zero _,T_sub u,T_mul u⟩

set_option maxHeartbeats 4000000 in
lemma Killed.iterate (h : Killed p Y f) (u : Slot ι s) (n : ℕ) : Killed p Y ((T p u)^[n] f) := by
  intro v hv
  have hc : Function.Commute (T p v (K := K)) (T p u) := T_comm v u
  rw [hc.iterate_right n f,h v hv]
  exact Function.iterate_fixed (T_zero _) _

set_option maxHeartbeats 4000000 in
lemma Killed.brack (h : Killed p Y f) (k : Killed p Y g) (u : Slot ι s) :
    Killed p Y (bracket (T p u) g f) :=
  fun v hv => (law v).kill (law u) (T_comm v u) (k v hv) (h v hv)

set_option maxHeartbeats 4000000 in
lemma Killed.pow (h : Killed p Y f) (r : ℕ) : Killed p Y (f^r) := by
  induction r with
  | zero =>
    intro v _
    rw [pow_zero,← map_one (C : K →+* Scalar ι s K),T_C]
  | succ r ih =>
    intro v hv
    rw [pow_succ,T_mul,ih v hv,h v hv,mul_zero,zero_mul,add_zero]

structure Live (S : Set (Points ι p s K)) (Y : Set (Slot ι s)) (d e : ℤ)
    (f : Scalar ι s K) : Prop where
  nz : f ≠ 0
  degree : Bound (deg p) d f
  high : ∀ z ∈ S, High z e f
  killed : Killed p Y f

omit [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Live.mono (h : Live S Y d e f) {d' e' : ℤ} (hd : d ≤ d') (he : e' ≤ e) :
    Live S Y d' e' f :=
  ⟨h.nz,h.degree.mono hd,fun z hz => (h.high z hz).mono he,h.killed⟩

omit [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma Live.add (h : Live S Y d e f) {v} (hv : T p v f = 0) :
    Live S (insert v Y) d e f := { h with killed := h.killed.insert hv }

omit [Infinite K] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma degree_nn (h : Bound (deg p) d f) (hf : f ≠ 0) : 0 ≤ d := by
  obtain ⟨x,hx⟩ := support_nonempty.mpr hf
  apply le_trans _ (h x hx)
  rw [w_deg]; positivity

variable [CharP K p]
set_option maxHeartbeats 4000000 in
lemma iter_degree (h : Bound (deg p) d f) (i : ι) (k : Fin (s+1)) (r : ℕ) :
    Bound (deg p) (d - r * (p:ℤ)^k.val) ((T p (i,k))^[r] f) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (T_bound ih i k).mono (le_of_eq (by push_cast; ring))

set_option maxHeartbeats 4000000 in
lemma iter_high (h : High z e f) (i : ι) (k : Fin (s+1)) (r : ℕ) :
    High z (e - r * (p:ℤ)^k.val) ((T p (i,k))^[r] f) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (T_high ih i k).mono (le_of_eq (by push_cast; ring))

set_option maxHeartbeats 4000000 in
lemma brack_high (h : High z e f) (g : Scalar ι s K) (i : ι) (k : Fin (s+1)) :
    High z (e - (p:ℤ)^k.val) (bracket (T p (i,k)) g f) := by
  apply High.sub
  · exact ((High.nonneg z g).mul (T_high h i k)).mono (by omega)
  exact ((High.nonneg z _).mul h).mono (by rw [zero_add]; exact sub_le_self _ (by positivity))

set_option maxHeartbeats 4000000 in
lemma brack_degree (h : Bound (deg p) d f) (hg : Bound (deg p) d g) (i : ι) (k : Fin (s+1)) :
    Bound (deg p) (2*d) (bracket (T p (i,k)) g f) := by
  have he : d - (p:ℤ)^k.val ≤ d := sub_le_self _ (by positivity)
  apply Bound.sub
  · exact (hg.mul (T_bound h i k)).mono (by omega)
  exact ((T_bound hg i k).mul h).mono (by omega)

set_option maxHeartbeats 4000000 in
lemma lower_once (hs : l.val = k.val + 1) (h : Live S Y d e f)
    (hn : (T p (i,l))^[n+1+1] f = 0) :
    ∃ g, Live S Y (2*d) (e - (p:ℤ)^k.val) g ∧ (T p (i,l))^[n+1] g = 0 := by
  let r := (T p (i,l))^[n+1] f
  by_cases hr : r = 0
  · have := degree_nn h.degree h.nz
    exact ⟨f,h.mono (by omega) (sub_le_self _ (by positivity)),hr⟩
  have hf : T p (i,l) f ≠ 0 := by
    intro he
    apply hr
    unfold r
    rw [Function.iterate_succ_apply,he]
    exact Function.iterate_fixed (T_zero _) _
  have he : T p (i,l) r = 0 := by rwa [Function.iterate_succ_apply'] at hn
  have hd : Bound (deg p) d r := (iter_degree h.degree i l (n+1)).mono (sub_le_self _ (by positivity))
  refine ⟨bracket (T p (i,k)) r f,⟨?_,brack_degree h.degree hd i k,
    fun z hz => brack_high (h.high z hz) _ _ _,?_⟩,?_⟩
  · exact (law _).nonzero (advance i hs) hr he hf
  · exact h.killed.brack (h.killed.iterate _ _) _
  exact (law _).lower (law _) (T_comm _ _) he rfl

set_option maxHeartbeats 4000000 in
lemma lower_all (hs : l.val = k.val + 1) (h : Live S Y d e f)
    (hn : (T p (i,l))^[n+1] f = 0) :
    ∃ g, Live S (insert (i,l) Y) (2^n * d) (e - n * (p:ℤ)^k.val) g := by
  induction n generalizing f d e with
  | zero =>
    exact ⟨f,by simpa using h.add (show T p (i,l) f = 0 from hn)⟩
  | succ n ih =>
    obtain ⟨g,hg,hn'⟩ := lower_once hs h hn
    obtain ⟨t,ht⟩ := ih hg hn'
    exact ⟨t,ht.mono (by rw [pow_succ,mul_assoc]) (le_of_eq (by push_cast; ring))⟩

set_option maxHeartbeats 4000000 in
lemma chain_end (h : Bound (deg p) (a*(p:ℤ)^l.val) f) (i : ι) :
    (T p (i,l))^[a+1] f = 0 := by
  by_contra hne
  have ht := degree_nn (iter_degree h i l (a+1)) hne
  have hp := (Fact.out : Nat.Prime p).pos
  have hv : 0 < (p:ℤ)^l.val := by positivity
  push_cast at ht
  linarith

noncomputable def cost (a : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => 2^(cost a n) * cost a n + 2*cost a n

def level (B : Finset ι) (k : Fin (s+1)) : Set (Slot ι s) :=
  (fun i => (i,k)) '' (B : Set ι)

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma level_insert (B : Finset ι) (k : Fin (s+1)) (i : ι) :
    level (insert i B) k = insert (i,k) (level B k) := by
  simp [level]

set_option maxHeartbeats 4000000 in
lemma remove_level (hs : l.val = k.val + 1)
    (h : Live S ∅ (a * (p:ℤ)^l.val) e f) (B : Finset ι) :
    ∃ g, Live S (level B l) (cost a B.card * (p:ℤ)^l.val)
        (e - cost a B.card * (p:ℤ)^k.val) g := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [card_empty,cost,level,coe_empty,Set.image_empty]
    exact ⟨f,h.mono le_rfl (sub_le_self _ (by positivity))⟩
  | @insert i B hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨G,hG⟩ := lower_all hs hg (chain_end hg.degree i)
    rw [level_insert,card_insert_of_notMem hi,cost]
    refine ⟨G,hG.mono ?_ ?_⟩
    · push_cast
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push_cast
      rw [sub_sub,← two_mul,← mul_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity)) (by positivity)) _

set_option maxHeartbeats 4000000 in
lemma remove_base (h : Live S Y d e f) (hl : ∀ i, (i,l) ∈ Y) (B : Finset ι) :
    ∃ g, Live S (level B 0 ∪ Y) d (e - B.card * (p:ℤ)^l.val) g := by
  induction B using Finset.induction_on with
  | empty =>
    simp only [card_empty,level,coe_empty,Set.image_empty,Set.empty_union,Nat.cast_zero,zero_mul,
      sub_zero]
    exact ⟨f,h⟩
  | @insert i B hi ih =>
    obtain ⟨g,hg⟩ := ih
    have he : (T p (i,0))^[p^l.val+1] g = 0 := by
      rw [Function.iterate_succ_apply',power_base,hg.killed _ (.inr (hl i)),T_zero]
    obtain ⟨r,hr,hn,he⟩ := QuotientStep.maximal hg.nz he
    rw [level_insert,Set.insert_union,card_insert_of_notMem hi]
    refine ⟨_,⟨hn,(iter_degree hg.degree i 0 r).mono (sub_le_self _ (by positivity)),
      fun z hz => (iter_high (hg.high z hz) i 0 r).mono ?_,
      (hg.killed.iterate _ _).insert he⟩⟩
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Fin.val_zero,pow_zero,mul_one,sub_sub]
    gcongr
    exact_mod_cast hr

end
end JetElimination
end

section
namespace JetProjection
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open WittTangents RootJets JetElimination
open Finsupp (weight)
variable {ι K : Type} [Field K] {p s n a : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e b : ℤ} {Y : Set (Slot ι s)}
variable {S : Set (Points ι p s K)} {k l : Fin (s+1)}

def enlarge (a m : ℕ) := 2*(m+1) * cost a m

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma arithmetic (c m : ℕ) (q : ℤ) (hq : 0 ≤ q) (hp : 2*c ≤ p) :
    p*q ≤ (2*((m:ℤ)+1)) * (p*q - c*q) - m*(p*q) := by
  have he : (2:ℤ)*c ≤ p := by exact_mod_cast hp
  have ht := mul_le_mul_of_nonneg_right he
    (show 0 ≤ ((m:ℤ)+1)*q by positivity)
  linarith

variable [CharP K p] [Infinite K] [Fintype ι] [PerfectRing K p]
set_option maxHeartbeats 4000000 in
lemma descend (hs : l.val = k.val + 1)
    (h : Live S ∅ (a*(p:ℤ)^l.val) ((p:ℤ)^l.val) f)
    (hp : 2*cost a (Fintype.card ι) ≤ p) :
    ∃ g, Live S ∅ ((enlarge a (Fintype.card ι):ℤ)*(p:ℤ)^k.val) ((p:ℤ)^k.val) g := by
  obtain ⟨g,hg⟩ := remove_level hs h Finset.univ
  let m := Fintype.card ι
  let r := 2*(m+1)
  have hG : Live S (level Finset.univ l) ((r:ℤ)*(cost a m * (p:ℤ)^l.val))
      ((r:ℤ)*((p:ℤ)^l.val - cost a m * (p:ℤ)^k.val)) (g^r) :=
    ⟨pow_ne_zero _ hg.nz,hg.degree.pow _,fun z hz => (hg.high z hz).pow r,hg.killed.pow _⟩
  have hy (i : ι) : (i,l) ∈ level Finset.univ l := ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨u,hu⟩ := remove_base hG hy Finset.univ
  have hu0 (i) : T p (i,0) u = 0 := hu.killed _ (.inl ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨v,rfl⟩ := root hu0
  refine ⟨v,⟨fun hv => hu.nz (by rw [hv,zero_pow (Fact.out : Nat.Prime p).ne_zero]),
    unpower (p := p) (hu.degree.mono ?_),fun z hz => unpower_high ((hu.high z hz).mono ?_),
    fun _ hy => False.elim (Set.notMem_empty _ hy)⟩⟩
  · apply le_of_eq
    simp only [hs,pow_succ,r,m,enlarge,Nat.cast_mul]
    ring
  · simp only [hs,pow_succ',r,m,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    exact arithmetic _ _ _ (by positivity) hp

noncomputable def cap (m : ℕ) : ℕ → ℕ → ℕ
  | 0,a => a
  | n+1,a => max (2*cost a m) (cap m n (enlarge a m))

set_option maxHeartbeats 4000000 in
lemma descend_all (hn : n ≤ s)
    (h : Live S ∅ (a*(p:ℤ)^n) ((p:ℤ)^n) f)
    (hp : cap (Fintype.card ι) n a < p) :
    ∃ g, Live S ∅ (cap (Fintype.card ι) n a) 1 g := by
  induction n generalizing a f with
  | zero => exact ⟨f,by simpa [cap] using h⟩
  | succ n ih =>
    rw [cap, max_lt_iff] at hp
    obtain ⟨g,hg⟩ := descend (k := ⟨n,by omega⟩) (l := ⟨n+1,by omega⟩) rfl h hp.1.le
    obtain ⟨t,ht⟩ := ih (by omega) hg hp.2
    exact ⟨t,ht.mono (by rw [cap]; exact_mod_cast le_max_right _ _) le_rfl⟩

omit [CharP K p] [Infinite K] [Fintype ι] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma base_only (hf : Bound (deg p) a f) (hp : a < p) {x : Expn ι s}
    (hx : x ∈ f.support) (i : Slot ι s) (hi : i ∈ x.support) : i.2 = 0 := by
  have he := hf x hx
  rw [w_deg] at he
  have hw : weight (SlotCounts.wt p) x ≤ a := by exact_mod_cast he
  by_contra hn
  have h₀ : 1 ≤ i.2.val := Nat.one_le_iff_ne_zero.mpr (by simpa using hn)
  have hi' : 1 ≤ x i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  apply hp.not_ge
  refine le_trans ?_ hw
  rw [Finsupp.weight_apply,Finsupp.sum]
  apply le_trans _ (single_le_sum (f := fun j => x j • SlotCounts.wt p j)
    (fun _ _ => Nat.zero_le _) hi)
  rw [smul_eq_mul,SlotCounts.wt]
  have hpos := (Fact.out : Nat.Prime p).pos
  exact (show p ≤ p^i.2.val by simpa using Nat.pow_le_pow_right hpos h₀).trans
    (Nat.le_mul_of_pos_left _ hi')

omit [CharP K p] [Infinite K] [Fintype ι] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma collapse (hf : Bound (deg p) a f) (hp : a < p) :
    ∃ F : MvPolynomial ι K, F.totalDegree ≤ a ∧ rename (fun i => (i,(0:Fin (s+1)))) F = f := by
  refine ⟨rename Prod.fst f,(totalDegree_rename_le ..).trans ?_,?_⟩
  · rw [totalDegree]
    apply Finset.sup_le
    intro x hx
    have he := hf _ hx
    rw [w_deg] at he
    apply le_trans _ (show weight (SlotCounts.wt p) x ≤ a by exact_mod_cast he)
    rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
    exact sum_le_sum fun i _ => by rw [SlotCounts.wt,base_only hf hp hx i (by assumption),
      Fin.val_zero,pow_zero,smul_eq_mul,mul_one]
  rw [rename_rename,← support_sum_monomial_coeff f,map_sum]
  apply sum_congr rfl
  intro x hx
  rw [rename_monomial]
  apply congrArg (fun d => monomial d _)
  refine Eq.trans (Finsupp.mapDomain_congr (g := id) ?_) Finsupp.mapDomain_id
  intro i hi
  exact Prod.ext rfl (base_only hf hp hx _ hi).symm

set_option maxHeartbeats 4000000 in
theorem project (hf : Bound (deg p) (a*(p:ℤ)^s) f) (hn : f ≠ 0)
    (hp : cap (Fintype.card ι) s a < p) :
    ∃ F : MvPolynomial ι K, F ≠ 0 ∧ F.totalDegree ≤ cap (Fintype.card ι) s a ∧
    ∀ z : Points ι p s K, High z ((p:ℤ)^s) f → eval (fun i => (z i).coeff 0) F = 0 := by
  let Z : Set (Points ι p s K) := {z | High z ((p:ℤ)^s) f}
  have h : Live Z ∅ (a*(p:ℤ)^s) ((p:ℤ)^s) f :=
    ⟨hn,hf,fun _ hz => hz,fun _ h0 => False.elim (Set.notMem_empty _ h0)⟩
  obtain ⟨g,hg⟩ := descend_all le_rfl h hp
  obtain ⟨F,hF,hgF⟩ := collapse hg.degree hp
  refine ⟨F,fun he => hg.nz (by rw [← hgF,he,map_zero]),hF,?_⟩
  intro z hz
  have hv := (hg.high z hz).vanish (by decide)
  rw [← hgF,run,eval₂Hom_rename] at hv
  exact hv
end
end JetProjection
end

section
namespace LabelSelection
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues ResidueJets JetCutoff IntegralExpressions ScaledRows

variable {ι H Q K A α J I : Type} [Field K] {p s b T N : ℕ} [Fact p.Prime]

def Often (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K], Prop) :=
  ∀ n : ℕ, ∃ p : ℕ, n < p ∧ ∃ _ : Fact p.Prime, ∃ K : Type, ∃ _ : Field K,
    ∃ _ : CharP K p, ∃ _ : Infinite K, P p K

set_option maxHeartbeats 4000000 in
lemma Often.mono {P Q : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K], Prop}
    (h : Often P) (ht : ∀ (p : ℕ) [Fact p.Prime] (K : Type)
      [Field K] [CharP K p] [Infinite K], P p K → Q p K) : Often Q := by
  intro n
  obtain ⟨p,hp,hp',K,hK,hc,hi,h⟩ := h n
  exact ⟨p,hp,hp',K,hK,hc,hi,ht p K h⟩

set_option maxHeartbeats 4000000 in
lemma fixed_choice [Fintype I]
    (P : I → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K], Prop)
    (h : Often (fun p _ K _ _ _ => ∃ i, P i p K)) : ∃ i, Often (P i) := by
  by_contra! he
  unfold Often at he
  push Not at he
  choose n hn using he
  obtain ⟨p,hp,hp',K,hK,hc,hi,i,hi'⟩ := h (univ.sup n)
  exact hn i p (lt_of_le_of_lt (le_sup (mem_univ i)) hp) hp' K hK hc hi hi'

variable {Rows Slopes : J → Type} [∀ j, Fintype (Slopes j)]
variable (c : ∀ j, Chart ι (Rows j) (Slopes j))
variable [Fintype ι]

def Core (s T b : ℕ) (w : I → ι → ℤ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  ∀ i, ∃ f : Scalar ι s K, Bound (deg p) ((3 * Fintype.card ι * (T*p^s):ℕ):ℤ) f ∧
    (∀ j, Uniform (c j) p (b*(T*p^s)) f) ∧
    run (RingHom.id K) (pointZ p s K (w i)) f ≠ 0

omit [Fintype ι] in
set_option maxHeartbeats 4000000 in
lemma base_cast (x : ι → ℤ) (i : ι) :
    (pointZ p s K x i).coeff 0 = (x i : K) := by
  rw [← base_apply,pointZ,map_intCast]

variable [CharP K p] [Infinite K]
set_option maxHeartbeats 4000000 in
lemma prepare {w : I → ι → ℤ} {f : Scalar ι s K}
    (hT : s+1 ≤ T) (hf : Bound (deg p) ((3 * Fintype.card ι * (T*p^s):ℕ):ℤ) f)
    (hu : ∀ j, Uniform (c j) p ((b+1)*(T*p^s)) f)
    (h : ∀ i, ¬ High (pointZ p s K (w i)) ((p:ℤ)^s) f) : Core c s T b w p K := by
  intro i
  obtain ⟨x,hx,hz⟩ := witness (h i)
  refine ⟨jet p x f,(jet_bound (p := p) 1 hf x).mono ?_,fun j => uniform_jet (hu j) x ?_,hz⟩
  · change _ - weight (deg p) x ≤ _
    rw [w_deg]
    exact sub_le_self _ (by positivity)
  rw [w_deg] at hx
  have he : weight (SlotCounts.wt p) x < p^s := by exact_mod_cast hx
  rw [add_mul b,one_mul,add_comm (b*_)]
  exact Nat.add_le_add_right (Nat.mul_le_mul hT he.le) _

omit [Infinite K] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma repeat_core {w : I → ι → ℤ} (h : Core c s T b w p K) (m : ℕ) :
    Core c s (T*m) b w p K := by
  intro i
  obtain ⟨f,hf,hu,hz⟩ := h i
  refine ⟨f^m,(hf.pow m).mono (le_of_eq (by push_cast; ring)),?_,
    by rw [map_pow]; exact pow_ne_zero _ hz⟩
  intro j
  rw [show b*(T*m*p^s) = b*(T*p^s)*m by ring]
  exact uniform_pow (hu j) m

omit [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
theorem select [Fintype J] [∀ j, Fintype (Rows j)] [Nonempty ι]
    (hk : ∀ j, 8*(b+1)+16+(Fintype.card (Slopes j)+1) ≤ Fintype.card (Rows j)) :
    ∃ s T B : ℕ, 0 < s ∧ s+1 ≤ T ∧
      ∀ (I : Type) [Fintype I] (S : I → (ι → ℤ) → Prop),
        (∀ i, {x | S i x}.Finite) → (∀ i, Tests (S i) B) →
        ∃ w : I → ι → ℤ, (∀ i, S i (w i)) ∧ Often (fun p _ K _ _ _ => Core c s T b w p K) := by
  obtain ⟨s,T,hs,hT,haux⟩ := uniform_auxiliary c hk
  let B := JetProjection.cap (Fintype.card ι) s (3 * Fintype.card ι * T)
  refine ⟨s,T,B,hs,hT,?_⟩
  intro I hI S hfin ht
  let M (i : I) := {x // S i x}
  let (i : I) : Fintype (M i) := (hfin i).fintype
  let x (i : I) : M i → ι → ℤ := Subtype.val
  have he (i : I) : Tests (fun y => y ∈ Set.range (x i)) B := by
    intro f hf hz
    exact ht i f hf (fun a ha => hz a ⟨⟨a,ha⟩,rfl⟩)
  choose d hd using fun i => ModularTests.transfer (x i) (he i)
  let w (m : ∀ i, M i) := fun i => x i (m i)
  suffices h : Often (fun p _ K _ _ _ => ∃ m, Core c s T b (w m) p K) by
    obtain ⟨m,hm⟩ := fixed_choice (fun m p _ K _ _ _ => Core c s T b (w m) p K) h
    exact ⟨w m,fun i => (m i).property,hm⟩
  intro n
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (max n (max B (univ.sup d))+1)
  have hp0 := max_lt_iff.mp (Nat.lt_of_succ_le hp)
  obtain ⟨hB,hD⟩ := max_lt_iff.mp hp0.2
  let : Fact p.Prime := ⟨hp'⟩
  let K := AlgebraicClosure (ZMod p)
  refine ⟨p,hp0.1,inferInstance,K,inferInstance,inferInstance,inferInstance,?_⟩
  obtain ⟨f,hf,hg,hu⟩ := haux p K
  have hdeg : Bound (deg p) (((3 * Fintype.card ι * T:ℕ):ℤ)*(p:ℤ)^s) f := by
    apply hg.mono
    exact le_of_eq (by push_cast; ring)
  obtain ⟨F,hF,hdF,hvan⟩ := JetProjection.project hdeg hf hB
  have hx (i) : ∃ m : M i, ¬ High (pointZ p s K (x i m)) ((p:ℤ)^s) f := by
    by_contra! hn
    apply hF
    apply hd i p ((le_sup (mem_univ i)).trans_lt hD) K F hdF
    intro m
    simpa only [base_cast] using hvan _ (hn m)
  choose m hm using hx
  exact ⟨m,prepare c hT hg hu hm⟩
end
end LabelSelection
end

section
namespace PatternProbes
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations BasePowers
open PivotChart UniversalResidues ResidueJets JetCutoff WittEvaluation WittGrading
open LabelSelection TaylorProbes

variable {α K β I ι : Type} [Field K] {s p T J E b a A n d : ℕ} [Fact p.Prime]
variable {Rows Slopes : β → Type} [∀ j, Fintype (Slopes j)]
variable {c : ∀ j, Chart ι (Rows j) (Slopes j)}

structure Code (α : Type) (c : ∀ j, Chart ι (Rows j) (Slopes j)) where
  V : ι → ZPoly α
  U : ∀ j, Slopes j → ZPoly α
  G : β → ZPoly α
  Y : ∀ j, Rows j → ZPoly α

structure ValidCode (C : Code α c) (a A : ℕ) : Prop where
  le : a ≤ A
  v : ∀ i, (C.V i).totalDegree ≤ a
  u : ∀ j k, (C.U j k).totalDegree ≤ A
  g : ∀ j, (C.G j).totalDegree ≤ A
  y : ∀ j k, (C.Y j k).totalDegree ≤ A

def ExactAt (C : Code α c) (x : α → ℤ) :=
  ∀ j, Fits (c j) C.V (C.U j) (C.G j) (C.Y j) x

def modulus (C : Code α c) (l : Option β) := l.elim 1 C.G

def expansion (a A : ℕ) (l : Option β) := l.elim a (fun _ => A+A)
def sizeG (A : ℕ) (l : Option β) := l.elim 0 (fun _ => A)
def length (a A d E J : ℕ) (l : Option β) :=
  J + (expansion a A l * d + (E+2*J) * sizeG A l)

def multipliers (C : Code α c) (E : ℕ) (l : Option β) := modulus C l ^ E

variable {C : Code α c} {x : I → α → ℤ}
omit [∀ j, Fintype (Slopes j)] in
set_option maxHeartbeats 4000000 in
lemma g_degree (h : ValidCode C a A) (l : Option β) :
    (modulus C l).totalDegree ≤ sizeG A l := by
  cases l with
  | none => simp [modulus,sizeG]
  | some j => exact h.g j

variable [CharP K p] [Infinite K]
set_option maxHeartbeats 4000000 in
lemma approximants (h : ValidCode C a A) {f : Scalar ι s K}
    (hf : Bound (deg p) ((d*p^s:ℕ):ℤ) f)
    (hu : ∀ j, Uniform (c j) p b f)
    (hr : (s+1)*(2*J*p^s) + (E+2*J)*p^s ≤ b) (l : Option β) :
    ∃ Φ : Scalar α s K,
      Bound (deg p) ((expansion a A l*d*p^s:ℕ):ℤ) Φ ∧
      Bound (en p) ((s*(d*p^s):ℕ):ℤ) Φ ∧
      (readW p s K (modulus C l)).coeff 0 ^ ((E+2*J)*p^s) ∣ Φ ∧
      ∀ x, ExactAt C x → High (pointZ p s K x) (((2*J*p^s:ℕ):ℤ)+1)
          (subst (readTuple p s K C.V) f - Φ) := by
  have hv (i : ι) : Valid a (readTuple p s K C.V i) := valid_read (h.v i)
  cases l with
  | none =>
    refine ⟨subst (readTuple p s K C.V) f,?_,?_,?_,?_⟩
    · apply (rescale hf (Nat.cast_nonneg a) (fun i => (hv i).degB)).mono
      simp [expansion,mul_assoc]
    · rw [Nat.cast_mul]
      exact substitute (energy_of_degree hf) (fun i => (hv i).enB)
    · rw [base_read]
      simp [modulus]
    intro x _
    rw [sub_self,High,map_zero]
    exact Bound.zero _ _
  | some j =>
    obtain ⟨Φ,hΦ,hg,hd,hx⟩ := pattern hf (hu j) hr
      (fun i => (h.v i).trans h.le) (h.u j) (h.g j) (h.y j)
    refine ⟨Φ,hΦ.mono ?_,hg.mono ?_,hd,fun x h => hx x (h j)⟩
    · simp [expansion,mul_assoc]
    simp only [Nat.cast_mul,le_refl]

variable [Fintype α]

set_option maxHeartbeats 4000000 in
lemma build (h : ValidCode C a A) {f : Scalar ι s K}
    (hf : Bound (deg p) ((d*p^s:ℕ):ℤ) f)
    (hu : ∀ j, Uniform (c j) p b f)
    (hr : (s+1)*(2*J*p^s) + (E+2*J)*p^s ≤ b) (l : Option β) :
    ∃ B : Pair α s K, Zdeg p (s*(d*p^s)+Fintype.card α*p^s+2*J*p^s) B ∧
      J+B.totalDegree ≤ length a A d E J l ∧
      ∀ z, ExactAt C z → Near p z (2*J*p^s+1)
        (MvPolynomial.C (subst (readTuple p s K C.V) f) - ordinary s K (multipliers C E l) * B) := by
  obtain ⟨Φ,hΦ,he,hd,hx⟩ := approximants h hf hu hr l
  obtain ⟨B,hB,ht,hg⟩ := BasePowers.separate hΦ he (g_degree h l) hd
  refine ⟨B,hB,Nat.add_le_add_left ht J,?_⟩
  intro z hz
  have hh := hx z hz
  have hn : Near p z (2*J*p^s+1)
      (MvPolynomial.C (subst (readTuple p s K C.V) f - Φ)) :=
    Near.scalar (by simpa only [Nat.cast_add,Nat.cast_one] using hh)
  rw [map_sub] at hn
  have ha := hn.add (hg z)
  rw [sub_add_sub_cancel] at ha
  rw [multipliers,map_pow]
  exact ha

omit [Fintype α] [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma price (hT : (s+1)*J ≤ T) :
    (s+1)*(2*J*p^s) + (b*T+2*J)*p^s ≤ (b+4)*(T*p^s) := by
  have hJ : J ≤ T := (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans hT
  have he : (s+1)*(2*J) + (b*T+2*J) ≤ (b+4)*T := by linarith
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (p^s) he).trans (le_of_eq (by ring)))

def width (m s : ℕ) := s*(3*m)+4

omit [Fintype α] [Fact p.Prime] [CharP K p] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma size_control {m f : ℕ} (hT : (s+1)*J ≤ T) (hf : f ≤ T) :
    J*p^s + (s*(3*m*T*p^s)+f*p^s+2*J*p^s) ≤ width m s * (T*p^s) := by
  have hJ : J ≤ T := (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans hT
  unfold width
  linarith [Nat.mul_le_mul_right (p^s) hJ,Nat.mul_le_mul_right (p^s) hf]

variable [Fintype ι] [Fintype β]
abbrev matrices (C : Code α c) (a A b J T : ℕ) (x : I → α → ℤ) :=
  fun (i : I) => probes (length a A (3*Fintype.card ι*T) (b*T) J) J (multipliers C (b*T)) (x i)

set_option maxHeartbeats 4000000 in
theorem from_core (h : ValidCode C a A)
    (hx : ∀ i, ExactAt C (x i)) (hT : (s+1)*J ≤ T) (hf : Fintype.card α ≤ T)
    (hc : Core c s T (b+4) (fun i => values C.V (x i)) p K) :
    Certified x (matrices C a A b J T x) s (J*p^s) (width (Fintype.card ι) s * (T*p^s)) p K := by
  let d := 3*Fintype.card ι*T
  refine Certified.mono (certify (W := s*(d*p^s)+Fintype.card α*p^s+2*J*p^s) ?_) le_rfl
    (size_control hT hf)
  intro t
  obtain ⟨f,hd,hu,hz⟩ := hc t
  rw [← mul_assoc] at hd
  choose B hB ht hg using build h hd hu (price hT)
  exact ⟨subst (readTuple p s K C.V) f,B,by rw [specialize_subst]; exact hz,hB,ht,
    fun i l => hg l _ (hx i)⟩

end
end PatternProbes
end

section
namespace IntegerDigits
noncomputable section
open Classical Finset MvPolynomial IntegralExpressions PatternProbes PivotChart

variable {α ι β I : Type} {a A L B : ℕ}

set_option maxHeartbeats 4000000 in
lemma expand_nat (hb : 0 < B) (n : ℕ) (h : n < B^L) :
    ∃ f : Fin L → ℤ, (∀ j, |f j| ≤ B) ∧ (∑ j, f j * (B:ℤ)^j.val) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨0,by simp,by simp [show n = 0 by omega]⟩
  | succ L ih =>
    obtain ⟨f,hf,he⟩ := ih (n/B) ((Nat.div_lt_iff_lt_mul hb).mpr (by rwa [← pow_succ]))
    refine ⟨Fin.cons ((n % B:ℕ):ℤ) f,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,abs_of_nonneg (Int.natCast_nonneg _)]
        exact Int.ofNat_le.mpr (Nat.mod_lt n hb).le
      | succ i => simpa using hf i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ,pow_succ,
      ← mul_assoc,← sum_mul,he]
    exact_mod_cast (by rw [mul_comm, Nat.mod_add_div] : n % B + n/B*B = n)

set_option maxHeartbeats 4000000 in
lemma expand (hb : 0 < B) (z : ℤ) (h : |z| < (B:ℤ)^L) :
    ∃ f : Fin L → ℤ, (∀ j, |f j| ≤ B) ∧ (∑ j, f j * (B:ℤ)^j.val) = z := by
  obtain ⟨f,hf,he⟩ := expand_nat (L := L) hb z.natAbs (by rw [← Int.natCast_natAbs] at h; exact_mod_cast h)
  rw [Int.natCast_natAbs] at he
  by_cases hz : 0 ≤ z
  · exact ⟨f,hf,he.trans (abs_of_nonneg hz)⟩
  refine ⟨-f,fun j => by simpa using hf j,?_⟩
  simp [neg_mul,sum_neg_distrib,he,abs_of_neg (lt_of_not_ge hz)]

def assemble (z : α) (d : Fin L → α) : ZPoly α :=
  ∑ i, X (d i) * X z ^ i.val

set_option maxHeartbeats 4000000 in
lemma degree (z : α) (d : Fin L → α) : (assemble z d).totalDegree ≤ L := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans ?_
  apply (Nat.add_le_add le_rfl (totalDegree_pow ..)).trans
  rw [totalDegree_X,totalDegree_X,mul_one]
  omega

set_option maxHeartbeats 4000000 in
lemma read (x : α → ℤ) (z : α) (d : Fin L → α) :
    eval x (assemble z d) = ∑ i, x (d i) * x z ^ i.val := by
  simp only [assemble,map_sum,map_mul,map_pow,eval_X]

variable {R Q : β → Type} [∀ j, Fintype (Q j)] {c : ∀ j, Chart ι (R j) (Q j)}

abbrev Extra (R Q : β → Type) := Σ j, Option (Q j ⊕ R j)
abbrev Alphabet (ι : Type) (R Q : β → Type) (a A : ℕ) :=
  Option ((ι × Fin a) ⊕ (Extra R Q × Fin A))

def primary (i : ι) (k : Fin a) : Alphabet ι R Q a A := some (.inl (i,k))
def extra (i : Extra R Q) (k : Fin A) : Alphabet ι R Q a A := some (.inr (i,k))

def code (c : ∀ j, Chart ι (R j) (Q j)) (a A : ℕ) : Code (Alphabet ι R Q a A) c where
  V i := assemble none (primary i)
  U j k := assemble none (extra ⟨j,some (.inl k)⟩)
  G j := assemble none (extra ⟨j,none⟩)
  Y j k := assemble none (extra ⟨j,some (.inr k)⟩)

omit [∀ j, Fintype (Q j)] in
set_option maxHeartbeats 4000000 in
lemma valid (ha : a ≤ A) : ValidCode (code c a A) a A :=
  ⟨ha,fun _ => degree ..,fun _ _ => degree ..,fun _ => degree ..,fun _ _ => degree ..⟩

def bundle (g : β → ℤ) (u : ∀ j, Q j → ℤ) (y : ∀ j, R j → ℤ) : Extra R Q → ℤ :=
  fun i => i.2.elim (g i.1) (Sum.elim (u i.1) (y i.1))

set_option maxHeartbeats 4000000 in
theorem encode (hb : 0 < B) (v : ι → ℤ) (g : β → ℤ) (u : ∀ j, Q j → ℤ)
    (y : ∀ j, R j → ℤ) (hf : ∀ j, fill (c j) v (u j) (g j) (y j) = v)
    (hv : ∀ i, |v i| < (B:ℤ)^a)
    (hg : ∀ j, |g j| < (B:ℤ)^A) (hu : ∀ j k, |u j k| < (B:ℤ)^A)
    (hy : ∀ j k, |y j k| < (B:ℤ)^A) :
    ∃ x : Alphabet ι R Q a A → ℤ, (∀ i, |x i| ≤ B) ∧
      ExactAt (code c a A) x ∧ values (code c a A).V x = v ∧
      ∀ j, eval x ((code c a A).G j) = g j := by
  have h : ∀ i, |bundle g u y i| < (B:ℤ)^A := by
    rintro ⟨j,_|(k|k)⟩
    · exact hg j
    · exact hu j k
    · exact hy j k
  choose l hl hl' using fun i => expand hb _ (hv i)
  choose r hr hr' using fun i => expand hb _ (h i)
  let x : Alphabet ι R Q a A → ℤ := fun i =>
    i.elim (B:ℤ) (Sum.elim (Function.uncurry l) (Function.uncurry r))
  have he (i) : eval x (assemble none (extra i)) = bundle g u y i :=
    (read ..).trans (hr' i)
  have h1 : values (code c a A).V x = v := funext fun i => (read x none (primary i)).trans (hl' i)
  have h2 (j) : values ((code c a A).U j) x = u j := funext fun k => he ⟨j,some (.inl k)⟩
  have h3 (j) : eval x ((code c a A).G j) = g j := he ⟨j,none⟩
  have h4 (j) : values ((code c a A).Y j) x = y j := funext fun k => he ⟨j,some (.inr k)⟩
  refine ⟨x,?_,?_,h1,h3⟩
  · rintro (_|(⟨i,k⟩|⟨i,k⟩))
    · exact (abs_of_nonneg (Int.natCast_nonneg B)).le
    · exact hl i k
    · exact hr i k
  intro j
  rw [Fits,h1,h2,h3,h4]
  exact hf j

end
end IntegerDigits
end

section
namespace ResidueCharts
noncomputable section
open Classical Finset PatternModuli PivotChart

variable {I H Q : Type} [Fintype I] [Fintype H] [Fintype Q] {M m b : ℕ}

abbrev Address (I : Type) (m : ℕ) := I × Option (Option (Fin m))
abbrev Used (ν : Pattern I M) := {i : I // ν.val i ≠ none}

def owner (ν : Pattern I M) (i : Used ν) : Fin M :=
  (ν.val i.val).get (Option.ne_none_iff_isSome.mp i.property)

set_option maxHeartbeats 4000000 in
lemma owner_eq (ν : Pattern I M) (i : Used ν) : ν.val i.val = some (owner ν i) :=
  (Option.some_get _).symm

abbrev Occupied (ν : Pattern I M) := Set.range (owner ν)

def tag (ν : Pattern I M) : Used ν → Occupied ν := Set.rangeFactorization (owner ν)

abbrev Columns (m : ℕ) (ν : Pattern I M) := Occupied ν ⊕ Fin m

set_option maxHeartbeats 4000000 in
lemma pivots (f : H → Q) (hf : Function.Surjective f)
    (hm : Fintype.card Q + m + 1 ≤ Fintype.card H) :
    ∃ e : Option (Q ⊕ Fin m) ↪ H, ∀ q, f (e (some (.inl q))) = q := by
  let g := Function.surjInv hf
  have hg : Function.Injective g := Function.LeftInverse.injective (Function.surjInv_eq hf)
  let Y := {u : H // u ∉ Set.range g}
  have hy : Fintype.card (Option (Fin m)) ≤ Fintype.card Y := by
    have hk : Fintype.card (Set.range g) ≤ Fintype.card Q :=
      Fintype.card_le_of_surjective _ Set.rangeFactorization_surjective
    rw [Fintype.card_option,Fintype.card_fin,show Fintype.card Y = _ from
      Fintype.card_subtype_compl (fun u => u ∈ Set.range g)]
    apply Nat.le_sub_of_add_le
    refine (Nat.add_le_add_left hk (m+1)).trans ?_
    omega
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le hy
  let e : Option (Q ⊕ Fin m) → H
    | none => (t none).val
    | some (.inl j) => g j
    | some (.inr j) => (t (some j)).val
  have hd (i : Option (Fin m)) (q) : (t i).val ≠ g q :=
    fun h => (t i).property ⟨_,h.symm⟩
  have ht : Function.Injective (fun i => (t i).val) := Subtype.val_injective.comp t.injective
  have he : Function.Injective e := by
    rintro (_|(_|_)) (_|(_|_)) h <;> simp only [e] at h
    all_goals first
      | rfl
      | exact False.elim (hd _ _ h)
      | exact False.elim (hd _ _ h.symm)
      | exact congrArg (fun q => some (Sum.inl q)) (hg h)
      | have he := ht h; simp at he <;> simp [he]
  exact ⟨⟨e,he⟩,fun j => Function.surjInv_eq hf j⟩

set_option maxHeartbeats 4000000 in
lemma enough (ν : Pattern I M)
    (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I) :
    8*b+16+(Fintype.card (Columns m ν)+1) ≤ Fintype.card (Used ν) := by
  have h : Fintype.card (Occupied ν) ≤ M :=
    (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have he : Fintype.card I ≤ 2*Fintype.card (Used ν) := by
    rw [Fintype.card_subtype]
    exact ν.property
  rw [Fintype.card_sum,Fintype.card_fin]
  omega

variable (m) (ν : Pattern I M)

def row : Used ν ↪ Address I m where
  toFun i := (i.val,some none)
  inj' := fun _ _ e => Subtype.ext (congrArg Prod.fst e)

def channel (i : Used ν) : Columns m ν → Option (Address I m)
  | .inl q => if tag ν i = q then some (i.val,none) else none
  | .inr j => some (i.val,some (some j))

set_option maxHeartbeats 4000000 in
lemma outside (i : Used ν) (j : Columns m ν) {x} (hx : channel m ν i j = some x) :
    x ∉ Set.range (row m ν) := by
  rintro ⟨a,rfl⟩
  change channel m ν i j = some (a.val,some none) at hx
  cases j with
  | inl q =>
    by_cases he : tag ν i = q <;> simp [channel,he] at hx
  | inr j => simp [channel] at hx

def diag (e : Option (Columns m ν) ↪ Used ν) (x : Address I m) : ℕ :=
  match x.2 with
  | none => if ∃ q : Occupied ν, x.1 = (e (some (.inl q))).val then 1 else 0
  | some none => 0
  | some (some j) => if x.1 = (e (some (.inr j))).val then 1 else 0

set_option maxHeartbeats 4000000 in
lemma unit (e : Option (Columns m ν) ↪ Used ν) (he : ∀ q, tag ν (e (some (.inl q))) = q)
    (i : Option (Columns m ν)) (j : Columns m ν) :
    (channel m ν (e i) j).elim 0 (diag m ν e) = if i = some j then 1 else 0 := by
  have hv (u v) : (e u).val = (e v).val ↔ u = v :=
    ⟨fun h => e.injective (Subtype.ext h),congrArg (fun i => (e i).val)⟩
  cases j with
  | inl q =>
    rw [channel]
    by_cases h : i = some (Sum.inl q)
    · subst i
      simp [he,diag,hv]
    rw [ite_eq_right h]
    split
    · rename_i hh
      have hn : ¬∃ a : Occupied ν, (e i).val = (e (some (.inl a))).val := by
        rintro ⟨a,ha⟩
        obtain rfl := (hv _ _).mp ha
        rw [he] at hh
        exact h (by rw [hh])
      simp [diag,hn]
    rfl
  | inr j => simp [channel,diag,hv]

variable (hk : 2*(8*b+16+(M+m+1)) ≤ Fintype.card I)
include hk in
set_option maxHeartbeats 4000000 in
lemma pick :
    ∃ e : Option (Columns m ν) ↪ Used ν, ∀ q, tag ν (e (some (.inl q))) = q := by
  apply pivots (tag ν) Set.rangeFactorization_surjective
  have h := enough ν hk
  rw [Fintype.card_sum,Fintype.card_fin] at h
  omega

def chart : Chart (Address I m) (Used ν) (Columns m ν) where
  row := row m ν
  pivot := (pick m ν hk).choose
  col := channel m ν
  outside := fun i j k hx => outside m ν i j hx
  diag := diag m ν (pick m ν hk).choose
  unit := by
    intro j k
    rw [unit m ν _ (pick m ν hk).choose_spec]
    split_ifs <;> rfl

def slope (w : Fin m → ℤ) (t : Fin M → ℤ) : Columns m ν → ℤ :=
  Sum.elim (fun q => t q.val) (fun k => -w k)

set_option maxHeartbeats 4000000 in
lemma identity (v : Address I m → ℤ) (w : Fin m → ℤ) (t : Fin M → ℤ) (i : Used ν) :
    linear (chart m ν hk) v (slope m ν w t) i =
      v (i.val,none) * t (owner ν i) -
        ∑ k, v (i.val,some (some k)) * w k := by
  rw [linear,Fintype.sum_sum_type,sub_eq_add_neg]
  congr 1
  · rw [Finset.sum_eq_single_of_mem (tag ν i) (Finset.mem_univ _)]
    · simp [entry,chart,channel,slope,tag,Set.rangeFactorization]
    intro j _ hj
    simp [entry,chart,channel,hj.symm]
  · simp [entry,chart,channel,slope,sum_neg_distrib]

variable {m ν}

def Matches (v : Address I m → ℤ) (g : Pattern I M → ℕ)
    (w : Pattern I M → Fin m → ℤ) (t : Pattern I M → Fin M → ℤ) :=
  Scheme I (Fin m) M (fun i => v (i,some none)) (fun i => v (i,none))
    (fun i k => v (i,some (some k))) g w t

variable {v : Address I m → ℤ} {g : Pattern I M → ℕ}
variable {w : Pattern I M → Fin m → ℤ} {t : Pattern I M → Fin M → ℤ}

set_option maxHeartbeats 4000000 in
lemma Matches.slope_small (h : Matches v g w t) (ν : Pattern I M) (j : Columns m ν) :
    |slope m ν (w ν) (t ν) j| ≤ g ν := by
  cases j with
  | inl j =>
    have hv := h.right ν j.val
    change |t ν j.val| ≤ _
    rw [abs_of_nonneg hv.1]
    exact hv.2.le
  | inr j =>
    have hv := h.left ν j
    change |(-w ν j)| ≤ _
    rw [abs_neg,abs_of_nonneg hv.1]
    exact hv.2.le

set_option maxHeartbeats 4000000 in
lemma Matches.solve (h : Matches v g w t) (ν : Pattern I M) :
    ∃ y, fill (chart m ν hk) v (slope m ν (w ν) (t ν)) (g ν) y = v ∧
      ∀ i : Used ν, (g ν:ℤ) * y i =
        v (i.val,some none) + ∑ k, v (i.val,some (some k)) * w ν k -
          v (i.val,none) * t ν (owner ν i) := by
  choose y hy using fun i : Used ν => h.congruence ν i.val _ (owner_eq ν i)
  refine ⟨y,?_,fun i => (hy i).symm⟩
  funext k
  by_cases he : k ∈ Set.range (chart m ν hk).row
  · obtain ⟨i,rfl⟩ := he
    rw [fill,inside,identity,← hy]
    change _ = v (i.val,some none)
    ring
  exact untouched _ _ _ he

set_option maxHeartbeats 4000000 in
lemma residual_bound {P : ℝ} (hP : 0 ≤ P) (hv : ∀ i, |(v i:ℝ)| ≤ P)
    (h : Matches v g w t) {ν : Pattern I M} (i : Used ν) {y : ℤ}
    (hy : (g ν:ℤ)*y = v (i.val,some none) + ∑ k, v (i.val,some (some k))*w ν k -
      v (i.val,none) * t ν (owner ν i)) :
    |(y:ℝ)| ≤ (m+2)*P := by
  have hp : 0 < (g ν:ℝ) := Nat.cast_pos.mpr (h.pos ν)
  have ht (z : ℤ) (hz : 0 ≤ z ∧ z < g ν) (a : Address I m) :
      |(v a:ℝ) * z| ≤ P * g ν := by
    have h0 : (0:ℝ) ≤ z := by exact_mod_cast hz.1
    rw [abs_mul,abs_of_nonneg h0]
    exact mul_le_mul (hv a) (by exact_mod_cast hz.2.le) h0 hP
  have hs : |∑ k, (v (i.val,some (some k)):ℝ) * w ν k| ≤ m*(P*g ν) := by
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    simpa using (Finset.sum_le_sum (s := univ)
      fun k _ => ht _ (h.left ν k) (i.val,some (some k)))
  have he : (g ν:ℝ)*y = (v (i.val,some none):ℝ) +
      ∑ k, (v (i.val,some (some k)):ℝ) * w ν k -
      (v (i.val,none):ℝ) * t ν (owner ν i) := by exact_mod_cast hy
  have hb : |(v (i.val,some none):ℝ)| ≤ P*g ν :=
    (hv _).trans (le_mul_of_one_le_right hP (by exact_mod_cast h.pos ν))
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_of_pos hp]
  refine (abs_sub ..).trans ?_
  exact (add_le_add ((abs_add_le ..).trans (add_le_add hb hs))
    (ht _ (h.right ν (owner ν i)) _)).trans (le_of_eq (by ring))

end
end ResidueCharts
end

section
namespace IntegerScales
noncomputable section
open Classical Finset ResidueCharts

variable {A n m K L : ℕ} {W : ℝ}

def base (W : ℝ) (K : ℕ) := ⌈Real.exp (W / K)⌉₊
def digits (A K : ℕ) := A*K+1
def aux (A n : ℕ) := A+n+1
def scale (r A : ℕ) (W : ℝ) := 100*((r:ℝ)+1)*A*W

set_option maxHeartbeats 4000000 in
lemma pos (W : ℝ) (K : ℕ) : 0 < base W K := Nat.ceil_pos.mpr (Real.exp_pos _)

set_option maxHeartbeats 4000000 in
lemma base_large (hK : 0 < K) (hW : (K:ℝ) ≤ W) :
    Real.exp (W/K) ≤ (base W K : ℝ) ∧ (1:ℝ)+base W K ≤ Real.exp (3*(W/K)) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : (1:ℝ) ≤ W/K := (one_le_div hk).mpr hW
  refine ⟨Nat.le_ceil _,?_⟩
  have he := Real.add_one_le_exp (W/K)
  have he' := Real.add_one_le_exp (2*(W/K))
  have h := Nat.ceil_lt_add_one (Real.exp_pos (W/K)).le
  rw [show 3*(W/K)=W/K+2*(W/K) by ring,Real.exp_add]
  unfold base
  nlinarith

set_option maxHeartbeats 4000000 in
lemma fits {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hz : |(z:ℝ)| ≤ Real.exp (A*W)) :
    |z| < (base W K:ℤ)^digits A K := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : (1:ℝ) ≤ W/K := (one_le_div hk).mpr hW
  have h : A*W < (digits A K:ℝ) * (W/K) := by
    unfold digits
    push_cast
    rw [add_mul,one_mul,mul_assoc,mul_div_cancel₀ _ hk.ne']
    linarith
  have h' := (Real.exp_lt_exp.mpr h)
  rw [Real.exp_nat_mul (W/K)] at h'
  have h'' := (hz.trans_lt h').trans_le
    (pow_le_pow_left₀ (Real.exp_pos _).le (base_large hK hW).1 _)
  exact_mod_cast h''

set_option maxHeartbeats 4000000 in
lemma digit_le (hA : 0 < A) (hK : 0 < K) : digits A K ≤ 2*A*K := by
  unfold digits
  have h := Nat.mul_pos hA hK
  rw [mul_assoc]
  omega

set_option maxHeartbeats 4000000 in
lemma aux_large (A n : ℕ) : A ≤ aux A n ∧ n ≤ aux A n ∧ 0 < aux A n := by
  unfold aux
  omega

set_option maxHeartbeats 4000000 in
lemma aux_fits {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hg : 0 < z) (hlog : Real.log z ≤ n*W) (A : ℕ) :
    |z| < (base W K:ℤ)^digits (aux A n) K := by
  have hz : 0 < (z:ℝ) := by exact_mod_cast hg
  apply fits hK hW
  rw [abs_of_pos hz,← Real.log_le_iff_le_exp hz]
  exact hlog.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (aux_large A n).2.1) ((Nat.cast_nonneg _).trans hW))

set_option maxHeartbeats 4000000 in
lemma aux_fits' {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hm : (m:ℝ)+2 ≤ W) (hz : |(z:ℝ)| ≤ (m+2)*Real.exp (A*W)) (n : ℕ) :
    |z| < (base W K:ℤ)^digits (aux A n) K := by
  apply fits hK hW
  refine hz.trans ?_
  have hw : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have he : (m:ℝ)+2 ≤ Real.exp W := hm.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp W))
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,aux]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw]

set_option maxHeartbeats 4000000 in
lemma scale_ge {r : ℕ} (hA : 0 < A) (hW : 0 ≤ W) : W ≤ scale r A W := by
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA
  exact le_mul_of_one_le_left hW (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) ha)

set_option maxHeartbeats 4000000 in
lemma z_bound {r : ℕ} {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hA : 0 < A)
    (hz : |z| ≤ base W K) : |(z:ℝ)| ≤ Real.exp (3*(scale r A W / K)) := by
  have hz1 : |(z:ℝ)| ≤ base W K := by exact_mod_cast hz
  refine (hz1.trans (le_add_of_nonneg_left zero_le_one)).trans ((base_large hK hW).2.trans ?_)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (scale_ge hA ((Nat.cast_nonneg _).trans hW)) (by positivity)) (by norm_num))

end
end IntegerScales
end
