import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer013
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer014
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer020
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer023
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer025
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer028
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer029
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer030

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src284

noncomputable section
namespace Singmaster.Price
open MvPolynomial
open scoped Classical

variable {σ K : Type} [Field K]

def BoxMatch (r : ℕ) (F G : MvPolynomial σ K) : Prop :=
  ∀ d : σ →₀ ℕ, (∀ i, d i ≤ r) → F.coeff d = G.coeff d

variable {r : ℕ} {F G P Q : MvPolynomial σ K}

lemma BoxMatch.mul (h : BoxMatch r F G) (h' : BoxMatch r P Q) :
    BoxMatch r (F*P) (G*Q) := by
  intro d hd
  refine (coeff_mul F P d).trans (Eq.trans ?_ (coeff_mul G Q d).symm)
  apply Finset.sum_congr rfl
  intro p hp
  have hm := Finset.mem_antidiagonal.mp hp
  have ha : ∀ i, p.1 i + p.2 i = d i := fun i => DFunLike.congr_fun hm i
  exact congrArg₂ (· * ·) (h p.1 (fun i => by have := ha i; have := hd i; omega))
    (h' p.2 (fun i => by have := ha i; have := hd i; omega))

lemma BoxMatch.mul_right (h : BoxMatch r F G) (P : MvPolynomial σ K) :
    BoxMatch r (F*P) (G*P) :=
  h.mul (fun _ _ => rfl)

lemma BoxMatch.prod {ι : Type} (s : Finset ι) (f g : ι → MvPolynomial σ K)
    (h : ∀ i, BoxMatch r (f i) (g i)) :
    BoxMatch r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fun _ _ => rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i).mul ih

lemma BoxMatch.of_dvd (i : σ) (h : X i ^ (r+1) ∣ F - G) : BoxMatch r F G := by
  obtain ⟨Q,hQ⟩ := h
  intro d hd
  rw [← sub_eq_zero,← coeff_sub_apply,hQ,mul_comm,X_pow_eq_monomial]
  refine (coeff_mul_monomial' d (Finsupp.single i (r+1)) (1 : K) Q).trans ?_
  exact ite_eq_right (mt Finsupp.single_le_iff.mp (Nat.not_lt.mpr (hd i)))

lemma polynomial_hermite (S : Finset K) {a : K} (ha : a ∈ S) (h r : ℕ) :
    ∃ P : Polynomial K, P.natDegree < S.card * (r+1) ∧
      ∀ b ∈ S, (Polynomial.X-Polynomial.C b)^(r+1) ∣
        P - (if b=a then (Polynomial.X-Polynomial.C a)^h else 0) := by
  obtain ⟨L,_,hL⟩ := exists_polynomial_selector S a r
  let D (b : K) := (Polynomial.X-Polynomial.C b)^(r+1)
  let R := ∏ b ∈ S, D b
  have hm : R.Monic := Polynomial.monic_prod_of_monic _ _ (fun b _ =>
    (Polynomial.monic_X_sub_C b).pow _)
  have hd : R.natDegree = S.card*(r+1) := by
    rw [Polynomial.natDegree_prod_of_monic S D (fun b _ => (Polynomial.monic_X_sub_C b).pow _)]
    simp [D,Polynomial.natDegree_pow]
  have hn : R ≠ 1 := by
    intro h
    have hpos : 0 < S.card * (r+1) := Nat.mul_pos (Finset.card_pos.mpr ⟨a,ha⟩) (by omega)
    rw [h,Polynomial.natDegree_one] at hd
    omega
  let Q := (Polynomial.X-Polynomial.C a)^h
  refine ⟨L * Q %ₘ R, hd ▸ Polynomial.natDegree_modByMonic_lt _ hm hn,?_⟩
  intro b hb
  have hdv := (Finset.dvd_prod_of_mem D hb).trans (Polynomial.dvd_modByMonic_sub (L*Q) R)
  have he := dvd_mul_of_dvd_left (hL b hb) Q
  rw [sub_mul] at he
  have hh := dvd_add hdv he
  rw [sub_add_sub_cancel] at hh
  split <;> rename_i h' <;> simpa [h',Q,D] using hh

variable [Fintype σ]

lemma axis_hermite (i : σ) (S : Finset K) {a : K} (ha : a ∈ S) (h r : ℕ) :
    ∃ P : MvPolynomial σ K, degreeOf i P < S.card * (r+1) ∧
      (∀ j ≠ i, degreeOf j P = 0) ∧
      ∀ z : σ → K, z i ∈ S →
        BoxMatch r (translate z P) (if z i = a then X i ^ h else 0) := by
  obtain ⟨f,hf,hv⟩ := polynomial_hermite S ha h r
  let A : Polynomial K →ₐ[K] MvPolynomial σ K := Polynomial.aeval (X i)
  have hdeg (j : σ) : degreeOf j (A f) ≤ if i = j then f.natDegree else 0 := by
    rw [degreeOf_le_iff]
    intro m hm
    let w : σ → ℝ := fun k => if k=j then 1 else 0
    have h := deg_polynomial_aeval_X w i (by dsimp [w]; split <;> simp) f le_rfl m hm
    dsimp only at h
    rw [Finsupp.weight_eq_sum] at h
    simp [w,nsmul_eq_mul] at h
    split <;> rename_i he <;> simpa [he] using h
  refine ⟨A f,lt_of_le_of_lt (by simpa using hdeg i) hf,?_,?_⟩
  · intro j hj
    simpa [Ne.symm hj] using hdeg j
  intro z hz
  refine BoxMatch.of_dvd i ?_
  obtain ⟨R,he⟩ := hv _ hz
  have hm := congrArg (fun P => translate z (A P)) he
  have hs (b : K) : A (Polynomial.X-Polynomial.C b) = X i - C b := by
    simp [A,algebraMap_eq]
  refine ⟨translate z (A R),?_⟩
  split <;> rename_i h' <;>
    simpa [h',map_sub,map_mul,map_pow,hs,translate_X] using hm

theorem box_selector {A : Type} (z : A → σ → K) (a : A) (r : ℕ) (m : σ →₀ ℕ)
    (S : σ → Finset K) (hS : ∀ i, z a i ∈ S i)
    (hsep : ∀ b, b ≠ a → ∃ i, z b i ∈ S i ∧ z b i ≠ z a i) :
    ∃ F : MvPolynomial σ K, (∀ d ∈ F.support, ∀ i, d i < (S i).card * (r+1)) ∧
      ∀ b : A, BoxMatch r (translate (z b) F) (if b=a then monomial m 1 else 0) := by
  choose f hf hn hc using fun i => axis_hermite i (S i) (hS i) (m i) r
  refine ⟨∏ i, f i,?_,?_⟩
  · intro d hd i
    have hdeg : degreeOf i (∏ j, f j) < (S i).card * (r+1) := by
      refine (degreeOf_prod_le i Finset.univ f).trans_lt ?_
      rw [Finset.sum_eq_single i (fun j _ hj => hn j i (Ne.symm hj)) (by simp)]
      exact hf i
    exact (degreeOf_lt_iff (Finset.card_pos.mpr ⟨z a i,hS i⟩ |>.trans_le
      (Nat.le_mul_of_pos_right _ (by omega)))).mp hdeg d hd
  intro b
  rw [map_prod]
  by_cases he : b = a
  · subst b
    rw [ite_eq_left rfl]
    have hmono : (monomial m 1 : MvPolynomial σ K) = ∏ i, X i ^ m i := by
      rw [monomial_eq,map_one,one_mul,Finsupp.prod_fintype m _ (by simp)]
    rw [hmono]
    exact BoxMatch.prod _ _ _ fun i => by simpa using hc i (z a) (hS i)
  · rw [ite_eq_right he]
    obtain ⟨i,hi,hne⟩ := hsep b he
    have hi' : BoxMatch r (translate (z b) (f i)) 0 := by simpa [hne] using hc i (z b) hi
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simpa only [zero_mul] using hi'.mul_right
      (∏ j ∈ Finset.univ.erase i, translate (z b) (f j))

open Probes

variable {k : ℕ} {U : Fin 2 → ℕ}

abbrev RectAdmits (U : Fin 2 → ℕ) (k r : ℕ) (T : Finset (Vars k →₀ ℕ)) : Prop :=
  ∀ a : Vars k →₀ ℕ, (∀ i, a (x i) < U i * (r+1)) → (∀ i, a (y i) ≤ r) →
    a theta ≤ r → (∀ i, a (digit i) ≤ r) → a ∈ T

theorem rect_selector (T : Finset (Vars k →₀ ℕ)) (hT : RectAdmits U k r T)
    (z : Labels U → Vars k → K) (X : ∀ i, Fin (U i) → K)
    (hinj : ∀ i, Function.Injective (X i)) (hX : ∀ a i, z a (x i) = X i (a i))
    (a : Labels U) (m : Idx k r) :
    ∃ F : MvPolynomial (Vars k) K, F.support ⊆ T ∧
      ∀ (b : Labels U) (h : Idx k r),
        (translate (z b) F).coeff (multi h) = if a=b ∧ m=h then 1 else 0 := by
  let S : Vars k → Finset K
    | .inl (.inl i) => Finset.univ.image (X i)
    | j => {z a j}
  have hx (i : Fin 2) : (S (x i)).card = U i := by
    simp [x,S,Finset.card_image_of_injective _ (hinj i)]
  have ha : ∀ i, z a i ∈ S i := by
    rintro ((i|i)|j)
    · change z a (x i) ∈ Finset.univ.image (X i)
      exact Finset.mem_image.mpr ⟨a i,Finset.mem_univ _,(hX a i).symm⟩
    all_goals simp [S]
  have hsep : ∀ b : Labels U, b ≠ a → ∃ i, z b i ∈ S i ∧ z b i ≠ z a i := by
    intro b hb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    refine ⟨x i, Finset.mem_image.mpr ⟨b i,Finset.mem_univ _,(hX b i).symm⟩,?_⟩
    rw [hX,hX]
    exact (hinj i).ne hi
  obtain ⟨F,hF,hc⟩ := box_selector z a r (multi m) S ha hsep
  refine ⟨F,?_,?_⟩
  · intro d hd
    exact hT d (fun i => by simpa only [hx] using hF _ hd (x i))
      (fun i => by simpa [S,y] using hF _ hd (y i))
      (by simpa [S,theta] using hF _ hd theta)
      (fun i => by simpa [S,digit] using hF _ hd (digit i))
  intro b h
  refine (hc b _ (fun i => by simpa using (h i).isLt)).trans ?_
  by_cases he : b = a
  · subst b
    simp [coeff_monomial_apply,multi_injective.eq_iff]
  · simp [he,Ne.symm he]

theorem col_linearIndependent_of_rect (T : Finset (Vars k →₀ ℕ)) (hT : RectAdmits U k r T)
    (z : Labels U → Vars k → K) (X : ∀ i, Fin (U i) → K)
    (hinj : ∀ i, Function.Injective (X i)) (hX : ∀ a i, z a (x i) = X i (a i)) :
    LinearIndependent K (fun q : Labels U × Idx k r => fun j : T =>
      (translate (z q.1) (monomial j.val 1)).coeff (multi q.2)) := by
  apply Fintype.linearIndependent_iff.mpr
  rintro c h ⟨a,m⟩
  obtain ⟨F,hF,hc⟩ := rect_selector T hT z X hinj hX a m
  have pair (q : Labels U × Idx k r) :
      (translate (z q.1) F).coeff (multi q.2) = ∑ j : T,
        F.coeff j.val * (translate (z q.1) (monomial j.val 1)).coeff (multi q.2) := by
    have he : F = ∑ j ∈ T, monomial j (F.coeff j) :=
      F.as_sum.trans (Finset.sum_subset hF (fun i _ hi => by simp [notMem_support_iff.mp hi]))
    rw [Finset.sum_coe_sort T (fun j =>
      F.coeff j * (translate (z q.1) (monomial j 1)).coeff (multi q.2))]
    conv_lhs => rw [he,map_sum,coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← coeff_C_mul_apply,← translate_C (z q.1) (F.coeff i),← map_mul,C_mul_monomial,mul_one]
  have hz : ∑ q : Labels U × Idx k r,
      c q * (translate (z q.1) F).coeff (multi q.2) = 0 := by
    simp_rw [pair, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have hi := congrFun h i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
    simp_rw [mul_left_comm (c _) (F.coeff _)]
    rw [← Finset.mul_sum,hi,mul_zero]
  rw [Finset.sum_eq_single (a,m)] at hz
  · simpa [hc] using hz
  · rintro ⟨b,t⟩ _ hne
    have hn : ¬ (a=b ∧ m=t) := fun h => hne (Prod.ext h.1 h.2).symm
    simp [hc,hn]
  · simp

end Singmaster.Price
end

end Src284

section Src285

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open OAI.NumberTheory.ABC.Witt
variable {K : Type} [Field K] [NumberField K] {H : ColdPrice K}
  {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]
  (L : ∀ i, Layout Plane (Y i)) (T : ∀ i, Y i → 𝓞 K)

theorem Coherent.frequent_comparison (hH : Coherent H) {w ε : ℝ}
    (hw : 0 ≤ w) (hε : 0 < ε) (D s : ℕ) [NeZero s] :
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (ρ : 𝓞 K →+* ZMod p)
      (ρw : 𝓞 K →+* W p s (ZMod p)) (R : UpperPrice (ZMod p)),
      W.base.comp ρw = ρ ∧ Simultaneous R w (p^D) ε H ρ L T := by
  refine ((frequently_redW K s).and_eventually
    (hH.eventually_simultaneous L T hw hε D)).mono ?_
  rintro p ⟨⟨hp,ρ,ρw,hρ⟩,h⟩
  obtain ⟨R, hR⟩ := h ρ
  exact ⟨hp,ρ,ρw,R,hρ,hR⟩

end Singmaster.Price
end

end Src285

section Src286

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat OAI.NumberTheory.ABC.Witt
open scoped Classical

variable {C α D E δ J P O K F : Type}
  [Finite C] [Finite α] [Finite D] [Finite E] [Finite δ] [Finite J]
  [Finite O] [Fintype P] [Field F] [Field K]
  {l G t n X e Lc logC d : ℝ} {m N s : ℕ}

structure Packet (N p : ℕ) (n X e d logC : ℝ)
    (U Z : Sheet C α D E δ J P → F) (C₀ : Sheet C α D E δ J O → F) where
  B : Type
  V : Type
  [bfin : Finite B]
  [bpos : Nonempty B]
  [vfin : Fintype V]
  hB : Nat.card B ≤ p^N
  hV : log (Nat.card V) ≤ log (Nat.card B) + n * logC
  f : α → V → B → F
  g : δ → B → O → V → P → F
  mask : D → α
  E₁ : Bare C B D E δ J O → F
  E₂ : Bare C B D E δ J O → F
  h₁ : act f g U = restore mask E₁
  h₂ : act f g Z - tmul C₀ (wire B F) = restore mask E₂
  h₃ : BoardCaps V α n X e d E₁
  h₄ : BoardCaps V α n X e d E₂

lemma bare_card (C B D E δ J O : Type) :
    Nat.card (Bare C B D E δ J O) =
    Nat.card (Bare C Unit D E δ J O) * (Nat.card B)^2 := by
  simp only [Bare,Nat.card_prod,Nat.card_unique]
  ring

lemma format_bound {x b p N : ℕ} (h : x ≤ p) (hb : b ≤ p^N) :
    x*b^2 ≤ p^(2*N+1) := by
  rw [Nat.mul_comm 2 N,pow_succ p,pow_mul,Nat.mul_comm x]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hb _) h

variable [NumberField K] [NeZero s] {H : ColdPrice K}
  {U Z : Sheet C α D E δ J P → 𝓞 K} {C₀ : Sheet C α D E δ J O → 𝓞 K}

def Offers (s N : ℕ) [NeZero s] (n X e d logC : ℝ)
    (U Z : Sheet C α D E δ J P → 𝓞 K) (C₀ : Sheet C α D E δ J O → 𝓞 K) :=
  ∀ᶠ p : ℕ in atTop, ∀ (_ : Fact p.Prime) (ρ : 𝓞 K →+* ZMod p)
    (ρw : 𝓞 K →+* W p s (ZMod p)), W.base.comp ρw = ρ →
      Nonempty (Packet N p n X e d logC (ρ ∘ U) (ρ ∘ Z) (ρ ∘ C₀))

theorem Coherent.no_offer (hH : Coherent H) (a : Scales l G t n X e Lc logC)
    (hword : Words H (coords l G t .M) (landed l G t C α D E δ J P)
      m Lc ((algebraMap (𝓞 K) K) ∘ U) ((algebraMap (𝓞 K) K) ∘ Z))
    (hu : H.val (landed l G t C α D E δ J P) ((algebraMap (𝓞 K) K) ∘ U) ≤
      ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d +
        (l+G+t)*n))
    (hc : ↑(refCost l G t (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card D)) d -
        t^2*X - (l+G+t)*n) ≤ H.val (landed l G t C α D E δ J O) ((algebraMap (𝓞 K) K) ∘ C₀))
    (hm : exp (100*X) ≤ m) (hm' : (m:ℝ) ≤ 2 * exp (100*X))
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2 * X)
    (h : Offers s N n X e d logC U Z C₀) : False := by
  have hx₀ : 0 < X := by
    by_contra! hx'
    have hp := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hx'
    linarith only [hp,a.parts.2.1]
  have hmp : 1 < m := by
    exact_mod_cast (one_lt_exp_iff.mpr (show 0 < 100*X by positivity)).trans_le hm
  cases m with
  | zero => omega
  | succ m =>
    have : NeZero m := ⟨by omega⟩
    rw [Nat.cast_succ] at hm hm'
    let T := fun _ : Unit => focus m U C₀
    let L := fun _ : Unit => reviewed l G t m C α D E δ J P O
    have hf := hH.frequent_comparison L T (common_pos a.hl a.hG a.ht).le
      (by norm_num : (0:ℝ) < 1) (2*N+1) s
    obtain ⟨p,⟨hp,ρ,ρw,R,hρ,hS⟩,hoff,h₀,h₁⟩ :=
      (hf.and_eventually (h.and ((eventually_ge_atTop (Nat.card (Bare C Unit D E δ J O))).and
        (eventually_ge_atTop (Nat.card (RX m C α D E δ J P O)))))).exists
    obtain ⟨@⟨B,V,_,_,_,hb,hv,f,g,mask,E₁,E₂,h₃,h₄,h₅,h₆⟩⟩ := hoff hp ρ ρw hρ
    exact comparison a hS hword hu hc hm hm'
      ((bare_card ..).trans_le (format_bound h₀ hb)) (format_bound h₁ hb) hx hy hv
      f g mask E₁ E₂ h₃ h₄ h₅ h₆

end Singmaster.Price
end

end Src286

section Src287

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open OAI.NumberTheory.Transcendence.Tensor
variable {σ K I T D V B J A R O C : Type} [Field K]
variable {α H U : Type}
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

open Real (exp)
open Singmaster.Transport

variable [Fintype B] [Fintype α] [Fintype A] [Fintype D] [Fintype T]
  [Fintype O] [Fintype C] [Fintype H]

def Test (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
    (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (z : T → σ → K) (ord : H → Ord σ) (β : ℝ) (N : T → I → D → Matrix V B K)
    (π : Matrix B V K) (L : Matrix O J K) : Prop :=
  ∀ t m, ∀ a ≤ ord m, ∀ (y : I → D) (S : Finset I), (S.card:ℝ) ≤ β*Fintype.card I →
    ∀ u : I → V → K, (∀ i ∉ S, u i ∈ (N t i (y i)).mulVecLin.range) →
      G (g ∘ y) *ᵥ wired u (fun r => jet (z t) a (p r)) =
        wired (fun i => π *ᵥ u i) (L *ᵥ fun j => jet (z t) a (v j))

def Covers (P : Board σ K I T D V B J A R O C) (ord : H → Ord σ) : Prop :=
  ∀ c t h, P.route c = some (t,h) → ∃ m, ord m = h

omit [Fintype A] [Fintype D] [Fintype T] [Fintype O] [Fintype H]
  [Fintype V] [Fintype B] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] in
theorem right_covers (U : Type) (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
    (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (z : T → σ → K) (ord : H → Ord σ) :
    Covers (rightBoard g v p G z ord U) ord := by
  rintro (_|(_|⟨t,m⟩)) t' h he <;> simp only [rightBoard,Option.some.injEq,Prod.mk.injEq,
    reduceCtorEq] at he
  exact ⟨m,he.2⟩

omit [Fintype A] [Fintype D] [Fintype T] [Fintype O] [Fintype H]
  [Fintype V] [Fintype B] [Fintype I] [DecidableEq I] [Fintype J] [Fintype R] in
theorem left_covers (U : Type) (g : D → A) (v : J → Poly σ K) (p : R → Poly σ K)
    (G : (I → A) → Matrix ((I → B) × O) ((I → V) × R) K)
    (z : T → σ → K) (ord : H → Ord σ) :
    Covers (leftBoard g v p G z ord U) ord := by
  rintro (_|(⟨t,m⟩|_)) t' h he <;> simp only [leftBoard,Option.some.injEq,Prod.mk.injEq,
    reduceCtorEq] at he
  exact ⟨m,he.2⟩

omit [Fintype H] in
theorem receipt (P : Board σ K I T D V B J A R O C)
    {F : I → α → Matrix V B K} {f : D → α} {N : T → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {l k β X e d : ℝ}
    {π : Matrix B V K} {L : Matrix O J K} {ord : H → Ord σ}
    (hp : Covers P ord)
    (test : Test P.dst P.v P.last P.read P.z ord β N π L)
    (h : ∀ i, SplitLeak (((Fintype.card (D × B):ℝ))*exp (-l)) (((Fintype.card (D × B):ℝ))*exp (-k)) (F i ∘ f) (fun t => N t i) (fun t => W t i))
    {S Y : Finset (Ord σ)} (hf : ∀ j k, (P.v j * P.v k).support ⊆ S)
    (hb : ∀ j r, (P.v j * P.last r).support ⊆ S)
    (hh : ∀ m u, u ≤ ord m → u ∈ Y)
    (hc : Loss ((Fintype.card I:ℝ)) β l k X e)
    (hs : (S.card:ℝ) ≤ exp (((Fintype.card I:ℝ))+d))
    (ht : (Fintype.card T:ℝ) * Y.card ≤ exp (((Fintype.card I:ℝ))+d+920*X)) :
    Price.BoardCaps (I → V) (I → α) ((Fintype.card I:ℝ)) X e d
      ((P.augment π L).image (gate (fun i => F i ∘ f) W)) := by
  have hz : P.Reads β N π L := by
    intro c t a ha y u hu
    obtain ⟨m,rfl⟩ := hp c t a ha
    exact test t m u hu y
  apply (P.augment π L).cost (hz.kills W) h (S:=S) (H:=Y)
    (fun j => hf _ _) _ _ hc hs ht
  · rintro ⟨j,r|r⟩
    · exact hb j r
    · exact hf j r
  · intro c t a ha u hu
    obtain ⟨m,rfl⟩ := hp c t a ha
    exact hh m u hu

end Singmaster.Cuts
end

end Src287

section Src288

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open OAI.NumberTheory.Transcendence.Tensor
variable {σ K I T D V B J A R O C : Type} [Field K]
variable {α H U : Type}
variable [Fintype I] [DecidableEq I] [Fintype V] [Fintype R] [Fintype J]

open Real (exp)
open Singmaster.Transport
variable {Y : Type} [Fintype B] [Nonempty B] [DecidableEq B]
  [Fintype α] [Fintype A] [Fintype D] [Fintype T] [Fintype U]
  [Fintype Y] [Fintype H]

theorem issue
    {g : D → A} {f : D → α} {v : J → Poly σ K} {p q : R → Poly σ K}
    {z : T → σ → K} {z' : U → σ → K} {ord : H → Ord σ} {ord' : Y → Ord σ}
    {F : I → α → Matrix V B K} {G : ((I → A) → Matrix ((I → B) × (T × H)) ((I → V) × R) K)}
    {N : T → I → D → Matrix V B K} {N' : U → I → D → Matrix V B K}
    {W : T → I → Matrix D D K} {W' : U → I → Matrix D D K}
    {π : Matrix B V K} {L : Matrix (T × H) J K}
    {l k β X e d logC : ℝ} {b a : ℕ}
    (hB : Nat.card (I → B) ≤ a^b)
    (hV : size (I → V) ≤ size (I → B) + ((Fintype.card I:ℝ)) * logC)
    (hπ : ∀ i x, π * F i x = 1)
    (low : Lower ord) (hl : Lower.Dual z ord v L)
    (test : Test g v p G z ord β N π L)
    (aux : Test g v q G z' ord' β N' π 0)
    (h : ∀ i, SplitLeak (((Fintype.card (D × B):ℝ))*exp (-l)) (((Fintype.card (D × B):ℝ))*exp (-k)) (F i ∘ f) (fun t => N t i) (fun t => W t i))
    (h' : ∀ i, SplitLeak (((Fintype.card (D × B):ℝ))*exp (-l)) (((Fintype.card (D × B):ℝ))*exp (-k)) (F i ∘ f) (fun t => N' t i) (fun t => W' t i))
    {S Z : Finset (Ord σ)} (hf : ∀ j k, (v j * v k).support ⊆ S)
    (hb : ∀ j r, (v j * p r).support ⊆ S)
    (hb' : ∀ j r, (v j * q r).support ⊆ S)
    (hh : ∀ m u, u ≤ ord m → u ∈ Z) (hh' : ∀ m u, u ≤ ord' m → u ∈ Z)
    (hc : Loss ((Fintype.card I:ℝ)) β l k X e)
    (hs : (S.card:ℝ) ≤ exp (((Fintype.card I:ℝ))+d))
    (ht : (Fintype.card T:ℝ) * Z.card ≤ exp (((Fintype.card I:ℝ))+d+920*X))
    (ht' : (Fintype.card U:ℝ) * Z.card ≤ exp (((Fintype.card I:ℝ))+d+920*X)) :
    Nonempty (Price.Packet b a ((Fintype.card I:ℝ)) X e d logC
      (Price.stack (B:=T × H) (ordinary g v q z' ord' f W') 0)
      (Price.stack (A:=U × Y) 0 (ordinary g v p z ord f W))
      (Price.idealZero (U × Y) (place f) (place g) (bundle W) ord (rectJets v z ord))) := by
  refine ⟨{
    B := I → B
    V := I → V
    hB := hB
    hV := hV
    f := input F
    g := output G
    mask := place f
    E₁ := _
    E₂ := _
    h₁ := left_error g v q G z' ord' f W' F π hπ (T × H)
    h₂ := right_error g v p z ord f W G F π hπ (U × Y) low hl
    h₃ := ?_
    h₄ := ?_
  }⟩
  · exact receipt _ (left_covers (T × H) g v q G z' ord') aux h' hf hb' hh' hc hs ht'
  · exact receipt _ (right_covers (U × Y) g v p G z ord) test h hf hb hh hc hs ht

end Singmaster.Cuts
end

end Src288

section Src289

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
variable {D : Roots.Plan (Fin (count (volume n B))) k}

namespace Run
variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

theorem factor_savings :
    wordBeta (D₀ q t) (top D.L) (order ρ (top D.L)) D.L + words (volume n B) * wordAlpha (volume n B) (top D.L) D.L ≤ 10*scale q t (top D.L) D.L ∧
    wordBeta (D₀ q t) (top D.L) (order ρ (top D.L)) D.L - log ((D.N^((D₀ q t)*((top D.L)-3*(order ρ (top D.L)))):ℕ):ℝ) +
      words (volume n B) * wordAlpha (volume n B) (top D.L) D.L ≤ -zeta q t * scale q t (top D.L) D.L /2 := by
  have hTH := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (top D.L)) u.Hpos.le
  unfold wordBeta
  apply price_budgets D u.Hpos.le
  · rw [zeta_scale]
    exact div_nonneg hTH (by norm_num)
  · rw [zeta_scale]
    unfold wordAlpha
    linarith only [hTH,mul_le_mul_of_nonneg_right u.bulk.words_cost hTH]
  · unfold scale CH
    linarith only [hTH,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (D₀ q t)) hTH]

theorem price {C' logFmt : ℝ} (hw : 0 < w) (hfmt : logFmt ≤ C'*D.L)
    (ht : 1600*words (volume n B)*(1+C') ≤ (top D.L)) :
    Price.Budget w (volume n B) ((top D.L)*D.L) (scale q t (top D.L) D.L) (zeta q t) (diffFactor s q t)
      (wordAlpha (volume n B) (top D.L) D.L) (wordBeta (D₀ q t) (top D.L) (order ρ (top D.L)) D.L)
      (log ((D.N^((D₀ q t)*((top D.L)-3*(order ρ (top D.L)))):ℕ):ℝ)) logFmt (words (volume n B)) (count (volume n B)) := by
  have hx := zero_le_one.trans u.bulk.hX
  have hT : (1:ℝ) ≤ (top D.L) := by exact_mod_cast u.Tpos
  have hTH := mul_pos (zero_lt_one.trans_le hT) u.Hpos
  have hz := zeta_scale q t (top D.L) D.L
  refine ⟨hx,hTH,hw,diffFactor_one _ _ _,zeta_pos _ _,zeta_le _ _,?_,?_,
    u.bulk.wide,words_pos _,words_le hx,le_count _,Price.size_of_linear u.window.big hfmt ht hz,
    mul_nonneg (exp_pos _).le hTH.le,?_,u.factor_savings.1,u.factor_savings.2⟩
  · linarith only [hz,hTH]
  · linarith only [hz,u.clock.big,le_mul_of_one_le_left u.Hpos.le hT]
  · exact mul_le_mul_of_nonneg_right
      ((exp_le_one_iff.mpr (by linarith only [hx])).trans (diffFactor_one _ _ _)) hTH.le

theorem precision_cost (j : Fin (count (volume n B))) :
    exp (-410*(volume n B)) * ((top D.L)*D.L) / 2 ≤ bits (volume n B) (top D.L) * log (D.ℓ j) :=
  Price.precision_of_bits u.Hpos u.clock.bmin (u.window.interval j).1

omit u in
theorem eventually_fmt (X C' : ℝ) :
    ∀ᶠ z : ℝ in atTop, 1600*words X*(1+C') ≤ top z := by
  filter_upwards [eventually_ge_atTop (1600*words X*(1+C'))] with z hz
  exact hz.trans (le_top z)

end Run
end Singmaster.Roots.Timing
end

end Src289

section Src290

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq : ℝ}
variable {D : Roots.Plan (Fin (count (volume n B))) k}

namespace Run
variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

open Price NumberField
variable {K : Type} [Field K] [NumberField K]
variable {X Y E F I : Type} {δ : ℝ}
variable (f : E → X) (g : F → Y)

theorem true_mask (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ (top D.L)*D.L/100)
    (v : InfinitePlace K) (i : Dir D.U k (sideOrder k (order ρ (top D.L)))) (x : ((X × E × F × Y) × (Corner D.U D.l η k (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L)))) :
    v (castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly probe₁)) i x) ≤ exp (wordBeta (D₀ q t) (top D.L) (order ρ (top D.L)) D.L) :=
  (u.window.true_mask f g u.plan le_rfl (low_pos _).le u.bulk.eps u.bulk.hsmall M hM v i x).trans
    (exp_le_exp.mpr (add_le_add_left hδ _))

theorem true_diff_mask (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ (top D.L)*D.L/100)
    (v : InfinitePlace K) (i : Dir D.U k (sideOrder k (order ρ (top D.L)))) (x : ((X × E × F × Y) × (Corner D.U D.l η k (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L)))) :
    v (castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ (order ρ (top D.L))))) i x) ≤
      exp (diffFactor s q t*((top D.L)*D.L)) :=
  u.window.true_diff_mask f g u.plan le_rfl (low_pos _).le u.bulk.eps u.bulk.hsmall
    u.clock.digit M hM hδ v i x

omit u [NumberField K] in
theorem second_mask (M : Labels D.U → Matrix F E (𝓞 K))
    (i : Dir D.U k (sideOrder k (order ρ (top D.L)))) (x : ((X × E × F × Y) × (Corner D.U D.l η k (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L)))) :
    ∃ z : 𝓞 K, castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly (probe₂ (order ρ (top D.L))))) i x =
      ((D.N^((D₀ q t)*((top D.L)-3*(order ρ (top D.L)))):ℕ):K)*z :=
  Roots.second_mask D f g le_rfl M i x

theorem aux_cost (hδ : δ ≤ exp (-180*(volume n B))*((top D.L)*D.L)) :
    δ + auxFactor k (D₀ q t) (wProbeCost s q t)*(top D.L)*(auxLoss k D.r η (high (volume n B)) (low (volume n B)) * D.L) ≤
      wordAlpha (volume n B) (top D.L) D.L := by
  have hTH := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (top D.L)) u.Hpos.le
  have hX := u.bulk.hX
  have h₁ : exp (-180*(volume n B)) ≤ exp (-160*(volume n B)) := exp_le_exp.mpr (by linarith only [hX])
  have h₂ : 2 ≤ exp (10*(volume n B)) := by linarith only [hX,add_one_le_exp (10*(volume n B))]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos (-160*(volume n B))).le
  rw [← exp_add,show 10*(volume n B) + -160*(volume n B) = -150*(volume n B) by ring] at h₃
  have h₄ : exp (-180*(volume n B))+exp (-160*(volume n B)) ≤ exp (-150*(volume n B)) := by linarith only [h₁,h₃]
  rw [u.window.precision]
  unfold wordAlpha
  linarith only [hδ,mul_le_mul_of_nonneg_right u.bulk.aux hTH,
    mul_le_mul_of_nonneg_right h₄ hTH]

theorem aux_mask (ord : I → Vars k →₀ ℕ) (M : D.Label K → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ exp (-180*(volume n B))*((top D.L)*D.L))
    (v : InfinitePlace K) (i : D.Label K × I) (x : ((X × E × F × Y) × (Corner D.U D.l η k (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L)))) :
    v (castRows (maskJet D.point ord f g M
      (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ (order ρ (top D.L))))) i x) ≤
      exp (wordAlpha (volume n B) (top D.L) D.L) :=
  (u.window.aux_mask f g (J:=(order ρ (top D.L))) u.r_le u.Tpos ord M hM v i x).trans
    (exp_le_exp.mpr (u.aux_cost hδ))

end Run
end Singmaster.Roots.Timing
end

end Src290

section Src291

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

variable {s q t k c₀ n W₀ T r h c J R : ℕ} {η ρ γ a₀ B w Aq l G τ X : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
  {D : Roots.Plan (Fin R) k}

abbrev fieldL (l G τ : ℝ) (α E δ Y P : Type) :=
  (carry l G τ α E E δ).prod (cornerL l G τ Y Y Y P)

def auxSheet (η : ℝ) (r h c T J : ℕ) (D : Roots.Plan (Fin R) k)
    (f : E → α) (g : E → δ) (M : D.Label K → Matrix E E (𝓞 K)) :
    Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
      α E E δ (Roots.Rect D.U k r) (Probe D.l η k h c T) → 𝓞 K :=
  stack (maskJet D.point (fun i : ↥(Cuts.orders k J) => i.val) f g M
    (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J))) 0

def trueSheet (η : ℝ) (r h c T J : ℕ) (D : Roots.Plan (Fin R) k)
    (f : E → α) (g : E → δ) (W : Labels D.U → Matrix E E (𝓞 K)) :
    Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
      α E E δ (Roots.Rect D.U k r) (Probe D.l η k h c T) → 𝓞 K :=
  stack 0 (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g W
    (corners rectPoly rectPoly rectPoly probe₁))

def perfectSheet (r J : ℕ) (D : Roots.Plan (Fin R) k)
    (f : E → α) (g : E → δ) (W : Labels D.U → Matrix E E (𝓞 K)) :
    Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
      α E E δ (Roots.Rect D.U k r) (Dir D.U k r) → 𝓞 K :=
  idealZero (D.Label K × ↥(Cuts.orders k J)) f g W multi
    (fun a h j =>
      (translate (truePoint (𝓞 K) D.a D.l D.U D.θ D.d a) (rectPoly j)).coeff (multi h))

abbrev Fmt (η : ℝ) (r h c T J : ℕ) (D : Roots.Plan (Fin R) k)
    (K α E δ : Type) [Field K] [NumberField K] :=
  Sheet (Tag (D.Label K × ↥(Cuts.orders k J)) (Dir D.U k r))
    α E E δ (Roots.Rect D.U k r) (Probe D.l η k h c T)

lemma fieldL_supp (l G τ : ℝ) (α E δ Y P : Type) :
    (fieldL l G τ α E δ Y P).supp ⊆ ↑(sites l G τ) := by
  apply (Layout.supp_prod ..).trans
  apply Set.union_subset
  · exact maskL_supp (mem_sites l G τ .A) (mem_sites _ _ _ .L)
      (mem_sites _ _ _ .M) (mem_sites _ _ _ .T) _ _ _ _
  · exact maskL_supp (mem_sites l G τ .L) (mem_sites _ _ _ .L')
      (mem_sites _ _ _ .T') (mem_sites _ _ _ .T) _ _ _ _

variable {F : Type} [CommRing F]
  (ψ : 𝓞 K →+* F) (f : E → α) (g : E → δ)

omit [NumberField K] in
lemma map_zero_rows {A X : Type} :
    (fun b => ψ ∘ (0 : A → X → 𝓞 K) b) = (0 : A → X → F) := by
  funext a x
  exact map_zero ψ

lemma auxSheet_map (M : D.Label K → Matrix E E (𝓞 K)) :
    ψ ∘ auxSheet η r h c T J D f g M =
      stack (maskJet (fun i j => ψ (D.point i j)) (fun i : ↥(Cuts.orders k J) => i.val)
        f g (fun i => (M i).map ψ)
        (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J))) 0 := by
  rw [auxSheet,stack_map,maskJet_corners_map]
  simp only [map_rectPoly,Pi.sub_apply,map_sub,map_probe₁,map_probe₂,map_zero_rows]
  rfl

lemma trueSheet_map (W : Labels D.U → Matrix E E (𝓞 K)) :
    ψ ∘ trueSheet η r h c T J D f g W =
      stack 0 (maskJet (truePoint F D.a D.l D.U D.θ D.d) multi f g (fun i => (W i).map ψ)
        (corners rectPoly rectPoly rectPoly probe₁)) := by
  rw [trueSheet,stack_map,maskJet_corners_map]
  have hh : (fun i j => ψ (truePoint (𝓞 K) D.a D.l D.U D.θ D.d i j)) =
      truePoint F D.a D.l D.U D.θ D.d := funext fun i => truePoint_map ψ D.a D.l D.U D.θ D.d i
  simp only [map_rectPoly,map_probe₁,map_zero_rows,hh]

lemma perfectSheet_map (W : Labels D.U → Matrix E E (𝓞 K)) :
    ψ ∘ perfectSheet r J D f g W =
      idealZero (D.Label K × ↥(Cuts.orders k J)) f g (fun i => (W i).map ψ) multi
        (fun a h j => (translate (truePoint F D.a D.l D.U D.θ D.d a)
          (rectPoly j)).coeff (multi h)) := by
  rw [perfectSheet,idealZero_map]
  simp only [←coeff_map,map_translate,truePoint_map,map_rectPoly]

end Singmaster.Price
end

end Src291

section Src292

noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
open Real (log exp)
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
variable {q t p : ℕ} {η ρ w Aq : ℝ}

omit [NeZero s] in
theorem scaled_labels (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) :
    (Fintype.card (Labels D.U):ℝ) * ((orders k (order ρ (top D.L)))).card ≤ exp (n+(log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))))) := by
  have hd : (0:ℝ) < Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))) := by
    exact_mod_cast (Run.dim_lower (D:=D) (ρ:=ρ))
  rw [Real.exp_add,Real.exp_log hd,card_dir,card_labels]
  rw [Nat.cast_mul (D.U 0*D.U 1),mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_orders k (order ρ (top D.L)))).trans u.ord)
    (by positivity)

omit [NeZero s] in
theorem scaled_true (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) :
    (Fintype.card (Labels D.U):ℝ) * ((orders k (order ρ (top D.L)))).card ≤ exp (n+(log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))))+920*(volume n B)) := by
  refine (scaled_labels u).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ?_))
  exact mul_nonneg (by norm_num) (zero_le_one.trans u.bulk.hX)

omit [NeZero s] in
theorem scaled_aux (K : Type) [Field K] [NumberField K] (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) :
    (Fintype.card (D.Label K):ℝ) * ((orders k (order ρ (top D.L)))).card ≤ exp (n+(log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))))+920*(volume n B)) := by
  have hc : (count (volume n B):ℝ) ≤ 2*exp (900*(volume n B)) := by
    have hx : 1 ≤ exp (900*(volume n B)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (zero_le_one.trans u.bulk.hX))
    unfold count
    linarith only [hx,Nat.ceil_lt_add_one (Real.exp_pos (900*(volume n B))).le]
  have hle : (count (volume n B):ℝ) * 9 ≤ exp (920*(volume n B)) := by
    rw [show 920*(volume n B) = 900*(volume n B) + 20*(volume n B) by ring,Real.exp_add]
    have ht : 18 ≤ exp (20*(volume n B)) := by linarith [u.bulk.hX,Real.add_one_le_exp (20*(volume n B))]
    linarith only [hc,mul_le_mul_of_nonneg_left ht (Real.exp_pos (900*(volume n B))).le]
  have ha := scaled_labels u
  rw [card_labels] at ha
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.card_le K)) (Nat.cast_nonneg _)).trans ?_
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_mul (9:ℕ),Nat.cast_ofNat,
    ←mul_assoc,mul_assoc,Real.exp_add,mul_comm (exp _)]
  exact mul_le_mul hle ha (by positivity) (Real.exp_pos _).le

omit [NeZero s] in
theorem scaled_box (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) : (((Roots.commonBox D.l k (D₀ q t) (wProbeCost s q t) (top D.L))).card:ℝ) ≤ exp (n+(log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))))) := by
  rw [Real.exp_add, Real.exp_log (show (0:ℝ) < Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))) by
    exact_mod_cast (Run.dim_lower (D:=D) (ρ:=ρ)))]
  exact u.dim

variable [Fact p.Prime]
theorem packet_bound (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) (hp : degreeCap s (channels γ n (top D.L)) < p) :
    Nat.card ((Fin n) → (BIndex (Fin 4) s p (channels γ n (top D.L)) a)) ≤ p^(s*W₀ (Fin 4) s*n) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  exact (card_B_le_V u.bulk.fixed.cal.aperture_le).trans (card_V_pow hp)

theorem packet_size (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) :
    size ((Fin n) → (VIndex (Fin 4) s p (channels γ n (top D.L)))) ≤ size ((Fin n) → (BIndex (Fin 4) s p (channels γ n (top D.L)) a)) + n * (log (dimCap (Fin 4) s a)) := by
  have ha := u.bulk.fixed.cal.aperture_pos
  have hb : (0:ℝ) < Fintype.card (BIndex (Fin 4) s p (channels γ n (top D.L)) a) := by exact_mod_cast card_B_pos ha.le
  have hv : (0:ℝ) < Fintype.card (VIndex (Fin 4) s p (channels γ n (top D.L))) :=
    hb.trans_le (Nat.cast_le.mpr (Graph.card_B_le_V u.bulk.fixed.cal.aperture_le))
  have hc : 0 < dimCap (Fin 4) s a := by unfold dimCap; have := cap_pos s; positivity
  have he := Real.log_le_log hv (card_V_le_B ha u.clock.many)
  rw [Real.log_mul hc.ne' hb.ne'] at he
  simp only [size,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem rect_dual (hU : ∀ i, D.U i ≤ p) :
    ∃ L, Lower.Dual (truePoint (ZMod p) D.a D.l D.U D.θ D.d) (@multi k (sideOrder k (order ρ (top D.L)))) (Roots.rectPoly (U:=D.U) (r:=(sideOrder k (order ρ (top D.L))))) L := by
  apply Lower.dual
  apply Price.col_linearIndependent_of_rect (Roots.rect D.U k (sideOrder k (order ρ (top D.L)))) _ (truePoint (ZMod p) D.a D.l D.U D.θ D.d)
    (fun i j => (D.a i:(ZMod p))+j.val)
  · intro i x y he
    apply Fin.ext
    have hmod := (CharP.cast_eq_iff_mod_eq (ZMod p) p).mp (add_left_cancel he)
    rwa [Nat.mod_eq_of_lt (x.isLt.trans_le (hU i)),
      Nat.mod_eq_of_lt (y.isLt.trans_le (hU i))] at hmod
  · intros; rfl
  · exact fun _ ha hb hc hd => Roots.mem_rect.mpr ⟨ha,hb,hc,hd⟩

theorem true_orders (m : Idx k (sideOrder k (order ρ (top D.L)))) (i : Vars k →₀ ℕ) (h : i ≤ multi m) :
    i ∈ (orders k (order ρ (top D.L))) :=
  mem_orders.mpr ((Finsupp.degree_mono h).trans ((multi_degree_le m).trans (sideOrder_le _ _)))

theorem all_orders (m : ↥(orders k (order ρ (top D.L)))) (i : Vars k →₀ ℕ) (h : i ≤ m.val) :
    i ∈ (orders k (order ρ (top D.L))) := mem_orders.mpr ((Finsupp.degree_mono h).trans (mem_orders.mp m.property))

end Singmaster.Cuts
end

end Src292

section Src293

noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
open Real (log exp)
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
variable {q t p : ℕ} {η ρ w Aq : ℝ}

open OAI.NumberTheory.ABC.Split
variable [Fact p.Prime]

variable (P₀ : Listing K s n D) (A : Fin n → Vars k → ℤ) (F : 𝓞 K →+* Relay.Wp p s)

set_option maxHeartbeats 400000 in
theorem tests_of_robust (h : (Robust A ((wThrough (substitute (ZMod p) p s k) ⁻¹' wCenters p s (ZMod p) sx sg sy (lengths D.l D.U))) (truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d) (@multi k (sideOrder k (order ρ (top D.L)))) (Probes.digits (ZMod p) k ^ ((D₀ q t)*((top D.L)-2*(order ρ (top D.L))))) (order ρ (top D.L)) (support₁ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (support₂ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (cap s*(channels γ n (top D.L))*Split.P p s) (a*(channels γ n (top D.L))*Split.P p s) ((a/cap s)))) (hu : IsUnit (((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))))
    {L : (Matrix (Dir D.U k (sideOrder k (order ρ (top D.L)))) (Roots.Rect D.U k (sideOrder k (order ρ (top D.L)))) (ZMod p))} (hl : Lower.Dual (truePoint (ZMod p) D.a D.l D.U D.θ D.d) (@multi k (sideOrder k (order ρ (top D.L)))) (Roots.rectPoly (R:=(ZMod p)) (U:=D.U) (r:=(sideOrder k (order ρ (top D.L)))) (k:=k)) L) :
    ∃ G : ((((Fin n) → P₀.δ) → Matrix (((Fin n) → (BIndex (Fin 4) s p (channels γ n (top D.L)) a)) × (Dir D.U k (sideOrder k (order ρ (top D.L))))) (((Fin n) → (VIndex (Fin 4) s p (channels γ n (top D.L)))) × (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L))) (ZMod p))),
      Test P₀.g (Roots.rectPoly (R:=(ZMod p)) (U:=D.U) (r:=(sideOrder k (order ρ (top D.L)))) (k:=k)) ((Roots.probe₁ : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) → MvPolynomial (Vars k) (ZMod p))) G (truePoint (ZMod p) D.a D.l D.U D.θ D.d) (@multi k (sideOrder k (order ρ (top D.L)))) ((a/cap s)) ((fun u i => P₀.exit (channels γ n (top D.L)) c₀ a (A i) F ((truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u) ∘ P₀.g)) (Graph.projection (Fin 4) s p (channels γ n (top D.L)) a) L ∧
      Test P₀.g (Roots.rectPoly (R:=(ZMod p)) (U:=D.U) (r:=(sideOrder k (order ρ (top D.L)))) (k:=k)) (((Roots.probe₁ : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) → MvPolynomial (Vars k) (ZMod p)))-((Roots.probe₂ (order ρ (top D.L)) : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) → MvPolynomial (Vars k) (ZMod p)))) G ((fun i j => (W.base.comp F) (D.point i j))) (fun i : ↥(orders k (order ρ (top D.L))) => i.val) ((a/cap s)) ((fun u i => P₀.exit (channels γ n (top D.L)) c₀ a (A i) F (D.point u) ∘ P₀.g)) (Graph.projection (Fin 4) s p (channels γ n (top D.L)) a) 0 := by
  let g (d : (Fin n) → P₀.δ) (i : (Fin n)) := castMask p (P₀.y (d i))
  choose M hM hM' using (fun d => robust_std h (((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))) hu (g d))
  have hh (d : (Fin n) → P₀.δ) (z : Vars k → 𝓞 K) :
      shifted (((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))) (g d) (polarCenter A (F ∘ z)) =
        fun i => tau (Journey.shift D c₀ (A i) F z) * g d i := by
    funext i
    simp only [shifted,polarCenter,Journey.shift,mul_assoc,Function.comp_apply]
  refine ⟨M,?_,?_⟩
  · intro label m z hz y S hS u hv
    obtain ⟨m',rfl⟩ := (lower_multi k (sideOrder k (order ρ (top D.L)))).down m _ hz
    rw [hl label m']
    have h₁ := hM (P₀.g ∘ y) (label,m')
    dsimp only at h₁
    rw [center_truePoint,← truePoint_map F, hh] at h₁
    have he : (fun r => jet ((truePoint (ZMod p) D.a D.l D.U D.θ D.d) label) (multi m') (((Roots.probe₁ : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) → MvPolynomial (Vars k) (ZMod p))) r)) = firstProbe (support₁ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (support₂ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) ((truePoint (ZMod p) D.a D.l D.U D.θ D.d) label) (multi m') :=
      funext (Roots.translate_probe₁ _ _)
    rw [he]
    exact h₁ S hS u hv
  · intro label m z hz y S hS u hv
    have hd := mem_orders.mp (all_orders m z hz)
    have h₁ := hM' (P₀.g ∘ y) _ (Journey.center_aux D F label) z hd
    rw [center_zmod_eq_base,hh] at h₁
    have he : (fun r => jet (((fun i j => (W.base.comp F) (D.point i j))) label) z ((((Roots.probe₁ : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) → MvPolynomial (Vars k) (ZMod p)))-((Roots.probe₂ (order ρ (top D.L)) : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) → MvPolynomial (Vars k) (ZMod p)))) r)) =
        firstProbe (support₁ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (support₂ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (((fun i j => (W.base.comp F) (D.point i j))) label) z - secondProbe (support₁ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (support₂ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (Probes.digits (ZMod p) k ^ ((D₀ q t)*((top D.L)-2*(order ρ (top D.L))))) (((fun i j => (W.base.comp F) (D.point i j))) label) z := by
      funext r
      simp only [jet,Pi.sub_apply,map_sub,MvPolynomial.coeff_sub,Roots.translate_probe₁,
        Roots.translate_probe₂]
      rfl
    rw [he, Matrix.zero_mulVec]
    exact h₁ S hS u hv

end Singmaster.Cuts
end

end Src293
