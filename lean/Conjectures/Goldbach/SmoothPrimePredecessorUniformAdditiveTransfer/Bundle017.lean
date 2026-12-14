import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle003
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle016

section
namespace SmoothPred.TransitionMarkFibre
open Finset
open scoped BigOperators Classical
noncomputable section

theorem reps_exist (B : ℕ → Finset ℕ) (T A : Finset ℕ) (hA : A ⊆ markingProducts B T) :
    ∃ r : ℕ → ↥T → ℕ, ∀ a ∈ A, (∀ i : ↥T, r a i ∈ B i) ∧ ∏ i, r a i = a := by
  have he : ∀ a : ℕ, ∃ f : ↥T → ℕ, a ∈ A → (∀ i : ↥T, f i ∈ B i) ∧ ∏ i, f i = a := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨f,_,hf⟩ := mem_image.mp (hA ha)
      exact ⟨fun i : ↥T => (f i).val, fun _ => ⟨fun i : ↥T => (f i).property, hf⟩⟩
    · exact ⟨fun _ => 0, fun h => (ha h).elim⟩
  choose r hr using he
  exact ⟨r,hr⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def forbid (r : ℕ → ι → ℕ) (a b : ℕ) (i : ι) : Finset ℕ := {r a i, r b i}

def padAllowance (ι : Type*) [Fintype ι] (J : ℕ) (W : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * ((J.choose 2 : ℝ) * W + J * (2 * W))

theorem padAllowance_bound (s : ι → Finset ℕ) (r : ℕ → ι → ℕ)
    (μ : ι → ℕ → ℝ) (J : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hmax : ∀ i x, x ∈ s i → μ i x ≤ W)
    {a b : ℕ} (ha : ∀ i, r a i ∈ s i) (hb : ∀ i, r b i ∈ s i) :
    padCost s (forbid r a b) μ J ≤ padAllowance ι J W := by
  unfold padCost padAllowance
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => add_le_add
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  · calc
      _ ≤ ∑ p ∈ s i, W * μ i p := sum_le_sum fun p hp => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax i p hp) (hw i p)
      _ = W := by rw [← mul_sum, hn, mul_one]
  · unfold forbid
    by_cases h : r a i = r b i
    · simp [h]
      linarith [hmax i _ (hb i)]
    · rw [sum_insert (by simpa using h), sum_singleton]
      linarith [hmax i _ (ha i),hmax i _ (hb i)]

theorem markCounts (s : ι → Finset ℕ) (r : ℕ → ι → ℕ)
    (μ : ι → ℕ → ℝ) (c : ι → ℝ) (A : Finset ℕ)
    (hp : ∀ i p, p ∈ s i → p.Prime)
    (hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hc : ∀ i p, p ∈ s i → (p : ℝ) * μ i p = c i)
    {W : ℝ} (hmax : ∀ i x, x ∈ s i → μ i x ≤ W)
    {U : ℕ} (hU : ∀ a ∈ A, a ≤ U)
    (hr : ∀ a ∈ A, (∀ i, r a i ∈ s i) ∧ ∏ i, r a i = a) :
    (A.card : ℝ)^2 * (∏ i, c i)^2 ≤ (U : ℝ)^2 ∧
    ((collisions A).card : ℝ) * (∏ i, c i)^2 ≤
      (U : ℝ)^2 * ((Fintype.card ι : ℝ) * W) := by
  let R := A.image r
  have hsub : R ⊆ Fintype.piFinset s := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr (hr a ha).1
  have hprod : ∀ f ∈ R, ((∏ i, f i : ℕ) : ℝ) ≤ U := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    rw [(hr a ha).2]
    exact_mod_cast hU a ha
  let M := fun f : ι → ℕ => ∏ i, μ i (f i)
  have hM : ∀ f, 0 ≤ M f := fun f => prod_nonneg fun i _ => hw i _
  have hrow (f) (hf : f ∈ R) : ((∏ i, f i : ℕ) : ℝ) * M f = ∏ i, c i := by
    unfold M
    rw [Nat.cast_prod, ← prod_mul_distrib]
    exact prod_congr rfl (fun i _ => hc i _ (Fintype.mem_piFinset.mp (hsub hf) i))
  have hsum : ∑ f ∈ R, M f ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun f _ _ => hM f)).trans ?_
    unfold M
    rw [← Finset.prod_univ_sum (κ := fun _ : ι => ℕ) s μ]
    exact le_of_eq (prod_eq_one fun i _ => hn i)
  have hpair : R ×ˢ R ⊆ Fintype.piFinset s ×ˢ Fintype.piFinset s :=
    product_subset_product hsub hsub
  constructor
  · have hcard : R.card = A.card := card_image_of_injOn (by
      intro a ha b hb heq
      rw [← (hr a ha).2, ← (hr b hb).2, heq])
    have h1 := D1.boxed_count_le_mass (R ×ˢ R) (fun f => ((∏ i, f i : ℕ) : ℝ))
      M (∏ i, c i) (U : ℝ)
      (fun z hz => ⟨Nat.cast_nonneg _,hprod _ (mem_product.mp hz).1,
        Nat.cast_nonneg _,hprod _ (mem_product.mp hz).2⟩)
      (fun z _ => ⟨hM _,hM _⟩)
      (fun z hz => ⟨hrow _ (mem_product.mp hz).1,hrow _ (mem_product.mp hz).2⟩)
    rw [card_product, hcard, Nat.cast_mul, ← sq, sum_product] at h1
    refine h1.trans ?_
    simp_rw [← mul_sum, ← sum_mul]
    have hn' : 0 ≤ ∑ f ∈ R, M f := sum_nonneg fun f _ => hM f
    exact mul_le_of_le_one_right (sq_nonneg _) ((mul_le_of_le_one_right hn' hsum).trans hsum)
  · let C := (R ×ˢ R).filter (fun z => ¬ (∏ i, z.1 i).Coprime (∏ i, z.2 i))
    have hcov : collisions A ⊆ C.image (fun z => (∏ i, z.1 i, ∏ i, z.2 i)) := by
      rintro ⟨a,b⟩ hu
      obtain ⟨hu,hco⟩ := mem_filter.mp hu
      obtain ⟨ha,hb⟩ := mem_product.mp hu
      have he₁ := (hr a ha).2
      have he₂ := (hr b hb).2
      refine mem_image.mpr ⟨(r a,r b), mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_image_of_mem _ ha,mem_image_of_mem _ hb⟩, ?_⟩, ?_⟩
      · change ¬ (∏ i, r a i).Coprime (∏ i, r b i)
        rw [he₁,he₂]
        exact hco
      · exact Prod.ext he₁ he₂
    have hle : ((collisions A).card : ℝ) ≤ C.card :=
      Nat.cast_le.mpr ((card_le_card hcov).trans card_image_le)
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
      (D1.boxed_noncoprime_count_le s μ c hp hd hw hn hc W (U:ℝ) (Nat.cast_nonneg _)
        hmax (R ×ˢ R) hpair (fun z hz => ⟨hprod _ (mem_product.mp hz).1,
          hprod _ (mem_product.mp hz).2⟩))

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset
open scoped BigOperators Classical
noncomputable section

theorem normalized_pad_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → Finset ℕ) (r : ℕ → ι → ℕ)
    (μ : ι → ℕ → ℝ) (c : ι → ℝ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ)
    (z : Pair → ℕ → ℂ)
    (hp : ∀ i p, p ∈ s i → p.Prime)
    (hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j)
    (hw : ∀ i x, 0 ≤ μ i x) (hn : ∀ i, ∑ x ∈ s i, μ i x = 1)
    (hc : ∀ i p, p ∈ s i → (p : ℝ) * μ i p = c i)
    {W : ℝ} (hW : 0 ≤ W) (hmax : ∀ i x, x ∈ s i → μ i x ≤ W)
    (hr : ∀ a ∈ A, (∀ i, r a i ∈ s i) ∧ ∏ i, r a i = a)
    {B U H D N : ℕ} (hB : 0 < B) (hA : ∀ a ∈ A, B ≤ a ∧ a ≤ U)
    (hU : U*H+1 ≤ N) (hND : N^3 ≤ D^4) (hDH : D ≤ H)
    (hm : ∀ p ∈ S, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1)
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ p ∈ S, ∀ a ∈ A, ‖z p a‖ ≤ C) :
    (∏ i, c i)^2 * ‖liftedSquare S A z 1 - paddedSquare s (forbid r) μ J S A z‖ ≤
      (U:ℝ)^2 * ((Fintype.card ι:ℝ)*W + padAllowance ι J W) * costFactor H D C := by
  have hco := markCounts s r μ c A hp hd hw hn hc hmax (fun a h => (hA a h).2) hr
  have he : 0 ≤ padAllowance ι J W := by unfold padAllowance; positivity
  have hF : ∀ a ∈ A, ∀ b ∈ A, ∀ i, forbid r a b i ⊆ s i := by
    intro a ha b hb i p h
    simp only [forbid, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact (hr _ ha).1 i
    · exact (hr _ hb).1 i
  have hsum := summed_pad_error s (forbid r) μ J S A z (fun i p h => (hp i p h).pos)
    hF hw hn he (fun a ha b hb => padAllowance_bound s r μ J hW hw hn hmax
      (hr a ha).1 (hr b hb).1) hB
    (fun a ha => ⟨(hA a ha).1,
      (Nat.add_le_add_right (Nat.mul_le_mul_right H (hA a ha).2) 1).trans hU⟩)
    hND hDH hm hC hz
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold costFactor; positivity)
  rw [mul_add, mul_add, mul_comm _ ((collisions A).card : ℝ),
    ← mul_assoc _ _ (padAllowance ι J W), mul_comm _ ((A.card:ℝ)^2)]
  exact add_le_add hco.2 (mul_le_mul_of_nonneg_right hco.1 he)

theorem rectSupport_bounded {x M N B H : ℕ} (hx : 1 ≤ x) (hH : M*N ≤ B*H+1) :
    ∀ p ∈ rectSupport x M N, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1 := by
  intro p hp
  obtain ⟨hb₀,hv⟩ := mem_filter.mp hp
  obtain ⟨hm,hn⟩ := mem_product.mp hb₀
  have hv₁ : 1 ≤ vaughanCut x := Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ x by exact_mod_cast hx) (by norm_num : (0 : ℝ) ≤ 1/5))
  exact ⟨(show 2 ≤ 2*2 by decide).trans (Nat.mul_le_mul (by omega) (by omega)),
    (Nat.mul_le_mul (mem_Ioc.mp hm).2 (mem_Ioc.mp hn).2).trans hH⟩

theorem coefficient_le (κ : ℝ) {x M N : ℕ} (t : ℝ) (a b ξ : ℕ → ℂ)
    (ha : ∀ m, ‖a m‖ = 1) (hb : ∀ n, ‖b n‖ = 1) (hξ : ∀ d, ‖ξ d‖ ≤ 1)
    (p : Pair) (hp : p ∈ rectSupport x M N) (d : ℕ) :
    ‖rectCoefficient κ x t a b ξ p d‖ ≤ Real.log (N+1 : ℝ) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_product.mp (mem_filter.mp hp).1).2
  have hn : 1 ≤ p.2 := by omega
  have hl' : 0 < (p.2:ℝ) := by exact_mod_cast hn
  have hu' : (p.2:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hu.trans (Nat.le_succ _)
  simp only [rectCoefficient, norm_mul, norm_addPhase, mul_one]
  exact (mul_le_of_le_one_right (by positivity) (hξ d)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (rect_left_bound κ x a ha _)).trans
    ((rect_right_bound κ x b hb hn).trans (Real.log_le_log hl' hu')))

set_option maxHeartbeats 800000 in
theorem actual_box_error (κ : ℝ) {x M N : ℕ} (T A : Finset ℕ)
    (t : ℝ) (a b ξ : ℕ → ℂ) (J : ℕ)
    (μ : ↥T → ℕ → ℝ) (c : ↥T → ℝ)
    (hx : 1 ≤ x) (ha : ∀ m, ‖a m‖ = 1) (hb : ∀ n, ‖b n‖ = 1) (hξ : ∀ d, ‖ξ d‖ ≤ 1)
    (hband : PrimeBands (localBands κ x)) (hsub : A ⊆ markingProducts (localBands κ x) T)
    (hw : ∀ i d, 0 ≤ μ i d) (hn : ∀ i : ↥T, ∑ d ∈ localBands κ x i, μ i d = 1)
    (hc : ∀ i : ↥T, ∀ d ∈ localBands κ x i, (d : ℝ) * μ i d = c i)
    {W : ℝ} (hW : 0 ≤ W) (hmax : ∀ i : ↥T, ∀ d ∈ localBands κ x i, μ i d ≤ W)
    {B U H D X : ℕ} (hB : 0 < B) (hA : ∀ d ∈ A, B ≤ d ∧ d ≤ U)
    (hU : U*H+1 ≤ X) (hXD : X^3 ≤ D^4) (hDH : D ≤ H) (hH : M*N ≤ B*H+1) :
    ∃ r : ℕ → ↥T → ℕ,
      (∀ d ∈ A, (∀ i : ↥T, r d i ∈ localBands κ x i) ∧ ∏ i, r d i = d) ∧
      (∏ i, c i)^2 * ‖liftedSquare (rectSupport x M N) A (rectCoefficient κ x t a b ξ) 1 -
        paddedSquare (fun i : ↥T => localBands κ x i) (forbid r) μ J
          (rectSupport x M N) A (rectCoefficient κ x t a b ξ)‖ ≤
      (U:ℝ)^2 * ((Fintype.card ↥T:ℝ)*W + padAllowance ↥T J W) *
        costFactor H D (Real.log (N+1 : ℝ)) := by
  obtain ⟨r,hr⟩ := reps_exist (localBands κ x) T A hsub
  refine ⟨r,hr,?_⟩
  exact normalized_pad_error (fun i : ↥T => localBands κ x i) r μ c J (rectSupport x M N) A (rectCoefficient κ x t a b ξ)
    (fun i p h => hband.prime i p h) (fun i j p h k => Subtype.ext (hband.index_eq h k))
    hw hn hc hW hmax hr hB hA hU hXD hDH (rectSupport_bounded (M := M) (N := N) hx hH)
    (Real.log_nonneg (show 1 ≤ (N:ℝ)+1 by simp)) (fun p hp d _ => coefficient_le κ t a b ξ ha hb hξ p hp d)

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

abbrev Pick (K J : ℕ) := Fin K → Fin (J+1)
abbrev Pad (K J : ℕ) := Fin K → Fin J → ℕ
abbrev Arc (K J : ℕ) := PhysicalState K J × PhysicalState K J × PhysicalChoice K J

def slot (r : ℕ → Fin K → ℕ) (a b : ℕ) (z : Pad K J) (k : Pick K J) :
    SlotOp (Fin K) J ℕ := ⟨k,z,r b,r a⟩

def srcState (e : SlotOp (Fin K) J ℕ) (p q : Pair) : PhysicalState K J :=
  (((e.srcProd:ℤ)*p.1, (q.2:ℤ)), e.src)

def dstState (e : SlotOp (Fin K) J ℕ) (p q : Pair) : PhysicalState K J :=
  (((e.dstProd:ℤ)*q.1, (p.2:ℤ)), e.dst)

def choice (e : SlotOp (Fin K) J ℕ) : PhysicalChoice K J := fun i => (e.pick i,e.new i)

def arc (e : SlotOp (Fin K) J ℕ) (p q : Pair) : Arc K J :=
  (srcState e p q, dstState e p q, choice e)

def decodeSlot (u : Arc K J) : SlotOp (Fin K) J ℕ :=
  SlotOp.ofSrc (fun i => (u.2.2 i).1) u.1.2 (fun i => (u.2.2 i).2)

@[simp] theorem decodeSlot_arc (e : SlotOp (Fin K) J ℕ) (p q : Pair) :
    decodeSlot (arc e p q) = e := by
  exact SlotOp.srcEquiv.left_inv e

theorem slot_valid (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ)
    {a b : ℕ} {z : Pad K J} (k : Pick K J)
    (ha : ∀ i, r a i ∈ s i) (hb : ∀ i, r b i ∈ s i)
    (hpa : ∏ i, r a i = a) (hpb : ∏ i, r b i = b)
    (hp : ∀ i x, x ∈ s i → x.Prime) (hab : a.Coprime b)
    (hz : z ∈ allPads s J) (hg : ¬ padBad (forbid r a b) z) :
    (slot r a b z k).Valid (fun i => ↑(s i)) := by
  intro i
  have hn (j : Fin J) : z i j ∉ forbid r a b i :=
    fun h => hg ⟨i, Or.inr ⟨j,h⟩⟩
  have hin : Function.Injective (z i) := by
    intro j l h
    rcases lt_trichotomy j l with h₁|h₁|h₁
    · exact (hg ⟨i, Or.inl ⟨j,l,h₁,h⟩⟩).elim
    · exact h₁
    · exact (hg ⟨i, Or.inl ⟨l,j,h₁,h.symm⟩⟩).elim
  refine ⟨hin, fun j => Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hz i) j,
    hb i, ha i, ?_, ?_, ?_⟩
  · rintro ⟨j,h⟩
    apply hn j
    exact mem_insert_of_mem (mem_singleton.mpr h)
  · rintro ⟨j,h⟩
    apply hn j
    exact mem_insert.mpr (Or.inl h)
  · change r b i ≠ r a i
    intro he
    have hva : r a i ∣ a := by simpa only [hpa] using dvd_prod_of_mem (r a) (mem_univ i)
    have hvb : r b i ∣ b := by simpa only [hpb] using dvd_prod_of_mem (r b) (mem_univ i)
    rw [he] at hvb
    have heq := Nat.dvd_gcd hva hvb
    rw [hab.gcd_eq_one] at heq
    exact (hp i _ (ha i)).ne_one (Nat.eq_one_of_dvd_one heq)

theorem slot_products (r : ℕ → Fin K → ℕ) {a b : ℕ} (z : Pad K J) (k : Pick K J)
    (hpa : ∏ i, r a i = a) (hpb : ∏ i, r b i = b) :
    (slot r a b z k).srcProd = padD z*b ∧ (slot r a b z k).dstProd = padD z*a := by
  rw [SlotOp.srcProd_eq, SlotOp.dstProd_eq]
  change (∏ i, r b i) * padD z = _ ∧ (∏ i, r a i) * padD z = _
  rw [hpa,hpb, mul_comm b, mul_comm a]
  exact ⟨rfl,rfl⟩

theorem arc_admissible (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ)
    {a b : ℕ} {z : Pad K J} (k : Pick K J) (p q : Pair)
    (hpa : ∏ i, r a i = a) (hpb : ∏ i, r b i = b)
    (hv : (slot r a b z k).Valid (fun i => ↑(s i)))
    {P : ℕ} (hP : ∀ i, 0 < r a i ∧ r a i ≤ P)
    {l d : ℕ → Prop} (ha : l a) (hb : l b) (hd : d (padD z))
    (hg : detGate (padD z) a b p q) :
    choice (slot r a b z k) ∈ PhysicalWalk.admissibleChoices P
      (fun i => ↑(s i)) l d (srcState (slot r a b z k) p q) (dstState (slot r a b z k) p q) := by
  let e := slot r a b z k
  apply PhysicalWalk.mem_admissibleChoices.mpr
  refine ⟨hP,?_⟩
  change (decodeSlot (arc e p q)).Valid (fun i => ↑(s i)) ∧ (decodeSlot (arc e p q)).dst = e.dst ∧
    l (decodeSlot (arc e p q)).oldProd ∧ l (decodeSlot (arc e p q)).newProd ∧
    d (decodeSlot (arc e p q)).sharedProd ∧
    crossV (srcState e p q).1 (dstState e p q).1 =
      ((decodeSlot (arc e p q)).srcProd : ℤ) - ((decodeSlot (arc e p q)).dstProd : ℤ)
  rw [decodeSlot_arc]
  have ho : e.oldProd = b := hpb
  have hn : e.newProd = a := hpa
  rw [ho,hn]
  refine ⟨hv,rfl,hb,ha,hd,?_⟩
  obtain ⟨h₁,h₂⟩ := slot_products r z k hpa hpb
  simp only [srcState,dstState,e,h₁,h₂,Nat.cast_mul]
  simpa only [detGate,liftPoint,Nat.cast_mul] using hg

def coeffAt (f g : ℕ → ℂ) (s : PhysicalState K J) : ℂ :=
  star (f (s.1.1.natAbs / (∏ i, ∏ j, s.2 i j))) * g s.1.2.natAbs

def arcValue (V : Fin K → ℝ) (d t : ℝ) (f g ξ : ℕ → ℂ) (u : Arc K J) : ℂ :=
  ((statePrefactor V J : ℝ) : ℂ) * star (coeffAt f g u.1) *
    PhysicalWalk.edgeValue V d t ξ u.1 u.2.1 u.2.2 * coeffAt f g u.2.1

theorem phase_swap (e : SlotOp (Fin K) J ℕ) (p q : Pair) (t : ℝ)
    (hs : 0 < e.srcProd) (hd : 0 < e.dstProd) :
    e.phaseArg (PhysicalPath.realPoint (srcState e p q).1)
      (PhysicalPath.realPoint (dstState e p q).1) t =
    t * ((p.1*p.2 : ℕ):ℝ) - t * ((q.1*q.2 : ℕ):ℝ) := by
  simp only [SlotOp.phaseArg,PhysicalPath.realPoint,srcState,dstState,
    Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  have h₁ : (e.srcProd:ℝ) ≠ 0 := by positivity
  have h₂ : (e.dstProd:ℝ) ≠ 0 := by positivity
  field_simp

theorem endpoint_swap (e : SlotOp (Fin K) J ℕ) (p q : Pair) (f g : ℕ → ℂ)
    (hs : 0 < e.srcProd) (hd : 0 < e.dstProd) :
    coeffAt f g (srcState e p q) = star (f p.1) * g q.2 ∧
    coeffAt f g (dstState e p q) = star (f q.1) * g p.2 := by
  simp only [coeffAt, srcState, dstState, Int.natAbs_mul, Int.natAbs_natCast]
  change star (f (e.srcProd * p.1 / e.srcProd)) * g q.2 = _ ∧
    star (f (e.dstProd * q.1 / e.dstProd)) * g p.2 = _
  rw [Nat.mul_div_cancel_left _ hs, Nat.mul_div_cancel_left _ hd]
  exact ⟨rfl,rfl⟩

theorem arcValue_swap (κ : ℝ) (x : ℕ) (t d : ℝ) (a b ξ : ℕ → ℂ)
    (V : Fin K → ℝ) (p q : Pair) (e : SlotOp (Fin K) J ℕ)
    (hs : 0 < e.srcProd) (hd : 0 < e.dstProd) :
    arcValue V d t (rectLeft κ x a) (rectRight κ x b) ξ (arc e p q) =
      ((statePrefactor V J * slotPrefactor V (d/e.sharedProd) J : ℝ) : ℂ) *
      (rectCoefficient κ x t a b ξ p e.newProd * star (rectCoefficient κ x t a b ξ q e.oldProd)) := by
  have hOp : SlotOp.ofSrc (fun i => (choice e i).1) (srcState e p q).2
      (fun i => (choice e i).2) = e := decodeSlot_arc e p q
  obtain ⟨he₁,he₂⟩ := endpoint_swap e p q (rectLeft κ x a) (rectRight κ x b) hs hd
  simp only [arcValue, arc, PhysicalWalk.edgeValue, hOp, SlotOp.edgeWeight,
    phase_swap e p q t hs hd, he₁, he₂]
  have hphase (u v : ℝ) : phaseExp (2 * Real.pi) (u-v) = addPhase u * star (addPhase v) := by
    rw [sub_eq_add_neg, show phaseExp (2*Real.pi) (u + -v) = addPhase (u + -v) from rfl,
      addPhase_add]
    exact congrArg (addPhase u * ·) (phaseExp_neg (2*Real.pi) v)
  simp only [hphase, rectCoefficient, Complex.ofReal_mul, star_mul', star_star]
  ring

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

theorem pad_density (s : Fin K → Finset ℕ) (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    {z : Pad K J} (hz : z ∈ allPads s J) :
    (padD z:ℝ) * padW μ z = ∏ i, ((V i)⁻¹)^J := by
  unfold padD padW
  simp only [Nat.cast_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simpa using prod_congr (s₁ := (univ : Finset (Fin J))) rfl
    (fun j _ => hc i (z i j) (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hz i) j))

theorem slot_mass (s : Fin K → Finset ℕ) (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    {z : Pad K J} (hz : z ∈ allPads s J) (hD : 0 < padD z) :
    (∑ _k : Pick K J, statePrefactor V J * slotPrefactor V (1/(padD z:ℝ)) J) =
      (∏ i, (V i)⁻¹)^2 * padW μ z := by
  rw [slot_sum_prefactor]
  have hp : (∏ i, ((V i)⁻¹)^(J+2)) =
      ((∏ i, (V i)⁻¹)^2) * ((padD z:ℝ) * padW μ z) := by
    rw [pad_density s μ V hc hz, ← prod_pow, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [pow_add, mul_comm]
  rw [hp]
  have h : (padD z:ℝ) ≠ 0 := by positivity
  field_simp

theorem sum_slot_swap (κ : ℝ) (x : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (V : Fin K → ℝ) (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    {z : Pad K J} (hz : z ∈ allPads s J) (hD : 0 < padD z)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hru : ∏ i, r u i = u)
    (hrv : ∏ i, r v i = v) (p q : Pair) :
    (∑ k : Pick K J, arcValue V 1 t (rectLeft κ x a) (rectRight κ x b) ξ
      (arc (slot r u v z k) p q)) =
    (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) * ((padW μ z : ℂ) *
      (rectCoefficient κ x t a b ξ p u * star (rectCoefficient κ x t a b ξ q v))) := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← slot_mass s μ V hc hz hD,
    Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro k _
  obtain ⟨hs,hd⟩ := slot_products r z k hru hrv
  have hs₁ : 0 < (slot r u v z k).srcProd := hs.symm ▸ Nat.mul_pos hD hv
  have hd₁ : 0 < (slot r u v z k).dstProd := hd.symm ▸ Nat.mul_pos hD hu
  rw [arcValue_swap κ x t 1 a b ξ V p q _ hs₁ hd₁]
  rw [show (slot r u v z k).newProd = u from hru,
    show (slot r u v z k).oldProd = v from hrv]
  rfl

abbrev Packet (K J : ℕ) := Pair × (Pair × Pair) × Pad K J × Pick K J

def encodeArc (r : ℕ → Fin K → ℕ) (y : Packet K J) : Arc K J :=
  arc (slot r y.1.1 y.1.2 y.2.2.1 y.2.2.2) y.2.1.1 y.2.1.2

def decodeArc (u : Arc K J) : Packet K J :=
  let e := decodeSlot u
  ((e.newProd,e.oldProd),
    ((u.1.1.1.natAbs / e.srcProd,u.2.1.1.2.natAbs),
     (u.2.1.1.1.natAbs / e.dstProd,u.1.1.2.natAbs)),e.kept,e.pick)

theorem decodeArc_eq (r : ℕ → Fin K → ℕ) {u v : ℕ} (z : Pad K J)
    (k : Pick K J) (p q : Pair) (hD : 0 < padD z) (hu : 0 < u) (hv : 0 < v)
    (hru : ∏ i, r u i = u) (hrv : ∏ i, r v i = v) :
    decodeArc (encodeArc r ((u,v),(p,q),z,k)) = ((u,v),(p,q),z,k) := by
  let e := slot r u v z k
  have hs : 0 < e.srcProd := (slot_products r z k hru hrv).1.symm ▸ Nat.mul_pos hD hv
  have hd : 0 < e.dstProd := (slot_products r z k hru hrv).2.symm ▸ Nat.mul_pos hD hu
  change decodeArc (arc e p q) = _
  simp only [decodeArc,decodeSlot_arc]
  rw [show e.newProd = u from hru, show e.oldProd = v from hrv]
  simp only [arc,srcState,dstState,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.mul_div_cancel_left _ hs,Nat.mul_div_cancel_left _ hd]
  rfl

def packetOK (r : ℕ → Fin K → ℕ) (y : Packet K J) : Prop :=
  y.1.1.Coprime y.1.2 ∧ ¬ padBad (forbid r y.1.1 y.1.2) y.2.2.1 ∧
    detGate (padD y.2.2.1) y.1.1 y.1.2 y.2.1.1 y.2.1.2

def packets (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ) :
    Finset (Packet K J) :=
  ((A ×ˢ A) ×ˢ (S ×ˢ S) ×ˢ (allPads s J) ×ˢ univ).filter (packetOK r)

def actualArcs (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ) :
    Finset (Arc K J) := (packets s r J S A).image (encodeArc r)

theorem decode_mem (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ)
    (S : Finset Pair) (A : Finset ℕ) (hs : ∀ i u, u ∈ s i → 0 < u)
    (hr : ∀ a ∈ A, 0 < a ∧ ∏ i, r a i = a)
    (y : Packet K J) (hy : y ∈ packets s r J S A) :
    decodeArc (encodeArc r y) = y := by
  rcases y with ⟨⟨u,v⟩,⟨p,q⟩,z,k⟩
  simp only [packets, mem_filter,mem_product] at hy
  obtain ⟨hu,hru⟩ := hr u hy.1.1.1
  obtain ⟨hv,hrv⟩ := hr v hy.1.1.2
  exact decodeArc_eq r z k p q (pad_pos hs hy.1.2.2.1) hu hv hru hrv


theorem physical_sum (κ : ℝ) (x : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (V : Fin K → ℝ) (J : ℕ) (S : Finset Pair) (A : Finset ℕ)
    (hs : ∀ i u, u ∈ s i → 0 < u)
    (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    (hr : ∀ u ∈ A, 0 < u ∧ ∏ i, r u i = u) :
    (∑ e ∈ actualArcs s r J S A, arcValue V 1 t (rectLeft κ x a) (rectRight κ x b) ξ e) =
      (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) *
        paddedSquare s (forbid r) μ J S A (rectCoefficient κ x t a b ξ) := by
  have hin : Set.InjOn (encodeArc (J := J) r) (↑(packets s r J S A)) := by
    intro i hi j hj heq
    rw [← decode_mem s r S A hs hr i hi, ← decode_mem s r S A hs hr j hj,heq]
  rw [actualArcs, sum_image hin, packets, sum_filter, sum_product, paddedSquare, mul_sum]
  apply sum_congr rfl
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hru⟩ := hr u (mem_product.mp h).1
  obtain ⟨hv,hrv⟩ := hr v (mem_product.mp h).2
  dsimp only
  unfold paddedPair
  by_cases huv : u.Coprime v
  · rw [ite_eq_left huv, sum_product]
    conv_rhs => rw [← sum_product' S S]
    rw [mul_sum]
    apply sum_congr rfl
    rintro ⟨p,q⟩ _
    dsimp only
    rw [sum_product, padTerm, sum_filter, mul_sum]
    apply sum_congr rfl
    intro z hz
    by_cases hg : ¬ padBad (forbid r u v) z
    · rw [ite_eq_left hg]
      by_cases ht : detGate (padD z) u v p q
      · rw [ite_eq_left ht]
        refine Eq.trans ?_ (sum_slot_swap κ x t a b ξ s r μ V hc hz (pad_pos hs hz) hu hv hru hrv p q)
        exact sum_congr rfl fun k _ => ite_eq_left (show packetOK r ((u,v),(p,q),z,k)
          from ⟨huv,hg,ht⟩)
      · rw [ite_eq_right ht,mul_zero,mul_zero]
        exact sum_eq_zero fun k _ => ite_eq_right (fun h' => ht h'.2.2)
    · rw [ite_eq_right hg,mul_zero]
      exact sum_eq_zero fun k _ => ite_eq_right (fun h' => hg h'.2.1)
  · rw [ite_eq_right huv,mul_zero]
    exact sum_eq_zero fun k _ => ite_eq_right (fun h' => huv h'.1)

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

def vertices (E : Finset (Arc K J)) : Finset (PhysicalState K J) :=
  E.image Prod.fst ∪ E.image (fun u => u.2.1)

def options (E : Finset (Arc K J)) (s t : PhysicalState K J) :=
  (E.image (fun u => u.2.2)).filter (fun k => (s,t,k) ∈ E)

theorem mem_options {E : Finset (Arc K J)} {s t : PhysicalState K J} {k : PhysicalChoice K J} :
    k ∈ options E s t ↔ (s,t,k) ∈ E := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(s,t,k),h,rfl⟩,h⟩

def graphMatrix (E : Finset (Arc K J)) (V : Fin K → ℝ) (d t : ℝ) (ξ : ℕ → ℂ) :=
  Slots.matrix (options E) (PhysicalWalk.edgeValue V d t ξ)

theorem arc_sum_reindex (E : Finset (Arc K J)) (w : Arc K J → ℂ) :
    ∑ e ∈ E, w e =
      ∑ u ∈ vertices E, ∑ v ∈ vertices E, ∑ k ∈ options E u v, w (u,v,k) := by
  have hset : E =
      (vertices E ×ˢ vertices E ×ˢ E.image (fun u => u.2.2)).filter (fun y => y ∈ E) := by
    ext y
    constructor
    · intro h
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,?_⟩⟩,h⟩
      · exact mem_union.mpr (Or.inl (mem_image_of_mem _ h))
      · exact mem_union.mpr (Or.inr (mem_image_of_mem _ h))
      · exact mem_image_of_mem _ h
    · exact fun h => (mem_filter.mp h).2
  conv_lhs => rw [hset, sum_filter]
  simp only [sum_product, options, sum_filter]

theorem graph_pair (E : Finset (Arc K J)) (V : Fin K → ℝ) (d t : ℝ) (f g ξ : ℕ → ℂ) :
    D7.wpair (vertices E) (fun _ => statePrefactor V J) (coeffAt f g)
      (D7.applyKernel (vertices E) (graphMatrix E V d t ξ) (coeffAt f g)) =
      ∑ e ∈ E, arcValue V d t f g ξ e := by
  rw [arc_sum_reindex]
  simp only [D7.wpair,D7.applyKernel,graphMatrix,Slots.matrix,arcValue,mul_sum,sum_mul,mul_assoc]

def back (u : PhysicalState K J) (k : PhysicalChoice K J) : PhysicalChoice K J :=
  fun i => ((k i).1,u.2 i (k i).1)

def flipArc (y : Arc K J) : Arc K J := (y.2.1,y.1,back y.1 y.2.2)

theorem flip_arc (e : SlotOp (Fin K) J ℕ) (p q : Pair) :
    flipArc (arc e p q) = arc e.reverse q p := by
  have h : back (srcState e p q) (choice e) = choice e.reverse := by
    funext i
    simp only [back,srcState,choice,SlotOp.src,SlotOp.reverse,Fin.insertNth_apply_same]
  change (dstState e p q,srcState e p q,back (srcState e p q) (choice e)) = _
  rw [h]
  rfl

theorem packets_reverse {s : Fin K → Finset ℕ} {r : ℕ → Fin K → ℕ}
    {S : Finset Pair} {A : Finset ℕ} {a b : ℕ} {p q : Pair} {z : Pad K J} {k : Pick K J}
    (hy : ((a,b),(p,q),z,k) ∈ packets s r J S A) :
    ((b,a),(q,p),z,k) ∈ packets s r J S A := by
  simp only [packets,mem_filter,mem_product,packetOK] at hy ⊢
  obtain ⟨⟨⟨ha,hb⟩,⟨hp,hq⟩,hz,hk⟩,hab,hg,ht⟩ := hy
  have hf : forbid r b a = forbid r a b := by
    funext i
    exact Finset.pair_comm _ _
  refine ⟨⟨⟨hb,ha⟩,⟨hq,hp⟩,hz,hk⟩,hab.symm,?_,?_⟩
  · rwa [hf]
  · simp only [detGate,crossV,liftPoint] at ht ⊢
    linear_combination -ht

theorem reverse_mem {s : Fin K → Finset ℕ} {r : ℕ → Fin K → ℕ}
    {S : Finset Pair} {A : Finset ℕ} {y : Arc K J} (hy : y ∈ actualArcs s r J S A) :
    flipArc y ∈ actualArcs s r J S A ∧ flipArc (flipArc y) = y := by
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,k⟩,h,rfl⟩ := mem_image.mp hy
  simp only [encodeArc,flip_arc,SlotOp.reverse_reverse]
  exact ⟨mem_image.mpr ⟨_,packets_reverse h,rfl⟩,trivial⟩

set_option maxHeartbeats 700000 in
theorem reverse_scalar (V : Fin K → ℝ) (d t : ℝ) (ξ : ℕ → ℂ)
    {s : Fin K → Finset ℕ} {r : ℕ → Fin K → ℕ} {S : Finset Pair} {A : Finset ℕ}
    {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (hy : (u,v,k) ∈ actualArcs s r J S A) :
    PhysicalWalk.edgeValue V d t ξ v u (back u k) =
      star (PhysicalWalk.edgeValue V d t ξ u v k) := by
  let eval := fun y : Arc K J => PhysicalWalk.edgeValue V d t ξ y.1 y.2.1 y.2.2
  suffices h : ∀ y ∈ actualArcs s r J S A, eval (flipArc y) = star (eval y) from h (u,v,k) hy
  intro y h
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,k'⟩,_,rfl⟩ := mem_image.mp h
  let e := slot r a b z k'
  change eval (flipArc (arc e p q)) = star (eval (arc e p q))
  rw [flip_arc]
  have he (op : SlotOp (Fin K) J ℕ) (m n : Pair) :
      eval (arc op m n) = op.edgeWeight (PhysicalPath.realPoint (srcState op m n).1)
        (PhysicalPath.realPoint (dstState op m n).1) t
        (fun a => ((slotPrefactor V (d/a) J : ℝ) : ℂ)) ξ (phaseExp (2*Real.pi)) := by
    change (decodeSlot (arc op m n)).edgeWeight (PhysicalPath.realPoint (srcState op m n).1) (PhysicalPath.realPoint (dstState op m n).1) t (fun a => ((slotPrefactor V (d/a) J : ℝ) : ℂ)) ξ (phaseExp (2*Real.pi)) = _
    rw [decodeSlot_arc]
  rw [he,he]
  exact SlotOp.complexEdgeWeight_reverse e _ _ t _ (fun a => slotPrefactor V (d/a) J) ξ

theorem matrix_selfadjoint (V : Fin K → ℝ) (d t : ℝ) (ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (S : Finset Pair) (A : Finset ℕ)
    (u v : PhysicalState K J) :
    graphMatrix (actualArcs s r J S A) V d t ξ u v =
      star (graphMatrix (actualArcs s r J S A) V d t ξ v u) := by
  unfold graphMatrix Slots.matrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back u k) (fun k _ => back v k) ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => mem_options.mpr (reverse_mem (mem_options.mp hk)).1
  · exact fun k hk => mem_options.mpr (reverse_mem (mem_options.mp hk)).1
  · exact fun k hk => congrArg (fun y => y.2.2) (reverse_mem (mem_options.mp hk)).2
  · exact fun k hk => congrArg (fun y => y.2.2) (reverse_mem (mem_options.mp hk)).2
  · intro k hk
    rw [reverse_scalar V d t ξ (mem_options.mp hk),star_star]

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

def activeRect (κ : ℝ) (x M N : ℕ) :=
  (rectSupport x M N).filter (fun p => Rough (roughCut κ x) p.1 ∧ Rough (roughCut κ x) p.2)

theorem fibre_active (κ : ℝ) (x M N : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (A : Finset ℕ) (h : ℕ) :
    fibre (rectSupport x M N) A (fun p => p.1*p.2) (rectCoefficient κ x t a b ξ) h =
    fibre (activeRect κ x M N) A (fun p => p.1*p.2) (rectCoefficient κ x t a b ξ) h := by
  unfold fibre activeRect
  symm
  apply sum_subset (filter_subset _ _)
  intro p hp hnp
  have hn : ¬ (Rough (roughCut κ x) p.1 ∧ Rough (roughCut κ x) p.2) :=
    fun h' => hnp (mem_filter.mpr ⟨hp,h'⟩)
  apply sum_eq_zero
  intro d _
  rcases not_and_or.mp hn with h'|h'
  · simp [rectCoefficient,rectLeft,rough,h']
  · simp [rectCoefficient,rectRight,rough,h']

theorem indexed_reps (B : ℕ → Finset ℕ) (T A : Finset ℕ) (e : Fin K ≃ ↥T)
    (hA : A ⊆ markingProducts B T) :
    ∃ r : ℕ → Fin K → ℕ, ∀ u ∈ A, (∀ i, r u i ∈ B (e i)) ∧ ∏ i, r u i = u := by
  obtain ⟨r,hr⟩ := reps_exist B T A hA
  refine ⟨fun u i => r u (e i),fun u hu => ⟨fun i => (hr u hu).1 (e i),?_⟩⟩
  exact (Equiv.prod_comp e (r u)).trans (hr u hu).2

def boxPair (κ : ℝ) (x M N : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ)
    (V : Fin K → ℝ) (J : ℕ) (A : Finset ℕ) :=
  let E := actualArcs s r J (activeRect κ x M N) A
  let u := coeffAt (rectLeft κ x a) (rectRight κ x b) (K := K) (J := J)
  D7.wpair (vertices E) (fun _ => statePrefactor V J) u
    (D7.applyKernel (vertices E) (graphMatrix E V 1 t ξ) u)

theorem boxPair_eq (κ : ℝ) (x M N : ℕ) (t : ℝ) (a b ξ : ℕ → ℂ)
    (s : Fin K → Finset ℕ) (r : ℕ → Fin K → ℕ) (μ : Fin K → ℕ → ℝ)
    (V : Fin K → ℝ) (J : ℕ) (A : Finset ℕ)
    (hs : ∀ i u, u ∈ s i → 0 < u)
    (hc : ∀ i p, p ∈ s i → (p:ℝ) * μ i p = (V i)⁻¹)
    (hr : ∀ u ∈ A, 0 < u ∧ ∏ i, r u i = u) :
    boxPair κ x M N t a b ξ s r V J A =
      (((∏ i, (V i)⁻¹)^2 : ℝ) : ℂ) *
        paddedSquare s (forbid r) μ J (activeRect κ x M N) A (rectCoefficient κ x t a b ξ) := by
  unfold boxPair
  dsimp only
  rw [graph_pair, physical_sum κ x t a b ξ s r μ V J _ A hs hc hr]

theorem re_pair_error {u v w : ℂ} {e d : ℝ} (hd : 0 ≤ d)
    (hp : w = (d:ℂ)*v) (he : d * ‖u-v‖ ≤ e) : d * u.re ≤ ‖w‖ + e := by
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg hd]
  have h := mul_le_mul_of_nonneg_left (Complex.re_le_norm u) hd
  have h' := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add u v) hd
  linarith

set_option maxHeartbeats 800000 in
theorem rectangle_physical_bound (κ : ℝ) {x Y M N : ℕ}
    (I T A : Finset ℕ) (η t : ℝ) (a b ξ : ℕ → ℂ) (J : ℕ)
    (e : Fin K ≃ ↥T) (μ : Fin K → ℕ → ℝ) (V : Fin K → ℝ)
    (hx : 1 ≤ x) (ha : ∀ m, ‖a m‖ = 1) (hb : ∀ n, ‖b n‖ = 1) (hξ : ∀ d, ‖ξ d‖ ≤ 1)
    (hband : PrimeBands (localBands κ x)) (hsub : A ⊆ markingProducts (localBands κ x) T)
    (hw : ∀ i d, 0 ≤ μ i d) (hn : ∀ i, ∑ d ∈ localBands κ x (e i), μ i d = 1)
    (hc : ∀ i, ∀ d ∈ localBands κ x (e i), (d : ℝ) * μ i d = (V i)⁻¹)
    {W : ℝ} (hW : 0 ≤ W) (hmax : ∀ i, ∀ d ∈ localBands κ x (e i), μ i d ≤ W)
    {B U H D X : ℕ} (hB : 0 < B) (hA : ∀ d ∈ A, B ≤ d ∧ d ≤ U)
    (hU : U*H+1 ≤ X) (hXD : X^3 ≤ D^4) (hDH : D ≤ H) (hH : M*N ≤ B*H+1) :
    ∃ r : ℕ → Fin K → ℕ, (∀ u ∈ A, (∀ i, r u i ∈ localBands κ x (e i)) ∧ ∏ i, r u i = u) ∧
    (∏ i, (V i)⁻¹)^2 * ‖rectanglePiece κ x Y M N I T A η t a b ξ‖^2 ≤
      (H:ℝ)*(1+|CI Y η|)^2 *
      (‖boxPair κ x M N t a b ξ (fun i => localBands κ x (e i)) r V J A‖ +
      (U:ℝ)^2 * ((K:ℝ)*W + padAllowance (Fin K) J W) *
        costFactor H D (Real.log (N+1 : ℝ))) := by
  let s := fun i => localBands κ x (e i)
  let z := rectCoefficient κ x t a b ξ
  let S := activeRect κ x M N
  obtain ⟨r,hr⟩ := indexed_reps (localBands κ x) T A e hsub
  refine ⟨r,hr,?_⟩
  have hp : ∀ i p, p ∈ s i → p.Prime := fun i p h => hband.prime (e i) p h
  have hd : ∀ i j p, p ∈ s i → p ∈ s j → i = j :=
    fun i j p h k => e.injective (Subtype.ext (hband.index_eq h k))
  have hm : ∀ p ∈ S, 2 ≤ p.1*p.2 ∧ p.1*p.2 ≤ B*H+1 :=
    fun p h => rectSupport_bounded (M := M) (N := N) hx hH p (mem_filter.mp h).1
  have herror := normalized_pad_error s r μ (fun i => (V i)⁻¹) J S A z hp hd hw hn hc
    hW hmax hr hB hA hU hXD hDH hm (Real.log_nonneg (show 1 ≤ (N:ℝ)+1 by simp))
    (fun p h d _ => coefficient_le κ t a b ξ ha hb hξ p (mem_filter.mp h).1 d)
  rw [Fintype.card_fin] at herror
  have heq := boxPair_eq κ x M N t a b ξ s r μ V J A
    (fun i p h => (hp i p h).pos) hc (fun u h => ⟨hB.trans_le (hA u h).1,(hr u h).2⟩)
  have he := re_pair_error (sq_nonneg _) heq herror
  have hcs := rectanglePiece_cauchy (Y := Y) κ I T A η t a b ξ hx hB (fun u h => (hA u h).1) hH
  simp_rw [fibre_active] at hcs
  rw [fibre_sq_lift S A z (by decide : 0 < 1) hB (fun u h => (hA u h).1) hm] at hcs
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ}

structure MarkBox (K : ℕ) where
  κ : ℝ
  x : ℕ
  M : ℕ
  N : ℕ
  B : ℕ
  s : Fin K → Finset ℕ
  r : ℕ → Fin K → ℕ
  A : Finset ℕ
  hx : 1 ≤ x
  hM : 2 ≤ M
  hN : 2 ≤ N
  hB : 1 < B
  hcut : 2*B ≤ roughCut κ x
  hp : ∀ i u, u ∈ s i → u.Prime
  hsmall : ∀ i u, u ∈ s i → u ≤ roughCut κ x
  hA : ∀ a ∈ A, B ≤ a ∧ a < 2*B
  hr : ∀ a ∈ A, (∀ i, r a i ∈ s i) ∧ ∏ i, r a i = a

namespace MarkBox
variable (m : MarkBox K)

def Z := roughCut m.κ m.x
def S := activeRect m.κ m.x m.M m.N
def E (J : ℕ) := actualArcs m.s m.r J m.S m.A
def U (d : ℕ) := d*m.B*m.M/2
def H (d : ℕ) := 2*d*m.B
def slice (J d : ℕ) := (m.E J).filter
  (fun y => d ≤ (decodeSlot y).sharedProd ∧ (decodeSlot y).sharedProd < 2*d)

theorem hU {d : ℕ} (hd : 0 < d) : 0 < m.U d := by
  have hB : 1 ≤ m.B := m.hB.le
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hd hB) m.hM
  unfold U
  omega

theorem hH {d : ℕ} (hd : 0 < d) : 0 < m.H d := by
  have := m.hB
  unfold H
  positivity

theorem positive (i : Fin K) (u : ℕ) (hu : u ∈ m.s i) : 0 < u := (m.hp i u hu).pos

theorem active_mem {p : Pair} (hp : p ∈ m.S) :
    m.M/2 < p.1 ∧ p.1 ≤ m.M ∧ m.N/2 < p.2 ∧ p.2 ≤ m.N ∧
    Rough m.Z p.1 ∧ Rough m.Z p.2 ∧ 2 ≤ p.1*p.2 := by
  obtain ⟨hh,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp hh).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp hn
  exact ⟨hl,hu,hl',hu',ha,hb,(show 2 ≤ 2*2 by decide).trans
    (Nat.mul_le_mul (by have := m.hM; omega) (by have := m.hN; omega))⟩

theorem pad_coprime {z : Pad K J} (hz : z ∈ allPads m.s J)
    {u : ℕ} (hu : Rough m.Z u) : (padD z).Coprime u := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  have hj := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hz i) j
  have hpr := m.hp i _ hj
  exact hpr.coprime_iff_not_dvd.mpr (fun h => not_lt_of_ge (m.hsmall i _ hj) (hu _ hpr h))

theorem long_test {z : Pad K J} (hz : z ∈ allPads m.s J) {u a b : ℕ}
    (hu : Rough m.Z u) (ha : a ∈ m.A) (hb : b ∈ m.A)
    (l : ℕ) (hl : l.Prime) (hv : l ∣ u) :
    a < l ∧ b < l ∧ ¬ l ∣ padD z*b := by
  have hlt := m.hcut.trans_lt (hu _ hl hv)
  have hbl := (m.hA _ hb).2.trans hlt
  refine ⟨(m.hA _ ha).2.trans hlt,hbl,?_⟩
  intro h
  rcases hl.dvd_mul.mp h with hd|hd
  · have he := Nat.dvd_gcd hd hv
    rw [(m.pad_coprime hz hu).gcd_eq_one] at he
    exact hl.ne_one (Nat.eq_one_of_dvd_one he)
  · exact (not_lt_of_ge (Nat.le_of_dvd ((Nat.zero_lt_of_lt m.hB).trans_le (m.hA _ hb).1) hd)) hbl

theorem lifted_primitive {z : Pad K J} (hz : z ∈ allPads m.s J) {p q : Pair} {a b : ℕ}
    (hp : p ∈ m.S) (hq : q ∈ m.S) (ha : a ∈ m.A) (hb : b ∈ m.A) (hab : a.Coprime b)
    (hg : detGate (padD z) a b p q) :
    (padD z*b*p.1).Coprime q.2 ∧ (padD z*a*q.1).Coprime p.2 := by
  have ha₁ := m.hB.trans_le (m.hA a ha).1
  have hne : a ≠ b := by
    intro he
    subst b
    have h := hab.gcd_eq_one
    rw [Nat.gcd_self] at h
    omega
  obtain ⟨_,_,_,_,_,hpn,hp₂⟩ := m.active_mem hp
  obtain ⟨_,_,_,_,_,hqs,hq₂⟩ := m.active_mem hq
  have hH : p.1*p.2 ≤ a*(p.1*p.2)+1 :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < a)).trans (Nat.le_succ _)
  refine gate_primitive (pad_pos m.positive hz) (by omega) hab hne hp₂ hq₂ hH hg
    (m.long_test hz hqs ha hb) ?_
  intro l hl hv
  obtain ⟨h1,h2,h3⟩ := m.long_test hz hpn hb ha l hl hv
  exact ⟨h2,h1,h3⟩

theorem horizontal {D b d v : ℕ} (hD : d ≤ D ∧ D < 2*d) (hb : b ∈ m.A)
    (hv : m.M/2 < v) (hv' : v ≤ m.M) :
    m.U d ≤ D*b*v ∧ D*b*v ≤ 16*m.U d := by
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul hD.1 (m.hA _ hb).1)
    (show m.M ≤ 2*v by omega)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul hD.2.le (m.hA _ hb).2.le) hv'
  have h₃ : 2 ≤ d*m.B*m.M :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1 ≤ d) m.hB.le) m.hM
  rw [show D*b*(2*v) = 2*(D*b*v) by ring] at h₁
  rw [show 2*d*(2*m.B)*m.M = 4*(d*m.B*m.M) by ring] at h₂
  unfold U
  omega

theorem reverse_slice {d : ℕ} {y : Arc K J} (hy : y ∈ m.slice J d) :
    flipArc y ∈ m.slice J d ∧ flipArc (flipArc y) = y := by
  obtain ⟨hh,hd⟩ := mem_filter.mp hy
  obtain ⟨hr,hin⟩ := reverse_mem hh
  refine ⟨mem_filter.mpr ⟨hr,?_⟩,hin⟩
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,k⟩,_,rfl⟩ := mem_image.mp hh
  simp only [encodeArc,flip_arc,decodeSlot_arc,SlotOp.sharedProd_reverse] at hd ⊢
  exact hd

theorem source_mem {d : ℕ} {u : PhysicalState K J} (hu : u ∈ vertices (m.slice J d)) :
    ∃ v k, (u,v,k) ∈ m.slice J d := by
  rcases mem_union.mp hu with h|h
  · obtain ⟨⟨s,t,k⟩,he,rfl⟩ := mem_image.mp h
    exact ⟨t,k,he⟩
  · obtain ⟨⟨s,t,k⟩,he,rfl⟩ := mem_image.mp h
    exact ⟨s,back s k,(m.reverse_slice he).1⟩

end MarkBox
end
end SmoothPred.TransitionMarkFibre

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def labelProdAt (u : PhysicalState K J) := ∏ i, ∏ j, u.2 i j

structure VertexFacts (m : MarkBox K) (d : ℕ) (u : PhysicalState K J) : Prop where
  state : PhysicalWalk.StateBounds (m.U d) m.Z u
  nonneg : 0 ≤ u.1.1 ∧ 0 ≤ u.1.2
  horiz : m.U d ≤ u.1.1.natAbs ∧ u.1.1.natAbs ≤ 16*m.U d
  vert : m.N/2 < u.1.2.natAbs ∧ u.1.2.natAbs ≤ m.N
  label : ∀ i j, u.2 i j ∈ m.s i
  factor : ∃ n, m.M/2 < n ∧ n ≤ m.M ∧ Rough m.Z n ∧ u.1.1.natAbs = labelProdAt u*n

theorem vertexFacts {d : ℕ} {u : PhysicalState K J} (hu : u ∈ vertices (m.slice J d)) :
    VertexFacts m d u := by
  obtain ⟨v,k,h⟩ := m.source_mem hu
  obtain ⟨hh,hd⟩ := mem_filter.mp h
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,i⟩,hy,he⟩ := mem_image.mp hh
  have heq := congrArg Prod.fst he
  change srcState (slot m.r a b z i) p q = u at heq
  rw [← heq]
  rw [← he] at hd
  simp only [encodeArc,decodeSlot_arc] at hd
  change d ≤ padD z ∧ padD z < 2*d at hd
  simp only [packets,mem_filter,mem_product,packetOK] at hy
  obtain ⟨⟨⟨ha,hb⟩,⟨hp,hq⟩,hz,_⟩,hab,hg,ht⟩ := hy
  have hu' := m.lifted_primitive hz hp hq ha hb hab ht
  obtain ⟨hpl,hpu,_,_,hpr,_,_⟩ := m.active_mem hp
  obtain ⟨_,_,hql,hqu,_,_,_⟩ := m.active_mem hq
  have hh' := m.horizontal hd hb hpl hpu
  obtain ⟨hra,hpa⟩ := m.hr _ ha
  obtain ⟨hrb,hpb⟩ := m.hr _ hb
  have hvo := slot_valid m.s m.r i hra hrb hpa hpb m.hp hab hz hg
  let e := slot m.r a b z i
  have hl : ∀ j l, e.src j l ∈ m.s j :=
    fun j l => ((e.valid_iff_src _).mp hvo j).2.1 l
  have he₁ : e.srcProd = padD z*b := (slot_products m.r z i hpa hpb).1
  have hpos : (srcState e p q).1.1 = ((padD z*b*p.1 : ℕ):ℤ) := by
    simp only [srcState,he₁,Nat.cast_mul]
  change VertexFacts m d (srcState e p q)
  constructor
  · constructor
    · rw [hpos]
      exact_mod_cast hh'
    · rw [hpos]
      exact hu'.1.isCoprime
    · exact fun j l => ⟨m.positive j _ (hl j l),m.hsmall j _ (hl j l)⟩
  · rw [hpos]
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  · rw [hpos,Int.natAbs_natCast]
    exact hh'
  · exact ⟨hql,hqu⟩
  · exact hl
  · refine ⟨p.1,hpl,hpu,hpr,?_⟩
    rw [hpos,Int.natAbs_natCast,← he₁]
    rfl

theorem edgeAllowed {d : ℕ} {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (h : k ∈ options (m.slice J d) u v) :
    k ∈ PhysicalWalk.admissibleChoices m.Z (fun i => ↑(m.s i))
      (fun a => a ∈ m.A) (fun D => d ≤ D ∧ D < 2*d) u v := by
  obtain ⟨hh,hd⟩ := mem_filter.mp (mem_options.mp h)
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,i⟩,hy,he⟩ := mem_image.mp hh
  have hu := congrArg Prod.fst he
  have hv := congrArg (fun y : Arc K J => y.2.1) he
  have hk := congrArg (fun y : Arc K J => y.2.2) he
  change srcState (slot m.r a b z i) p q = u at hu
  change dstState (slot m.r a b z i) p q = v at hv
  change choice (slot m.r a b z i) = k at hk
  rw [← hu,← hv,← hk]
  rw [← he] at hd
  simp only [encodeArc,decodeSlot_arc] at hd
  simp only [packets,mem_filter,mem_product,packetOK] at hy
  obtain ⟨⟨⟨ha,hb⟩,⟨_,_⟩,hz,_⟩,hab,hg,ht⟩ := hy
  obtain ⟨hra,hpa⟩ := m.hr _ ha
  obtain ⟨hrb,hpb⟩ := m.hr _ hb
  exact arc_admissible m.s m.r i p q hpa hpb
    (slot_valid m.s m.r i hra hrb hpa hpb m.hp hab hz hg)
    (fun j => ⟨m.positive j _ (hra j),m.hsmall j _ (hra j)⟩) ha hb hd ht

theorem stepBounds {d : ℕ} {u v : PhysicalState K J} {k : PhysicalChoice K J}
    (h : k ∈ options (m.slice J d) u v) :
    PhysicalWalk.StepBounds (m.H d) m.Z u v k := by
  obtain ⟨hl,hc⟩ := PhysicalWalk.mem_admissibleChoices.mp (m.edgeAllowed h)
  let e := decodeSlot (u,v,k)
  have ho : e.oldProd ∈ m.A := hc.2.2.1
  have hn : e.newProd ∈ m.A := hc.2.2.2.1
  have hd : e.sharedProd < 2*d := hc.2.2.2.2.1.2
  have he : crossV u.1 v.1 = (e.srcProd:ℤ) - (e.dstProd:ℤ) := hc.2.2.2.2.2
  refine ⟨?_,hl⟩
  rw [he,SlotOp.srcProd_eq,SlotOp.dstProd_eq]
  obtain ⟨h₁,h₂⟩ := m.hA _ ho
  obtain ⟨h₃,h₄⟩ := m.hA _ hn
  have he' : |((e.oldProd*e.sharedProd : ℕ):ℤ) - ((e.newProd*e.sharedProd : ℕ):ℤ)| ≤
      (m.H d:ℤ) := by
    have hh : |(e.oldProd:ℤ)-(e.newProd:ℤ)| ≤ m.B := abs_le.mpr (by omega)
    rw [Nat.cast_mul,Nat.cast_mul,← sub_mul,abs_mul,Int.abs_natCast]
    unfold H
    rw [mul_comm (2*d),Nat.cast_mul]
    exact mul_le_mul hh (by exact_mod_cast hd.le) (by positivity) (by positivity)
  exact_mod_cast he'

theorem update (J d : ℕ) : PhysicalWalk.RespectsLists (options (m.slice J d)) := by
  intro u v k hk
  exact PhysicalWalk.admissibleChoices_respectsLists m.Z (fun i => ↑(m.s i))
    (fun a => a ∈ m.A) (fun D => d ≤ D ∧ D < 2*d) u v k (m.edgeAllowed hk)

theorem slice_rooted (J : ℕ) {d : ℕ} (hd : 0 < d) (V : Fin K → ℝ)
    (t : ℝ) (ξ : ℕ → ℂ) (n : ℕ) :
    let E' := m.slice J d
    let states := vertices E'
    ∃ T : Finset (PhysicalPath.Index n (coordRadius n (m.H d)) K (J+1) m.Z),
      (∀ y ∈ T, canonical (PhysicalPath.startOf y.2.1 y.2.2)
        (PhysicalPath.complementOf y.2.1 y.2.2) ∧ vertex y.1 n = (1,0)) ∧
      (∑ p ∈ states.image Prod.fst,
        D7.wpair states (fun _ => statePrefactor V J) (D7.positionIndicator Prod.fst p)
          ((D7.applyKernel states (graphMatrix E' V d t ξ))^[n]
            (D7.positionIndicator Prod.fst p))) =
        ∑ c ∈ PhysicalPath.codes T, (PhysicalPath.rootBox T c).physical c V d t ξ := by
  exact PhysicalWalk.sum_rooted_matrix (states := vertices (m.slice J d))
    (choices := options (m.slice J d)) (U := (m.U d:ℝ)) (H := (m.H d:ℝ)) (P := m.Z)
    (by exact_mod_cast m.hU hd) (by positivity)
    (fun _ h => (m.vertexFacts h).state) (fun _ _ _ h => m.stepBounds h)
    (m.update J d) V d t ξ n

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def sharedIndex (u : Arc K J) := Nat.log 2 (decodeSlot u).sharedProd
def occupied (J : ℕ) := (m.E J).image sharedIndex
def states (J d : ℕ) := vertices (m.slice J d)
def mat (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ) :=
  graphMatrix (m.slice J d) V d t ξ
def slicePair (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :=
  let u := coeffAt (rectLeft m.κ m.x a) (rectRight m.κ m.x b) (K := K) (J := J)
  D7.wpair (m.states J d) (fun _ => statePrefactor V J) u
    (D7.applyKernel (m.states J d) (m.mat J d V t ξ) u)

theorem shared_pos {u : Arc K J} (hu : u ∈ m.E J) : 0 < (decodeSlot u).sharedProd := by
  obtain ⟨⟨⟨a,b⟩,⟨p,q⟩,z,k⟩,hy,rfl⟩ := mem_image.mp hu
  simp only [packets,mem_filter,mem_product] at hy
  simp only [encodeArc,decodeSlot_arc]
  exact pad_pos m.positive hy.1.2.2.1

theorem slice_index (J j : ℕ) :
    m.slice J (2^j) = (m.E J).filter (fun u => sharedIndex u = j) := by
  ext u
  rw [slice,mem_filter,mem_filter]
  unfold sharedIndex
  refine and_congr_right fun hu => ?_
  have hpos := m.shared_pos hu
  constructor
  · rintro ⟨hl,hr⟩
    exact Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ,mul_comm];exact hr)
  · intro he
    rw [← he]
    exact ⟨Nat.pow_log_le_self 2 hpos.ne',by
      simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2)
        (decodeSlot u).sharedProd⟩

theorem mat_star (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (ξ : ℕ → ℂ)
    (u v : PhysicalState K J) :
    m.mat J d V t ξ u v = star (m.mat J d V t ξ v u) := by
  unfold mat graphMatrix Slots.matrix
  rw [star_sum]
  refine sum_bij' (fun k _ => back u k) (fun k _ => back v k) ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => mem_options.mpr (m.reverse_slice (mem_options.mp hk)).1
  · exact fun k hk => mem_options.mpr (m.reverse_slice (mem_options.mp hk)).1
  · exact fun k hk => congrArg (fun y => y.2.2) (m.reverse_slice (mem_options.mp hk)).2
  · exact fun k hk => congrArg (fun y => y.2.2) (m.reverse_slice (mem_options.mp hk)).2
  · intro k hk
    have h : (u,v,k) ∈ m.E J := (mem_filter.mp (mem_options.mp hk)).1
    rw [reverse_scalar V d t ξ h, star_star]

theorem arc_scale (d : ℕ) (hd : 0 < d) (V : Fin K → ℝ) (t : ℝ) (f g ξ : ℕ → ℂ)
    (u : Arc K J) : arcValue V 1 t f g ξ u = (d:ℂ)⁻¹ * arcValue V d t f g ξ u := by
  have h : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  apply mul_left_cancel₀ h
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  simp only [arcValue, PhysicalWalk.edgeValue, SlotOp.edgeWeight, slotPrefactor,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    div_eq_mul_inv]
  ring

theorem boxPair_decomp (J : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :
    boxPair m.κ m.x m.M m.N t a b ξ m.s m.r V J m.A =
      ∑ j ∈ m.occupied J, ((2^j : ℕ):ℂ)⁻¹ * m.slicePair J (2^j) V t a b ξ := by
  unfold boxPair
  dsimp only
  rw [graph_pair]
  change (∑ u ∈ m.E J, arcValue V 1 t (rectLeft m.κ m.x a) (rectRight m.κ m.x b) ξ u) = _
  have hmap : ∀ u ∈ m.E J, sharedIndex u ∈ m.occupied J := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j _
  rw [← m.slice_index J j]
  unfold slicePair
  dsimp only
  unfold states mat
  rw [graph_pair,mul_sum]
  exact sum_congr rfl fun u _ => arc_scale _ (by positivity) _ _ _ _ _ u

end
end SmoothPred.TransitionMarkFibre.MarkBox

end


section
section
open Finset
open scoped BigOperators InnerProductSpace

namespace SmoothPred.D7



noncomputable def energy {S : Type*} (states : Finset S) (w : S → ℝ)
    (v : S → ℂ) : ℝ := ∑ s ∈ states, w s * ‖v s‖ ^ 2

theorem energy_nonneg {S : Type*} (states : Finset S) (w : S → ℝ) (v : S → ℂ)
    (hw : ∀ s ∈ states, 0 ≤ w s) : 0 ≤ energy states w v :=
  sum_nonneg fun s hs => mul_nonneg (hw s hs) (sq_nonneg _)

private theorem norm_sum_coeff_sq_le {P : Type*} (positions : Finset P)
    (c v : P → ℂ) :
    ‖∑ p ∈ positions, c p * v p‖ ^ 2 ≤
      (∑ p ∈ positions, ‖c p‖ ^ 2) * (∑ p ∈ positions, ‖v p‖ ^ 2) := by
  have h := norm_sum_le positions (fun p => c p * v p)
  simp only [Complex.norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq positions (fun p => ‖c p‖) (fun p => ‖v p‖))



theorem gram_energy_le {S P : Type*} (states : Finset S) (positions : Finset P)
    (w : S → ℝ) (c : P → ℂ) (v : P → S → ℂ)
    (hw : ∀ s ∈ states, 0 ≤ w s) :
    energy states w (fun s => ∑ p ∈ positions, c p * v p s) ≤
      (∑ p ∈ positions, ‖c p‖ ^ 2) * (∑ p ∈ positions, energy states w (v p)) := by
  let k := ∑ p ∈ positions, ‖c p‖ ^ 2
  calc
    _ ≤ ∑ s ∈ states, w s * (k * ∑ p ∈ positions, ‖v p s‖ ^ 2) :=
      sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
        (norm_sum_coeff_sq_le positions c (fun p => v p s)) (hw s hs)
    _ = k * ∑ s ∈ states, ∑ p ∈ positions, w s * ‖v p s‖ ^ 2 := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro s hs
      apply sum_congr rfl
      intro p hp
      ring
    _ = _ := by rw [sum_comm]; rfl



theorem gram_energy_le_position_budget {S P : Type*} (states : Finset S) (positions : Finset P)
    (w : S → ℝ) (c : P → ℂ) (v : P → S → ℂ) (C K : ℝ)
    (hw : ∀ s ∈ states, 0 ≤ w s) (_hC : 0 ≤ C)
    (hc : ∀ p ∈ positions, ‖c p‖ ≤ C) (hK : (positions.card : ℝ) ≤ K) :
    energy states w (fun s => ∑ p ∈ positions, c p * v p s) ≤
      K * C ^ 2 * (∑ p ∈ positions, energy states w (v p)) := by
  refine (gram_energy_le states positions w c v hw).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun p _ => energy_nonneg _ _ _ hw)
  calc
    _ ≤ ∑ _p ∈ positions, C ^ 2 := sum_le_sum fun p hp =>
      pow_le_pow_left₀ (norm_nonneg _) (hc p hp) 2
    _ = (positions.card : ℝ) * C ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ K * C ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)



theorem energy_overlap {S J : Type*} (states : Finset S) (segments : Finset J)
    (w : S → ℝ) (v : S → ℂ) (near : J → S → Prop) [DecidableRel near]
    (B : ℕ) (hw : ∀ s ∈ states, 0 ≤ w s)
    (hB : ∀ s ∈ states, (segments.filter fun j => near j s).card ≤ B) :
    (∑ j ∈ segments, energy (states.filter (near j)) w v) ≤ B * energy states w v := by
  simp only [energy, sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ s ∈ states, ∑ j ∈ segments with near j s, w s * ‖v s‖ ^ 2 := by simp only [sum_filter]
    _ ≤ ∑ s ∈ states, (B : ℝ) * (w s * ‖v s‖ ^ 2) := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB s hs)
        (mul_nonneg (hw s hs) (sq_nonneg _))
    _ = _ := by rw [mul_sum]




theorem logConvex_first_moment_pow (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hlog : ∀ n, (b (n+1)) ^ 2 ≤ b n * b (n+2))
    (n : ℕ) : (b 1) ^ (n+1) ≤ (b 0) ^ n * b (n+1) := by
  by_cases hz : b 1 = 0
  · rw [hz, zero_pow (Nat.succ_ne_zero n)]
    exact mul_nonneg (pow_nonneg (hb 0) _) (hb _)
  have hpos (k : ℕ) : 0 < b (k+1) := by
    induction k with
    | zero => exact lt_of_le_of_ne (hb 1) (fun h => hz h.symm)
    | succ k ih =>
      by_contra! h
      have hh : b (k+2) = 0 := le_antisymm h (hb _)
      have hk := hlog k
      rw [hh, mul_zero] at hk
      exact (not_lt_of_ge hk) (pow_pos ih _)
  have hprod (k : ℕ) : b 1 * b (k+1) ≤ b 0 * b (k+2) := by
    induction k with
    | zero => simpa [pow_two] using hlog 0
    | succ k ih =>
      refine (mul_le_mul_iff_of_pos_right (hpos k)).mp ?_
      calc
        _ = (b 1 * b (k+1)) * b (k+2) := by ring
        _ ≤ (b 0 * b (k+2)) * b (k+2) :=
          mul_le_mul_of_nonneg_right ih (hb _)
        _ = b 0 * b (k+2)^2 := by ring
        _ ≤ b 0 * (b (k+1)*b (k+3)) :=
          mul_le_mul_of_nonneg_left (hlog (k+1)) (hb _)
        _ = _ := by ring
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (b 1) ^ (n+1) * b 1 := by rw [pow_succ]
      _ ≤ ((b 0)^n * b (n+1)) * b 1 := mul_le_mul_of_nonneg_right ih (hb 1)
      _ = (b 0)^n * (b 1 * b (n+1)) := by ring
      _ ≤ (b 0)^n * (b 0 * b (n+2)) :=
        mul_le_mul_of_nonneg_left (hprod n) (pow_nonneg (hb 0) _)
      _ = _ := by rw [pow_succ (b 0) n]; ring

theorem logConvex_first_moment (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hlog : ∀ n, (b (n+1)) ^ 2 ≤ b n * b (n+2))
    (R : ℕ) (hR : 0 < R) :
    b 1 ≤ b 0 ^ (1 - (1:ℝ) / R) * b R ^ ((1:ℝ) / R) := by
  cases R with
  | zero => contradiction
  | succ n =>
    let z : ℝ := (1:ℝ) / (n+1:ℝ)
    have hden : (n + 1 : ℝ) ≠ 0 := by positivity
    have ha : (↑(n+1) : ℝ) * z = 1 := by simp [z, Nat.cast_add]; field_simp
    have hexp : (n:ℝ) * z = 1 - z := by dsimp [z]; field_simp; ring
    have h := Real.rpow_le_rpow (pow_nonneg (hb 1) _) (logConvex_first_moment_pow b hb hlog n)
      (show 0 ≤ z by positivity)
    rw [Real.mul_rpow (pow_nonneg (hb 0) _) (hb _), ← Real.rpow_natCast (b 1),
      ← Real.rpow_natCast (b 0), ← Real.rpow_mul (hb 1), ← Real.rpow_mul (hb 0),
      ha, hexp, Real.rpow_one] at h
    simpa [z, Nat.cast_succ] using h



theorem symmetric_iterates_first_moment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E → E)
    (hT : ∀ v w, ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ)
    (f : E) (R : ℕ) (hR : 0 < R) :
    ‖T f‖ ^ 2 ≤
      (‖f‖ ^ (2:ℕ)) ^ (1 - (1:ℝ) / R) *
      (‖T^[R] f‖ ^ (2:ℕ)) ^ ((1:ℝ) / R) := by
  let b (k : ℕ) := ‖T^[k] f‖ ^ (2:ℕ)
  have hlog (k : ℕ) : b (k+1) ^ 2 ≤ b k * b (k+2) := by
    have hi : ⟪T^[k+1] f, T^[k+1] f⟫_ℂ = ⟪T^[k] f, T^[k+2] f⟫_ℂ := by
      rw [show T^[k+2] f = T (T^[k+1] f) by exact Function.iterate_succ_apply' ..]
      rw [← hT]
      rw [show T (T^[k] f) = T^[k+1] f by exact (Function.iterate_succ_apply' ..).symm]
    have hn := norm_inner_le_norm (𝕜 := ℂ) (T^[k] f) (T^[k+2] f)
    rw [← hi, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at hn
    simpa [b, mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hn 2
  simpa [b] using logConvex_first_moment b (fun _ => sq_nonneg _) hlog R hR



theorem sum_weighted_geometric_mean_le {J : Type*} (segments : Finset J)
    (a m : J → ℝ) (ha : ∀ j ∈ segments, 0 ≤ a j) (hm : ∀ j ∈ segments, 0 ≤ m j)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    (∑ j ∈ segments, (a j) ^ (1-p) * (m j) ^ p) ≤
      (∑ j ∈ segments, a j) ^ (1-p) * (∑ j ∈ segments, m j) ^ p := by
  have hp1 : 0 < 1-p := sub_pos.mpr hp'
  have hc : ((1-p)⁻¹ : ℝ).HolderConjugate (p⁻¹) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ hp1).mpr (by linarith), by simp⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg segments
    (f := fun j => (a j) ^ (1-p)) (g := fun j => (m j) ^ p) hc
    (fun j hj => Real.rpow_nonneg (ha j hj) _) (fun j hj => Real.rpow_nonneg (hm j hj) _)
  have eA : (∑ j ∈ segments, ((a j) ^ (1-p)) ^ ((1-p)⁻¹)) = ∑ j ∈ segments, a j :=
    sum_congr rfl fun j hj => by rw [← Real.rpow_mul (ha j hj), mul_inv_cancel₀ hp1.ne', Real.rpow_one]
  have eM : (∑ j ∈ segments, ((m j) ^ p) ^ (p⁻¹)) = ∑ j ∈ segments, m j :=
    sum_congr rfl fun j hj => by rw [← Real.rpow_mul (hm j hj), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  simpa only [eA, eM, one_div, inv_inv] using h


private theorem pair_sum_sq {J : Type*} (segments : Finset J) (z : J → ℂ)
    (g m : J → ℝ) (hg : ∀ j ∈ segments, 0 ≤ g j) (hm : ∀ j ∈ segments, 0 ≤ m j)
    (hgm : ∀ j ∈ segments, ‖z j‖ ^ 2 ≤ g j * m j) :
    ‖∑ j ∈ segments, z j‖ ^ 2 ≤ (∑ j ∈ segments, g j) * (∑ j ∈ segments, m j) := by
  have h : ‖∑ j ∈ segments, z j‖ ≤ ∑ j ∈ segments, √(g j) * √(m j) :=
    (norm_sum_le segments z).trans <| sum_le_sum fun j hj => by
      rw [← Real.sqrt_mul (hg j hj)]
      exact Real.le_sqrt_of_sq_le (hgm j hj)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq segments (fun j => √(g j)) (fun j => √(m j))).trans_eq ?_
  rw [show (∑ j ∈ segments, √(g j) ^ 2) = ∑ j ∈ segments, g j by
    exact sum_congr rfl fun j hj => Real.sq_sqrt (hg j hj)]
  rw [show (∑ j ∈ segments, √(m j) ^ 2) = ∑ j ∈ segments, m j by
    exact sum_congr rfl fun j hj => Real.sq_sqrt (hm j hj)]





theorem segment_trace_pairing_sq {E J : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (segments : Finset J) (T : E → E)
    (hT : ∀ v w, ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ)
    (f g : J → E) (trace : J → ℝ) (B E₀ K D : ℝ)
    (R : ℕ) (hR : 2 ≤ R)
    (hB : 0 ≤ B) (hE : 0 ≤ E₀) (hK : 0 ≤ K) (_hD : 0 ≤ D)
    (ht : ∀ j ∈ segments, 0 ≤ trace j)
    (hGram : ∀ j ∈ segments, ‖T^[R] (f j)‖ ^ 2 ≤ K * trace j)
    (hF : (∑ j ∈ segments, ‖f j‖ ^ 2) ≤ E₀)
    (hG : (∑ j ∈ segments, ‖g j‖ ^ 2) ≤ B * E₀)
    (hTrace : (∑ j ∈ segments, trace j) ≤ D) :
    ‖∑ j ∈ segments, ⟪g j, T (f j)⟫_ℂ‖ ^ 2 ≤
      B * E₀ * (E₀ ^ (1 - (1:ℝ)/R) * (K*D) ^ ((1:ℝ)/R)) := by
  let p : ℝ := (1:ℝ) / R
  have hr : 0 < R := by omega
  have hr' : (1:ℝ) < (R:ℝ) := by exact_mod_cast (show 1 < R by omega)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p < 1 := (div_lt_iff₀ (show (0:ℝ) < (R:ℝ) by exact_mod_cast hr)).mpr
    (by simpa only [one_mul] using hr')
  let a (j : J) : ℝ := ‖f j‖ ^ 2
  let m (j : J) : ℝ := K * trace j
  have ha (j : J) (_ : j ∈ segments) : 0 ≤ a j := sq_nonneg _
  have hm (j : J) (hj : j ∈ segments) : 0 ≤ m j := mul_nonneg hK (ht j hj)
  let e (j : J) : ℝ := (a j) ^ (1-p) * (m j) ^ p
  have he (j : J) (hj : j ∈ segments) : 0 ≤ e j :=
    mul_nonneg (Real.rpow_nonneg (ha j hj) _) (Real.rpow_nonneg (hm j hj) _)
  have hpair : ∀ j ∈ segments, ‖⟪g j, T (f j)⟫_ℂ‖ ^ 2 ≤ ‖g j‖ ^ 2 * e j := by
    intro j hj
    calc
      _ ≤ (‖g j‖ * ‖T (f j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖g j‖ ^ 2 * ‖T (f j)‖ ^ 2 := mul_pow ..
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine (symmetric_iterates_first_moment T hT (f j) R hr).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sq_nonneg _) (hGram j hj) hp.le)
          (Real.rpow_nonneg (sq_nonneg _) _)
  have hum : (∑ j ∈ segments, m j) ≤ K * D := by
    dsimp [m]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hTrace hK
  have heSum : (∑ j ∈ segments, e j) ≤ E₀ ^ (1-p) * (K*D) ^ p := by
    refine (sum_weighted_geometric_mean_le segments a m ha hm p hp hp').trans ?_
    exact mul_le_mul
      (Real.rpow_le_rpow (sum_nonneg ha) hF (sub_nonneg.mpr hp'.le))
      (Real.rpow_le_rpow (sum_nonneg hm) hum hp.le)
      (Real.rpow_nonneg (sum_nonneg hm) _) (Real.rpow_nonneg hE _)
  refine (pair_sum_sq segments (fun j => ⟪g j, T (f j)⟫_ℂ)
    (fun j => ‖g j‖ ^ 2) e (fun _ _ => sq_nonneg _) he hpair).trans ?_
  exact mul_le_mul hG heSum (sum_nonneg he) (mul_nonneg hB hE)





theorem segment_trace_pairing_sq_normalized {E J : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (segments : Finset J) (T : E → E)
    (hT : ∀ v w, ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ)
    (f g : J → E) (trace : J → ℝ) (area B F K D : ℝ)
    (R : ℕ) (hR : 2 ≤ R) (ha : 0 < area)
    (hB : 0 ≤ B) (hF₀ : 0 ≤ F) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (ht : ∀ j ∈ segments, 0 ≤ trace j)
    (hGram : ∀ j ∈ segments, ‖T^[R] (f j)‖ ^ 2 ≤ K * trace j)
    (hF : (∑ j ∈ segments, ‖f j‖ ^ 2) ≤ area * F)
    (hG : (∑ j ∈ segments, ‖g j‖ ^ 2) ≤ B * (area * F))
    (hTrace : (∑ j ∈ segments, trace j) ≤ area * D) :
    (‖∑ j ∈ segments, ⟪g j, T (f j)⟫_ℂ‖ / area) ^ 2 ≤
      B * F ^ (2 - (1:ℝ)/R) * (K*D) ^ ((1:ℝ)/R) := by
  let p : ℝ := (1:ℝ) / R
  have h0 := segment_trace_pairing_sq segments T hT f g trace B (area*F) K (area*D)
    R hR hB (mul_nonneg ha.le hF₀) hK (mul_nonneg ha.le hD) ht hGram hF hG hTrace
  change _ ≤ B * (area * F) * ((area * F) ^ (1-p) * (K*(area*D)) ^ p) at h0
  have hone : (1-p) + p = (1:ℝ) := by ring
  have harea : area ^ (1-p) * area ^ p = area := by
    rw [← Real.rpow_add ha, hone, Real.rpow_one]
  have hFpow : F * F ^ (1-p) = F ^ (2-p) := by
    calc
      F * F ^ (1-p) = F ^ (1:ℝ) * F ^ (1-p) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add' hF₀ (show (1:ℝ)+(1-p) ≠ 0 by
          have hp : p ≤ 1 := by dsimp [p]; exact (div_le_iff₀ (by positivity : (0:ℝ) < (R:ℝ))).2 (by
            have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
            simpa using hR')
          linarith), show (1:ℝ)+(1-p) = 2-p by ring]
  have hform :
      B * (area*F) * ((area*F) ^ (1-p) * (K*(area*D)) ^ p) =
      (B * F ^ (2-p) * (K*D) ^ p) * area ^ 2 := by
    rw [show K * (area*D) = area * (K*D) by ring,
      Real.mul_rpow ha.le hF₀, Real.mul_rpow ha.le (mul_nonneg hK hD)]
    calc
      _ = (B * (F * F ^ (1-p)) * (K*D) ^ p) * (area * (area ^ (1-p) * area ^ p)) := by ring
      _ = _ := by rw [hFpow, harea, pow_two]
  rw [hform] at h0
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos ha)]
  exact h0

end SmoothPred.D7
end


section
open Finset
open scoped BigOperators

namespace SmoothPred.D7

private theorem weighted_pair_cauchy {S : Type*} (states : Finset S) (w : S → ℝ)
    (hw : ∀ s ∈ states, 0 ≤ w s) (f g : S → ℂ) :
    ‖wpair states w f g‖ ^ 2 ≤ energy states w f * energy states w g := by
  have hb : ‖wpair states w f g‖ ≤ ∑ s ∈ states, (√(w s)*‖f s‖)*(√(w s)*‖g s‖) := by
    refine (norm_sum_le states (fun s => (w s : ℂ) * star (f s) * g s)).trans ?_
    refine sum_le_sum fun s hs => ?_
    have hm := Real.sq_sqrt (hw s hs)
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw s hs), Complex.star_def, Complex.norm_conj]
    nlinarith only [congrArg (fun x : ℝ => x * ‖f s‖ * ‖g s‖) hm]
  have he (v : S → ℂ) : (∑ s ∈ states, (√(w s)*‖v s‖)^2) = energy states w v :=
    sum_congr rfl fun s hs => by rw [mul_pow, Real.sq_sqrt (hw s hs)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  simpa only [he] using sum_mul_sq_le_sq_mul_sq states
    (fun s => √(w s)*‖f s‖) (fun s => √(w s)*‖g s‖)

private theorem wpair_self_energy {S : Type*} (states : Finset S) (w : S → ℝ) (u : S → ℂ) :
    wpair states w u u = (energy states w u : ℂ) := by
  rw [wpair, energy, Complex.ofReal_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  ring



theorem weighted_kernel_first_moment {S : Type*} (states : Finset S)
    (A : S → S → ℂ) (w : S → ℝ) (R : ℕ) (hR : 0 < R)
    (hw : ∀ s ∈ states, 0 ≤ w s)
    (hA : ∀ s ∈ states, ∀ t ∈ states, (w s : ℂ) * A s t = (w t : ℂ) * star (A t s))
    (f : S → ℂ) :
    energy states w (applyKernel states A f) ≤
      (energy states w f) ^ (1-(1:ℝ)/R) *
        (energy states w ((applyKernel states A)^[R] f)) ^ ((1:ℝ)/R) := by
  let T := applyKernel states A
  let b := fun n => energy states w (T^[n] f)
  have hb (n : ℕ) : 0 ≤ b n := energy_nonneg _ _ _ hw
  have hsT (v z : S → ℂ) : wpair states w (T v) z = wpair states w v (T z) :=
    kernel_symmetric states A w hA v z
  have hlog (k : ℕ) : b (k+1) ^ 2 ≤ b k * b (k+2) := by
    have h := weighted_pair_cauchy states w hw (T^[k] f) (T^[k+2] f)
    change ‖wpair states w (T^[k] f) (T^[k+2] f)‖ ^ 2 ≤ _ at h
    rw [show T^[k+2] f = T (T^[k+1] f) by exact Function.iterate_succ_apply' ..,
      ← hsT,
      show T (T^[k] f) = T^[k+1] f by exact (Function.iterate_succ_apply' ..).symm,
      wpair_self_energy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb (k+1))] at h
    rw [← Function.iterate_succ_apply' T (k+1) f] at h
    exact h
  simpa [b, T] using logConvex_first_moment b hb hlog R hR




theorem energy_restrict_eq {S : Type*} (states : Finset S) (w : S → ℝ)
    (P : S → Prop) [DecidablePred P] (v : S → ℂ) :
    energy states w (restrictBy P v) = energy (states.filter P) w v := by
  simp only [energy, sum_filter]
  exact sum_congr rfl fun s _ => by by_cases h : P s <;> simp [restrictBy,h]


theorem energy_partition {S J : Type*} [DecidableEq J]
    (states : Finset S) (segments : Finset J) (w : S → ℝ) (idx : S → J)
    (hidx : ∀ s ∈ states, idx s ∈ segments) (v : S → ℂ) :
    (∑ j ∈ segments, energy states w (restrictBy (fun s => idx s = j) v)) =
      energy states w v := by
  have h : (∑ j ∈ segments, energy states w (restrictBy (fun s => idx s = j) v)) =
      ∑ j ∈ segments, energy (states.filter (fun s => idx s = j)) w v :=
    sum_congr rfl fun j _ => energy_restrict_eq states w (fun s => idx s = j) v
  rw [h]
  simp only [energy, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun s hs => by simp [hidx s hs]

private theorem bounded_pair_squares_sum {J : Type*} (segments : Finset J) (z : J → ℂ)
    (g m : J → ℝ) (hg : ∀ j ∈ segments, 0 ≤ g j) (hm : ∀ j ∈ segments, 0 ≤ m j)
    (hgm : ∀ j ∈ segments, ‖z j‖ ^ 2 ≤ g j * m j) :
    ‖∑ j ∈ segments, z j‖ ^ 2 ≤ (∑ j ∈ segments, g j) * (∑ j ∈ segments, m j) := by
  have h : ‖∑ j ∈ segments, z j‖ ≤ ∑ j ∈ segments, √(g j) * √(m j) :=
    (norm_sum_le segments z).trans <| sum_le_sum fun j hj => by
      rw [← Real.sqrt_mul (hg j hj)]
      exact Real.le_sqrt_of_sq_le (hgm j hj)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq segments (fun j => √(g j)) (fun j => √(m j))).trans_eq ?_
  rw [show (∑ j ∈ segments, √(g j) ^ 2) = ∑ j ∈ segments, g j by
    exact sum_congr rfl fun j hj => Real.sq_sqrt (hg j hj)]
  rw [show (∑ j ∈ segments, √(m j) ^ 2) = ∑ j ∈ segments, m j by
    exact sum_congr rfl fun j hj => Real.sq_sqrt (hm j hj)]




theorem weighted_banded_pairing_sq {S J : Type*} [DecidableEq J]
    (states : Finset S) (segments : Finset J) (A : S → S → ℂ) (w : S → ℝ)
    (idx : S → J) (near : J → J → Prop) [DecidableRel near]
    (hw : ∀ s ∈ states, 0 ≤ w s)
    (hidx : ∀ s ∈ states, idx s ∈ segments)
    (hband : ∀ s ∈ states, ∀ t ∈ states, ¬ near (idx t) (idx s) → A s t = 0)
    (hA : ∀ s ∈ states, ∀ t ∈ states, (w s : ℂ) * A s t = (w t : ℂ) * star (A t s))
    (v : S → ℂ) (B R : ℕ) (hR : 2 ≤ R)
    (hB : ∀ s ∈ states, (segments.filter fun j => near j (idx s)).card ≤ B)
    (K : ℝ) (hK : 0 ≤ K) (trace : J → ℝ) (ht : ∀ j ∈ segments, 0 ≤ trace j)
    (hGram : ∀ j ∈ segments, energy states w
      ((applyKernel states A)^[R] (restrictBy (fun s => idx s = j) v)) ≤ K * trace j) :
    ‖wpair states w v (applyKernel states A v)‖ ^ 2 ≤
      B * energy states w v *
        ((energy states w v) ^ (1 - (1:ℝ)/R) *
          ((K * ∑ j ∈ segments, trace j) ^ ((1:ℝ)/R))) := by
  let p : ℝ := (1:ℝ)/R
  have hr : 0 < R := by omega
  have hp : 0 < p := by dsimp [p]; positivity
  have hp' : p < 1 := (div_lt_iff₀ (show (0:ℝ) < R by exact_mod_cast hr)).mpr
    (by simpa using (show (1:ℝ) < R by exact_mod_cast (show 1 < R by omega)))
  let g (j : J) := restrictBy (fun s => near j (idx s)) v
  let f (j : J) := restrictBy (fun s => idx s = j) v
  let T := applyKernel states A
  let a (j : J) := energy states w (f j)
  let b (j : J) := energy states w (g j)
  let m (j : J) := K * trace j
  let e (j : J) := (a j) ^ (1-p) * (m j)^p
  have ha : ∀ j ∈ segments, 0 ≤ a j := fun _ _ => energy_nonneg _ _ _ hw
  have hb : ∀ j ∈ segments, 0 ≤ b j := fun _ _ => energy_nonneg _ _ _ hw
  have hm : ∀ j ∈ segments, 0 ≤ m j := fun j hj => mul_nonneg hK (ht j hj)
  have he : ∀ j ∈ segments, 0 ≤ e j := fun j hj =>
    mul_nonneg (Real.rpow_nonneg (ha j hj) _) (Real.rpow_nonneg (hm j hj) _)
  have hpair (j : J) (hj : j ∈ segments) :
      ‖wpair states w (g j) (T (f j))‖^2 ≤ b j * e j := by
    apply (weighted_pair_cauchy states w hw _ _).trans
    apply mul_le_mul_of_nonneg_left _ (hb j hj)
    apply (weighted_kernel_first_moment states A w R hr hw hA (f j)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (ha j hj) _)
    exact Real.rpow_le_rpow (energy_nonneg _ _ _ hw) (hGram j hj) hp.le
  have hG : (∑ j ∈ segments, b j) ≤ B * energy states w v := by
    simp only [b, g, energy_restrict_eq]
    exact energy_overlap states segments w v (fun j s => near j (idx s)) B hw hB
  have hE := sum_weighted_geometric_mean_le segments a m ha hm p hp hp'
  have hEtot : (∑ j ∈ segments, e j) ≤
      (energy states w v) ^ (1-p) * (K * ∑ j ∈ segments, trace j) ^ p := by
    simpa [e, a, f, m, energy_partition states segments w idx hidx v, ← mul_sum] using hE
  rw [pairing_segment_split states segments A w idx near hidx hband v]
  apply (bounded_pair_squares_sum segments (fun j => wpair states w (g j) (T (f j))) b e hb he hpair).trans
  exact mul_le_mul hG hEtot (sum_nonneg he)
    (mul_nonneg (by positivity) (energy_nonneg _ _ _ hw))

private theorem iterate_sum_on_states {S P : Type*} (states : Finset S)
    (positions : Finset P) (A : S → S → ℂ) (c : P → ℂ) (z : P → S → ℂ)
    (u : S → ℂ) (hu : ∀ s ∈ states, u s = ∑ p ∈ positions, c p * z p s)
    (n : ℕ) (s : S) (hs : s ∈ states) :
    ((applyKernel states A)^[n] u) s =
      ∑ p ∈ positions, c p * ((applyKernel states A)^[n] (z p)) s := by
  induction n generalizing s with
  | zero => exact hu s hs
  | succ n ih =>
    simp only [Function.iterate_succ_apply',applyKernel]
    conv_rhs => simp only [mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [ih t ht, mul_sum]
    exact sum_congr rfl fun p _ => by ring



theorem weighted_position_slice_gram {S P J : Type*} [DecidableEq P] [DecidableEq J]
    (states : Finset S) (positions : Finset P) (A : S → S → ℂ) (w : S → ℝ)
    (pos : S → P) (segment : P → J) (hpos : ∀ s ∈ states, pos s ∈ positions)
    (c : P → ℂ) (C K : ℝ) (hw : ∀ s ∈ states, 0 ≤ w s) (hC : 0 ≤ C)
    (hc : ∀ p ∈ positions, ‖c p‖ ≤ C) (j : J) (R : ℕ)
    (hK : ((positions.filter fun p => segment p = j).card : ℝ) ≤ K) :
    energy states w ((applyKernel states A)^[R]
      (restrictBy (fun s => segment (pos s) = j) (fun s => c (pos s)))) ≤
        K * C ^ 2 * (∑ p ∈ positions with segment p = j,
          energy states w ((applyKernel states A)^[R] (positionIndicator pos p))) := by
  let part := positions.filter fun p => segment p = j
  let u := restrictBy (fun s => segment (pos s) = j) (fun s => c (pos s))
  let T := applyKernel states A
  have hp : ∀ s ∈ states, u s = ∑ p ∈ part, c p * positionIndicator pos p s := by
    intro s hs
    have hm : pos s ∈ part ↔ segment (pos s) = j :=
      by simp [part, hpos s hs]
    simp only [positionIndicator, mul_ite, mul_one, mul_zero, sum_ite_eq,
      u, restrictBy, hm]
  have henergy : energy states w (T^[R] u) =
      energy states w (fun s => ∑ p ∈ part, c p * (T^[R] (positionIndicator pos p)) s) := by
    simp only [energy]
    exact sum_congr rfl fun s hs => by rw [iterate_sum_on_states states part A c _ u hp R s hs]
  change energy states w (T^[R] u) ≤ _
  rw [henergy]
  exact gram_energy_le_position_budget states part w c (fun p => T^[R] (positionIndicator pos p))
    C K hw hC (fun p hp => hc p (mem_filter.mp hp).1) hK




theorem weighted_position_trace_pairing_sq {S P J : Type*} [DecidableEq P] [DecidableEq J]
    (states : Finset S) (positions : Finset P) (segments : Finset J)
    (A : S → S → ℂ) (w : S → ℝ) (pos : S → P) (segment : P → J)
    (near : J → J → Prop) [DecidableRel near]
    (hw : ∀ s ∈ states, 0 ≤ w s)
    (hpos : ∀ s ∈ states, pos s ∈ positions)
    (hsegment : ∀ p ∈ positions, segment p ∈ segments)
    (hband : ∀ s ∈ states, ∀ t ∈ states, ¬ near (segment (pos t)) (segment (pos s)) → A s t = 0)
    (hA : ∀ s ∈ states, ∀ t ∈ states, (w s : ℂ) * A s t = (w t : ℂ) * star (A t s))
    (c : P → ℂ) (B R : ℕ) (hR : 2 ≤ R)
    (hB : ∀ s ∈ states, (segments.filter fun j => near j (segment (pos s))).card ≤ B)
    (C K : ℝ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ p ∈ positions, ‖c p‖ ≤ C)
    (hposcard : ∀ j ∈ segments, ((positions.filter fun p => segment p = j).card : ℝ) ≤ K) :
    let u (s : S) := c (pos s)
    let T := applyKernel states A
    ‖wpair states w u (T u)‖ ^ 2 ≤ B * energy states w u *
      ((energy states w u) ^ (1 - (1:ℝ)/R) *
        ((K*C^2 * ∑ p ∈ positions,
          energy states w (T^[R] (positionIndicator pos p))) ^ ((1:ℝ)/R))) := by
  let u (s : S) := c (pos s)
  let T := applyKernel states A
  let e (p : P) := energy states w (T^[R] (positionIndicator pos p))
  let trace (j : J) := ∑ p ∈ positions with segment p = j, e p
  have ht (j : J) (_ : j ∈ segments) : 0 ≤ trace j :=
    sum_nonneg fun _ _ => energy_nonneg _ _ _ hw
  have hc' : ∀ j ∈ segments, energy states w
      (T^[R] (restrictBy (fun s => segment (pos s) = j) u)) ≤ K*C^2 * trace j :=
    fun j hj => weighted_position_slice_gram states positions A w pos segment hpos
      c C K hw hC hc j R (hposcard j hj)
  have hTrace : (∑ j ∈ segments, trace j) = ∑ p ∈ positions, e p := by
    simp only [trace, sum_filter, sum_comm (s := segments) (t := positions)]
    exact sum_congr rfl fun p hp => by simp [hsegment p hp]
  simpa only [hTrace] using weighted_banded_pairing_sq
    states segments A w (fun s => segment (pos s)) near hw (fun s hs => hsegment _ (hpos s hs))
    hband hA u B R hR hB (K*C^2) (mul_nonneg hK (sq_nonneg _)) trace ht hc'

end SmoothPred.D7
end


section
open Finset

namespace SmoothPred.D7

private def determinant (p q : ℕ × ℕ) : ℤ := (p.1:ℤ)*q.2-(p.2:ℤ)*q.1

private theorem same_det_same_horizontal_block (p q r : ℕ × ℕ)
    (hx : 0 < p.1) (hp : p.1.Coprime p.2)
    (h : determinant p q = determinant p r) (hdiv : q.1 / p.1 = r.1 / p.1) :
    q = r := by
  have hlinear : p.1*q.2+p.2*r.1 = p.1*r.2+p.2*q.1 := by
    unfold determinant at h
    exact_mod_cast (show (p.1:ℤ)*q.2+(p.2:ℤ)*r.1=(p.1:ℤ)*r.2+(p.2:ℤ)*q.1 by omega)
  have hq0 : p.1*q.2 ≡ 0 [MOD p.1] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hr0 : p.1*r.2 ≡ 0 [MOD p.1] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hprod : p.2*q.1 ≡ p.2*r.1 [MOD p.1] := by
    calc
      _ ≡ p.1*r.2+p.2*q.1 [MOD p.1] := by simpa only [zero_add] using (hr0.add (Nat.ModEq.refl _)).symm
      _ ≡ p.1*q.2+p.2*r.1 [MOD p.1] := by rw [hlinear]
      _ ≡ _ [MOD p.1] := by simpa only [zero_add] using hq0.add (Nat.ModEq.refl _)
  have hmod : q.1  %  p.1 = r.1  %  p.1 :=
    Nat.ModEq.cancel_left_of_coprime hp.gcd_eq_one hprod
  have hfst : q.1 = r.1 := by
    calc
      q.1 = p.1 * (q.1 / p.1) + q.1  %  p.1 := (Nat.div_add_mod _ _).symm
      _ = p.1 * (r.1 / p.1) + r.1  %  p.1 := by rw [hdiv,hmod]
      _ = r.1 := Nat.div_add_mod _ _
  have hsnd : q.2 = r.2 := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [hfst] at hlinear
    exact Nat.add_right_cancel hlinear
  exact Prod.ext hfst hsnd




theorem slope_segment_positions_card {U C H : ℕ} (hU : 0 < U) (p : ℕ × ℕ)
    (hp : p.1.Coprime p.2) (hpL : U ≤ p.1) (hpR : p.1 ≤ C*U)
    (T : Finset (ℕ × ℕ)) (l : ℝ)
    (hpseg : l ≤ (p.2:ℝ)/(p.1:ℝ) ∧ (p.2:ℝ)/(p.1:ℝ) ≤ l+(H:ℝ)/(U:ℝ)^2)
    (hT : ∀ q ∈ T, U ≤ q.1 ∧ q.1 ≤ C*U ∧ l ≤ (q.2:ℝ)/(q.1:ℝ) ∧
      (q.2:ℝ)/(q.1:ℝ) ≤ l+(H:ℝ)/(U:ℝ)^2) :
    T.card ≤ (2*C^2*H+1)*(C+1) := by
  let D : ℤ := (C:ℤ)^2*(H:ℤ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let F : (ℕ × ℕ) → ℤ × ℕ := fun q => (determinant p q, q.1/p.1)
  have hP : 0 < p.1 := hU.trans_le hpL
  have hmap : Set.MapsTo F ↑T ↑(Icc (-D) D ×ˢ range (C+1)) := by
    intro q hq
    obtain ⟨hqL,hqR,hql,hqr⟩ := hT q hq
    have hQ := hU.trans_le hqL
    have hpos : 0 < (p.1:ℝ)*(q.1:ℝ) :=
      mul_pos (Nat.cast_pos.mpr hP) (Nat.cast_pos.mpr hQ)
    have hUU : 0 < (U:ℝ)^2 := pow_pos (Nat.cast_pos.mpr hU) _
    have hab : (p.1:ℝ)*(q.1:ℝ) ≤ ((C:ℝ)*(U:ℝ))^2 := by
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast hpR) (by exact_mod_cast hqR) (by positivity) (by positivity)
    have hΔ : 0 ≤ (H:ℝ)/(U:ℝ)^2 := div_nonneg (Nat.cast_nonneg H) hUU.le
    have hmargin : ((p.1:ℝ)*(q.1:ℝ))*((H:ℝ)/(U:ℝ)^2) ≤ (C:ℝ)^2*(H:ℝ) := by
      calc
        _ ≤ ((C:ℝ)*(U:ℝ))^2*((H:ℝ)/(U:ℝ)^2) := mul_le_mul_of_nonneg_right hab hΔ
        _ = _ := by rw [mul_pow, mul_assoc, mul_div_cancel₀ _ hUU.ne']
    have hr : (q.2:ℝ)/(q.1:ℝ)-(p.2:ℝ)/(p.1:ℝ) ≤ (H:ℝ)/(U:ℝ)^2 := by
      linarith only [hqr,hpseg.1]
    have hl : -((H:ℝ)/(U:ℝ)^2) ≤ (q.2:ℝ)/(q.1:ℝ)-(p.2:ℝ)/(p.1:ℝ) := by
      linarith only [hql,hpseg.2]
    have he : ((determinant p q : ℤ) : ℝ) =
        ((p.1:ℝ)*(q.1:ℝ))*((q.2:ℝ)/(q.1:ℝ)-(p.2:ℝ)/(p.1:ℝ)) := by
      unfold determinant
      push_cast
      field_simp [(Nat.cast_pos.mpr hP : (0:ℝ) < p.1).ne',
        (Nat.cast_pos.mpr hQ : (0:ℝ) < q.1).ne']
    have hhR : ((determinant p q : ℤ) : ℝ) ≤ (C:ℝ)^2*(H:ℝ) := by
      rw [he]; exact (mul_le_mul_of_nonneg_left hr hpos.le).trans hmargin
    have hhL : -((C:ℝ)^2*(H:ℝ)) ≤ ((determinant p q : ℤ) : ℝ) := by
      rw [he]
      have htmp := mul_le_mul_of_nonneg_left hl hpos.le
      rw [mul_neg] at htmp
      exact (neg_le_neg hmargin).trans htmp
    have hj : q.1/p.1 < C+1 := by
      apply (Nat.div_lt_iff_lt_mul hP).mpr
      calc
        q.1 ≤ C*U := hqR
        _ ≤ C*p.1 := Nat.mul_le_mul_left C hpL
        _ < (C+1)*p.1 := by rw [Nat.add_mul, one_mul]; omega
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩, mem_range.mpr hj⟩
    · exact_mod_cast hhL
    · exact_mod_cast hhR
  have hinj : Set.InjOn F ↑T := by
    intro q _ r _ h
    exact same_det_same_horizontal_block p q r hP hp (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hcard := card_le_card_of_injOn F hmap hinj
  rw [card_product, Int.card_Icc, card_range] at hcard
  have hcc : ((D + 1 - -D : ℤ).toNat) = 2*C^2*H+1 := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by omega)]
    push_cast
    unfold D
    ring
  rwa [hcc] at hcard



theorem slope_segment_uniform_card {U C H : ℕ} (hU : 0 < U)
    (T : Finset (ℕ × ℕ)) (l : ℝ)
    (hp : ∀ p ∈ T, p.1.Coprime p.2)
    (hT : ∀ q ∈ T, U ≤ q.1 ∧ q.1 ≤ C*U ∧ l ≤ (q.2:ℝ)/(q.1:ℝ) ∧
      (q.2:ℝ)/(q.1:ℝ) ≤ l+(H:ℝ)/(U:ℝ)^2) :
    T.card ≤ (2*C^2*H+1)*(C+1) := by
  by_cases he : T.Nonempty
  · obtain ⟨p, hm⟩ := he
    obtain ⟨hL,hR,hl,hr⟩ := hT p hm
    exact slope_segment_positions_card hU p (hp p hm) hL hR T l ⟨hl,hr⟩ hT
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

private theorem signed_floor_bound {x y δ : ℝ} (hd : 0 < δ) (C : ℕ)
    (h : |y-x| ≤ (C:ℝ)*δ) :
    |⌊y/δ⌋-⌊x/δ⌋| ≤ (C:ℤ)+1 := by
  rw [abs_le] at h ⊢
  have hI : y/δ-x/δ ≤ C := by
    rw [← sub_div, div_le_iff₀ hd]
    exact h.2
  have hII : -(C:ℝ) ≤ y/δ-x/δ := by
    rw [← sub_div, le_div_iff₀ hd, neg_mul]
    exact h.1
  have hy := Int.floor_le (y/δ)
  have hy' := Int.lt_floor_add_one (y/δ)
  have hx := Int.floor_le (x/δ)
  have hx' := Int.lt_floor_add_one (x/δ)
  constructor
  · exact_mod_cast (show -((C:ℝ)+1) ≤ (⌊y/δ⌋:ℝ)-(⌊x/δ⌋:ℝ) by linarith only [hII,hy',hx])
  · exact_mod_cast (show (⌊y/δ⌋:ℝ)-(⌊x/δ⌋:ℝ) ≤ (C:ℝ)+1 by linarith only [hI,hy,hx'])



theorem determinant_band_implies_segment_band {U H C : ℕ} (hU : 0 < U) (hH : 0 < H)
    (p q : ℕ × ℕ) (hp : U ≤ p.1) (hq : U ≤ q.1)
    (hb : |(p.1:ℤ)*q.2-(p.2:ℤ)*q.1| ≤ (C:ℤ)*(H:ℤ)) :
    let δ := (H:ℝ)/(U:ℝ)^2
    |⌊((q.2:ℝ)/(q.1:ℝ))/δ⌋-⌊((p.2:ℝ)/(p.1:ℝ))/δ⌋| ≤ (C:ℤ)+1 := by
  dsimp only
  have h1 : (0:ℝ) < p.1 := Nat.cast_pos.mpr (hU.trans_le hp)
  have h2 : (0:ℝ) < q.1 := Nat.cast_pos.mpr (hU.trans_le hq)
  have hU' : (0:ℝ) < U := Nat.cast_pos.mpr hU
  have hH' : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hm : 0 < (p.1:ℝ)*(q.1:ℝ) := mul_pos h1 h2
  have hU2 : (U:ℝ)^2 ≤ (p.1:ℝ)*(q.1:ℝ) := by
    rw [pow_two]
    exact mul_le_mul (Nat.cast_le.mpr hp) (Nat.cast_le.mpr hq) hU'.le h1.le
  have hb' : |(p.1:ℝ)*q.2-(p.2:ℝ)*q.1| ≤ (C:ℝ)*(H:ℝ) := by exact_mod_cast hb
  apply signed_floor_bound (div_pos hH' (pow_pos hU' _))
  calc
    _ = |((p.1:ℝ)*q.2-(p.2:ℝ)*q.1)/((p.1:ℝ)*(q.1:ℝ))| := by
      congr 1
      field_simp [h1.ne',h2.ne']
    _ ≤ ((C:ℝ)*(H:ℝ))/((p.1:ℝ)*(q.1:ℝ)) := by
      rw [abs_div, abs_of_pos hm]
      exact div_le_div_of_nonneg_right hb' hm.le
    _ ≤ ((C:ℝ)*(H:ℝ))/(U:ℝ)^2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hU' _) hU2
    _ = _ := by rw [mul_div_assoc]

end SmoothPred.D7
end


section
open Finset

namespace SmoothPred.D7



theorem labelled_positions_card {C U V G : ℕ} (hG : 0 < G)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ uv ∈ S, 0 < uv.1 ∧ uv.1 ≤ C*U ∧ G ∣ uv.1 ∧ V ≤ uv.2 ∧ uv.2 ≤ 2*V) :
    S.card ≤ (C*U/G)*(V+1) := by
  let f : (ℕ × ℕ) → ℕ × ℕ := fun t => (t.1/G,t.2)
  have hmap : Set.MapsTo f ↑S ↑(Icc 1 (C*U/G) ×ˢ Icc V (2*V)) := by
    intro uv huv
    obtain ⟨hu,hu',hd,hv,hv'⟩ := hS uv huv
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu hd) hG,
      Nat.div_le_div_right hu'⟩,mem_Icc.mpr ⟨hv,hv'⟩⟩
  have hinj : Set.InjOn f ↑S := by
    intro p hp q hq he
    have h := congrArg Prod.fst he
    have h₂ := congrArg (fun t : ℕ × ℕ => t.2) he
    change p.2 = q.2 at h₂
    exact Prod.ext
      ((Nat.mul_div_cancel' (hS p hp).2.2.1).symm.trans
        ((congrArg (fun k : ℕ => G*k) h).trans (Nat.mul_div_cancel' (hS q hq).2.2.1)))
      h₂
  have h := card_le_card_of_injOn f hmap hinj
  rw [card_product, Nat.card_Icc, Nat.card_Icc] at h
  simpa [show 2*V+1-V=V+1 by omega] using h




theorem state_mass_endpoint_le {Λ : Type*} (C U V : ℕ) (hV : 0 < V)
    (L : Finset Λ) (G : Λ → ℕ) (w : Λ → ℝ) (S : Λ → Finset (ℕ × ℕ))
    (hG : ∀ a ∈ L, 0 < G a) (hw : ∀ a ∈ L, 0 ≤ w a)
    (hS : ∀ a ∈ L, ∀ uv ∈ S a, 0 < uv.1 ∧ uv.1 ≤ C*U ∧ G a ∣ uv.1 ∧
      V ≤ uv.2 ∧ uv.2 ≤ 2*V)
    (hn : ∑ a ∈ L, w a / (G a : ℝ) ≤ 1)
    (f : Λ → (ℕ × ℕ) → ℝ) {F : ℝ} (_hF : 0 ≤ F)
    (hf : ∀ a ∈ L, ∀ uv ∈ S a, 0 ≤ f a uv ∧ f a uv ≤ F) :
    ∑ a ∈ L, w a * ∑ uv ∈ S a, (f a uv)^2 ≤
      2*(C:ℝ)*(U:ℝ)*(V:ℝ)*F^2 := by
  let K := (C:ℝ)*(U:ℝ)*(2*(V:ℝ))*F^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc (a) (ha : a ∈ L) :
      ((S a).card : ℝ) ≤ ((C:ℝ)*(U:ℝ))/((G a:ℝ))*(2*(V:ℝ)) := by
    have h : ((S a).card : ℝ) ≤ ((C*U/G a : ℕ) : ℝ)*((V:ℝ)+1) := by
      exact_mod_cast labelled_positions_card (hG a ha) (S a) (hS a ha)
    refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · simpa [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := C*U) (n := G a))
    · have : (1:ℝ) ≤ V := by exact_mod_cast hV
      linarith
  have hy (a) (ha : a ∈ L) :
      w a * (∑ uv ∈ S a, (f a uv)^2) ≤ K * (w a/(G a:ℝ)) := by
    have hcap : (∑ uv ∈ S a, (f a uv)^2) ≤ ((S a).card : ℝ)*F^2 := by
      calc
        _ ≤ ∑ _uv ∈ S a, F^2 := sum_le_sum (fun uv huv =>
          pow_le_pow_left₀ (hf a ha uv huv).1 (hf a ha uv huv).2 2)
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ w a * (((S a).card : ℝ)*F^2) := mul_le_mul_of_nonneg_left hcap (hw a ha)
      _ ≤ w a * (((C:ℝ)*(U:ℝ))/((G a:ℝ))*(2*(V:ℝ))*F^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc a ha) (sq_nonneg F)) (hw a ha)
      _ = _ := by dsimp [K]; simp only [div_eq_mul_inv]; ring
  calc
    _ ≤ ∑ a ∈ L, K * (w a/(G a:ℝ)) := sum_le_sum hy
    _ = K * (∑ a ∈ L, w a/(G a:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hn hK
    _ = _ := by dsimp [K]; ring

end SmoothPred.D7
end

end


section
namespace SmoothPred.TransitionMarkFibre.MarkBox
open Finset SmoothPred.D2 SmoothPred.D5
open scoped BigOperators Classical
noncomputable section
variable {K J : ℕ} (m : MarkBox K)

def posNat (u : Point) : Pair := (u.1.natAbs, u.2.natAbs)

theorem posNat_inj {p q : Point} (hp : 0 ≤ p.1 ∧ 0 ≤ p.2) (hq : 0 ≤ q.1 ∧ 0 ≤ q.2)
    (he : posNat p = posNat q) : p = q := by
  have h₁ : p.1.natAbs = q.1.natAbs := congrArg Prod.fst he
  have h₂ : p.2.natAbs = q.2.natAbs := congrArg Prod.snd he
  exact Prod.ext (by omega) (by omega)

theorem allsmall {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d)
    {n : ℕ} (hn : Rough m.Z n) : (labelProdAt u).Coprime n := by
  have h := m.vertexFacts hu
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  have hp := m.hp i _ (h.label i j)
  exact hp.coprime_iff_not_dvd.mpr (fun he => not_lt_of_ge (m.hsmall i _ (h.label i j)) (hn _ hp he))

theorem labelPos {d : ℕ} {u : PhysicalState K J} (hu : u ∈ m.states J d) :
    0 < labelProdAt u := by
  have h := (m.vertexFacts hu).label
  exact prod_pos fun i _ => prod_pos fun j _ => m.positive i _ (h i j)

theorem label_unique {d : ℕ} {u v : PhysicalState K J}
    (hu : u ∈ m.states J d) (hv : v ∈ m.states J d) (he : u.1 = v.1) :
    labelProdAt u = labelProdAt v := by
  obtain ⟨a,_,_,ha,h₁⟩ := (m.vertexFacts hu).factor
  obtain ⟨b,_,_,hb,h₂⟩ := (m.vertexFacts hv).factor
  rw [he,h₂] at h₁
  apply Nat.dvd_antisymm
  · apply (m.allsmall hu hb).dvd_of_dvd_mul_right
    rw [h₁]
    exact dvd_mul_right _ _
  · apply (m.allsmall hv ha).dvd_of_dvd_mul_right
    rw [← h₁]
    exact dvd_mul_right _ _

def endpoint (m : MarkBox K) (J d : ℕ) (a b : ℕ → ℂ) (p : Point) : ℂ :=
  if h : ∃ u ∈ m.states J d, u.1 = p then
    coeffAt (rectLeft m.κ m.x a) (rectRight m.κ m.x b) (Classical.choose h)
  else 0

theorem endpoint_eq {d : ℕ} (a b : ℕ → ℂ) {u : PhysicalState K J}
    (hu : u ∈ m.states J d) :
    m.endpoint J d a b u.1 = coeffAt (rectLeft m.κ m.x a) (rectRight m.κ m.x b) u := by
  have h : ∃ v ∈ m.states J d, v.1 = u.1 := ⟨u,hu,rfl⟩
  rw [endpoint,dite_eq_left h]
  obtain ⟨hv,he⟩ := Classical.choose_spec h
  have heG := m.label_unique hv hu he
  unfold labelProdAt at heG
  unfold coeffAt
  rw [he,heG]

theorem endpoint_bound {d : ℕ} (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ = 1)
    (hb : ∀ n, ‖b n‖ = 1) (p : Point) :
    ‖m.endpoint J d a b p‖ ≤ Real.log (m.N+1 : ℝ) := by
  unfold endpoint
  split
  · rename_i h
    obtain ⟨hv,_⟩ := Classical.choose_spec h
    obtain ⟨h₁,h₂⟩ := (m.vertexFacts hv).vert
    have hn : 1 ≤ (Classical.choose h).1.2.natAbs := by omega
    simp only [coeffAt,norm_mul,norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (rect_left_bound _ _ _ ha _)).trans
      ((rect_right_bound _ _ _ hb hn).trans
        (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h₂.trans (Nat.le_succ _))))
  · rw [norm_zero]
    exact Real.log_nonneg (by simp)

theorem position_pair (J d : ℕ) (V : Fin K → ℝ) (t : ℝ) (a b ξ : ℕ → ℂ) :
    m.slicePair J d V t a b ξ =
      D7.wpair (m.states J d) (fun _ => statePrefactor V J)
        (fun u => m.endpoint J d a b u.1)
        (D7.applyKernel (m.states J d) (m.mat J d V t ξ)
          (fun u => m.endpoint J d a b u.1)) := by
  unfold slicePair D7.wpair D7.applyKernel
  dsimp only
  apply sum_congr rfl
  intro u hu
  rw [m.endpoint_eq a b hu]
  apply congrArg (fun z : ℂ => ((statePrefactor V J:ℝ):ℂ) * star (coeffAt (rectLeft m.κ m.x a) (rectRight m.κ m.x b) u) * z)
  apply sum_congr rfl
  intro v hv
  rw [m.endpoint_eq a b hv]

def byList (J d : ℕ) (z : Pad K (J+1)) :=
  ((m.states J d).filter (fun u => u.2 = z)).image (fun u => posNat u.1)

theorem weight_nonneg (J : ℕ) {V : Fin K → ℝ} (hV : ∀ i, 0 ≤ V i) :
    0 ≤ statePrefactor V J :=
  prod_nonneg fun i _ => pow_nonneg (inv_nonneg.mpr (hV i)) _

theorem listSum_le (J : ℕ) (V : Fin K → ℝ) (_hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1) :
    (∑ z ∈ allPads m.s (J+1), statePrefactor V J / (padD z:ℝ)) ≤ 1 := by
  let μ : Fin K → ℕ → ℝ := fun i p => (V i)⁻¹ / (p:ℝ)
  have hc : ∀ i p, p ∈ m.s i → (p:ℝ) * μ i p = (V i)⁻¹ := by
    intro i p hp
    have h : (p:ℝ) ≠ 0 := by exact_mod_cast (m.positive i p hp).ne'
    unfold μ
    field_simp
  apply le_of_eq
  trans ∑ z ∈ allPads m.s (J+1), padW μ z
  · apply sum_congr rfl
    intro z hz
    have h : (padD z:ℝ) ≠ 0 := by exact_mod_cast (pad_pos m.positive hz).ne'
    rw [div_eq_iff h,mul_comm]
    exact (pad_density m.s μ V hc hz).symm
  · unfold allPads padW
    rw [← prod_univ_sum (κ := fun _ : Fin K => Fin (J+1) → ℕ)
      (fun i => Fintype.piFinset (fun _ : Fin (J+1) => m.s i)) (fun i r => ∏ j, μ i (r j))]
    apply prod_eq_one
    intro i _
    rw [← prod_univ_sum (κ := fun _ : Fin (J+1) => ℕ) (fun _ => m.s i) (fun _ u => μ i u)]
    exact prod_eq_one fun _ _ => hn i


def restore (p : Pair) : Point := ((p.1:ℤ),(p.2:ℤ))

theorem restore_posNat {p : Point} (h : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    restore (posNat p) = p :=
  Prod.ext (by simp [restore,posNat,abs_of_nonneg h.1])
    (by simp [restore,posNat,abs_of_nonneg h.2])

theorem endpoint_energy {J d : ℕ} (hd : 0 < d)
    (V : Fin K → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hn : ∀ i, ∑ p ∈ m.s i, (V i)⁻¹ / (p:ℝ) = 1)
    (a b : ℕ → ℂ) (ha : ∀ n, ‖a n‖ = 1) (hb : ∀ n, ‖b n‖ = 1) :
    D7.energy (m.states J d) (fun _ => statePrefactor V J) (fun u => m.endpoint J d a b u.1) ≤
      2 * (16:ℝ) * (m.U d:ℝ) * (((m.N+1)/2 : ℕ):ℝ) * Real.log (m.N+1 : ℝ)^2 := by
  have hmap : ∀ u ∈ m.states J d, u.2 ∈ allPads m.s (J+1) := by
    intro u hu
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr (m.vertexFacts hu |>.label i)
  have hS : ∀ z ∈ allPads m.s (J+1), ∀ p ∈ m.byList J d z, 0 < p.1 ∧
      p.1 ≤ 16*m.U d ∧ padD z ∣ p.1 ∧ (m.N+1)/2 ≤ p.2 ∧ p.2 ≤ 2*((m.N+1)/2) := by
    intro z _ p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨hu₀,rfl⟩ := mem_filter.mp hu
    have h := m.vertexFacts hu₀
    obtain ⟨n,_,_,_,he⟩ := h.factor
    obtain ⟨hl,hr⟩ := h.vert
    exact ⟨(m.hU hd).trans_le h.horiz.1,h.horiz.2,⟨n,he⟩,
      show (m.N+1)/2 ≤ u.1.2.natAbs by omega,show u.1.2.natAbs ≤ 2*((m.N+1)/2) by omega⟩
  have hbound := D7.state_mass_endpoint_le 16 (m.U d) ((m.N+1)/2) (by have := m.hN; omega)
    (allPads m.s (J+1)) padD (fun _ => statePrefactor V J) (m.byList J d)
    (fun _ h => pad_pos m.positive h) (fun _ _ => weight_nonneg J hV) hS
    (m.listSum_le J V hV hn) (fun _ p => ‖m.endpoint J d a b (restore p)‖)
    (Real.log_nonneg (show 1 ≤ (m.N:ℝ)+1 by simp))
    (fun _ _ p _ => ⟨norm_nonneg _,m.endpoint_bound a b ha hb _⟩)
  refine le_trans (le_of_eq ?_) hbound
  unfold D7.energy
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) hmap]
  apply sum_congr rfl
  intro z _
  have hin : Set.InjOn (fun u : PhysicalState K J => posNat u.1)
      ↑((m.states J d).filter (fun u => u.2 = z)) := by
    intro u hu v hv he
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    exact Prod.ext (posNat_inj (m.vertexFacts hu).nonneg (m.vertexFacts hv).nonneg he)
      (hu'.trans hv'.symm)
  rw [byList,sum_image hin,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [restore_posNat (m.vertexFacts (mem_filter.mp hu).1).nonneg]

end
end SmoothPred.TransitionMarkFibre.MarkBox

end
