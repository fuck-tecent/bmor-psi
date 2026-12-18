import Mathlib
import Conjectures.TriangleLogSaving.Ix6.Primes

-- A uniform positive improvement over the proposed threshold.
-- The prime counts and spectral arc bound use our earlier Ix6 estimates.
-- A narrow shell of smooth products supplies extra interpolation nodes.
-- Low layers sharply reduce the necessary order of exchange differences.
-- The remaining differences are controlled by balanced exchanges inside
-- the shell, using a finite Fourier argument after arbitrary exclusions.

-- From signed measures to Boolean polynomials and exact layer averages.

noncomputable section
namespace Label
open Finset
open scoped Classical

def law (I : Finset ℕ) (p : ℕ → ℝ) : Prop :=
  (∀ n ∈ I, 0 ≤ p n) ∧ ∑ n ∈ I, p n = 1

def mass (I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ n ∈ I, if P n then p n else 0
  map_add' p q := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by split <;> simp
  map_smul' a p := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun n _ => by split <;> simp

def test (I : Finset ℕ) (s : ℕ → Finset ℕ) (A : Finset ℕ) (b : ℕ) :=
  mass I fun n => A ⊆ s n ∧ (s n).card % 2 = b

def readout (I : Finset ℕ) (s : ℕ → Finset ℕ) :=
  mass I fun n => s n = ∅

def determined (I P : Finset ℕ) (s : ℕ → Finset ℕ) (r : ℕ) : Prop :=
  I.Nonempty ∧ ∀ p q, law I p → law I q →
  (∀ A ∈ P.powerset, A.card ≤ r → ∀ b < 2, test I s A b p = test I s A b q) →
  readout I s p = readout I s q

theorem from_signed {I : Finset ℕ} (hi : I.Nonempty) {x : ℕ → ℝ}
    (hz : ∑ n ∈ I, x n = 0) :
    ∃ (p q : ℕ → ℝ) (a : ℝ), law I p ∧ law I q ∧ 0 < a ∧ p = a • x + q := by
  let y := fun n => |x n| + 1
  let b := ∑ n ∈ I, y n
  have hp : ∀ i, 0 < y i := fun i => by dsimp [y]; linarith [abs_nonneg (x i)]
  have hb : 0 < b := sum_pos (fun i _ => hp i) hi
  have ha : 0 < b⁻¹ := inv_pos.mpr hb
  refine ⟨b⁻¹ • x + b⁻¹ • y, b⁻¹ • y, b⁻¹, ⟨?_,?_⟩, ⟨?_,?_⟩, ha, rfl⟩
  · intro n _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_nonneg ha.le (by dsimp [y]; linarith [neg_le_abs (x n)])
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hz,
      mul_zero, zero_add]
    exact inv_mul_cancel₀ hb.ne'
  · exact fun n _ => (mul_pos ha (hp n)).le
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hb.ne'

theorem signed_vanish {I P : Finset ℕ} {s : ℕ → Finset ℕ} {r : ℕ}
    (hd : determined I P s r) (x : ℕ → ℝ)
    (hx : ∀ A ∈ P.powerset, A.card ≤ r → ∀ b < 2, test I s A b x = 0) :
    readout I s x = 0 := by
  have h := hx ∅ (mem_powerset.mpr (empty_subset _)) (Nat.zero_le r)
  have ht : ∑ n ∈ I, x n = 0 := by
    rw [← show test I s ∅ 0 x + test I s ∅ 1 x = ∑ n ∈ I, x n from ?_,
      h 0 (by decide), h 1 (by decide), zero_add]
    simp only [test, mass, LinearMap.coe_mk, AddHom.coe_mk, empty_subset, true_and,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    have he : (s n).card % 2 = 0 ∨ (s n).card % 2 = 1 := by omega
    rcases he with hh|hh <;> simp [hh]
  obtain ⟨p,q,a,hp,hq,ha,rfl⟩ := from_signed hd.1 ht
  have he := hd.2 _ _ hp hq (by
    intro A hA hAr b hb
    rw [map_add, map_smul, hx A hA hAr b hb, smul_zero, zero_add])
  rw [map_add, map_smul, smul_eq_mul, add_eq_right] at he
  exact (mul_eq_zero.mp he).resolve_left ha.ne'

theorem combination {ι : Type} (J : Finset ι) (L : ι → (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (K : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h : ∀ x, (∀ i ∈ J, L i x = 0) → K x = 0) :
    ∃ c : ι → ℝ, ∀ x, (∑ i ∈ J, c i * L i x) = K x := by
  have hker : (⨅ i : J, (L i).ker) ≤ K.ker := by
    intro x hx
    rw [Submodule.mem_iInf] at hx
    exact LinearMap.mem_ker.mpr (h x fun i hi => LinearMap.mem_ker.mp (hx ⟨i,hi⟩))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨fun i => if hi : i ∈ J then c ⟨i,hi⟩ else 0, ?_⟩
  intro x
  have eq := DFunLike.congr_fun hc x
  rw [LinearMap.sum_apply] at eq
  rw [← sum_attach, ← eq]
  exact sum_congr rfl fun i _ => by simp [i.property]

theorem on_atom {I : Finset ℕ} {n : ℕ} (hn : n ∈ I) (P : ℕ → Prop) [DecidablePred P] :
    mass I P (fun m => if m = n then 1 else 0) = if P n then 1 else 0 := by
  change (∑ m ∈ I, if P m then (if m = n then 1 else 0) else (0:ℝ)) = _
  rw [sum_eq_single_of_mem n hn]
  · simp
  · intro m _ h
    simp [h]

def form (J : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ A ∈ J, if A ⊆ S then c A else 0

theorem represent {I P : Finset ℕ} {s : ℕ → Finset ℕ} {r : ℕ} (hd : determined I P s r) :
    ∃ (J : Finset (Finset ℕ)) (c : Finset ℕ → ℝ),
      (∀ A ∈ J, A.card ≤ r) ∧
      ∀ n ∈ I, (s n).card % 2 = 0 → form J c (s n) = if s n = ∅ then 1 else 0 := by
  let J := P.powerset.filter (fun A => A.card ≤ r)
  let T := J ×ˢ range 2
  let L := fun z : Finset ℕ × ℕ => test I s z.1 z.2
  obtain ⟨c,hc⟩ := combination T L (readout I s) fun x hx =>
    signed_vanish hd x (fun A hA hAr b hb =>
      hx (A,b) (mem_product.mpr ⟨mem_filter.mpr ⟨hA,hAr⟩,mem_range.mpr hb⟩))
  refine ⟨J, fun A => c (A,0),fun _ hi => (mem_filter.mp hi).2,?_⟩
  intro n hn he
  have ha := hc (fun m => if m = n then 1 else 0)
  simp only [T,sum_product,L,test,readout,on_atom hn,he] at ha
  refine Eq.trans ?_ (ha.trans (by by_cases e : s n = ∅ <;> simp [e]))
  unfold form
  apply sum_congr rfl
  intro A _
  by_cases h : A ⊆ s n <;> simp [h]

end Label
end

noncomputable section
namespace Label
open Finset
open scoped Classical

def carriers (N : ℕ) : Finset ℕ := (Ioc N (2*N)).filter Squarefree

def pins (N : ℕ) : Finset ℕ := (Icc 2 N).filter fun p => p.Prime ∧ p^4 ≤ N

def tag (N n : ℕ) := (pins N).filter fun p => p ∣ n

def identifiable (N r : ℕ) := determined (carriers N) (pins N) (tag N) r

def wt (i : ℕ) := Real.log (i:ℝ)

theorem prime_pin {N p : ℕ} (hp : p ∈ pins N) : p.Prime := (mem_filter.mp hp).2.1

theorem prime_log {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p ∧ Real.log ((∏ p ∈ S, p : ℕ) : ℝ) = ∑ p ∈ S, wt p := by
  refine ⟨prod_pos fun p hp => (hs p hp).pos, ?_⟩
  rw [Nat.cast_prod, Real.log_prod]
  · rfl
  · exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero

theorem realize {N : ℕ} {S T : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (h : ∀ p, p ∈ T ↔ p ∈ pins N ∧ p ∈ S)
    (lo : N < ∏ p ∈ S, p) (hi : ∏ p ∈ S, p ≤ 2*N) :
    ∃ n ∈ carriers N, tag N n = T := by
  let n := ∏ p ∈ S, p
  have eq : n.primeFactors = S := Nat.primeFactors_prod hs
  have hs' := Nat.squarefree_prod_primeFactors n
  rw [eq] at hs'
  refine ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,hs'⟩, ?_⟩
  ext p
  rw [tag, mem_filter,h,← eq,Nat.mem_primeFactors]
  exact ⟨fun h => ⟨h.1,prime_pin h.1,h.2, (Nat.zero_le _ |>.trans_lt lo).ne'⟩,
    fun h => ⟨h.1,h.2.2.1⟩⟩

theorem lower_label {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hs : S ⊆ pins N)
    (low : (∑ p ∈ S, wt p) ≤ 3/4 * Real.log N) :
    ∃ n ∈ carriers N, tag N n = S := by
  let a := ∏ p ∈ S, p
  have prime : ∀ p ∈ S, Nat.Prime p := fun _ hp => prime_pin (hs hp)
  obtain ⟨ha,hl⟩ := prime_log prime
  change 0 < a at ha
  change Real.log a = _ at hl
  have ha' : 0 < (a:ℝ) := by positivity
  have hn' : 0 < (N:ℝ) := by positivity
  have hle : a ≤ N := by
    exact_mod_cast (Real.log_le_log_iff ha' hn').mp
      (by linarith [Real.log_natCast_nonneg N])
  obtain ⟨q,hq,hq₁,hq₂⟩ := Nat.exists_prime_lt_and_le_two_mul (N/a)
    (Nat.div_pos hle ha).ne'
  have hqa : N < q*a := (Nat.div_lt_iff_lt_mul ha).mp hq₁
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hnq : q ∉ pins N := by
    intro hh
    have hpow : (q:ℝ)^4 ≤ N := by exact_mod_cast (mem_filter.mp hh).2.2
    have he := Real.log_le_log (by positivity) hpow
    have he' := Real.log_lt_log hn' (show (N:ℝ) < q*a by exact_mod_cast hqa)
    rw [Real.log_pow] at he
    rw [Real.log_mul hq'.ne' ha'.ne'] at he'
    norm_num at he
    linarith
  have hnqs : q ∉ S := fun h => hnq (hs h)
  apply realize (S := insert q S)
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hq
    · exact prime p hp
  · intro p
    rw [mem_insert]
    exact ⟨fun hp => ⟨hs hp,Or.inr hp⟩,fun ⟨hp,h⟩ =>
      h.resolve_left (fun he => hnq (he ▸ hp))⟩
  · rw [prod_insert hnqs]
    exact hqa
  · rw [prod_insert hnqs]
    exact (Nat.mul_le_mul_right a hq₂).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _))

theorem upper_label {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hs : S ⊆ pins N)
    (low : Real.log N < ∑ p ∈ S, wt p)
    (hi : (∑ p ∈ S, wt p) ≤ Real.log N + 1/2) :
    ∃ n ∈ carriers N, tag N n = S := by
  have prime : ∀ p ∈ S, Nat.Prime p := fun _ hp => prime_pin (hs hp)
  obtain ⟨ha,hl⟩ := prime_log prime
  have hn' : 0 < (N:ℝ) := by positivity
  have ha' : 0 < ((∏ p ∈ S, p : ℕ):ℝ) := by positivity
  apply realize prime (fun p => ⟨fun hp => ⟨hs hp,hp⟩, And.right⟩)
  · exact_mod_cast (Real.log_lt_log_iff hn' ha').mp (hl.symm ▸ low)
  · have hb : ((∏ p ∈ S, p : ℕ):ℝ) ≤ 2*N := by
      apply (Real.log_le_log_iff ha' (by positivity)).mp
      rw [Real.log_mul (by norm_num) hn'.ne',hl]
      linarith [Real.log_two_gt_d9]
    exact_mod_cast hb

end Label
end

noncomputable section
namespace Label
open Finset Polynomial
open scoped Classical

def mon (U A : Finset ℕ) (c : ℝ) : ℝ[X] :=
  if A ⊆ U then C (c/(U.card.descFactorial A.card : ℝ)) * descPochhammer ℝ A.card
  else 0

theorem mon_degree (U A : Finset ℕ) (c : ℝ) : (mon U A c).natDegree ≤ A.card := by
  unfold mon
  split
  · exact (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree ℝ _).le
  · simp

theorem mon_sum (U A : Finset ℕ) (c : ℝ) (k : ℕ) :
    (U.card.choose k : ℝ) * (mon U A c).eval (k:ℝ) =
    ∑ S ∈ U.powersetCard k, if A ⊆ S then c else 0 := by
  by_cases ha : A ⊆ U
  · rw [mon, ite_eq_left ha, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    by_cases h : A.card ≤ k
    · rw [← sum_filter, sum_const, nsmul_eq_mul,card_filter_powersetCard_subset _ _ _ ha h]
      have h₁ : 0 < (A.card.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
      have h₂ : 0 < (U.card.choose A.card:ℝ) := by
        exact_mod_cast Nat.choose_pos (card_le_card ha)
      have he := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_mul (n := U.card) h)
      simp only [Nat.cast_mul] at he ⊢
      field_simp
      linear_combination c * he
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), mul_zero, Nat.cast_zero, mul_zero,
        mul_zero,eq_comm]
      apply sum_eq_zero
      intro S hS
      exact ite_eq_right fun hh => h ((card_le_card hh).trans (mem_powersetCard.mp hS).2.le)
  · rw [mon, ite_eq_right ha,eval_zero, mul_zero,eq_comm]
    apply sum_eq_zero
    intro S hS
    exact ite_eq_right fun hh => ha (hh.trans (mem_powersetCard.mp hS).1)

def average (U : Finset ℕ) (J : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) : ℝ[X] :=
  ∑ A ∈ J, mon U A (c A)

theorem avg_eq (U : Finset ℕ) (J : Finset (Finset ℕ)) (c : Finset ℕ → ℝ) (k : ℕ) :
    (U.card.choose k : ℝ) * (average U J c).eval (k:ℝ) =
    ∑ S ∈ U.powersetCard k, form J c S := by
  rw [average, eval_finsetSum,mul_sum]
  simp_rw [mon_sum,form]
  exact sum_comm

theorem count_layers {U : Finset ℕ} {J : Finset (Finset ℕ)} {c : Finset ℕ → ℝ}
    {r : ℕ} (hd : ∀ A ∈ J, A.card ≤ r) (hzero : form J c ∅ = 1)
    (K : Finset ℕ) (hub : ∀ k ∈ K, k ≤ U.card)
    (hv : ∀ k ∈ K, ∀ S ⊆ U, S.card = k → form J c S = 0) : K.card ≤ r := by
  let p := average U J c
  have hp : p ≠ 0 := by
    intro he
    have ht := avg_eq U J c 0
    change (U.card.choose 0:ℝ) * p.eval _ = _ at ht
    simp [he,hzero] at ht
  have hs : (K.image (Nat.cast : ℕ → ℝ)).val ⊆ p.roots := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_val.mp hx)
    apply (mem_roots hp).mpr
    have h₁ : 0 < (U.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (hub k hk)
    apply (mul_eq_zero.mp (show (U.card.choose k:ℝ)*p.eval (k:ℝ) = 0 from ?_)).resolve_left h₁.ne'
    rw [show p = average U J c from rfl,avg_eq]
    exact sum_eq_zero fun S hS => hv k hk S (mem_powersetCard.mp hS).1 (mem_powersetCard.mp hS).2
  have hc := card_le_degree_of_subset_roots hs
  rw [card_image_of_injective _ Nat.cast_injective] at hc
  exact hc.trans (natDegree_sum_le_of_forall_le _ _ fun A ha =>
    (mon_degree _ _ _).trans (hd A ha))

end Label
end

-- Eliminating low layers and propagating zeros under exchanges.

noncomputable section
namespace Label.BT
open Finset

abbrev Bag := Finset ℕ
abbrev Eval := Bag → ℝ

def dif (A B : Bag) (F : Eval) : Eval := fun H => F (A ∪ H) - F (B ∪ H)

theorem dif_comm (A B C D : Bag) (F : Eval) :
    dif A B (dif C D F) = dif C D (dif A B F) := by
  funext H
  simp only [dif, union_left_comm C A, union_left_comm D A, union_left_comm C B,
    union_left_comm D B]
  linarith

/-- All iterated ordinary exchanges of the indicated order vanish at the given layer. -/
def Kill : ℕ → Bag → ℕ → Eval → Prop
  | 0, U, k, F => ∀ S ⊆ U, S.card = k → F S = 0
  | d+1, U, k, F => ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ l : ℕ, k = l+1 →
      Kill d (U \ {i,j}) l (dif {i} {j} F)

variable {U V A B C : Bag} {k l d : ℕ} {F G : Eval}

theorem Kill.zero (d : ℕ) (U : Bag) (k : ℕ) : Kill d U k (fun _ => 0) := by
  induction d generalizing U k with
  | zero => exact fun _ _ _ => rfl
  | succ d ih =>
    intro i _ j _ _ l _
    unfold dif
    simpa using ih (U \ {i,j}) l

theorem Kill.add (hf : Kill d U k F) (hg : Kill d U k G) :
    Kill d U k (fun S => F S + G S) := by
  induction d generalizing U k F G with
  | zero =>
    intro S hS hs
    simp only [hf S hS hs, hg S hS hs, add_zero]
  | succ d ih =>
    intro i hi j hj hij l hl
    convert ih (hf i hi j hj hij l hl) (hg i hi j hj hij l hl) using 1
    funext H
    unfold dif
    simp only
    linarith

theorem Kill.fixing (hf : Kill d U (k+C.card) F)
    (hc : C ⊆ U) (hv : V ⊆ U \ C) :
    Kill d V k (fun S => F (C ∪ S)) := by
  induction d generalizing U k V F with
  | zero =>
    intro S hs hs'
    have hsC : S ⊆ U \ C := hs.trans hv
    have hCS : Disjoint C S := disjoint_sdiff.mono_right hsC
    exact hf _ (union_subset hc (hsC.trans sdiff_subset))
      (by rw [card_union_of_disjoint hCS, hs', Nat.add_comm])
  | succ d ih =>
    intro i hi j hj hij l hl
    obtain ⟨hiu, hin⟩ := mem_sdiff.mp (hv hi)
    obtain ⟨hju, hjn⟩ := mem_sdiff.mp (hv hj)
    have hc' : C ⊆ U \ {i,j} := by
      intro x hx
      exact mem_sdiff.mpr ⟨hc hx, by simp; grind⟩
    have hv' : V \ {i,j} ⊆ (U \ {i,j}) \ C := by
      intro x hx
      obtain ⟨h, h'⟩ := mem_sdiff.mp hx
      obtain ⟨h₁, h₂⟩ := mem_sdiff.mp (hv h)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h₁,h'⟩,h₂⟩
    convert ih (hf i hiu j hju hij (l+C.card) (by omega)) hc' hv' using 1
    funext H
    simp only [dif, union_left_comm C]

theorem Kill.wide (hf : Kill (d+1) U (k+A.card) F) (ha : A ⊆ U) (hb : B ⊆ U)
    (hab : Disjoint A B) (hn : A.card = B.card) :
    Kill d (U \ (A ∪ B)) k (dif A B F) := by
  induction A using Finset.induction_on generalizing B k with
  | empty =>
    have he : B = ∅ := card_eq_zero.mp hn.symm
    subst B
    unfold dif
    simpa using Kill.zero d U k
  | @insert i A hi ih =>
    have hn' : A.card + 1 = B.card := by simpa [card_insert_of_notMem hi] using hn
    obtain ⟨j,hj⟩ : B.Nonempty := card_pos.mp (by omega)
    let C := B.erase j
    have hc : C ⊆ B := erase_subset j B
    have hC : insert j C = B := insert_erase hj
    have hac : A.card = C.card := by
      unfold C
      rw [card_erase_of_mem hj]
      omega
    have hia : i ∈ insert i A := mem_insert_self _ _
    have hja : j ∉ insert i A := fun h => disjoint_left.mp hab h hj
    have hne : i ≠ j := by rintro rfl; contradiction
    have hAU : A ⊆ U := (subset_insert i A).trans ha
    have hA : A ⊆ U \ {i,j} := by
      intro x hx
      exact mem_sdiff.mpr ⟨hAU hx, by simp at hja ⊢; grind⟩
    let V := U \ (insert i A ∪ B)
    have hv : V ⊆ (U \ {i,j}) \ A := by
      intro x hx
      simp [V] at hx ⊢
      grind
    have h₁ := (hf i (ha hia) j (hb hj) hne (k+A.card)
      (by rw [card_insert_of_notMem hi]; omega)).fixing hA hv
    have h₂ := ih (B := C) (k := k+1) (by
      rw [card_insert_of_notMem hi] at hf
      rwa [show k + 1 + A.card = k + (A.card + 1) by omega])
      hAU (hc.trans hb) (hab.mono (subset_insert i A) hc) hac
    have hjA : j ∉ A := fun h => hja (mem_insert_of_mem h)
    have hj' : ({j} : Bag) ⊆ U \ (A ∪ C) := by
      simp [C, hb hj, hjA]
    have hv' : V ⊆ (U \ (A ∪ C)) \ {j} := by
      intro x hx
      simp [V, C] at hx ⊢
      grind
    have h₃ : Kill d V k (fun S => dif A C F ({j} ∪ S)) :=
      Kill.fixing (by simpa using h₂) hj' hv'
    convert h₁.add h₃ using 1
    funext H
    unfold dif
    rw [← hC, ← singleton_union, ← singleton_union j, union_assoc, union_assoc,
      union_left_comm A {j}, union_left_comm C {j}]
    linarith

end Label.BT
end

noncomputable section
namespace Label.BT
open Finset

/-- Strict degree bound, expressed by differences of arbitrary disjoint blocks. -/
def Deg : ℕ → Bag → Eval → Prop
  | 0, U, F => ∀ S ⊆ U, F S = 0
  | r+1, U, F => ∀ A ⊆ U, ∀ B ⊆ U, Deg r (U \ (A ∪ B)) (dif A B F)

variable {U : Bag} {k r d : ℕ} {F G : Eval}

theorem Deg.zero (r : ℕ) (U : Bag) : Deg r U (fun _ => 0) := by
  induction r generalizing U with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    intro A _ B _
    unfold dif
    simpa using ih (U \ (A ∪ B))

theorem Deg.add (hf : Deg r U F) (hg : Deg r U G) : Deg r U (fun S => F S + G S) := by
  induction r generalizing U F G with
  | zero =>
    intro S hs
    simp only [hf S hs, hg S hs, add_zero]
  | succ r ih =>
    intro A ha B hb
    convert ih (hf A ha B hb) (hg A ha B hb) using 1
    funext H
    simp only [dif]
    linarith

theorem Deg.congr (hf : Deg r U F) (he : ∀ H ⊆ U, F H = G H) : Deg r U G := by
  induction r generalizing U F G with
  | zero =>
    intro S hs
    rw [← he S hs, hf S hs]
  | succ r ih =>
    intro A ha B hb
    apply ih (hf A ha B hb)
    intro H hh
    have hu := hh.trans sdiff_subset
    rw [dif, dif, he _ (union_subset ha hu), he _ (union_subset hb hu)]

private theorem test_union {T A E H : Bag} (ha : A ⊆ E) (hh : H ⊆ U \ E) :
    T ⊆ A ∪ H ↔ T \ E ⊆ H ∧ T ∩ E ⊆ A := by
  constructor
  · intro ht
    constructor
    · intro i hi
      obtain ⟨hit,hie⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (ht hit)).resolve_left (fun h => hie (ha h))
    · intro i hi
      obtain ⟨hit,hie⟩ := mem_inter.mp hi
      exact (mem_union.mp (ht hit)).resolve_right (fun h => (mem_sdiff.mp (hh h)).2 hie)
  · rintro ⟨ht,ht'⟩ i hi
    by_cases he : i ∈ E
    · exact mem_union_left _ (ht' (mem_inter.mpr ⟨hi,he⟩))
    · exact mem_union_right _ (ht (mem_sdiff.mpr ⟨hi,he⟩))

theorem Deg.monoTerm (T : Bag) (c : ℝ) (hr : T.card < r) :
    Deg r U (fun S => if T ⊆ S then c else 0) := by
  induction r generalizing T c U with
  | zero => omega
  | succ r ih =>
    intro A _ B _
    let E := A ∪ B
    have ha : A ⊆ E := subset_union_left
    have hb : B ⊆ E := subset_union_right
    by_cases ht : (T ∩ E).Nonempty
    · obtain ⟨x,hx⟩ := ht
      have hlt : (T \ E).card < r := by
        have hp : 0 < (E ∩ T).card := card_pos.mpr ⟨x, by rwa [inter_comm]⟩
        have he : (E ∩ T).card ≤ T.card := card_le_card inter_subset_right
        rw [card_sdiff]
        omega
      apply (ih (T \ E) ((if T ∩ E ⊆ A then c else 0) -
        (if T ∩ E ⊆ B then c else 0)) hlt).congr
      intro H hh
      simp only [dif, test_union ha hh, test_union hb hh]
      by_cases h : T \ E ⊆ H <;> simp [h]
    · apply (Deg.zero r _).congr
      intro H hh
      have he : T ∩ E = ∅ := not_nonempty_iff_eq_empty.mp ht
      simp only [dif, test_union ha hh, test_union hb hh, he, empty_subset, and_true, sub_self]

theorem Deg.poly (J : Finset Bag) (c : Bag → ℝ) (hj : ∀ T ∈ J, T.card < r)
    (he : ∀ S ⊆ U, F S = ∑ T ∈ J, if T ⊆ S then c T else 0) : Deg r U F := by
  suffices hp : Deg r U (fun S => ∑ T ∈ J, if T ⊆ S then c T else 0) from
    hp.congr (fun S hs => (he S hs).symm)
  clear he
  induction J using Finset.induction_on with
  | empty => simpa using Deg.zero r U
  | @insert T J ht ih =>
    have hh := Deg.add (Deg.monoTerm (U := U) T (c T) (hj T (mem_insert_self _ _)))
      (ih (fun i hi => hj i (mem_insert_of_mem hi)))
    simpa [sum_insert ht] using hh

/-- Deleting two elements preserves the layer parity and lowers strict degree by one. -/
theorem Deg.parity (hf : Deg r U F)
    (low : ∀ S ⊆ U, S.card % 2 = k % 2 → S.card < 2*r → F S = 0) :
    ∀ S ⊆ U, S.card % 2 = k % 2 → F S = 0 := by
  induction r generalizing U F with
  | zero => exact fun S hs _ => hf S hs
  | succ r ih =>
    intro S
    induction S using Finset.strongInductionOn with
    | _ S hs =>
      intro hu hp
      by_cases hl : S.card < 2*(r+1)
      · exact low S hu hp hl
      obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
      have hau : A ⊆ U := ha.trans hu
      have hG : Deg r (U \ A) (dif A ∅ F) := by
        simpa using hf A hau ∅ (empty_subset _)
      have hzero : ∀ T ⊆ U \ A, T.card % 2 = k % 2 → T.card < 2*r →
          dif A ∅ F T = 0 := by
        intro T ht ht' ht''
        have hu' := ht.trans sdiff_subset
        have hct : (A ∪ T).card = 2 + T.card := by
          rw [card_union_of_disjoint (disjoint_sdiff.mono_right ht), hc]
        simp only [dif, empty_union, low T hu' ht' (by omega),
          low (A ∪ T) (union_subset hau hu') (by omega) (by omega), sub_zero]
      have hpar : (S \ A).card % 2 = k % 2 := by
        rw [card_sdiff_of_subset ha]
        omega
      have hres := ih hG hzero (S \ A) (sdiff_subset_sdiff hu (Subset.refl _)) hpar
      have hrest := hs (S \ A) (sdiff_ssubset ha (card_pos.mp (by omega)))
        (sdiff_subset.trans hu) hpar
      simpa [dif, union_sdiff_of_subset ha, hrest] using hres

theorem low_kill (hf : Deg (d+r) U F)
    (low : ∀ S ⊆ U, d ≤ S.card → S.card % 2 = k % 2 → S.card < d + 2*r → F S = 0) :
    Kill d U k F := by
  induction d generalizing U F k with
  | zero =>
    rw [Nat.zero_add] at hf
    intro S hs hs'
    exact hf.parity (k := k) (fun T ht h n => low T ht (by omega) h (by omega))
      S hs (by omega)
  | succ d ih =>
    intro i hi j hj _ l he
    rw [Nat.succ_add] at hf
    have hA : ({i} : Bag) ⊆ U := singleton_subset_iff.mpr hi
    have hB : ({j} : Bag) ⊆ U := singleton_subset_iff.mpr hj
    apply ih (by simpa only [singleton_union] using hf {i} hA {j} hB)
    intro S hs hn hp hlo
    have hs' := hs.trans sdiff_subset
    have ha : i ∉ S := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
    have hb : j ∉ S := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
    have hca := card_insert_of_notMem ha
    have hcb := card_insert_of_notMem hb
    rw [dif, singleton_union, singleton_union,
      low _ (insert_subset hi hs') (by omega) (by omega) (by omega),
      low _ (insert_subset hj hs') (by omega) (by omega) (by omega), sub_zero]

end Label.BT
end

noncomputable section
namespace Label.BT
open Finset

variable {U V S T : Bag} {k : ℕ} {F : Eval}

theorem avail {E : Bag} (h : k + E.card ≤ U.card) :
    ∃ H ⊆ U \ E, H.card = k :=
  exists_subset_card_eq (by have := le_card_sdiff E U; omega)

/-- A layer is connected by individual exchanges. -/
theorem Kill.constant (hf : Kill 1 U k F) (hs : S ⊆ U) (ht : T ⊆ U)
    (hs' : S.card = k) (ht' : T.card = k) : F S = F T := by
  generalize he : (S \ T).card = n
  induction n generalizing S with
  | zero =>
    have hst := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)
    rw [eq_of_subset_of_card_le hst (by omega)]
  | succ n ih =>
    have he' : (T \ S).card = n+1 := by
      rw [card_sdiff, inter_comm, ht']
      rwa [card_sdiff, hs'] at he
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (S \ T).card by omega)
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (T \ S).card by omega)
    obtain ⟨his,hit⟩ := mem_sdiff.mp hi
    obtain ⟨hjt,hjs⟩ := mem_sdiff.mp hj
    have hij : i ≠ j := by rintro rfl; contradiction
    let W := S.erase i
    have hw : W ⊆ U \ {i,j} := by
      intro x hx
      obtain ⟨hne,hxs⟩ := mem_erase.mp hx
      exact mem_sdiff.mpr ⟨hs hxs, by simp; grind⟩
    have hw' : k = W.card + 1 := by rw [← hs']; exact (card_erase_add_one his).symm
    have hdiff := hf i (hs his) j (ht hjt) hij W.card hw' W hw rfl
    have hF : F S = F (insert j W) := by
      simpa only [dif, singleton_union, W, insert_erase his, sub_eq_zero] using hdiff
    rw [hF]
    apply ih (insert_subset (ht hjt) (hw.trans sdiff_subset))
    · rw [card_insert_of_notMem (show j ∉ W from fun h => hjs (mem_erase.mp h).2), ← hw']
    · have hh : insert j W \ T = (S \ T).erase i := by
        ext x
        by_cases e : x = j
        · simp [e, hjt]
        simp [W, e, and_assoc]
      rw [hh, card_erase_of_mem hi, he]
      omega

private theorem dif_constant {a b : ℕ} (hf : Kill 2 U (k+1) F)
    (ha : a ∈ U) (hb : b ∈ U)
    (hs : S ⊆ U \ {a,b}) (ht : T ⊆ U \ {a,b})
    (hs' : S.card = k) (ht' : T.card = k) :
    dif {a} {b} F S = dif {a} {b} F T := by
  by_cases he : a = b
  · simp [dif, he]
  exact (hf a ha b hb he k rfl).constant hs ht hs' ht'

/-- Vanishing second exchanges give a linear function up to an additive constant on the layer. -/
theorem affine (hf : Kill 2 U (k+1) F) (hu : k + 3 ≤ U.card) :
    ∃ f : ℕ → ℝ, Kill 1 U (k+1) (fun S => F S - ∑ i ∈ S, f i) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  have ex (i : ℕ) : ∃ H ⊆ U \ {i,a}, H.card = k := by
    apply avail
    have hs : (insert i ({a} : Bag)).card ≤ 2 := by simpa using card_insert_le i {a}
    omega
  choose H hH hcard using ex
  let f : ℕ → ℝ := fun i => dif {i} {a} F (H i)
  have rep (i : ℕ) (hi : i ∈ U) (T : Bag) (ht : T ⊆ U \ {i,a}) (hc : T.card = k) :
      f i = dif {i} {a} F T := dif_constant hf hi ha (hH i) ht (hcard i) hc
  refine ⟨f, ?_⟩
  intro i hi j hj _ l hl S hs hS
  have hsk : S.card = k := by omega
  obtain ⟨T,ht,hc⟩ : ∃ T ⊆ U \ {i,j,a}, T.card = k := by
    apply avail
    have hj2 : (insert j ({a} : Bag)).card ≤ 2 := by simpa using card_insert_le j {a}
    have hi3 := card_insert_le i ({j,a} : Bag)
    omega
  have hti : T ⊆ U \ {i,a} :=
    ht.trans (sdiff_subset_sdiff (Subset.refl _) (insert_subset_insert i (subset_insert j _)))
  have htj : T ⊆ U \ {j,a} :=
    ht.trans (sdiff_subset_sdiff (Subset.refl _) (subset_insert i _))
  have htij : T ⊆ U \ {i,j} :=
    ht.trans (sdiff_subset_sdiff (Subset.refl _) (insert_subset_insert i
      (singleton_subset_iff.mpr (mem_insert_self _ _))))
  have h₁ := rep i hi T hti hc
  have h₂ := rep j hj T htj hc
  have h₃ := dif_constant hf hi hj hs htij hsk hc
  have his : i ∉ S := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
  have hjs : j ∉ S := fun h => (mem_sdiff.mp (hs h)).2 (by simp)
  simp only [dif, singleton_union, sum_insert his, sum_insert hjs] at h₁ h₂ h₃ ⊢
  linarith

end Label.BT
end

noncomputable section
namespace Label.BT
open Finset

def Rig (U : Bag) (w : ℕ → ℝ) (h : ℝ) (t d : ℕ) : Prop :=
  ∀ E ⊆ U, E.card ≤ 4*t*d → ∀ f : ℕ → ℝ,
    (∀ A ⊆ U \ E, ∀ B ⊆ U \ E, Disjoint A B → A.card = B.card → A.card ≤ 2*t →
      |(∑ i ∈ A, w i) - (∑ i ∈ B, w i)| ≤ h → ∑ i ∈ A, f i = ∑ i ∈ B, f i) →
      ∀ a ∈ U \ E, ∀ b ∈ U \ E, f a = f b

def BalancedZero (U : Bag) (w : ℕ → ℝ) (h : ℝ) (t k d : ℕ) (F : Eval) : Prop :=
  ∀ A ⊆ U, ∀ B ⊆ U, Disjoint A B → A.card = B.card → A.card ≤ 2*t →
    |(∑ i ∈ A, w i) - (∑ i ∈ B, w i)| ≤ h →
      Kill d (U \ (A ∪ B)) (k - A.card) (dif A B F)

variable {U E : Bag} {w : ℕ → ℝ} {h : ℝ} {k t d : ℕ} {F : Eval}

theorem cut (U E A : Bag) : (U \ E) \ A = U \ (E ∪ A) := by
  ext i
  simp [and_assoc]

theorem Rig.restrict (hr : Rig U w h t (d+1)) (he : E ⊆ U) (hn : E.card ≤ 4*t) :
    Rig (U \ E) w h t d := by
  intro A ha hn'
  rw [cut]
  apply hr (E ∪ A) (union_subset he (ha.trans sdiff_subset))
  have hc := card_union_le E A
  rw [Nat.mul_succ]
  omega

private theorem rigid_base (hu : k + 4*t + 10 ≤ U.card) (hk : 2*t + 1 ≤ k)
    (hr : Rig U w h t 1) (hf : Kill 2 U k F) (hb : BalancedZero U w h t k 0 F) :
    Kill 1 U k F := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨f, hconst⟩ := affine hf (by omega)
    have hrig := hr ∅ (empty_subset _) (by simp) f
    rw [sdiff_empty] at hrig
    have hall : ∀ i ∈ U, ∀ j ∈ U, f i = f j := by
      apply hrig
      intro A ha B hb' hab hn hw hw'
      have hsize := card_union_le A B
      obtain ⟨S,hs,hc⟩ : ∃ S ⊆ U \ (A ∪ B), S.card = k+1 - A.card := avail (by omega)
      have h₁ : Disjoint A S := disjoint_sdiff.mono subset_union_left hs
      have h₂ : Disjoint B S := disjoint_sdiff.mono subset_union_right hs
      have hz := hb A ha B hb' hab hn hw hw' S hs hc
      have hsU := hs.trans sdiff_subset
      have he := hconst.constant (union_subset ha hsU) (union_subset hb' hsU)
        (by rw [card_union_of_disjoint h₁]; omega)
        (by rw [card_union_of_disjoint h₂]; omega)
      simp only [sum_union h₁, sum_union h₂] at he
      unfold dif at hz
      linarith
    intro i hi j hj hij l hl S hs hc
    have hz := hconst i hi j hj hij l hl S hs hc
    have his : i ∉ S := fun m => (mem_sdiff.mp (hs m)).2 (by simp)
    have hjs : j ∉ S := fun m => (mem_sdiff.mp (hs m)).2 (by simp)
    simp only [dif, singleton_union, sum_insert his, sum_insert hjs, hall i hi j hj] at hz ⊢
    linarith

/-- Commute a free exchange past the balanced one, and use rigidity at the linear layer. -/
theorem rigid_step (ht : 1 ≤ t) (hu : 4*t*(d+1) + k + 4*t + 10 ≤ U.card)
    (hk : 2*t*(d+1) + 1 ≤ k) (hr : Rig U w h t (d+1)) (hf : Kill (d+2) U k F)
    (hb : BalancedZero U w h t k d F) : Kill (d+1) U k F := by
  induction d generalizing U k F with
  | zero =>
    simp only [Nat.zero_add, Nat.mul_one] at hk hu
    exact rigid_base (by omega) hk hr hf hb
  | succ d ih =>
    intro i hi j hj hij l hl
    have he : ({i,j} : Bag) ⊆ U := insert_subset hi (singleton_subset_iff.mpr hj)
    have hn : ({i,j} : Bag).card ≤ 2 := by simpa using card_insert_le i {j}
    have hu' := card_sdiff_add_card_eq_card he
    rw [Nat.mul_succ] at hk hu
    refine ih (by omega) (by omega) (hr.restrict he (by omega)) (hf i hi j hj hij l hl) ?_
    intro A ha B hb' hab hn' hw hw'
    have hAB := union_subset ha hb'
    have hdis : Disjoint ({i,j} : Bag) (A ∪ B) := disjoint_sdiff.mono_right hAB
    have hi' : i ∈ U \ (A ∪ B) :=
      mem_sdiff.mpr ⟨hi, disjoint_left.mp hdis (by simp)⟩
    have hj' : j ∈ U \ (A ∪ B) :=
      mem_sdiff.mpr ⟨hj, disjoint_left.mp hdis (by simp)⟩
    have heq : k - A.card = l - A.card + 1 := by omega
    have hh := hb A (ha.trans sdiff_subset) B (hb'.trans sdiff_subset)
      hab hn' hw hw' i hi' j hj' hij _ heq
    rw [cut, union_comm (A ∪ B), dif_comm] at hh
    rwa [cut]

end Label.BT
end

noncomputable section
namespace Label.BT
open Finset

def Fill (U : Bag) (w : ℕ → ℝ) (X : ℝ) (t k d : ℕ) : Prop :=
  ∀ E ⊆ U, E.card ≤ 4*t*d → ∀ C ⊆ E, C.card ≤ 2*t*d →
    ∃ H ⊆ U \ E, H.card + C.card = k ∧
      |(∑ i ∈ C, w i) + (∑ i ∈ H, w i) - X| ≤ 1/10

def Shell (U : Bag) (w : ℕ → ℝ) (h X : ℝ) (k d : ℕ) (F : Eval) : Prop :=
  ∀ S ⊆ U, S.card = k → |(∑ i ∈ S, w i) - X| ≤ 1/10 + d*h → F S = 0

variable {U A B : Bag} {w : ℕ → ℝ} {h X : ℝ} {k t d : ℕ} {F : Eval}

theorem Fill.restrict (hf : Fill U w X t k (d+1)) (ha : A ⊆ U) (hb : B ⊆ U)
    (hn : A.card = B.card) (hw : A.card ≤ 2*t) :
    Fill (U \ (A ∪ B)) w (X - ∑ i ∈ A, w i) t (k-A.card) d := by
  intro E he hen C hc hcn
  have hAC : Disjoint A C := disjoint_sdiff.mono subset_union_left (hc.trans he)
  have he' := union_subset (union_subset ha hb) (he.trans sdiff_subset)
  have hen' : ((A ∪ B) ∪ E).card ≤ 4*t*(d+1) := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) E
    rw [Nat.mul_succ]
    omega
  have hc' : A ∪ C ⊆ (A ∪ B) ∪ E :=
    union_subset (subset_union_left.trans subset_union_left) (hc.trans subset_union_right)
  have hcn' : (A ∪ C).card ≤ 2*t*(d+1) := by
    rw [card_union_of_disjoint hAC, Nat.mul_succ]
    omega
  obtain ⟨H,hH,hk,hx⟩ := hf _ he' hen' _ hc' hcn'
  rw [card_union_of_disjoint hAC] at hk
  rw [sum_union hAC] at hx
  rw [cut]
  refine ⟨H,hH,by omega,?_⟩
  rw [abs_le] at hx ⊢
  constructor <;> linarith

theorem Shell.restrict (hf : Shell U w h X k (d+1) F) (ha : A ⊆ U) (hb : B ⊆ U)
    (hn : A.card = B.card) (hk : A.card ≤ k)
    (hbal : |(∑ i ∈ A, w i) - (∑ i ∈ B, w i)| ≤ h) :
    Shell (U \ (A ∪ B)) w h (X - ∑ i ∈ A, w i) (k-A.card) d (dif A B F) := by
  intro S hs hc hx
  have hs' := hs.trans sdiff_subset
  have hAS : Disjoint A S := disjoint_sdiff.mono subset_union_left hs
  have hBS : Disjoint B S := disjoint_sdiff.mono subset_union_right hs
  have hpos := (abs_nonneg _).trans hbal
  rw [abs_le] at hbal hx
  have h₁ : F (A ∪ S) = 0 := by
    apply hf _ (union_subset ha hs') (by rw [card_union_of_disjoint hAS]; omega)
    rw [sum_union hAS, abs_le, Nat.cast_succ, add_mul, one_mul]
    constructor <;> linarith
  have h₂ : F (B ∪ S) = 0 := by
    apply hf _ (union_subset hb hs') (by rw [card_union_of_disjoint hBS]; omega)
    rw [sum_union hBS, abs_le, Nat.cast_succ, add_mul, one_mul]
    constructor <;> linarith
  rw [dif, h₁, h₂, sub_zero]

/-- Keep the first side of each exchange for the centre of the shell.
Its radius loses at most one tolerance at each recursion. -/
theorem step (ht : 1 ≤ t) (hu : 4*t*d + k + 4*t + 10 ≤ U.card)
    (hk : 2*t*d + 1 ≤ k) (hr : Rig U w h t d) (hfill : Fill U w X t k d)
    (hs : Shell U w h X k d F) (hf : Kill (d+1) U k F) : Kill d U k F := by
  induction d generalizing U k F X with
  | zero =>
    obtain ⟨H,hH,hc,hx⟩ := hfill ∅ (empty_subset _) (by simp) ∅ (empty_subset _) (by simp)
    simp only [sdiff_empty, card_empty, Nat.add_zero, sum_empty, zero_add] at hH hc hx
    have hz := hs H hH hc (by simpa using hx)
    intro S hu' hc'
    exact (hf.constant hu' hH hc' hc).trans hz
  | succ d ih =>
    apply rigid_step ht hu hk hr hf
    intro A ha B hb hab hn hw hw'
    have he := union_subset ha hb
    have hsize : (A ∪ B).card ≤ 4*t := by have := card_union_le A B; omega
    have hU := card_sdiff_add_card_eq_card he
    rw [Nat.mul_succ] at hu hk
    have hle : A.card ≤ k := by omega
    have hf' : Kill (d+1) (U \ (A ∪ B)) (k-A.card) (dif A B F) := by
      apply Kill.wide _ ha hb hab hn
      rwa [Nat.sub_add_cancel hle]
    exact ih (by omega) (by omega) (hr.restrict he hsize) (hfill.restrict ha hb hn hw)
      (hs.restrict ha hb hn hle hw') hf'

theorem descend (hh : 0 < h) (ht : 1 ≤ t) (hu : 4*t*d + k + 4*t + 10 ≤ U.card)
    (hk : 2*t*d + 1 ≤ k) (hr : Rig U w h t d) (hfill : Fill U w X t k d)
    (hs : Shell U w h X k d F) (hf : Kill (d+1) U k F) : Kill 0 U k F := by
  induction d with
  | zero => exact step ht hu hk hr hfill hs hf
  | succ d ih =>
    have hf' := step ht hu hk hr hfill hs hf
    have h₁ := Nat.mul_le_mul_left (4*t) (Nat.le_succ d)
    have h₂ := Nat.mul_le_mul_left (2*t) (Nat.le_succ d)
    rw [Nat.mul_succ] at hu hk
    refine ih (by omega) (by omega) ?_ ?_ ?_ hf'
    · exact fun E he hn => hr E he (hn.trans h₁)
    · exact fun E he hn C hc hm => hfill E he (hn.trans h₁) C hc (hm.trans h₂)
    · intro S hS hc hx
      apply hs S hS hc
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith

end Label.BT
end

noncomputable section
namespace Label
open Finset

theorem propagate (U : Finset ℕ) (w : ℕ → ℝ) (F : Finset ℕ → ℝ)
    (r L D k t : ℕ) (h X : ℝ)
    (ht : 1 ≤ t) (hh : 0 < h) (hdh : D*h ≤ 1/10)
    (hu : 4*t*D + k + 4*t + 10 ≤ U.card)
    (hk : k % 2 = 0) (hdk : 2*t*D + 1 ≤ k) (hL : 2*r + 2 ≤ L + D)
    (poly : ∃ (J : Finset (Finset ℕ)) (c : Finset ℕ → ℝ),
      (∀ A ∈ J, A.card ≤ r) ∧ ∀ S ⊆ U, F S = ∑ A ∈ J, if A ⊆ S then c A else 0)
    (low : ∀ S ⊆ U, S.Nonempty → S.card % 2 = 0 → S.card ≤ L → F S = 0)
    (shell : ∀ S ⊆ U, S.card = k → X < ∑ i ∈ S, w i →
      ∑ i ∈ S, w i ≤ X + 1/2 → F S = 0)
    (fill : ∀ E ⊆ U, E.card ≤ 4*t*D → ∀ C ⊆ E, C.card ≤ 2*t*D →
      ∃ H ⊆ U \ E, H.card + C.card = k ∧
        |(∑ i ∈ C, w i) + (∑ i ∈ H, w i) - (X + 1/4)| ≤ 1/10)
    (rigid : ∀ E ⊆ U, E.card ≤ 4*t*D → ∀ f : ℕ → ℝ,
      (∀ A ⊆ U \ E, ∀ B ⊆ U \ E, Disjoint A B → A.card = B.card → A.card ≤ 2*t →
        |(∑ i ∈ A, w i) - (∑ i ∈ B, w i)| ≤ h → ∑ i ∈ A, f i = ∑ i ∈ B, f i) →
        ∀ a ∈ U \ E, ∀ b ∈ U \ E, f a = f b) :
    ∀ S ⊆ U, S.card = k → F S = 0 := by
  obtain ⟨J,c,hJ,hc⟩ := poly
  have hd : BT.Deg ((D+1) + (r-D)) U F := by
    apply BT.Deg.poly J c _ hc
    intro A ha
    have := hJ A ha
    omega
  have hkill : BT.Kill (D+1) U k F := by
    apply BT.low_kill hd
    intro S hs hn hp hm
    exact low S hs (card_pos.mp (by omega)) (by omega) (by omega)
  have hshell : BT.Shell U w h (X+1/4) k D F := by
    intro S hs hn hw
    rw [abs_le] at hw
    exact shell S hs hn (by linarith) (by linarith)
  exact BT.descend hh ht hu hdk rigid fill hshell hkill

end Label
end

-- Filling an interval and proving rigidity from small differences.

noncomputable section
namespace Label
open Finset
open scoped Classical

-- Uniform coverage after removing an arbitrary finite set.
structure Windows (U : Finset ℕ) (w : ℕ → ℝ) (l r : ℝ) (M : ℕ) : Prop where
  bounds : ∀ i ∈ U, l ≤ w i ∧ w i ≤ r
  pick : ∀ E : Finset ℕ, E.card ≤ M → ∀ x : ℝ, l ≤ x → x ≤ r →
    ∃ a ∈ U \ E, |w a - x| ≤ 1/25

variable {U : Finset ℕ} {w : ℕ → ℝ} {l r : ℝ} {M : ℕ}

-- Each new point corrects the previous error, so the bound is independent of n.
theorem Windows.approx (W : Windows U w l r M) (E : Finset ℕ) (x : ℝ)
    (hl : l + 1/25 ≤ x) (hr : x ≤ r - 1/25)
    (n : ℕ) (hc : E.card + n ≤ M) :
    ∃ H ⊆ U \ E, H.card = n ∧ |(∑ i ∈ H, w i) - n*x| ≤ 1/25 := by
  induction n with
  | zero => exact ⟨∅,empty_subset _,by simp,by norm_num⟩
  | succ n ih =>
    obtain ⟨H,hH,hn,he⟩ := ih (by omega)
    rw [abs_le] at he
    have hc' : (E ∪ H).card ≤ M := (card_union_le _ _).trans (by omega)
    obtain ⟨a,ha,hx⟩ := W.pick (E ∪ H) hc' (x - ((∑ i ∈ H, w i)-n*x))
      (by linarith) (by linarith)
    rw [mem_sdiff,mem_union,not_or] at ha
    refine ⟨insert a H,insert_subset (mem_sdiff.mpr ⟨ha.1,ha.2.1⟩) hH,
      by rw [card_insert_of_notMem ha.2.2,hn], ?_⟩
    rw [sum_insert ha.2.2,Nat.cast_succ,show
      w a + (∑ i ∈ H, w i) - ((n:ℝ) + 1)*x = w a - (x - ((∑ i ∈ H, w i)-n*x)) by ring]
    exact hx

theorem Windows.connect (W : Windows U w l r M) (E : Finset ℕ) (hc : E.card ≤ M)
    (f : ℕ → ℝ)
    (same : ∀ a ∈ U \ E, ∀ b ∈ U \ E, |w a - w b| ≤ 2 → f a = f b) :
    ∀ a ∈ U \ E, ∀ b ∈ U \ E, f a = f b := by
  have step (n : ℕ) : ∀ a ∈ U \ E, ∀ b ∈ U \ E, |w a - w b| ≤ n → f a = f b := by
    induction n with
    | zero =>
      intro a ha b hb he
      exact same a ha b hb (he.trans (by norm_num))
    | succ n ih =>
      intro a ha b hb he
      by_cases h : |w a - w b| ≤ 2
      · exact same a ha b hb h
      have h₁ := W.bounds a (mem_sdiff.mp ha).1
      have h₂ := W.bounds b (mem_sdiff.mp hb).1
      rw [Nat.cast_succ,abs_le] at he
      rw [abs_le,not_and_or] at h
      rcases h with h|h
      · obtain ⟨c,hc',he'⟩ := W.pick E hc (w a + 3/2) (by linarith) (by linarith)
        rw [abs_le] at he'
        exact (same a ha c hc' (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
          (ih c hc' b hb (abs_le.mpr ⟨by linarith,by linarith⟩))
      · obtain ⟨c,hc',he'⟩ := W.pick E hc (w a - 3/2) (by linarith) (by linarith)
        rw [abs_le] at he'
        exact (same a ha c hc' (abs_le.mpr ⟨by linarith,by linarith⟩)).trans
          (ih c hc' b hb (abs_le.mpr ⟨by linarith,by linarith⟩))
  intro a ha b hb
  obtain ⟨n,hn⟩ := exists_nat_gt |w a - w b|
  exact step n a ha b hb hn.le

end Label
end

noncomputable section
namespace Label
open Finset
open scoped Classical

def balanced (V : Finset ℕ) (w f : ℕ → ℝ) (t : ℕ) (h : ℝ) : Prop :=
  ∀ A ⊆ V, ∀ B ⊆ V, Disjoint A B → A.card = B.card → A.card ≤ 2*t →
  |(∑ i ∈ A, w i) - (∑ i ∈ B, w i)| ≤ h → ∑ i ∈ A, f i = ∑ i ∈ B, f i

def fine (U : Finset ℕ) (w : ℕ → ℝ) (t M : ℕ) (h : ℝ) : Prop :=
  ∀ E : Finset ℕ, E.card ≤ M → ∀ v : ℝ, |v| ≤ 2 →
    ∃ A B : Finset ℕ, A ⊆ U \ E ∧ B ⊆ U \ E ∧ A.card = t ∧ B.card = t ∧
      Disjoint A B ∧ |(∑ i ∈ A, w i) - (∑ i ∈ B, w i) - v| ≤ h/10

variable {U E A B C D : Finset ℕ} {w f : ℕ → ℝ} {t M : ℕ} {h l r : ℝ}

theorem bridge (hf : balanced (U \ E) w f t h)
    (ha : A ⊆ U \ E) (hb : B ⊆ U \ E) (hab : Disjoint A B)
    (hc : C ⊆ U \ (E ∪ (A ∪ B))) (hd : D ⊆ U \ (E ∪ (A ∪ B))) (hcd : Disjoint C D)
    (hab' : A.card = B.card) (ht : A.card ≤ t) (hc' : C.card = t) (hd' : D.card = t)
    (he : |((∑ i ∈ A, w i) - (∑ i ∈ B, w i)) - ((∑ i ∈ C, w i) - (∑ i ∈ D, w i))| ≤ h)
    (hz : ∑ i ∈ C, f i = ∑ i ∈ D, f i) : ∑ i ∈ A, f i = ∑ i ∈ B, f i := by
  have split {S : Finset ℕ} (hs : S ⊆ U \ (E ∪ (A ∪ B))) :
      S ⊆ U \ E ∧ Disjoint A S ∧ Disjoint B S := by
    have h₁ (i) (hi : i ∈ S) : i ∈ U ∧ i ∉ E ∧ i ∉ A ∧ i ∉ B := by
      simpa only [mem_sdiff,mem_union,not_or] using hs hi
    exact ⟨fun i hi => mem_sdiff.mpr ⟨(h₁ i hi).1,(h₁ i hi).2.1⟩,
      disjoint_left.mpr fun i hi hj => (h₁ i hj).2.2.1 hi,
      disjoint_left.mpr fun i hi hj => (h₁ i hj).2.2.2 hi⟩
  obtain ⟨hcu,hac,hbc⟩ := split hc
  obtain ⟨hdu,had,hbd⟩ := split hd
  have hdis : Disjoint (A ∪ D) (B ∪ C) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hab,hac⟩,
      disjoint_union_right.mpr ⟨hbd.symm,hcd.symm⟩⟩
  have e := hf (A ∪ D) (union_subset ha hdu) (B ∪ C) (union_subset hb hcu) hdis
    (by rw [card_union_of_disjoint had,card_union_of_disjoint hbc,hab',hd',hc'])
    (by rw [card_union_of_disjoint had,hd'];omega)
    (by rw [sum_union had,sum_union hbc,abs_le];rw [abs_le] at he; constructor <;> linarith)
  rw [sum_union had,sum_union hbc,hz] at e
  exact add_right_cancel e

lemma reduce_step {v : ℝ} (n : ℕ) (hh : 0 < h) (hv : |v| ≤ 2)
    (hn : |v| ≤ (↑n+1)*h/2) :
    ∃ u : ℝ, |u| ≤ 2 ∧ |u| ≤ n*h/2 ∧ |v-u| ≤ h/2 := by
  have hp : 0 ≤ (n:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh.le
  by_cases hv' : |v| ≤ h/2
  · exact ⟨0,by norm_num,by rw [abs_zero];linarith,by simpa using hv'⟩
  rw [abs_le] at hv hn
  rw [abs_le,not_and_or] at hv'
  rcases hv' with hv'|hv'
  · refine ⟨v + h/2,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  · refine ⟨v - h/2,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

end Label
end

noncomputable section
namespace Label
open Finset
open scoped Classical

variable {U E : Finset ℕ} {w f : ℕ → ℝ} {t M : ℕ} {h l r : ℝ}

-- The attainable differences have arbitrarily fine steps, even after
-- excluding all points already in the construction.
theorem zero_steps (W : fine U w t M h) (hh : 0 < h)
    (hs : E.card + 2*t ≤ M) (hf : balanced (U \ E) w f t h)
    (n : ℕ) (v : ℝ) (hv : |v| ≤ 2) (hn : |v| ≤ n*h/2) (A B : Finset ℕ)
    (ha : A ⊆ U \ E) (hb : B ⊆ U \ E) (ha' : A.card = t) (hb' : B.card = t)
    (hab : Disjoint A B) (he : |(∑ i ∈ A, w i) - (∑ i ∈ B, w i) - v| ≤ h/10) :
    ∑ i ∈ A, f i = ∑ i ∈ B, f i := by
  induction n generalizing v A B with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_div,abs_le] at hn
    apply hf A ha B hb hab (ha'.trans hb'.symm) (by omega)
    rw [abs_le] at he ⊢
    constructor <;> linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨u,hu,hun,huv⟩ := reduce_step n hh hv hn
    have hc : (E ∪ (A ∪ B)).card ≤ M := by
      rw [← ha'] at hs
      exact (card_union_le _ _).trans (by rw [card_union_of_disjoint hab];omega)
    obtain ⟨C,D,hc',hd',hc₁,hd₁,hcd,hval⟩ := W _ hc u hu
    apply bridge hf ha hb hab hc' hd' hcd (ha'.trans hb'.symm) ha'.le hc₁ hd₁
    · rw [abs_le] at he huv hval ⊢
      constructor <;> linarith
    · have hs' : U \ (E ∪ (A ∪ B)) ⊆ U \ E := by
        intro i hi
        simp only [mem_sdiff,mem_union,not_or] at hi ⊢
        exact ⟨hi.1,hi.2.1⟩
      exact ih u hu hun C D (hc'.trans hs') (hd'.trans hs') hc₁ hd₁ hcd hval

theorem rigidity (X : Windows U w l r M) (W : fine U w t M h)
    (ht : 1 ≤ t) (hh : 0 < h) (hs : E.card + 2*t ≤ M)
    (hf : balanced (U \ E) w f t h) :
    ∀ a ∈ U \ E, ∀ b ∈ U \ E, f a = f b := by
  apply X.connect E (by omega)
  intro a ha b hb hab
  by_cases eq : a = b
  · rw [eq]
  have hc : (E ∪ ({a} ∪ {b} : Finset ℕ)).card ≤ M := (card_union_le _ _).trans (by
    rw [card_union_of_disjoint (by simpa using eq),card_singleton,card_singleton]
    omega)
  obtain ⟨C,D,hc',hd',hc₁,hd₁,hcd,hval⟩ := W _ hc _ hab
  have sub : U \ (E ∪ ({a} ∪ {b} : Finset ℕ)) ⊆ U \ E := by
    intro i hi
    simp only [mem_sdiff,mem_union,not_or] at hi ⊢
    exact ⟨hi.1,hi.2.1⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (4/h)
  have hn' : |w a - w b| ≤ n*h/2 := by linarith [(div_lt_iff₀ hh).mp hn]
  have hz := zero_steps W hh hs hf n _ hab hn' C D (hc'.trans sub) (hd'.trans sub)
    hc₁ hd₁ hcd hval
  have he := bridge hf (singleton_subset_iff.mpr ha) (singleton_subset_iff.mpr hb)
    (by simpa using eq) hc' hd' hcd (by simp) (by simpa using ht) hc₁ hd₁
    (by rw [sum_singleton,sum_singleton,abs_sub_comm];linarith) hz
  simpa using he

end Label
end

-- Counting the additional layers and proving a finite obstruction.

noncomputable section
namespace Label
open Finset
open scoped Classical

structure Scale (t : ℕ) (δ W u : ℝ) : Prop where
  tpos : 1000 ≤ t
  tiny : t*δ ≤ 1/1000
  dpos : 0 < δ
  dsmall : δ ≤ 1/1000
  wpos : 0 < W
  ubig : 10*t + 100 ≤ u
  dw : 100 ≤ δ*W
  du : 1000 ≤ δ*u

def floorCap (δ u : ℝ) : ℕ := ⌊(3/4 - 3/4*δ)*u⌋₊
def loft (δ u : ℝ) (k : ℕ) : Prop := (1-19/20*δ)*u ≤ k ∧ (k:ℝ) ≤ (1-δ/20)*u

variable {t k r : ℕ} {δ W u : ℝ}

theorem Scale.up (s : Scale t δ W u) : 1 ≤ u := by linarith [s.ubig,Nat.cast_nonneg (α := ℝ) t]

theorem Scale.margins (s : Scale t δ W u) (hr : r/u ≤ 3/8 + δ/100) :
    2*r + 2 ≤ floorCap δ u + ⌊δ*u⌋₊ := by
  have hu := s.up
  have hv := (div_le_iff₀ (by linarith : 0 < u)).mp hr
  unfold floorCap
  have hl := Nat.lt_floor_add_one ((3/4-3/4*δ)*u)
  have hm := Nat.lt_floor_add_one (δ*u)
  exact_mod_cast (show 2*(r:ℝ) + 2 ≤ (⌊(3/4-3/4*δ)*u⌋₊:ℝ) + (⌊δ*u⌋₊:ℝ) from
    by linarith [s.du])

theorem Scale.width (s : Scale t δ W u) :
    (2:ℝ)*t*⌊δ*u⌋₊ ≤ u/100 := by
  have hu : 0 < u := by linarith [s.up]
  have hd := s.dpos
  have h₁ := mul_le_mul_of_nonneg_right s.tiny hu.le
  have h₂ := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ δ*u by positivity))
    (Nat.cast_nonneg (α := ℝ) t)
  linarith

theorem Scale.high (s : Scale t δ W u) (hk : loft δ u k) :
    2*t*⌊δ*u⌋₊ + 1 ≤ k ∧ k ≤ ⌈u⌉₊ ∧
    4*t*⌊δ*u⌋₊ + k + 4*t + 10 ≤ 10*⌈u⌉₊ := by
  have hu : 0 < u := by linarith [s.up]
  have hm := Nat.le_ceil u
  have he : 9/10*u ≤ k ∧ (k:ℝ) ≤ u := by
    constructor
    · linarith [hk.1,mul_le_mul_of_nonneg_right s.dsmall hu.le]
    · linarith [hk.2,s.du]
  have h₁ : (2:ℝ)*t*⌊δ*u⌋₊ + 1 ≤ k := by
    linarith [he.1,s.width,s.ubig,Nat.cast_nonneg (α := ℝ) t]
  have h₂ : (4:ℝ)*t*⌊δ*u⌋₊ + k + 4*t + 10 ≤ 10*⌈u⌉₊ := by
    linarith [he.2,s.width,s.ubig,Nat.cast_nonneg (α := ℝ) t]
  exact ⟨by exact_mod_cast h₁,by exact_mod_cast he.2.trans hm,by exact_mod_cast h₂⟩

theorem Scale.tinyErr (s : Scale t δ W u) :
    0 < 1 / (1000*(⌈u⌉₊:ℝ)) ∧ (⌊δ*u⌋₊:ℝ) * (1 / (1000*(⌈u⌉₊:ℝ))) ≤ 1/10 := by
  have hm := Nat.le_ceil u
  have hc : 0 < (⌈u⌉₊:ℝ) := by linarith [s.up]
  have hu : 0 < u := by linarith [s.up]
  have hd := s.dpos
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [Nat.floor_le (show 0 ≤ δ*u by positivity),mul_le_mul_of_nonneg_right s.dsmall hu.le]

theorem Scale.small (s : Scale t δ W u) {U S : Finset ℕ} {w : ℕ → ℝ} {M : ℕ}
    (X : Windows U w ((1+δ/100)*W) ((1+δ)*W) M)
    (hs : S ⊆ U) (hn : S.card ≤ floorCap δ u) : (∑ i ∈ S, w i) ≤ 3/4 * (u*W) := by
  have hd := s.dpos
  have hw := s.wpos
  have hu : 0 < u := by linarith [s.up]
  have hS : (S.card:ℝ) ≤ (3/4-3/4*δ)*u :=
    (Nat.cast_le.mpr hn).trans (Nat.floor_le (mul_nonneg (by linarith [s.dsmall]) hu.le))
  calc
    _ ≤ ∑ _i ∈ S, (1+δ)*W := sum_le_sum (fun _ hi => (X.bounds _ (hs hi)).2)
    _ = (S.card:ℝ)*((1+δ)*W) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (3/4-3/4*δ)*u*((1+δ)*W) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ _ := by linarith [show 0 ≤ δ^2*u*W by positivity]

end Label
end

noncomputable section
namespace Label
open Finset
open scoped Classical

variable {t k r : ℕ} {δ W u : ℝ}

theorem Scale.layers (s : Scale t δ W u) (hr : r/u ≤ 3/8 + δ/100) :
    ∃ K : Finset ℕ, r < K.card ∧ ∀ k ∈ K, 0 < k ∧ k % 2 = 0 ∧ k ≤ ⌈u⌉₊ ∧
      (k ≤ floorCap δ u ∨ loft δ u k) := by
  let z := ⌊(3/4-3/4*δ)*u/2⌋₊
  let a := ⌊(1-19/20*δ)*u/2⌋₊
  let b := ⌊(1-δ/20)*u/2⌋₊
  have hu : 0 < u := by linarith [s.up]
  have hz : (z:ℝ) ≤ (3/4-3/4*δ)*u/2 :=
    Nat.floor_le (by apply div_nonneg _ (by norm_num);exact mul_nonneg (by linarith [s.dsmall]) hu.le)
  have ha : (a:ℝ) ≤ (1-19/20*δ)*u/2 :=
    Nat.floor_le (by apply div_nonneg _ (by norm_num);exact mul_nonneg (by linarith [s.dsmall]) hu.le)
  have hb : (b:ℝ) ≤ (1-δ/20)*u/2 :=
    Nat.floor_le (by apply div_nonneg _ (by norm_num);exact mul_nonneg (by linarith [s.dsmall]) hu.le)
  have hz' : (3/4-3/4*δ)*u/2 < (z:ℝ)+1 := Nat.lt_floor_add_one _
  have ha' : (1-19/20*δ)*u/2 < (a:ℝ)+1 := Nat.lt_floor_add_one _
  have hb' : (1-δ/20)*u/2 < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hza : z ≤ a := Nat.cast_le (α := ℝ) |>.mp (by
    linarith [mul_le_mul_of_nonneg_right s.dsmall hu.le,s.du])
  have hdis : Disjoint (Ioc 0 z) (Ioc a b) := by
    rw [disjoint_left]
    intro i hi hi'
    exact (mem_Ioc.mp hi').1.not_ge ((mem_Ioc.mp hi).2.trans hza)
  refine ⟨(Ioc 0 z ∪ Ioc a b).image (fun i => 2*i),?_,?_⟩
  · rw [card_image_of_injective _ (fun i j he => by omega),
      card_union_of_disjoint hdis,Nat.card_Ioc,Nat.card_Ioc]
    have h : r+a < z+b := by
      exact_mod_cast (show (r:ℝ)+a < z+b from by linarith [(div_le_iff₀ hu).mp hr,s.du])
    omega
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rcases mem_union.mp hi with h|h
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
    have hx := Nat.cast_le (α := ℝ) |>.mpr h₂
    refine ⟨by omega,by omega,?_, Or.inl (Nat.le_floor ?_)⟩
    · apply Nat.cast_le (α := ℝ) |>.mp
      push_cast
      linarith [Nat.le_ceil u,s.du]
    · push_cast
      linarith
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
    have hx := Nat.cast_le (α := ℝ) |>.mpr h₂
    have hx' : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a + 1 ≤ i from h₁)
    have hk : loft δ u (2*i) := by
      unfold loft
      push_cast
      constructor <;> linarith
    exact ⟨by omega, by omega, (s.high hk).2.1,Or.inr hk⟩

end Label
end

noncomputable section
namespace Label
open Finset
open scoped Classical

variable {t k : ℕ} {δ W u : ℝ}

-- In the upper band the mean log still lies inside the prime window,
-- regardless of which balanced choices have already been made.
theorem Scale.slack (s : Scale t δ W u) (hk : loft δ u k)
    (c : ℝ) (hc : c ≤ u/100) :
    (k:ℝ)*((1+δ/100)*W) + c*(δ*W) + k/25 ≤ u*W ∧
    u*W + 1 ≤ (k:ℝ)*((1+δ)*W) - c*(δ*W) - k/25 := by
  have hw := s.wpos
  have hu : 0 < u := by linarith [s.up]
  have hd := s.dpos
  have hw₁ := mul_le_mul_of_nonneg_left s.dw hu.le
  have hc₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ δ*W by positivity)
  have hk' : (k:ℝ) ≤ u := by linarith [hk.2,s.du]
  constructor
  · have he := mul_le_mul_of_nonneg_right hk.2 (show 0 ≤ (1+δ/100)*W by positivity)
    linarith [show 0 ≤ δ^2*u*W by positivity]
  · have he := mul_le_mul_of_nonneg_right hk.1 (show 0 ≤ (1+δ)*W by positivity)
    have h' := mul_le_mul_of_nonneg_right s.dsmall (show 0 ≤ δ*u*W by positivity)
    linarith [s.up]

theorem Scale.fill (s : Scale t δ W u) (hk : loft δ u k)
    {U : Finset ℕ} {w : ℕ → ℝ}
    (X : Windows U w ((1+δ/100)*W) ((1+δ)*W) (10*⌈u⌉₊))
    (E : Finset ℕ) (he : E ⊆ U) (he' : E.card ≤ 4*t*⌊δ*u⌋₊)
    (C : Finset ℕ) (hc : C ⊆ E) (hc' : C.card ≤ 2*t*⌊δ*u⌋₊) :
    ∃ H ⊆ U \ E, H.card + C.card = k ∧
      |(∑ i ∈ C, w i) + (∑ i ∈ H, w i) - (u*W + 1/4)| ≤ 1/10 := by
  obtain ⟨hk₁,_,hk₃⟩ := s.high hk
  let n := k-C.card
  have hn : n + C.card = k := by dsimp [n];omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn'' : (n:ℝ) + C.card = k := by exact_mod_cast hn
  have hw : (C.card:ℝ) ≤ u/100 :=
    le_trans (by exact_mod_cast hc' : (C.card:ℝ) ≤ 2*t*⌊δ*u⌋₊) s.width
  obtain ⟨hl,hr⟩ := s.slack hk _ hw
  let L := (1+δ/100)*W
  let R := (1+δ)*W
  let z := ∑ i ∈ C, w i
  have hz₁ : C.card*L ≤ z := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (X.bounds i (he (hc hi))).1
  have hz₂ : z ≤ C.card*R := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (X.bounds i (he (hc hi))).2
  let x := (u*W + 1/4 - z)/n
  have hs : R - L ≤ δ*W := by
    dsimp [L,R]
    linarith [s.dw]
  have cs := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) C.card)
  change (k:ℝ)*L + _ + _ ≤ u*W at hl
  change u*W + 1 ≤ (k:ℝ)*R - _ - _ at hr
  have hx₁ : L + 1/25 ≤ x := by
    apply (le_div_iff₀ hn').mpr
    linarith [congrArg (fun a => a*L) hn'',Nat.cast_nonneg (α := ℝ) C.card]
  have hx₂ : x ≤ R - 1/25 := by
    apply (div_le_iff₀ hn').mpr
    linarith [congrArg (fun a => a*R) hn'',Nat.cast_nonneg (α := ℝ) C.card]
  obtain ⟨H,hH,hH',hH''⟩ := X.approx E x hx₁ hx₂ n (by omega)
  have hx : n*x = u*W + 1/4 - z := mul_div_cancel₀ _ hn'.ne'
  refine ⟨H,hH,by rw [hH',hn],?_⟩
  rw [hx,abs_le] at hH''
  change |z + _ - _| ≤ _
  rw [abs_le]
  constructor <;> linarith

end Label
end

noncomputable section
namespace Label
open Finset
open scoped Classical

theorem Scale.obstruction {t N : ℕ} {δ W u : ℝ} {U : Finset ℕ} (s : Scale t δ W u)
    (hN : 0 < N) (he : Real.log N = u*W) (hu : U ⊆ pins N)
    (X : Windows U wt ((1+δ/100)*W) ((1+δ)*W) (10*⌈u⌉₊))
    (Y : fine U wt t (10*⌈u⌉₊) (1 / (1000*(⌈u⌉₊:ℝ)))) :
    ∀ r : ℕ, identifiable N r → 3/8 + δ/100 < (r:ℝ)/u := by
  have hc : 10*⌈u⌉₊ ≤ U.card := by
    by_contra! hm
    obtain ⟨a,ha,_⟩ := X.pick U hm.le _ le_rfl (by linarith [s.dw])
    exact (mem_sdiff.mp ha).2 (mem_sdiff.mp ha).1
  intro r hd
  by_contra! hr
  obtain ⟨K,hK,hmem⟩ := s.layers hr
  obtain ⟨J,c,hJ,hc'⟩ := represent hd
  have rep (S : Finset ℕ) (hS : S.card % 2 = 0)
      (h : ∃ n ∈ carriers N, tag N n = S) : form J c S = if S = ∅ then 1 else 0 := by
    obtain ⟨n,hn,rfl⟩ := h
    exact hc' n hn hS
  have hzero : form J c ∅ = 1 := by
    have h := rep ∅ (by simp) (lower_label hN (empty_subset _)
      (by rw [sum_empty];linarith [Real.log_natCast_nonneg N]))
    simpa using h
  have low : ∀ S ⊆ U, S.Nonempty → S.card % 2 = 0 →
      S.card ≤ floorCap δ u → form J c S = 0 := by
    intro S hS hn hp hL
    rw [rep S hp (lower_label hN (hS.trans hu) (by rw [he];exact s.small X hS hL)),
      ite_eq_right hn.ne_empty]
  have hlim (k : ℕ) (hk : k ∈ K) : k ≤ U.card :=
    (hmem k hk).2.2.1.trans (le_trans (by omega) hc)
  apply hK.not_ge
  apply count_layers hJ hzero K hlim
  intro k hk
  obtain ⟨hpos,hpar,_,h⟩ := hmem k hk
  rcases h with h|h
  · intro S hS hn
    exact low S hS (card_pos.mp (by omega)) (by omega) (by omega)
  obtain ⟨h₁,_,h₂⟩ := s.high h
  have ht : 1 ≤ t := le_trans (by decide) s.tpos
  refine propagate U wt (form J c) r (floorCap δ u) ⌊δ*u⌋₊ k t _ (u*W) ht
    s.tinyErr.1 s.tinyErr.2 (h₂.trans hc) hpar h₁ (s.margins hr)
    ⟨J,c,hJ,fun S _ => rfl⟩ low ?_ (s.fill h X) ?_
  · intro S hS hn hlo hhi
    have hrep := upper_label hN (hS.trans hu) (by rwa [he]) (by rwa [he])
    rw [rep S (by rw [hn,hpar]) hrep,
      ite_eq_right (card_pos.mp (by omega : 0 < S.card)).ne_empty]
  · intro E _ he' f hf
    exact rigidity (E := E) (f := f) X Y ht s.tinyErr.1 (by omega) hf

end Label
end

-- Realizing the prime window and its central band.

noncomputable section
namespace Label
open Finset
open scoped Classical

variable {t N : ℕ} {δ W u : ℝ}

theorem Scale.weight (s : Scale t δ W u) : 10 ≤ W := by
  linarith [s.dw,mul_le_mul_of_nonneg_right s.dsmall s.wpos.le]

theorem Scale.ceil_cap (s : Scale t δ W u) (he : Real.exp W = u*W) :
    (⌈u⌉₊:ℝ) ≤ Real.exp W := by
  have hu : 0 ≤ u := le_trans (by norm_num) s.up
  rw [he]
  linarith [Nat.ceil_lt_add_one hu,mul_le_mul_of_nonneg_left s.weight hu,s.up]

theorem Scale.windowSet (s : Scale t δ W u) (hN : 0 < N) (he : Real.log N = u*W) :
    ∃ U ⊆ pins N,
      ∀ p, p ∈ U ↔ Nat.Prime p ∧ (1+δ/100)*W ≤ wt p ∧ wt p ≤ (1+δ)*W := by
  refine ⟨(pins N).filter (fun p => (1+δ/100)*W ≤ wt p ∧ wt p ≤ (1+δ)*W),
    filter_subset _ _,?_⟩
  intro p
  rw [mem_filter]
  refine ⟨fun hp => ⟨prime_pin hp.1,hp.2⟩,fun hp => ⟨?_,hp.2⟩⟩
  have hb := hp.2.2
  unfold wt at hb
  have hu : 10 ≤ u := by linarith [s.ubig, Nat.cast_nonneg (α := ℝ) t]
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
  have hp4 : (p:ℝ)^4 ≤ N := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,he]
    norm_num
    linarith [mul_le_mul_of_nonneg_right s.dsmall s.wpos.le,
      mul_le_mul_of_nonneg_right hu s.wpos.le, s.wpos]
  have hp₄ : p^4 ≤ N := by exact_mod_cast hp4
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.two_le,(Nat.le_self_pow (by decide) p).trans hp₄⟩,
    hp.1,hp₄⟩

theorem Scale.middle (s : Scale t δ W u) (he : Real.exp W = u*W)
    (a : ℕ) (ha : (a:ℝ) ≤ Real.exp W) :
    ∃ Y : ℕ, a ≤ Y ∧ (⌈u⌉₊:ℝ) ≤ (Y:ℝ) ^ (1 - δ / 5 : ℝ) ∧
      ∀ p : ℕ, Y ≤ p → p ≤ 2*Y → (1+δ/100)*W ≤ wt p ∧ wt p ≤ (1+δ)*W := by
  let x := (1+δ/2)*W
  let Y := ⌈Real.exp x⌉₊
  have hY : Real.exp x ≤ (Y:ℝ) := Nat.le_ceil _
  have hY' : (Y:ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hY₀ : 0 < (Y:ℝ) := (Real.exp_pos _).trans_le hY
  have hx : W ≤ x := by dsimp [x];linarith [s.dw]
  have hxl : x ≤ Real.log Y := (Real.le_log_iff_exp_le hY₀).mpr hY
  have hua : (a:ℝ) ≤ Y := ha.trans ((Real.exp_le_exp.mpr hx).trans hY)
  refine ⟨Y,by exact_mod_cast hua,?_,?_⟩
  · apply (s.ceil_cap he).trans
    rw [Real.rpow_def_of_pos hY₀,Real.exp_le_exp]
    apply le_trans _ (mul_le_mul_of_nonneg_right hxl (by linarith [s.dsmall]))
    dsimp [x]
    linarith [mul_le_mul_of_nonneg_right s.dsmall
      (show 0 ≤ δ*W by linarith [s.dw]),s.dw]
  · intro p h₁ h₂
    have hp : (Y:ℝ) ≤ p := by exact_mod_cast h₁
    have hp' : 0 < (p:ℝ) := hY₀.trans_le hp
    have hx' : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr (s.wpos.le.trans hx)
    have hb : (p:ℝ) ≤ 2*Y := by exact_mod_cast h₂
    have hlog := Real.log_le_log hp' (show (p:ℝ) ≤ 4*Real.exp x by linarith)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hlog
    unfold wt
    dsimp [x] at hxl hlog
    constructor
    · linarith [s.dw, Real.log_le_log hY₀ hp]
    · linarith [s.dw,Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

end Label
end

noncomputable section
namespace Label
open Filter Finset

namespace BP
open Scan.Primes

private theorem growth {δ W : ℝ} (hδ : 0 < δ) (hw : 0 < W)
    (hbig : 2000000000 / δ^2 < W) :
    40000 * W < Real.exp (δ/100 * W) := by
  have he := (div_lt_iff₀ (by positivity : 0 < δ^2)).mp hbig
  have hs : 40000 * W < (δ/200 * W)^2 := by
    linarith only [mul_lt_mul_of_pos_right he hw, hw]
  have he' : δ/200 * W ≤ Real.exp (δ/200 * W) := by
    linarith only [Real.add_one_le_exp (δ/200 * W)]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ δ/200 * W) he' 2
  rw [sq (Real.exp _), ← Real.exp_add,
    show δ/200 * W + δ/200 * W = δ/100 * W by ring] at hsq
  exact hs.trans_le hsq

theorem many (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ W : ℝ in atTop, ∀ y : ℝ, (1+δ/100)*W ≤ y → y ≤ 2*W - 1/100 →
    ∀ E : Finset ℕ, (E.card : ℝ) ≤ 20*Real.exp W →
    ∃ p : ℕ, p.Prime ∧ p ∉ E ∧ y ≤ wt p ∧ wt p ≤ y + 1/100 := by
  obtain ⟨P₀,h₀⟩ := eventually_atTop.1
    (plentiful 1 (201/200) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop (P₀:ℝ),
    eventually_gt_atTop (2000000000 / δ^2)] with W hw hp hbig
  intro y hlo hhi E he
  let P := ⌈Real.exp y⌉₊
  have hy : W ≤ y := by nlinarith only [hlo, mul_nonneg hδ.le (show 0 ≤ W by linarith)]
  have hceil : Real.exp y ≤ P := Nat.le_ceil _
  have hceil' : (P:ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hexp := Real.add_one_le_exp y
  have hP : 1 < (P:ℝ) := by linarith
  have hl : 0 < Real.log P := Real.log_pos hP
  have hu : 201/200 * P ≤ Real.exp (y + 1/100) := by
    rw [Real.exp_add]
    have hg := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/100))
      (Real.exp_pos y).le
    linarith only [hg, hceil', hexp, hy, hw]
  have hlu : Real.log P ≤ 2*W := by
    apply le_trans _ (show y + 1/100 ≤ 2*W by linarith)
    exact (Real.log_le_iff_le_exp (by linarith : 0 < (P:ℝ))).mpr (by linarith)
  have hlo' : 40000 * W * Real.exp W < P := by
    have hg := mul_lt_mul_of_pos_right (growth hδ (by linarith) hbig) (Real.exp_pos W)
    rw [← Real.exp_add] at hg
    exact hg.trans_le ((Real.exp_le_exp.mpr (by linarith only [hlo])).trans hceil)
  have hcnt : E.card < (band P 1 (201/200)).card := by
    have hP₀ : P₀ ≤ P := by exact_mod_cast (show (P₀:ℝ) ≤ P by linarith)
    have hlt : (E.card : ℝ) < (band P 1 (201/200)).card := by
      apply lt_of_lt_of_le _ (h₀ P hP₀)
      apply (lt_div_iff₀ (by positivity)).mpr
      have hcmp := mul_le_mul he (mul_le_mul_of_nonneg_left hlu (by norm_num : (0:ℝ) ≤ 1000))
        (by positivity) (by positivity)
      linarith only [hcmp, hlo']
    exact_mod_cast hlt
  obtain ⟨p,hp'⟩ := sdiff_nonempty_of_card_lt_card hcnt
  obtain ⟨hmem,hout⟩ := mem_sdiff.mp hp'
  obtain ⟨hprime,hbelow,habove⟩ := (mem_band (by norm_num) (by norm_num) p).mp hmem
  have hpos : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  refine ⟨p,hprime,hout,?_,(Real.log_le_iff_le_exp hpos).mpr (habove.trans hu)⟩
  exact (Real.le_log_iff_exp_le hpos).mpr (by linarith only [hceil,hbelow])

end BP

theorem prime_windows (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/1000) :
    ∀ᶠ W : ℝ in atTop, ∀ (m : ℕ), (m:ℝ) ≤ 2*Real.exp W → ∀ U : Finset ℕ,
      (∀ p, p ∈ U ↔ Nat.Prime p ∧ (1+δ/100)*W ≤ wt p ∧ wt p ≤ (1+δ)*W) →
      Windows U wt ((1+δ/100)*W) ((1+δ)*W) (10*m) := by
  filter_upwards [BP.many δ hδ, eventually_ge_atTop (1/δ)] with W hm hW
  intro m hm' U hU
  refine ⟨fun i hi => ((hU i).mp hi).2, ?_⟩
  intro E hE x hx₁ hx₂
  let y := min x ((1+δ)*W - 1/100)
  have hw : 0 ≤ W := le_trans (by positivity : 0 ≤ 1/δ) hW
  have hy : (1+δ/100)*W ≤ y := le_min hx₁ (by
    linarith only [(div_le_iff₀ hδ).mp hW])
  have hy' : y ≤ (1+δ)*W - 1/100 := min_le_right _ _
  have hy'' : y ≤ 2*W - 1/100 := by
    linarith only [hy', mul_le_mul_of_nonneg_right hsmall hw, hw]
  have he : (E.card:ℝ) ≤ 20*Real.exp W := by
    have hle : (E.card:ℝ) ≤ 10*m := by exact_mod_cast hE
    linarith only [hle,hm']
  obtain ⟨p,hp,hout,h₁,h₂⟩ := hm y hy hy'' E he
  have hu := (hU p).mpr ⟨hp,hy.trans h₁,by linarith only [h₂,hy']⟩
  have ha : x - 1/100 ≤ y := le_min (by linarith) (by linarith)
  have hb : y ≤ x := min_le_left _ _
  exact ⟨p,mem_sdiff.mpr ⟨hu,hout⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Label
end

-- Fourier estimates for short sums of logarithms of distinct primes.

noncomputable section
namespace Label.Z
open Finset Filter Scan.Fq
open scoped ComplexConjugate BigOperators

lemma pha_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma pha_zero : phase 0 = 1 := by simp [phase]

lemma pha_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase, ← Complex.exp_conj]

lemma pha_sub (x y : ℝ) : phase (x-y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, pha_add, pha_neg]

lemma pha_re (x : ℝ) : (phase x).re = Real.cos x := by
  rw [phase, mul_comm]
  simp

lemma pha_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ S, f i) = ∏ i ∈ S, phase (f i) := by
  simp only [phase, Complex.ofReal_sum, mul_sum, Complex.exp_sum]

lemma pha_lower (x : ℝ) (hx : |x| ≤ 1/2) : |x| ≤ 2 * ‖phase x-1‖ := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hx ⊢
    simpa [pha_zero] using phase_lower h (by linarith)
  · rw [abs_of_nonpos h, norm_sub_rev]
    simpa [pha_zero] using phase_lower h (by linarith [neg_le_abs x])

variable {α ι : Type} [Fintype α] [Fintype ι]

def avg (X : α → ℝ) (u : ℝ) := 𝔼 i, phase (u * X i)

lemma exp_conj (f : α → ℂ) : (𝔼 i, conj (f i)) = conj (𝔼 i, f i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum]

lemma exp_re (f : α → ℂ) : (𝔼 i, (f i).re) = (𝔼 i, f i).re := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Complex.re_sum, ← Complex.ofReal_natCast, Complex.div_ofReal_re]

lemma avg_neg (X : α → ℝ) (u : ℝ) : avg X (-u) = conj (avg X u) := by
  simp only [avg, neg_mul, pha_neg, exp_conj]

lemma exp_prod [DecidableEq ι] (f : ι → α → ℂ) :
    (𝔼 x : ι → α, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]

abbrev Pair (t : ℕ) := Fin t ⊕ Fin t

def offset {t : ℕ} (X : α → ℝ) (x : Pair t → α) :=
  (∑ i : Fin t, X (x (.inl i))) - ∑ i : Fin t, X (x (.inr i))

lemma offset_phi (t : ℕ) (X : α → ℝ) (u : ℝ) :
    avg (offset (t:=t) X) u = ((‖avg X u‖ ^ (2*t) : ℝ):ℂ) := by
  let f : Pair t → α → ℂ := Sum.elim (fun _ a => phase (u*X a)) (fun _ a => conj (phase (u*X a)))
  have he (x : Pair t → α) : phase (u * offset X x) = ∏ i, f i (x i) := by
    rw [offset, mul_sub, pha_sub, mul_sum, mul_sum, pha_sum, pha_sum, map_prod,
      Fintype.prod_sum_type]
    rfl
  rw [avg]
  simp_rw [he]
  rw [exp_prod f, Fintype.prod_sum_type]
  simp only [f, Sum.elim_inl, Sum.elim_inr, exp_conj, prod_const, card_univ, Fintype.card_fin]
  rw [← mul_pow, abs_sq, pow_mul]
  simp only [Complex.ofReal_pow, avg]

lemma cos_avg (X : α → ℝ) (u : ℝ) : (𝔼 i, Real.cos (u*X i)) = (avg X u).re := by
  simp_rw [← pha_re, exp_re]
  rfl

lemma offset_cos (t : ℕ) (X : α → ℝ) (u v : ℝ) :
    (𝔼 x : Pair t → α, Real.cos (u*(offset X x - v))) =
      ‖avg X u‖^(2*t) * Real.cos (u*v) := by
  simp_rw [← pha_re, exp_re, mul_sub, pha_sub, ← expect_mul]
  change (avg (offset (t:=t) X) u * conj (phase (u*v))).re = _
  rw [offset_phi]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]

lemma diff_cos (X : α → ℝ) (u : ℝ) :
    (𝔼 p, 𝔼 q, Real.cos (u*(X p-X q))) = ‖avg X u‖^2 := by
  simp_rw [← pha_re, exp_re, mul_sub, pha_sub, ← mul_expect, ← expect_mul, exp_conj]
  rw [abs_sq, Complex.ofReal_re]
  rfl

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset Scan.Fq
open scoped ComplexConjugate BigOperators
variable {α ι : Type} [Fintype α]

def block (S : Finset ι) (f : ι → ℕ) (x : ℝ) := ‖∑ i ∈ S, phase (f i * x)‖^2

def ray (K : ℕ) := block (range K) id

lemma ray_nonneg (K : ℕ) (x : ℝ) : 0 ≤ ray K x := sq_nonneg _

lemma ray_max (K : ℕ) (x : ℝ) : ray K x ≤ (K:ℝ)^2 := by
  unfold ray block
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp [phase_norm]

lemma ray_tail (K : ℕ) (x : ℝ) (hx : |x| ≤ 1/2) :
    ray K x * x^2 ≤ 16 := by
  have h1 := pha_lower x hx
  have h2 : ‖(∑ j ∈ range K, (phase x)^j) * (phase x - 1)‖ ≤ 2 := by
    rw [geom_sum_mul]
    apply (norm_sub_le _ _).trans
    simp [phase_norm]
    norm_num
  rw [norm_mul] at h2
  simp_rw [phase_pow] at h2
  have h3 : ‖∑ j ∈ range K, phase (j*x)‖ * |x| ≤ 4 := by
    linarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg (∑ j ∈ range K, phase (j*x)))]
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow, sq_abs] at h4
  exact h4.trans (by norm_num)

def rect (K : ℕ) := (range K) ×ˢ (range K)
def total (p : ℕ × ℕ) := p.1+p.2

lemma sq_ray (K : ℕ) (x : ℝ) : ray K x ^2 = block (rect K) total x := by
  simp only [ray, block, id_eq, rect, total, sum_product, Nat.cast_add, add_mul, pha_add,
    ← sum_mul_sum, norm_mul]
  ring

lemma block_sum (S : Finset ι) (f : ι → ℕ) (x : ℝ) :
    block S f x = ∑ i ∈ S, ∑ j ∈ S, Real.cos (Nat.dist (f i) (f j) * x) := by
  have hc (a b : ℕ) : Real.cos (Nat.dist a b * x) = (phase (a*x) * conj (phase (b*x))).re := by
    rw [← pha_sub, pha_re, ← sub_mul]
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, ← neg_sub (a:ℝ), neg_mul, Real.cos_neg]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  simp_rw [hc, ← Complex.re_sum, ← sum_mul_sum, ← map_sum, abs_sq, Complex.ofReal_re]
  rfl

lemma block_avg (S : Finset ι) (f : ι → ℕ) (t : ℕ) (X : α → ℝ) (v B : ℝ) :
    (𝔼 y : Pair t → α, block S f ((offset X y - v)/B)) =
      ∑ i ∈ S, ∑ j ∈ S,
        ‖avg X ((Nat.dist (f i) (f j) : ℝ)/B)‖^(2*t) *
          Real.cos (Nat.dist (f i) (f j) / B * v) := by
  simp_rw [block_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← offset_cos]
  exact expect_congr rfl (fun y _ => by congr 1; ring)

lemma ray_avg (K : ℕ) (X : α → ℝ) (B : ℝ) :
    (𝔼 p, 𝔼 q, ray K ((X p-X q)/B)) =
      ∑ i ∈ range K, ∑ j ∈ range K, ‖avg X ((Nat.dist i j : ℝ)/B)‖^2 := by
  simp_rw [ray, block_sum, expect_sum_comm, id_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← diff_cos]
  exact expect_congr rfl (fun p _ => expect_congr rfl (fun q _ => by congr 1; ring))

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset
variable {ι : Type}

lemma sum_dist_le {S : Finset ι} {f : ι → ℕ} {a L : ℕ} {D : ℝ} (ha : a < L)
    (hf : ∀ i ∈ S, f i < L) (hc : ∀ j, ((S.filter fun i => f i = j).card:ℝ) ≤ D)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ S, g (Nat.dist a (f i))) ≤ 2*D * (∑ j ∈ range L, g j) := by
  classical
  have ht (i) (hi : i ∈ S) : Nat.dist a (f i) ∈ range L := by
    rw [mem_range, Nat.dist]
    have := hf i hi
    omega
  rw [← sum_fiberwise_of_maps_to' ht, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hg _)
  have hs : (S.filter fun i => Nat.dist a (f i) = j) ⊆
      (S.filter fun i => f i = a-j) ∪ (S.filter fun i => f i = a+j) := by
    intro i hi
    obtain ⟨hi', hh⟩ := mem_filter.mp hi
    unfold Nat.dist at hh
    rcases le_total (f i) a with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi', by omega⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi', by omega⟩)
  rw [two_mul]
  refine le_trans ?_ (add_le_add (hc (a-j)) (hc (a+j)))
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

lemma zero_count {S : Finset ι} {f : ι → ℕ} {L : ℕ} (hf : ∀ i ∈ S, f i < L) :
    (S.card:ℝ)^2 ≤ L * ∑ i ∈ S, ∑ j ∈ S, if f i = f j then (1:ℝ) else 0 := by
  let c := fun l => ((S.filter fun i => f i = l).card:ℝ)
  have ht (i) (hi : i ∈ S) : f i ∈ range L := mem_range.mpr (hf i hi)
  have hc : (S.card:ℝ) = ∑ l ∈ range L, c l := by
    rw [card_eq_sum_card_fiberwise ht, Nat.cast_sum]
  have he : (∑ i ∈ S, ∑ j ∈ S, if f i = f j then (1:ℝ) else 0) =
      ∑ l ∈ range L, c l ^ 2 := by
    calc
      _ = ∑ i ∈ S, c (f i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_congr rfl (g := fun j => if f j = f i then (1:ℝ) else 0)
          (fun j _ => by simp [eq_comm]), ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to' ht]
        simp only [sum_const, nsmul_eq_mul, c, sq]
  rw [hc, he]
  simpa using sum_mul_sq_le_sq_mul_sq (range L) (fun _ => (1:ℝ)) c

lemma sum_pos_dist (L : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (L:ℝ) * (∑ j ∈ range L, g j) ≤
      ∑ i ∈ range (2*L), ∑ j ∈ range (2*L), g (Nat.dist i j) := by
  have hm : range L ⊆ range (2*L) := range_mono (by omega)
  have he : (L:ℝ) * (∑ j ∈ range L, g j) =
      ∑ _ ∈ range L, ∑ j ∈ range L, g j := by rw [sum_const, card_range, nsmul_eq_mul]
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hm
    (f := fun i => ∑ j ∈ range (2*L), g (Nat.dist i j))
    (fun i _ _ => sum_nonneg (fun j _ => hg _)))
  refine sum_le_sum fun i hi => ?_
  have hs : (range L).image (fun j => i+j) ⊆ range (2*L) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    simp only [mem_range] at hi hj ⊢
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun j => g (Nat.dist i j)) (fun j _ _ => hg _))
  rw [sum_image (by intro a _ b _ h; exact Nat.add_left_cancel h)]
  exact sum_le_sum (fun j _ => by rw [Nat.dist_eq_sub_of_le (by omega), Nat.add_sub_cancel_left])

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset Filter Scan.Fq
open scoped BigOperators ComplexConjugate

def logs (P : Finset ℕ) (p : ↥P) := Real.log (p.val:ℝ)

lemma chord (x y : ℝ) : ‖phase x - phase y‖^2 = 2 - 2*Real.cos (x-y) := by
  have h (a : ℝ) : (phase a).re * (phase a).re + (phase a).im * (phase a).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, phase_norm, one_pow]
  rw [← pha_re, pha_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_im, Complex.conj_re]
  linarith [h x, h y]

lemma enlarge {x y : ℝ} {c : ℝ} (h : ‖phase x - phase y‖ ≤ c/200) :
    ‖phase (200*x) - phase (200*y)‖ ≤ c := by
  let z := phase x * conj (phase y)
  have hz : ‖z‖ = 1 := by simp [z, phase_norm]
  have hd (a b : ℝ) : ‖phase a - phase b‖ = ‖phase (a-b) - 1‖ := by
    have he : phase a - phase b = (phase (a-b)-1)*phase b := by
      rw [sub_mul, ← pha_add, sub_add_cancel, one_mul]
    rw [he, norm_mul, phase_norm, mul_one]
  rw [hd] at h ⊢
  rw [← mul_sub, show (200:ℝ)=((200:ℕ):ℝ) by norm_num, ← phase_pow]
  rw [pha_sub] at h ⊢
  exact (pow_gap hz 200).trans (by norm_num; unfold z; linarith)

lemma pair_lower {Y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y)
    {c u : ℝ} (hpos : 0 < c) (h : ∀ z : ℂ, ‖z‖ = 1 →
      2 * (arc Y (200*u) z c).card ≤ P.card)
    (q : ↥P) :
    (P.card:ℝ) * ((c/200)^2/2) ≤ ∑ p : ↥P, ‖phase (u*logs P p)-phase (u*logs P q)‖^2 := by
  let A := arc Y (200*u) (phase (200*u*logs P q)) c
  have hA : 2 * A.card ≤ P.card := h _ (phase_norm _)
  let G := univ.filter (fun p : ↥P => p.val ∉ A)
  have hc : P.card ≤ 2*G.card := by
    let T := univ.filter (fun p : ↥P => p.val ∈ A)
    have hT : T.card ≤ A.card := card_le_card_of_injOn Subtype.val
      (fun _ hp => (mem_filter.mp hp).2) (fun _ _ _ _ he => Subtype.ext he)
    have he : T.card + G.card = P.card := by
      exact (card_filter_add_card_filter_not (s:=univ) (fun p : ↥P => p.val ∈ A)).trans
        (card_univ.trans (Fintype.card_coe P))
    omega
  have hd (p : ↥P) (hp : p ∈ G) : c/200 ≤ ‖phase (u*logs P p)-phase (u*logs P q)‖ := by
    apply le_of_not_ge
    intro hh
    have h' := enlarge hh
    rw [← mul_assoc, ← mul_assoc] at h'
    exact (mem_filter.mp hp).2 (mem_arc.mpr ⟨(hP _ p.property).2,(hP _ p.property).1,h'⟩)
  have hnon : 0 ≤ c/200 := by positivity
  calc
    _ ≤ ∑ _ ∈ G, (c/200)^2 := by
      rw [sum_const, nsmul_eq_mul]
      have hc' : (P.card:ℝ) ≤ 2*G.card := by exact_mod_cast hc
      linarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg (c/200))]
    _ ≤ ∑ p ∈ G, ‖phase (u*logs P p)-phase (u*logs P q)‖^2 :=
      sum_le_sum fun p hp => pow_le_pow_left₀ hnon (hd p hp) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma gap_sq {Y : ℕ} {P : Finset ℕ} [Nonempty ↥P]
    (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y)
    {c u : ℝ} (hc : 0 < c) (h : ∀ z : ℂ, ‖z‖ = 1 →
      2 * (arc Y (200*u) z c).card ≤ P.card) :
    ‖avg (logs P) u‖^2 ≤ 1 - (c/200)^2/4 := by
  have hn : 0 < (P.card:ℝ) := by
    rw [← Fintype.card_coe]
    positivity
  have he (q : ↥P) :
      (c/200)^2/2 ≤ 𝔼 p, ‖phase (u*logs P p)-phase (u*logs P q)‖^2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe, le_div_iff₀ hn, mul_comm]
    exact pair_lower hP hc h q
  have ha := le_expect univ_nonempty (fun q _ => he q)
  rw [expect_comm] at ha
  simp_rw [chord, ← mul_sub, expect_sub_distrib, ← mul_expect, Fintype.expect_const, diff_cos] at ha
  linarith

set_option maxHeartbeats 650000 in
lemma spectral_gap : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y) →
      (Y:ℝ)/(2000*Real.log Y) ≤ P.card →
      ∀ u : ℝ, 1/2 ≤ u → u ≤ (Y:ℝ)^2 → ‖avg (logs P) u‖^2 ≤ ρ := by
  obtain ⟨c,hc,ha⟩ := Scan.ix_arc Scan.ix_vdc
  refine ⟨max (1/2) (1-(c/200)^2/4), by positivity,
    max_lt (by norm_num) (by nlinarith [sq_pos_of_pos hc]), ?_⟩
  filter_upwards [ha, eventually_ge_atTop (200:ℕ)] with Y hA hy
  intro P hP hn u hu hu'
  have hy' : 200 ≤ (Y:ℝ) := by exact_mod_cast hy
  have hl := Real.log_pos (show 1 < (Y:ℝ) by linarith)
  have hp : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hn
  have : Nonempty ↥P := (card_pos.mp (by exact_mod_cast hp)).to_subtype
  have hu1 : 200*u ≤ (Y:ℝ)^(13/2:ℝ) := by
    calc
      _ ≤ (Y:ℝ)*Y^2 := mul_le_mul hy' hu' (by linarith) (by positivity)
      _ = (Y:ℝ)^((3:ℕ):ℝ) := by rw [Real.rpow_natCast]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  refine le_max_of_le_right (gap_sq hP hc ?_)
  intro z hz
  have hw : ((arc Y (200*u) z c).card:ℝ) ≤ (Y:ℝ)/(1000000*Real.log Y) :=
    hA _ z (by linarith) hu1 hz
  have hle : 2 * ((arc Y (200*u) z c).card:ℝ) ≤ P.card := by
    apply le_trans _ hn
    refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    field_simp
    linarith
  exact_mod_cast hle

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset
open scoped Classical BigOperators

lemma repetitions (n d : ℕ) :
    (n:ℝ) * ((n:ℝ)^d - n.descFactorial d) ≤ (d:ℝ)^2 * (n:ℝ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : (n:ℝ) - d ≤ ((n-d:ℕ):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show n ≤ n-d+d by omega)
    have h' : (n.descFactorial d:ℝ) ≤ (n:ℝ)^d := by
      exact_mod_cast Nat.descFactorial_le_pow n d
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right h
      (show 0 ≤ (n:ℝ)*n.descFactorial d by positivity),
      mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right h' (show 0 ≤ (n:ℝ)*d by positivity),
      show 0 ≤ (n:ℝ)^d * n * (d+1:ℝ) by positivity]

variable {ι α : Type} [Fintype ι] [Fintype α] [Nonempty α]

def failure (x : ι → α) : ℝ := if Function.Injective x then 0 else 1

lemma repeated_chance (ι α : Type) [DecidableEq ι] [Fintype ι] [Fintype α] [Nonempty α] :
    (𝔼 x : ι → α, failure x) ≤ (Fintype.card ι:ℝ)^2 / Fintype.card α := by
  let n := Fintype.card α
  let d := Fintype.card ι
  let A := univ.filter (fun f : ι → α => Function.Injective f)
  have he : A.card = n.descFactorial d := by
    let e : (ι ↪ α) ≃ ↥A :=
      { toFun := fun f => ⟨f,mem_filter.mpr ⟨mem_univ _,f.injective⟩⟩
        invFun := fun f => ⟨f.val,(mem_filter.mp f.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_embedding_eq, Fintype.card_coe] using (Fintype.card_congr e).symm
  have hsum : (∑ x : ι → α, failure x) = (n:ℝ)^d - n.descFactorial d := by
    have h (x : ι → α) : failure x = 1 - (if Function.Injective x then (1:ℝ) else 0) := by
      unfold failure
      split <;> norm_num
    simp_rw [h, sum_sub_distrib]
    rw [← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fun, he]
    simp [n, d]
  rw [Fintype.expect_eq_sum_div_card, hsum, Fintype.card_fun, Nat.cast_pow]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fintype.card_pos
  change ((n:ℝ)^d - n.descFactorial d) / n^d ≤ (d:ℝ)^2 / n
  rw [div_le_div_iff₀ (by positivity) hn, mul_comm]
  exact repetitions n d

lemma extract [DecidableEq ι] {g : (ι → α) → ℝ} {K B : ℕ}
    (hk : 0 < K) (hC : 16 * (Fintype.card ι : ℝ)^2 * K ≤ Fintype.card α)
    (hn : ∀ y, 0 ≤ g y) (hu : ∀ y, g y ≤ (K:ℝ)^2)
    (h₁ : (𝔼 y, g y) ≤ (K:ℝ)*(2*(B+1)))
    (h₂ : (K:ℝ)^3/4 ≤ 𝔼 y, g y ^ 2) :
    ∃ y, Function.Injective y ∧ (K:ℝ)^2 < 16*(B+1)*g y := by
  have hk' : 0 < (K:ℝ) := by positivity
  by_contra! h
  have h0 (y) : (16*((B:ℝ)+1))*g y ^ 2 ≤
      (K:ℝ)^2*g y + 16*(B+1)*K^4 * failure y := by
    by_cases hi : Function.Injective y
    · rw [failure, ite_eq_left hi, mul_zero, add_zero, sq (g y), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h y hi) (hn y)
    rw [failure, ite_eq_right hi, mul_one]
    refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (hn y)) ?_
    gcongr
    exact (pow_le_pow_left₀ (hn _) (hu _) 2).trans (by ring_nf; exact le_rfl)
  have hh := expect_le_expect (s:=univ) (fun y _ => h0 y)
  rw [← mul_expect, expect_add_distrib, ← mul_expect, ← mul_expect] at hh
  have h3 : (K:ℝ) * (𝔼 y : ι → α, failure y) ≤ 1/16 := by
    apply (mul_le_mul_of_nonneg_left (repeated_chance ι α) hk'.le).trans
    have hc : 0 < (Fintype.card α:ℝ) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hc]
    linarith
  have he := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 16*((B:ℝ)+1) by positivity)
  have hd := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (K:ℝ)^2 by positivity)
  have hf := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 16*((B:ℝ)+1)*K^3 by positivity)
  linarith only [hh, he, hd, hf, show 0 < (K:ℝ)^3*(B+1) by positivity]

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset
open scoped BigOperators

def weight (K d : ℕ) := 320*(K:ℝ)^2*(1/(d+1:ℝ) - 1/(d+1+1:ℝ))

lemma weight_eq (K d : ℕ) : weight K d =
    320*(K:ℝ)^2 / ((d+1:ℝ)*(d+1+1:ℝ)) := by
  unfold weight
  field_simp
  ring

lemma weight_sum (K L : ℕ) : (∑ i ∈ range L, weight K i) ≤ 320*(K:ℝ)^2 := by
  have he (L : ℕ) : (∑ i ∈ range L, weight K i) =
      320*(K:ℝ)^2*(1 - 1/(L+1:ℝ)) := by
    induction L with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ, ih, weight, Nat.cast_succ]
      ring
  rw [he]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

lemma envelope {K B H d : ℕ} {x : ℝ} (hk : K = B*H) (hB : 2 ≤ B) (hx : |x| ≤ 1)
    (hd : (d:ℝ) ≤ H*|x|+1) : ray (4*K) (x/B) ≤ weight K d := by
  have hB' : 2 ≤ (B:ℝ) := by exact_mod_cast hB
  have hB0 : 0 < (B:ℝ) := by linarith
  have h1 : |x / B| ≤ 1/2 := by
    rw [abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
    linarith
  have h2 := ray_tail (4*K) (x/B) h1
  have h3 := ray_max (4*K) (x/B)
  push_cast at h3
  have hk' : (K:ℝ) = B*(H:ℝ) := by exact_mod_cast hk
  have h4 : ray (4*K) (x/B) * (H*|x|)^2 ≤ 16*(K:ℝ)^2 := by
    rw [mul_pow, sq_abs]
    calc
      _ = ray (4*K) (x/B) * (x/B)^2 * (K:ℝ)^2 := by
        rw [hk']
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hd' : ((d:ℝ)+1)*((d:ℝ)+1+1) ≤ 4*(H*|x|)^2+16 := by
    have he := pow_le_pow_left₀ (show 0 ≤ (d:ℝ)+1 by positivity) (show (d:ℝ)+1 ≤ H*|x|+(2:ℝ) by linarith) 2
    nlinarith [sq_nonneg (H*|x|-2:ℝ)]
  rw [weight_eq, le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hd' (ray_nonneg _ _)).trans
  linarith

variable {α : Type} [Fintype α] [Nonempty α]

set_option maxHeartbeats 500000 in
lemma ltwo {K B H L : ℕ} {M : ℝ} (hk : K = B*H) (hB : 2 ≤ B)
    (hH : 1 ≤ H) (X : α → ℝ) (f : α → ℕ)
    (hf : ∀ a, f a < L)
    (hc : ∀ j, ((univ.filter (fun i => f i = j)).card:ℝ) ≤ M * Fintype.card α / H)
    (hx : ∀ p q, |X p-X q| ≤ 1)
    (hd : ∀ p q, (Nat.dist (f p) (f q) : ℝ) ≤ H*|X p-X q|+1) :
    (∑ j ∈ range (2*K), ‖avg X ((j:ℝ)/B)‖^2) ≤ 320*M*B := by
  have hn : 0 < (Fintype.card α:ℝ) := by positivity
  have hK : 0 < (K:ℝ) := by rw [hk]; positivity
  have hM : 0 ≤ M := by
    have hh := (Nat.cast_nonneg _).trans (hc 0)
    exact nonneg_of_mul_nonneg_left ((le_div_iff₀ (by positivity : 0 < (H:ℝ))).mp hh |>
      fun r => by simpa only [zero_mul] using r) hn
  have hE (p : α) : (𝔼 q, ray (4*K) ((X p-X q)/B)) ≤ 640*M*K^2/H := by
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn]
    calc
      _ ≤ ∑ q, weight K (Nat.dist (f p) (f q)) :=
        sum_le_sum fun q _ => envelope hk hB (hx p q) (hd p q)
      _ ≤ 2*(M*Fintype.card α/H) * (∑ j ∈ range L, weight K j) :=
        sum_dist_le (hf _) (fun i _ => hf i) hc _ (fun j => by rw [weight_eq]; positivity)
      _ ≤ 2*(M*Fintype.card α/H) * (320*K^2:ℝ) :=
        mul_le_mul_of_nonneg_left (weight_sum _ _) (by positivity)
      _ = _ := by ring
  have hG := expect_le univ_nonempty (fun p _ => hE p)
  rw [ray_avg, show 4*K = 2*(2*K) by omega] at hG
  have hs := (sum_pos_dist (2*K) (fun j => ‖avg X ((j:ℝ)/B)‖^2) (fun _ => sq_nonneg _)).trans hG
  have hK0 : 0 < K := by exact_mod_cast hK
  apply le_of_mul_le_mul_left _ (show 0 < ((2*K:ℕ):ℝ) by positivity)
  apply hs.trans
  rw [hk]
  push_cast
  field_simp
  ring_nf
  exact le_rfl

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset Scan.Fq
open scoped BigOperators
variable {α : Type} [Fintype α] [Nonempty α]

lemma avg_le (X : α → ℝ) (u : ℝ) : ‖avg X u‖ ≤ 1 := by
  have hc : 0 < (Fintype.card α:ℝ) := by positivity
  rw [avg, Fintype.expect_eq_sum_div_card, norm_div, Complex.norm_natCast, div_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ?_
  simp [phase_norm]

lemma avg_zero (X : α → ℝ) : avg X 0 = 1 := by simp [avg, pha_zero]

def tail (X : α → ℝ) (t B j : ℕ) :=
  if 2*j < B then (0:ℝ) else ‖avg X (j / (B:ℝ))‖^(2*t)

def term (X : α → ℝ) (t B : ℕ) (v : ℝ) (j : ℕ) :=
  ‖avg X (j / (B:ℝ))‖^(2*t) * Real.cos (j/(B:ℝ)*v)

omit [Nonempty α] in
lemma tail_nn (X : α → ℝ) (t B j : ℕ) : 0 ≤ tail X t B j := by
  unfold tail
  split <;> positivity

lemma term_upper (X : α → ℝ) (t B : ℕ) (v : ℝ) (j : ℕ) :
    term X t B v j ≤ (if j < B then (1:ℝ) else 0) + tail X t B j := by
  have hc : term X t B v j ≤ ‖avg X (j / (B:ℝ))‖^(2*t) :=
    mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
  by_cases h : j < B
  · rw [ite_eq_left h]
    exact (hc.trans (pow_le_one₀ (norm_nonneg _) (avg_le _ _))).trans
      (le_add_of_nonneg_right (tail_nn _ _ _ _))
  rw [ite_eq_right h, zero_add, tail, ite_eq_right (by omega)]
  exact hc

lemma term_lower (X : α → ℝ) (t B : ℕ) {v : ℝ} (hv : |v| ≤ 2) (a b : ℕ) :
    (if a=b then (1:ℝ) else 0) - tail X t B (Nat.dist a b) ≤
      term X t B v (Nat.dist a b) := by
  split_ifs with he
  · rw [Nat.dist_eq_zero he]
    have h := tail_nn X t B 0
    simpa [term, avg_zero] using sub_le_self (1:ℝ) h
  let j := Nat.dist a b
  change 0 - tail X t B j ≤ term X t B v j
  unfold term tail
  rw [zero_sub]
  split_ifs with hs
  · have hB : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hj : (j:ℝ)/B ≤ 1/2 := by
      rw [div_le_iff₀ hB]
      linarith [show 2*(j:ℝ) < B by exact_mod_cast hs]
    have hcos : |(j:ℝ)/B*v| ≤ Real.pi/2 := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (j:ℝ)/B by positivity)]
      exact (mul_le_mul hj hv (abs_nonneg _) (by norm_num)).trans (by linarith [Real.pi_gt_three])
    rw [neg_zero]
    exact mul_nonneg (by positivity)
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(abs_le.mp hcos).1]) (abs_le.mp hcos).2)
  · rw [← mul_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) (by positivity)

lemma first_moment {K t B : ℕ} {X : α → ℝ} (v : ℝ)
    (ht : (∑ j ∈ range (2*K), tail X t B j) ≤ 1/16) :
    (𝔼 y : Pair t → α, ray K ((offset X y - v)/B)) ≤ (K:ℝ)*(2*(B+1)) := by
  let g := fun j => (if j < B then (1:ℝ) else 0) + tail X t B j
  have he : (∑ j ∈ range (2*K), g j) ≤ (B:ℝ)+1 := by
    unfold g
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hs : ((range (2*K)).filter fun j => j < B) ⊆ range B :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    have hc := card_le_card hs
    rw [card_range] at hc
    linarith [Nat.cast_le (α:=ℝ) |>.mpr hc]
  rw [ray, block_avg]
  calc
    _ ≤ ∑ _ ∈ range K, 2*((B:ℝ)+1) := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hs := sum_dist_le (S:=range K) (f:=id) (D:=1) (a:=i) (L:=2*K)
        (by omega) (fun j hj => (mem_range.mp hj).trans_le (by omega))
        (fun j => by simp; split <;> simp) g
        (fun j => add_nonneg (by split <;> norm_num) (tail_nn _ _ _ _))
      rw [mul_one] at hs
      exact (sum_le_sum fun j _ => term_upper X t B v (Nat.dist i j)).trans
        (hs.trans (by gcongr))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

lemma rect_card (K : ℕ) : ((rect K).card:ℝ) = (K:ℝ)^2 := by
  simp [rect, sq]

lemma rect_total {K : ℕ} {p : ℕ × ℕ} (hp : p ∈ rect K) : total p < 2*K := by
  simp only [rect, mem_product, mem_range] at hp
  unfold total
  omega

lemma rect_fiber (K a : ℕ) : (((rect K).filter fun p => total p = a).card:ℝ) ≤ K := by
  apply Nat.cast_le.mpr
  refine le_trans ?_ (card_range K).le
  refine card_le_card_of_injOn Prod.fst (fun p hp =>
    (mem_product.mp (mem_filter.mp hp).1).1) ?_
  intro p hp q hq h
  have h1 := (mem_filter.mp hp).2
  have h2 := (mem_filter.mp hq).2
  unfold total at h1 h2
  exact Prod.ext h (by omega)

lemma second_moment {K t B : ℕ} (hk : 0 < K) {X : α → ℝ} {v : ℝ} (hv : |v| ≤ 2)
    (ht : (∑ j ∈ range (2*K), tail X t B j) ≤ 1/16) :
    (K:ℝ)^3/4 ≤ 𝔼 y : Pair t → α, ray K ((offset X y - v)/B)^2 := by
  have hK : 0 < (K:ℝ) := by positivity
  have hz : (K:ℝ)^3/2 ≤ ∑ i ∈ rect K, ∑ j ∈ rect K,
      if total i = total j then (1:ℝ) else 0 := by
    have h := zero_count (S:=rect K) (f:=total) (L:=2*K) (fun _ h => rect_total h)
    rw [rect_card, Nat.cast_mul, Nat.cast_ofNat] at h
    apply le_of_mul_le_mul_left _ (show 0 < 2*(K:ℝ) by positivity)
    linarith
  have he : (∑ i ∈ rect K, ∑ j ∈ rect K, tail X t B (Nat.dist (total i) (total j)))
      ≤ (K:ℝ)^3/8 := by
    calc
      _ ≤ ∑ _ ∈ rect K, 2*(K:ℝ)*(1/16) := by
        refine sum_le_sum fun i hi => ?_
        refine (sum_dist_le (rect_total hi) (fun _ h => rect_total h) (rect_fiber K)
          (tail X t B) (tail_nn X t B)).trans ?_
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul, rect_card]; ring
  simp_rw [sq_ray, block_avg]
  have hl := sum_le_sum (s:=rect K) (fun i _ => sum_le_sum (s:=rect K)
    (fun j _ => term_lower X t B hv (total i) (total j)))
  simp_rw [sum_sub_distrib] at hl
  refine le_trans ?_ hl
  linarith [pow_nonneg hK.le 3]

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset Scan
open scoped BigOperators

def digit (Y H a : ℕ) := ⌊(H:ℝ)*(Real.log a - Real.log Y)⌋₊

lemma height {Y p : ℕ} (hy : 1 < Y) (hp : Y ≤ p ∧ p ≤ 2*Y) :
    0 ≤ Real.log p - Real.log Y ∧ Real.log p - Real.log Y ≤ 1 := by
  have hy' : 0 < (Y:ℝ) := by positivity
  have hp' : (Y:ℝ) ≤ p := by exact_mod_cast hp.1
  have hp0 : 0 < (p:ℝ) := by linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos hp0 hy')
  rw [Real.log_div hp0.ne' hy'.ne'] at ht
  have hh : (p:ℝ)/Y ≤ 2 := (div_le_iff₀ hy').mpr (by exact_mod_cast hp.2)
  exact ⟨sub_nonneg.mpr (Real.log_le_log hy' hp'), by linarith⟩

lemma height_gap {P : Finset ℕ} {Y : ℕ} (hy : 1 < Y)
    (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y)
    (p q : ↥P) : |logs P p - logs P q| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := height hy (hP p p.property).2
  obtain ⟨h₃,h₄⟩ := height hy (hP q q.property).2
  rw [abs_le]
  unfold logs
  constructor <;> linarith

lemma digit_floor {Y p : ℕ} (hy : 1 < Y) (hp : Y ≤ p ∧ p ≤ 2*Y) (H : ℕ) :
    (digit Y H p:ℝ) ≤ H*(Real.log p - Real.log Y) ∧
    H*(Real.log p - Real.log Y) < (digit Y H p:ℝ) + 1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) (height hy hp).1), Nat.lt_floor_add_one _⟩

lemma digit_dist {Y p q : ℕ} (hy : 1 < Y) (hp : Y ≤ p ∧ p ≤ 2*Y)
    (hq : Y ≤ q ∧ q ≤ 2*Y) (H : ℕ) :
    (Nat.dist (digit Y H p) (digit Y H q):ℝ) ≤ H * |Real.log p - Real.log q| + 1 := by
  obtain ⟨ha,hb⟩ := digit_floor hy hp H
  obtain ⟨hc,hd⟩ := digit_floor hy hq H
  rcases le_total (digit Y H p) (digit Y H q) with h|h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log p - Real.log q)) (Nat.cast_nonneg H)]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log p - Real.log q)) (Nat.cast_nonneg H)]

lemma digit_width {Y H a b : ℕ} (hy : 1 < Y) (ha : Y ≤ a ∧ a ≤ 2*Y)
    (hb : Y ≤ b ∧ b ≤ 2*Y) (hab : a ≤ b) (he : digit Y H a = digit Y H b)
    (hh : 1 ≤ H) (hl : H ≤ Y) : (b:ℝ)-a+1 ≤ 3*Y/H := by
  have hh' : 0 < (H:ℝ) := by positivity
  have hy' : 0 < (Y:ℝ) := by positivity
  have ha' := (digit_floor hy ha H).1
  rw [he] at ha'
  have hb' := (digit_floor hy hb H).2
  have hd : H*(Real.log b - Real.log a) ≤ 1 := by linarith
  rw [le_div_iff₀ hh']
  linarith [mul_le_mul_of_nonneg_right (Fq.log_gap (by omega) ha.1 hab hb.2) hh'.le,
    mul_le_mul_of_nonneg_right hd hy'.le, Nat.cast_le (α:=ℝ) |>.mpr hl]

def rate (t : ℕ) := 1/(t:ℝ)^2

lemma rate_bounds {t : ℕ} (ht : 1 ≤ t) : 0 < rate t ∧ rate t ≤ 1 := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  unfold rate
  exact ⟨by positivity, div_le_self zero_le_one (by nlinarith)⟩

def budget (t : ℕ) := 5000000*(t:ℝ)^2

set_option maxHeartbeats 650000 in
lemma prime_short {Y H a b t : ℕ} {P : Finset ℕ} (hy : 1 < Y) (hh : 1 ≤ H)
    (ht : 1 ≤ t) (ha : Y ≤ a) (hab : a ≤ b)
    (hw : (b:ℝ)-a+1 ≤ 3*Y/H) (hr : (H:ℝ)*(Y:ℝ)^(6*(rate t/100)) ≤ Y / Real.log Y)
    (hn : (Y:ℝ)/(2000*Real.log Y) ≤ P.card) :
    (((Icc a b).filter Nat.Prime).card:ℝ) ≤ budget t * P.card / H := by
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast hy
  have hy0 : 0 < (Y:ℝ) := by linarith
  have hH : 0 < (H:ℝ) := by positivity
  have hlog := Real.log_pos hy'
  have hκ := rate_bounds ht
  have hM : 0 ≤ (b:ℝ) - a + 1 := by linarith [Nat.cast_le (α:=ℝ) |>.mpr hab]
  have h := Sv.sieve_pow hy (m := 1) le_rfl (κ:=rate t/100)
    (by linarith [hκ.1]) (by linarith [hκ.2]) (Icc a b)
    (fun i hi => ha.trans (mem_Icc.mp hi).1) (fun _ => 1) (fun _ => zero_le_one)
    hM (E:=1) zero_le_one (fun d hd _ hc => by
      have ht' := Sv.prog_count (m:=1) 0 hab le_rfl hd hc
      rw [filter_true_of_mem (fun _ _ => Nat.modEq_one), Nat.cast_one, div_one] at ht'
      simpa only [sum_const, nsmul_eq_mul, mul_one] using ht')
  simp only [sum_const, nsmul_eq_mul, Nat.cast_one, Real.sqrt_one, mul_one] at h
  refine h.trans ?_
  have hh₁ : 0 < rate t := hκ.1
  calc
    _ ≤ 4/(rate t/100)*(3*Y/H)/Real.log Y + (Y / Real.log Y)/H := by
      apply add_le_add
      · gcongr
      · rwa [le_div_iff₀ hH, mul_comm]
    _ = (1200*(t:ℝ)^2 + 1)*(Y/Real.log Y)/H := by
      unfold rate
      field_simp
      ring
    _ ≤ (1200*(t:ℝ)^2 + 1)*(2000*P.card)/H := by
      have hd : (Y:ℝ)/Real.log Y ≤ 2000*P.card := by
        rw [div_le_iff₀ hlog]
        rw [div_le_iff₀ (by positivity)] at hn
        linarith
      gcongr
    _ ≤ _ := by
      unfold budget
      apply div_le_div_of_nonneg_right _ hH.le
      have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
      have h2 : 1 ≤ (t:ℝ)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg P.card), Nat.cast_nonneg (α:=ℝ) P.card]

set_option maxHeartbeats 450000 in
lemma digit_bound {Y H t : ℕ} {P : Finset ℕ} (hy : 1 < Y) (hh : 1 ≤ H)
    (hl : H ≤ Y) (ht : 1 ≤ t) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y)
    (hr : (H:ℝ)*(Y:ℝ)^(6*(rate t/100)) ≤ Y / Real.log Y)
    (hn : (Y:ℝ)/(2000*Real.log Y) ≤ P.card) (j : ℕ) :
    ((univ.filter (fun i : ↥P => digit Y H i.val = j)).card:ℝ) ≤
      budget t * Fintype.card ↥P / H := by
  rw [Fintype.card_coe]
  let F := P.filter fun a => digit Y H a = j
  have hs : (univ.filter (fun i : ↥P => digit Y H i.val = j)).card ≤ F.card :=
    card_le_card_of_injOn Subtype.val
      (fun p hp => mem_filter.mpr ⟨p.property,(mem_filter.mp hp).2⟩)
      (fun _ _ _ _ he => Subtype.ext he)
  refine (Nat.cast_le.mpr hs).trans ?_
  rcases F.eq_empty_or_nonempty with he|he
  · rw [he, card_empty, Nat.cast_zero]
    unfold budget
    positivity
  let a := F.min' he
  let b := F.max' he
  have ha : a ∈ F := min'_mem _ _
  have hb : b ∈ F := max'_mem _ _
  have hab : a ≤ b := le_max' _ _ ha
  have ha' := (hP _ (mem_filter.mp ha).1).2
  have hb' := (hP _ (mem_filter.mp hb).1).2
  have ha'' : digit Y H a = j := (mem_filter.mp ha).2
  have hb'' : digit Y H b = j := (mem_filter.mp hb).2
  have hw := digit_width hy ha' hb' hab (ha''.trans hb''.symm) hh hl
  refine le_trans ?_ (prime_short hy hh ht ha'.1 hab hw hr hn)
  apply Nat.cast_le.mpr
  exact card_le_card fun p hp => mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hp, le_max' _ _ hp⟩,
    (hP _ (mem_filter.mp hp).1).1⟩

lemma log_ltwo {Y B H K t : ℕ} {P : Finset ℕ} [Nonempty ↥P]
    (hy : 1 < Y) (hh : 1 ≤ H) (hB : 2 ≤ B) (hk : K = B*H)
    (hl : H ≤ Y) (ht : 1 ≤ t) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y)
    (hr : (H:ℝ)*(Y:ℝ)^(6*(rate t/100)) ≤ Y / Real.log Y)
    (hn : (Y:ℝ)/(2000*Real.log Y) ≤ P.card) :
    (∑ j ∈ range (2*K), ‖avg (logs P) ((j:ℝ)/B)‖^2) ≤ 320*budget t*B := by
  refine ltwo hk hB hh (logs P) (fun p => digit Y H p) (L:=H+1)
    ?_ (digit_bound hy hh hl ht hP hr hn) (height_gap hy hP)
    (fun p q => digit_dist hy (hP _ p.property).2 (hP _ q.property).2 H)
  intro p
  have hp := (hP _ p.property).2
  have h := (digit_floor hy hp H).1.trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (height hy hp).2)
  exact Nat.lt_succ_of_le (Nat.cast_le.mp h)

end Label.Z
end

noncomputable section
namespace Label.Z
open Finset
open scoped BigOperators

def freq (t : ℕ) := 20*(t+1)
def step (t : ℕ) := 1000000*(freq t+1)
def size (t m : ℕ) := freq t*(step t*m)

lemma freq_ge (t : ℕ) : 2 ≤ freq t := by unfold freq; omega

lemma step_pos (t : ℕ) : 1 ≤ step t := by unfold step; omega

lemma size_pos {t m : ℕ} (hm : 1 ≤ m) : 0 < size t m := by
  exact Nat.mul_pos (by have := freq_ge t; omega) (Nat.mul_pos (step_pos _) hm)

lemma size_eq (t m : ℕ) : size t m = size t 1 * m := by simp [size, mul_assoc]

variable {α : Type} [Fintype α] [Nonempty α]

omit [Fintype α] [Nonempty α] in
lemma offset_small {t : ℕ} (X : α → ℝ) (hx : ∀ p q, |X p - X q| ≤ 1)
    {v : ℝ} (hv : |v| ≤ 2) (y : Pair t → α) :
    |(offset X y-v)/freq t| ≤ 1/2 := by
  have hf := freq_ge t
  have hfp : 0 < (freq t:ℝ) := by positivity
  have ho : |offset X y| ≤ t := by
    rw [offset, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun i _ => hx (y (.inl i)) (y (.inr i)))).trans ?_
    simp
  rw [abs_div, abs_of_pos hfp, div_le_iff₀ hfp]
  apply (abs_sub _ _).trans
  unfold freq
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) t]

lemma ray_small {t m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : |x/freq t| ≤ 1/2)
    (hh : (size t m:ℝ)^2 < 16*((freq t:ℝ)+1)*ray (size t m) (x/freq t)) :
    |x| ≤ 1/(10000*(m:ℝ)) := by
  let B := freq t
  have hb : 0 < (B:ℝ) := by have := freq_ge t; unfold B; positivity
  have hs : (size t m:ℝ) = B*(1000000*((B:ℝ)+1)*m) := by
    simp [B, size, step]
  have he := mul_le_mul_of_nonneg_right hh.le (sq_nonneg (x/freq t))
  have hu := ray_tail (size t m) (x/freq t) hx
  have hq : (size t m:ℝ)^2 * (x/B)^2 ≤ 16*((B:ℝ)+1)*16 :=
    he.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (by positivity))
  rw [hs, ← mul_pow, show B*(1000000*((B:ℝ)+1)*m)*(x/B) =
    ((B:ℝ)+1)*(1000000*m*x) by field_simp, mul_pow] at hq
  have hlo : 1 ≤ ((B:ℝ)+1) := by linarith
  have hx2 : (1000000*(m:ℝ)*x)^2 ≤ 256 := by
    apply le_of_mul_le_mul_left _ (show 0 < ((B:ℝ)+1)^2 by positivity)
    apply hq.trans
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 1)
  rw [mul_pow, sq_abs]
  nlinarith

set_option maxHeartbeats 500000 in
lemma take_raw {K B t : ℕ} {X : α → ℝ} (v : ℝ) (hk : 0 < K)
    (hc : 16 * ((2*t:ℕ):ℝ)^2 * K ≤ Fintype.card α) (hv : |v| ≤ 2)
    (ht : (∑ j ∈ range (2*K), tail X t B j) ≤ 1/16) :
    ∃ y : Pair t → α, Function.Injective y ∧
      (K:ℝ)^2 < 16*((B:ℝ)+1)*ray K ((offset X y - v)/B) := by
  have hC : 16 * (Fintype.card (Pair t):ℝ)^2 * K ≤ Fintype.card α := by
    rw [show Fintype.card (Pair t) = 2*t by simp [Pair, two_mul]]
    exact hc
  exact extract (g := fun y : Pair t → α => ray K ((offset X y - v)/B))
    (B:=B) (K:=K) hk hC
    (fun y => ray_nonneg K ((offset X y - v)/B))
    (fun y => ray_max K ((offset X y - v)/B))
    (first_moment (K:=K) (B:=B) (X:=X) (t:=t) v ht)
    (second_moment (K:=K) (B:=B) (X:=X) (t:=t) hk hv ht)

set_option maxHeartbeats 500000 in
lemma take_pairs {t m : ℕ} (hm : 1 ≤ m) {X : α → ℝ}
    (hx : ∀ p q, |X p - X q| ≤ 1)
    (hc : 16 * ((2*t:ℕ):ℝ)^2 * size t m ≤ Fintype.card α)
    {v : ℝ} (hv : |v| ≤ 2)
    (ht : (∑ j ∈ range (2*size t m), tail X t (freq t) j) ≤ 1/16) :
    ∃ y : Pair t → α, Function.Injective y ∧ |offset X y-v| ≤ 1/(10000*(m:ℝ)) := by
  obtain ⟨y,hy,hr⟩ := take_raw (K:=size t m) (B:=freq t) (X:=X) (t:=t) v
    (size_pos (t:=t) hm) hc hv ht
  exact ⟨y,hy,ray_small (t:=t) hm (offset_small X hx hv y) hr⟩

end Label.Z
end

noncomputable section
namespace Label.Z
open Filter Finset

lemma choose_degree {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    ∃ t : ℕ, 1000 ≤ t ∧ ρ^(t-1) * (320*budget t*freq t) ≤ 1/16 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 3 hρ.le hρ₁
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (1000:ℕ)).and
    (h.eventually_le_const (show (0:ℝ) < ρ/2000000000000 by positivity))).exists
  refine ⟨t, ht, ?_⟩
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hB : (freq t:ℝ) ≤ 40*t := by unfold freq; push_cast; linarith
  have hst : (t:ℝ)^3 * ρ^t ≤ ρ/2000000000000 := hsmall
  apply le_of_mul_le_mul_left _ hρ
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
  calc
    _ ≤ ρ^t * (320*budget t*(40*t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by unfold budget; positivity))
        (by positivity)
    _ ≤ _ := by unfold budget; linarith

lemma tails {Y t B H K : ℕ} {P : Finset ℕ} {ρ : ℝ}
    (ht : 1 ≤ t) (hB : 2 ≤ B) (hy : 1 < Y) (hl : H ≤ Y) (hk : K = B*H)
    (hρ : 0 < ρ) (hgap : ∀ u : ℝ, 1/2 ≤ u → u ≤ (Y:ℝ)^2 → ‖avg (logs P) u‖^2 ≤ ρ)
    (hj : (∑ j ∈ range (2*K), ‖avg (logs P) ((j:ℝ)/B)‖^2) ≤ 320*budget t*B)
    (hsmall : ρ^(t-1) * (320*budget t*B) ≤ 1/16) :
    (∑ j ∈ range (2*K), tail (logs P) t B j) ≤ 1/16 := by
  have hB' : 0 < (B:ℝ) := by positivity
  have hy' : 2 ≤ (Y:ℝ) := by exact_mod_cast (show 2 ≤ Y by omega)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hj (pow_nonneg hρ.le (t-1))).trans hsmall)
  rw [mul_sum]
  refine sum_le_sum fun j h => ?_
  unfold tail
  split_ifs with hd
  · positivity
  have h1 : 1/2 ≤ (j:ℝ)/B := by
    rw [le_div_iff₀ hB']
    linarith [show (B:ℝ) ≤ 2*j by exact_mod_cast (show B ≤ 2*j by omega)]
  have h2 : (j:ℝ)/B ≤ (Y:ℝ)^2 := by
    rw [div_le_iff₀ hB']
    have hh : (j:ℝ) ≤ 2*((B:ℝ)*H) := by
      rw [mem_range, hk] at h
      exact_mod_cast h.le
    have hl' : (H:ℝ) ≤ Y := by exact_mod_cast hl
    have he : 2*(H:ℝ) ≤ (Y:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right he hB'.le]
  rw [pow_mul]
  have hc := pow_le_pow_left₀ (sq_nonneg _) (hgap _ h1 h2) (t-1)
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg (‖avg (logs P) ((j:ℝ)/B)‖))
  rw [← pow_succ, Nat.sub_add_cancel ht] at hh
  exact hh

end Label.Z
end

noncomputable section
namespace Label.Z
open Filter Finset Scan

lemma slow {t : ℕ} (ht : 1 ≤ t) (C : ℝ) (hc : 0 < C) :
    ∀ᶠ Y : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (Y:ℝ)^(1-rate t/5) →
      C*m*(Y:ℝ)^(6*(rate t/100)) ≤ Y/Real.log Y ∧ C*m ≤ Y/Real.log Y := by
  have hr := (rate_bounds ht).1
  have hx : 1-rate t/5 + 6*(rate t/100) < 1 := by linarith
  filter_upwards [Fq.decay hx (show 0 < C⁻¹ by positivity), eventually_gt_atTop (1:ℕ)]
    with Y hh hy
  intro m hm
  have hy' : 1 < (Y:ℝ) := by exact_mod_cast hy
  have hy0 : 0 < (Y:ℝ) := by linarith
  have h₁ : C*m*(Y:ℝ)^(6*(rate t/100)) ≤ Y/Real.log Y := by
    calc
      _ ≤ C*((Y:ℝ)^(1-rate t/5) * (Y:ℝ)^(6*(rate t/100))) := by
        rw [← mul_assoc]
        gcongr
      _ ≤ C*(C⁻¹*Y/Real.log Y) := by
        rw [← Real.rpow_add hy0]
        exact mul_le_mul_of_nonneg_left hh hc.le
      _ = _ := by rw [← mul_div_assoc, mul_inv_cancel_left₀ hc.ne']
  exact ⟨h₁, (le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow hy'.le (by positivity))).trans h₁⟩

lemma params {t : ℕ} (ht : 1 ≤ t) :
    ∀ᶠ Y : ℕ in atTop, 1 < Y ∧ ∀ m : ℕ, (m:ℝ) ≤ (Y:ℝ)^(1-rate t/5) →
      ∀ E : Finset ℕ, E.card ≤ 10*m → ∃ P : Finset ℕ,
      Disjoint P E ∧ (∀ p ∈ P, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y) ∧
      (Y:ℝ)/(2000*Real.log Y) ≤ P.card ∧
      16 * ((2*t:ℕ):ℝ)^2 * size t m ≤ P.card ∧ step t*m ≤ Y ∧
      ((step t*m:ℕ):ℝ)*(Y:ℝ)^(6*(rate t/100)) ≤ Y / Real.log Y := by
  let C := 2000*(16*((2*t:ℕ):ℝ)^2*size t 1)
  have hs := step_pos t
  have hc : 0 < C := by
    have := size_pos (t:=t) le_rfl
    unfold C
    positivity
  have hx : ∀ᶠ Y : ℕ in atTop, 1 ≤ Real.log Y :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [slow ht C hc, slow ht 20000 (by norm_num),
    slow ht (step t) (by positivity), hx, eventually_gt_atTop (1:ℕ),
    Primes.plentiful 1 2 (by norm_num) (by norm_num)] with Y h₁ h₂ h₃ hlog hy hpool
  refine ⟨hy, ?_⟩
  intro m hm E hE
  let P := Primes.pool Y \ E
  have hlog' : 0 < Real.log Y := by linarith
  have hn : (Y:ℝ)/(2000*Real.log Y) ≤ P.card := by
    have hs' : ((Primes.pool Y).card:ℝ) ≤ (P.card:ℝ) + E.card := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=Primes.pool Y) (t:=E)
    have he' : (E.card:ℝ) ≤ 10*m := by exact_mod_cast hE
    have h2 := (h₂ m hm).2
    change (Y:ℝ)/(1000*Real.log Y) ≤ (Primes.pool Y).card at hpool
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hpool
    rw [le_div_iff₀ hlog'] at h2
    linarith [mul_le_mul_of_nonneg_right hs' hlog'.le, mul_le_mul_of_nonneg_right he' hlog'.le]
  refine ⟨P, disjoint_left.mpr (fun _ h j => (mem_sdiff.mp h).2 j), ?_, hn, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hpr,hl,hu⟩ := Primes.pool_mem.mp (mem_sdiff.mp hp).1
    exact ⟨hpr,hl.le,hu⟩
  · refine le_trans ?_ hn
    rw [le_div_iff₀ (by positivity), size_eq, Nat.cast_mul (size t 1) m]
    have h1 := (h₁ m hm).2
    rw [le_div_iff₀ hlog'] at h1
    unfold C at h1
    linarith
  · have h3 := (h₃ m hm).2.trans (div_le_self (Nat.cast_nonneg _) hlog)
    exact_mod_cast h3
  · rw [Nat.cast_mul]
    exact (h₃ m hm).1

end Label.Z
end

noncomputable section
namespace Label
open Finset Filter

namespace Z

lemma expose {t : ℕ} {P : Finset ℕ} (y : Pair t → ↥P) (hy : Function.Injective y) :
    ∃ A B : Finset ℕ, A.card = t ∧ B.card = t ∧ Disjoint A B ∧ A ∪ B ⊆ P ∧
      (∑ p ∈ A, Real.log (p:ℝ)) - (∑ p ∈ B, Real.log (p:ℝ)) = offset (logs P) y := by
  let f := fun i : Fin t => (y (.inl i)).val
  let g := fun i : Fin t => (y (.inr i)).val
  have hf : Function.Injective f := fun i j he => Sum.inl.inj (hy (Subtype.ext he))
  have hg : Function.Injective g := fun i j he => Sum.inr.inj (hy (Subtype.ext he))
  refine ⟨univ.image f, univ.image g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  · rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  · refine disjoint_left.mpr ?_
    intro n hn hn'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    obtain ⟨j,_,he⟩ := mem_image.mp hn'
    have hh : (Sum.inr j : Pair t) = Sum.inl i := hy (Subtype.ext he)
    contradiction
  · intro n hn
    rcases mem_union.mp hn with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (y (.inl i)).property
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (y (.inr i)).property
  · rw [sum_image hf.injOn, sum_image hg.injOn]
    rfl

end Z

open Z

set_option maxHeartbeats 800000 in
theorem micro : ∃ t : ℕ, 1000 ≤ t ∧ ∀ᶠ Y : ℕ in atTop, ∀ m : ℕ,
    1 ≤ m → (m:ℝ) ≤ (Y:ℝ) ^ (1 - (1 / (t:ℝ)^2) / 5 : ℝ) →
    ∀ E : Finset ℕ, E.card ≤ 10*m → ∀ v : ℝ, |v| ≤ 2 →
      ∃ A B : Finset ℕ, A.card = t ∧ B.card = t ∧ Disjoint A B ∧ Disjoint (A ∪ B) E ∧
      (∀ p ∈ A ∪ B, p.Prime ∧ Y ≤ p ∧ p ≤ 2*Y) ∧
      |(∑ p ∈ A, Real.log (p:ℝ)) - (∑ p ∈ B, Real.log (p:ℝ)) - v| ≤ 1 / (10000*(m:ℝ)) := by
  obtain ⟨ρ,hρ,hρ₁,hgap⟩ := spectral_gap
  obtain ⟨t,ht,hsmall⟩ := choose_degree hρ hρ₁
  have ht' : 1 ≤ t := by omega
  refine ⟨t,ht,?_⟩
  filter_upwards [params ht', hgap] with Y h₁ h₂
  obtain ⟨hy,h⟩ := h₁
  intro m hm hm' E he v hv
  obtain ⟨P,hd,hP,hn,hc,hl,hr⟩ := h m hm' E he
  have hlog := Real.log_pos (show 1 < (Y:ℝ) by exact_mod_cast hy)
  have hpos : 0 < (P.card:ℝ) := lt_of_lt_of_le (by positivity) hn
  have : Nonempty ↥P := (card_pos.mp (by exact_mod_cast hpos)).to_subtype
  have hh : 1 ≤ step t*m := Nat.mul_pos (step_pos t) hm
  have hj := log_ltwo (K:=size t m) hy hh (freq_ge t) rfl hl ht' hP hr hn
  have he' := tails (K:=size t m) ht' (freq_ge t) hy hl rfl hρ (h₂ P hP hn) hj hsmall
  rw [← Fintype.card_coe] at hc
  obtain ⟨y,hy',herr⟩ := take_pairs (t:=t) hm (height_gap hy hP) hc hv he'
  obtain ⟨A,B,ha,hb,hab,ha',hs⟩ := expose y hy'
  exact ⟨A,B,ha,hb,hab,hd.mono_left ha',fun p hp => hP _ (ha' hp),by rwa [hs]⟩

end Label
end

-- A uniform positive improvement over three eighths.

noncomputable section
namespace Label
open Finset Filter
open scoped Classical

theorem scales {t : ℕ} (ht : 1000 ≤ t) :
    ∀ᶠ W : ℝ in atTop, Scale t (1/(t:ℝ)^2) W (Real.exp W / W) := by
  have ht' : 1000 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := by linarith
  let δ := 1/(t:ℝ)^2
  have hd : 0 < δ := by unfold δ;positivity
  have hl : Tendsto (fun W : ℝ => Real.exp W / W) atTop atTop := by
    simpa using Real.tendsto_exp_div_pow_atTop 1
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (100/δ),
    hl.eventually_ge_atTop (10*t+100),hl.eventually_ge_atTop (1000/δ)] with W hw hw' hu hu'
  refine ⟨ht,?_,hd,?_,hw,hu,?_,?_⟩
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp hw'
  · rw [mul_comm]
    exact (div_le_iff₀ hd).mp hu'

-- The lower bound applies to every successful order at every sufficiently
-- large N, whether or not one selects the least such order.
set_option maxHeartbeats 1600000 in
theorem strict_bound : ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, identifiable N r →
    3/8 + η < (r:ℝ) / (Real.log N / Real.log (Real.log N)) := by
  obtain ⟨t,ht,hm⟩ := micro
  obtain ⟨a,ha⟩ := eventually_atTop.mp hm
  let δ := 1/(t:ℝ)^2
  have ht' : 1000 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht₀ : 0 < (t:ℝ) := by linarith
  have hd : 0 < δ := by unfold δ;positivity
  have hsmall : δ ≤ 1/1000 := by
    unfold δ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hp := prime_windows δ hd hsmall
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  refine ⟨δ/100,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hl.eventually_gt_atTop 0, hl.eventually_ge_atTop a,
    hw.eventually hp,hw.eventually (scales ht)] with N hN hlog haa hP s
  let W := Real.log (Real.log N)
  let u := Real.log N / W
  have he : Real.exp W = Real.log N := Real.exp_log hlog
  have s' : Scale t δ W u := by
    change Scale t δ W (Real.exp W / W) at s
    rw [he] at s
    exact s
  have hlog' : Real.log N = u*W := (div_mul_cancel₀ _ s'.wpos.ne').symm
  have he' : Real.exp W = u*W := he.trans hlog'
  obtain ⟨U,hU,hmem⟩ := s'.windowSet hN hlog'
  have X := hP ⌈u⌉₊ (show (⌈u⌉₊:ℝ) ≤ 2*Real.exp W by
    linarith [s'.ceil_cap he',Real.exp_pos W]) U hmem
  apply s'.obstruction hN hlog' hU X
  obtain ⟨Y,hY,hY',hpr⟩ := s'.middle he' a (he.symm ▸ haa)
  intro E hE v hv
  have hm₁ : 1 ≤ ⌈u⌉₊ := by exact_mod_cast (s'.up.trans (Nat.le_ceil _))
  obtain ⟨A,B,hA,hB,hab,hdis,hi,hj⟩ := ha Y hY ⌈u⌉₊ hm₁ hY' E hE v hv
  have hs : A ∪ B ⊆ U \ E := by
    intro p hp'
    obtain ⟨h₁,h₂,h₃⟩ := hi p hp'
    exact mem_sdiff.mpr ⟨(hmem p).mpr ⟨h₁,hpr p h₂ h₃⟩, disjoint_left.mp hdis hp'⟩
  refine ⟨A,B,subset_union_left.trans hs,subset_union_right.trans hs,hA,hB,hab,?_⟩
  refine hj.trans (le_of_eq ?_)
  ring

end Label
end

theorem Conjectures.Cuts.Refute2b6493332f2fe0b8ae107c41 : ¬ (open scoped Classical in
let det := fun N r : ℕ =>
 let I := (Finset.Ioc N (2*N)).filter Squarefree
 let P := (Finset.Icc 2 N).filter fun p => p.Prime ∧ p^4 ≤ N
 let S := fun n : ℕ => P.filter fun p => p ∣ n
 let law := fun p : ℕ → ℝ => (∀ n ∈ I, 0 ≤ p n) ∧ ∑ n ∈ I, p n = 1
 let val := fun (p : ℕ → ℝ) (A : Finset ℕ) (b : ℕ) =>
  ∑ n ∈ I, if A ⊆ S n ∧ (S n).card % 2 = b then p n else 0
 I.Nonempty ∧ ∀ p q, law p → law q →
  (∀ A ∈ P.powerset, A.card ≤ r → ∀ b < 2, val p A b = val q A b) →
  (∑ n ∈ I, if S n = ∅ then p n else 0) = ∑ n ∈ I, if S n = ∅ then q n else 0
∀ ε : ℝ, 0 < ε → ∃ X : ℕ, 16 ≤ X ∧ ∀ N ≥ X,
 let u := Real.log N / Real.log (Real.log N)
 ∃ r : ℕ, det N r ∧ (∀ j < r, ¬det N j) ∧ |(r:ℝ)/u-3/8| < ε) := by
  intro h
  obtain ⟨η,hη,hb⟩ := Label.strict_bound
  obtain ⟨X,_,hx⟩ := h η hη
  obtain ⟨N,hN,he⟩ := (hb.and (Filter.eventually_ge_atTop X)).exists
  obtain ⟨r,hr,_,hnear⟩ := hx N he
  have hfar := hN r hr
  have ht := (abs_lt.mp hnear).2
  linarith
