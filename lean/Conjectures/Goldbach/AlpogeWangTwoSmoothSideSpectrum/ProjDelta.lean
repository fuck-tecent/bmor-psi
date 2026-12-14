import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjBridge

/- ProjDelta -/
section SourceProjDelta

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def DeltaDiv (d : ℕ) (Q N B : ℝ) : Prop :=
  ∀ (A : Finset ZPoint), Shape N A → ∀ I : Finset ℕ,
    (∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q ∧ d ∣ q) → DirectBound I A B

def Delta (Q N B : ℝ) : Prop := DeltaDiv 1 Q N B

variable {p d : ℕ} {Q N B : ℝ}

lemma psi_cost (hp : p.Prime) (hd : 0 < d) :
    psi (p*d) = cost p d * psi d := by
  by_cases h : p ∣ d
  · have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero d := ⟨hd.ne'⟩
    have hsub : p.primeFactors ⊆ d.primeFactors := Nat.primeFactors_mono h hd.ne'
    rw [psi_euler,psi_euler,Nat.primeFactors_mul hp.ne_zero hd.ne',
      Finset.union_eq_right.mpr hsub,cost,ite_eq_left h,Nat.cast_mul,mul_assoc]
  rw [psi_mul (hp.coprime_iff_not_dvd.mpr h),psi_prime hp,cost,ite_eq_right h]

lemma split_indices (hp : 0 < p) {I : Finset ℕ}
    (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q ∧ p*d ∣ q) :
    ∃ J : Finset ℕ, (∀ q ∈ J, 0 < q ∧ (q:ℝ) ≤ Q/p ∧ d ∣ q) ∧
      J.image (fun q => p*q) = I := by
  let J := I.image (fun q => q/p)
  have hq (q : ℕ) (h : q ∈ I) : p*(q/p) = q :=
    Nat.mul_div_cancel' (dvd_trans (dvd_mul_right p d) (hi q h).2.2)
  refine ⟨J,?_,?_⟩
  · intro m hm
    obtain ⟨q,h,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3⟩ := hi q h
    have he := hq q h
    refine ⟨Nat.pos_of_ne_zero (fun hz => ?_),?_,?_⟩
    · rw [hz,mul_zero] at he
      exact h1.ne he
    · apply (le_div_iff₀ (by positivity : 0 < (p:ℝ))).mpr
      rw [mul_comm,← Nat.cast_mul,he]
      exact h2
    · exact (Nat.mul_dvd_mul_iff_left hp).mp (by rw [he]; exact h3)
  · ext q
    constructor
    · intro h
      obtain ⟨m,hm,rfl⟩ := mem_image.mp h
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      rwa [hq n hn]
    · intro h
      exact mem_image.mpr ⟨q/p,mem_image_of_mem _ h,hq q h⟩

lemma DeltaDiv.prime (hp : p.Prime) (h : DeltaDiv d (Q/p) (N/p) B) :
    DeltaDiv (p*d) Q N (cost p d * B) := by
  intro A ha I hi b
  obtain ⟨J,hj,rfl⟩ := split_indices hp.pos hi
  rw [sum_image (show Set.InjOn (fun q => p*q) J from
    fun _ _ _ _ hq => Nat.eq_of_mul_eq_mul_left hp.pos hq)]
  calc
    _ ≤ ∑ q ∈ J, cost p d *
        ∑ j ∈ A.image (direction p), quad (part A p j) b (subKernel p q) := by
      exact sum_le_sum fun q hq => prime_reduce ha hp (hj q hq).1 (hj q hq).2.2 b
    _ ≤ _ := by
      rw [← mul_sum,sum_comm,mul_assoc,← sum_part A p (fun v => ‖b v‖^2)]
      apply mul_le_mul_of_nonneg_left _ (cost_nonneg p d)
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      obtain ⟨f,hf⟩ := ha.part_compression p j
      obtain ⟨c,hc⟩ := hf.pull b
      have ht := h _ (hf.shape (ha.subset (part_subset A p j)) hp.pos) J hj c
      rw [hf.weights hc] at ht
      refine le_trans (le_of_eq ?_) ht
      exact sum_congr rfl fun q _ => hf.quad hc _ _ (subKernel_cancel hp.pos q)

lemma Delta.divisor (hd : 0 < d) (h : Delta (Q/d) (N/d) B) :
    DeltaDiv d Q N (psi d * B) := by
  induction d using Nat.strong_induction_on generalizing Q N with
  | ind d ih =>
    by_cases he : d = 1
    · subst d
      simp only [Nat.cast_one,div_one] at h
      rw [psi_one,one_mul]
      exact h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨m,rfl⟩ := hpd
    have hm := Nat.pos_of_ne_zero (right_ne_zero_of_mul hd.ne')
    have hlt : m < p*m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    rw [Nat.cast_mul,← div_div,← div_div] at h
    have h' := ih m hlt hm h
    rw [psi_cost hp hm,mul_assoc]
    exact DeltaDiv.prime hp h'

lemma DeltaDiv.with_direction (h : DeltaDiv d Q (N/p) B) (hp : 0 < p)
    {A : Finset ZPoint} (ha : Shape N A)
    (hc : ∀ v ∈ A, ∀ w ∈ A, (p:ℤ) ∣ det v w)
    {I : Finset ℕ} (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q ∧ d ∣ q)
    (hr : ∀ q ∈ I, q.Coprime p) : DirectBound I A B := by
  intro b
  obtain ⟨f,hf⟩ := ha.compress p hc
  obtain ⟨c,he⟩ := hf.pull b
  have ht := h _ (hf.shape ha hp) I hi c
  rw [hf.weights he] at ht
  refine le_trans (le_of_eq ?_) ht
  exact sum_congr rfl fun q hq => hf.quad he _ _ (kernel_dilate (hr q hq))

end

end WangSieve

end SourceProjDelta

/- ProjSchur -/
section SourceProjSchur

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

def repWeight (q : ℕ) (v : ZPoint) (x : RPoint q) : ℝ := (atom (red q v) x).re

lemma atom_real (q : ℕ) (v : ZPoint) (x : RPoint q) :
    atom (red q v) x = (repWeight q v x : ℂ) := by
  unfold repWeight atom cutoff term
  split <;> simp

lemma repWeight_pair {v w : ZPoint} (hv : prim v) (hw : prim w) (q : ℕ) [NeZero q] :
    (∑ x : RPoint q, repWeight q v x * repWeight q w x) =
      mass q * kernel q (det v w) := by
  have he := atom_inner (hv.red_primitive q) (hw.red_primitive q)
  rw [(atom_layer _).pavg_mul,term_full _ _ (red_cross v w q).symm,
    div_eq_iff (mass_ne q),mul_comm] at he
  simp only [atom_real] at he
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using he

lemma repWeight_sq {v : ZPoint} (hv : prim v) (q : ℕ) [NeZero q] :
    (∑ x : RPoint q, repWeight q v x ^ 2) =
      mass q * kernel q 0 := by
  simpa only [sq,show det v v = 0 by unfold det; ring] using repWeight_pair hv hv q

def repTimes (q : ℕ) (x : RPoint q) (b : ZPoint → ℂ) (v : ZPoint) : ℂ :=
  (repWeight q v x : ℂ) * b v

variable {A : Finset ZPoint} {B : ℝ} {I : Finset ℕ}

lemma repTimes_energy (ha : ∀ v ∈ A, prim v) (q : ℕ) [NeZero q] (b : ZPoint → ℂ) :
    (∑ x : RPoint q, ∑ v ∈ A, ‖repTimes q x b v‖^2) =
      mass q * kernel q 0 * ∑ v ∈ A, ‖b v‖^2 := by
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro v hv
  simp only [repTimes,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← sum_mul,repWeight_sq (ha v hv)]

lemma repTimes_quad (ha : ∀ v ∈ A, prim v) (q : ℕ) [NeZero q]
    (b : ZPoint → ℂ) (K : ℤ → ℝ) :
    (∑ x : RPoint q, quad A (repTimes q x b) K) =
      mass q * quad A b (fun D => kernel q D * K D) := by
  unfold quad
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro w hw
  have he (x : RPoint q) : (conj (repTimes q x b v) * repTimes q x b w).re =
      repWeight q v x * repWeight q w x * (conj (b v) * b w).re := by
    simp only [repTimes,map_mul,Complex.conj_ofReal]
    rw [mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  simp only [he,← sum_mul,repWeight_pair (ha v hv) (ha w hw)]
  ring

lemma DirectBound.schur (h : DirectBound I A B) (ha : ∀ v ∈ A, prim v)
    (q : ℕ) [NeZero q] (b : ZPoint → ℂ) :
    (∑ m ∈ I, quad A b (fun D => kernel q D * kernel m D)) ≤
      kernel q 0 * (B * ∑ v ∈ A, ‖b v‖^2) := by
  apply le_of_mul_le_mul_left _ (mass_pos q)
  rw [mul_sum]
  simp_rw [← repTimes_quad ha q b]
  rw [sum_comm]
  calc
    _ ≤ ∑ x : RPoint q, B * ∑ v ∈ A, ‖repTimes q x b v‖^2 :=
      sum_le_sum fun x _ => h (repTimes q x b)
    _ = _ := by rw [← mul_sum,repTimes_energy ha q b]; ring

end

end WangSieve

end SourceProjSchur

/- ProjAmplify -/
section SourceProjAmplify

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

lemma binary_kernel_zero (a : ℕ) :
    kernel (2^(a+2)) 0 = (2:ℝ)^a * 3 := by
  rw [kernel_prime_pow Nat.prime_two (a+1)]
  simp only [congrKernel_dvd,dvd_zero,ite_true,psi_prime_pow Nat.prime_two]
  norm_num
  ring

lemma binary_kernel_sq (a : ℕ) (D : ℤ) :
    kernel (2^(a+2)) D ^ 2 =
      kernel (2^(a+2)) 0 * congrKernel (2^(a+1)) D := by
  rw [binary_kernel_zero,kernel_prime_pow Nat.prime_two (a+1)]
  simp only [congrKernel_dvd,psi_prime_pow Nat.prime_two]
  by_cases h : (((2:ℕ)^(a+2):ℕ):ℤ) ∣ D
  · have h' : (((2:ℕ)^(a+1):ℕ):ℤ) ∣ D := by
      exact dvd_trans (by rw [pow_succ (2:ℕ) (a+1),Nat.cast_mul]; exact dvd_mul_right _ _) h
    rw [ite_eq_left h,ite_eq_left h']
    push_cast
    ring
  rw [ite_eq_right h]
  split <;> push_cast <;> ring

lemma binary_kernel_prod (a : ℕ) {n : ℕ} (hn : Nat.Coprime 2 n) (D : ℤ) :
    kernel (2^(a+2)) D * kernel (2^(a+2)*n) D =
      kernel (2^(a+2)) 0 * ∑ j ∈ range (a+2), kernel (2^j*n) D := by
  rw [kernel_mul (hn.pow_left _),← mul_assoc,← sq,binary_kernel_sq,
    ← kernel_sum (2^(a+1)) (by positivity),Nat.sum_divisors_prime_pow Nat.prime_two,
    mul_assoc,sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => (kernel_mul (hn.pow_left _) D).symm

lemma binary_quad (A : Finset ZPoint) (b : ZPoint → ℂ) (a : ℕ)
    {n : ℕ} (hn : Nat.Coprime 2 n) :
    quad A b (fun D => kernel (2^(a+2)) D * kernel (2^(a+2)*n) D) =
      kernel (2^(a+2)) 0 * ∑ j ∈ range (a+2), kform A b (2^j*n) := by
  simp only [binary_kernel_prod a hn]
  rw [quad_mul]
  congr 1
  unfold quad kform
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]

lemma DirectBound.binary {B : ℝ} {A : Finset ZPoint} {I : Finset ℕ} (a : ℕ)
    (h : DirectBound (I.image (fun n => 2^(a+2)*n)) A B)
    (ha : ∀ v ∈ A, prim v) (hi : ∀ n ∈ I, Nat.Coprime 2 n) (b : ZPoint → ℂ) :
    (∑ n ∈ I, ∑ j ∈ range (a+2), kform A b (2^j*n)) ≤ B * ∑ v ∈ A, ‖b v‖^2 := by
  have he := h.schur ha (2^(a+2)) b
  have hp : 0 < kernel (2^(a+2)) 0 := by rw [binary_kernel_zero]; positivity
  apply le_of_mul_le_mul_left _ hp
  rw [sum_image (show Set.InjOn (fun n => 2^(a+2)*n) I from
    fun _ _ _ _ hq => Nat.eq_of_mul_eq_mul_left (by positivity) hq)] at he
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) he
  exact sum_congr rfl fun n hn => (binary_quad A b a (hi n hn)).symm

end

end WangSieve

end SourceProjAmplify

/- ProjExp -/
section SourceProjExp

namespace WangSieve

noncomputable section

def FirstExp (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N →
    Delta Q N (C * (Q*N)^ε * (Q^2 + N^β))

def SecondExp (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N →
    Delta Q N (C * (Q*N)^ε * (Q^(2*α) + N))

def WideQ (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → 4*N ≤ Q^2 →
    Delta Q N (C * (Q*N)^ε * (Q^2 + N^(2*α-1) * Q^(2-2*α)))

def WideN (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ Q N : ℝ, 1 ≤ Q → 1 ≤ N → Q^2 ≤ N →
    Delta Q N (C * (Q*N)^ε * (N + Q^2 * (max 1 (Q^4/N))^(β-1)))

end

end WangSieve

end SourceProjExp

/- ProjCoverage -/
section SourceProjCoverage

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

lemma cover_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → ℝ)
    (g : κ → ι) (hf : ∀ x, 0 ≤ f x) (hc : ∀ x ∈ s, ∃ y ∈ t, g y = x) :
    (∑ x ∈ s, f x) ≤ ∑ y ∈ t, f (g y) := by
  have hh (x : ι) (hx : x ∈ s) :
      f x ≤ ∑ y ∈ t, if g y = x then f (g y) else 0 := by
    obtain ⟨y,hy,rfl⟩ := hc x hx
    have hp : ∀ z ∈ t, 0 ≤ if g z = g y then f (g z) else 0 := by
      intro z _
      split <;> simp [hf]
    simpa only [ite_true] using single_le_sum hp hy
  refine le_trans (sum_le_sum hh) ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  simp only [sum_ite_eq]
  split <;> simp [hf]

def oddSet (Q : ℝ) (a : ℕ) :=
  (Icc 1 ⌊Q⌋₊).filter (fun m => Nat.Coprime 2 m ∧ Q ≤ (2:ℝ)^(a+2) * m ∧
     (2:ℝ)^(a+2) * m ≤ 4*Q)

def oddCover (Q : ℝ) (k : ℕ) :=
  (range (k+1)).sigma fun a => (oddSet Q a) ×ˢ (range (a+2))

def coverVal (x : (_a : ℕ) × ℕ × ℕ) : ℕ := 2^x.2.2 * x.2.1

lemma odd_coverage {Q : ℝ} {k q : ℕ} (hk : Q < 2^(k+1))
    (hq : 0 < q) (hq' : (q:ℝ) ≤ Q) : ∃ x ∈ oddCover Q k, coverVal x = q := by
  obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' 2 Nat.prime_two.ne_one
  have hm1 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hq.ne')
  have hm2 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmp : (0:ℝ) < m := by positivity
  push_cast at hq'
  have hm3 : (m:ℝ) ≤ Q := le_trans (le_mul_of_one_le_left hmp.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) hq'
  obtain ⟨a,ha,ha'⟩ := exists_nat_pow_near ((one_le_div hmp).mpr hm3) (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀ hmp] at ha
  rw [div_lt_iff₀ hmp] at ha'
  have hak : a < k+1 := by
    by_contra! hn
    have he : (2:ℝ)^(k+1) ≤ 2^a := pow_le_pow_right₀ (by norm_num) hn
    exact (not_lt.mpr (le_trans he (le_trans (le_mul_of_one_le_right (by positivity) hm2) ha))) hk
  have hja : j < a+2 := by
    by_contra! hn
    have he : (2:ℝ)^(a+1) ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_lt.mpr (le_trans (mul_le_mul_of_nonneg_right he hmp.le) hq')) ha'
  refine ⟨⟨a,(m,j)⟩,?_,rfl⟩
  rw [oddCover,mem_sigma,mem_product]
  refine ⟨mem_range.mpr hak,?_,mem_range.mpr hja⟩
  rw [oddSet,mem_filter,mem_Icc]
  refine ⟨⟨hm1,Nat.le_floor hm3⟩,Nat.prime_two.coprime_iff_not_dvd.mpr hm,?_,?_⟩
  · rw [pow_succ (2:ℝ) (a+1)]
    nlinarith
  · rw [pow_add]
    nlinarith

lemma binary_cover_bound {Q B : ℝ} {k : ℕ} {A : Finset ZPoint} {I : Finset ℕ}
    (ha : ∀ v ∈ A, prim v) (hk : Q < 2^(k+1)) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q)
    (h : ∀ J : Finset ℕ, (∀ q ∈ J, Q ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*Q) → DirectBound J A B) :
    DirectBound I A (((k:ℝ)+1)*B) := by
  intro b
  refine le_trans (cover_sum I (oddCover Q k) (kform A b) coverVal
    (kform_nonneg ha b) (fun q hq => odd_coverage hk (hi q hq).1 (hi q hq).2)) ?_
  rw [oddCover,sum_sigma]
  calc
    _ ≤ ∑ _ ∈ range (k+1), B * ∑ v ∈ A, ‖b v‖^2 := by
      apply sum_le_sum
      intro a _
      rw [sum_product]
      have ht : ∀ q : ℕ, q ∈ (oddSet Q a).image (fun m => (2:ℕ)^(a+2)*m) →
          Q ≤ (q:ℝ) ∧ (q:ℝ) ≤ 4*Q := by
        intro q hq
        obtain ⟨m,hm,rfl⟩ := mem_image.mp hq
        push_cast
        exact (mem_filter.mp hm).2.2
      exact DirectBound.binary a (h _ ht) ha (fun _ hm => (mem_filter.mp hm).2.1) b
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

end

end WangSieve

end SourceProjCoverage

/- ProjLoss -/
section SourceProjLoss

namespace WangSieve

open Finset RPoint
open scoped Classical

noncomputable section

def geomCost (δ : ℝ) := 1 + ((2:ℝ)^δ - 1)⁻¹

lemma geomCost_one {δ : ℝ} (hδ : 0 < δ) : 1 ≤ geomCost δ := by
  have h : (0:ℝ) < 2^δ - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hδ)
  exact le_add_of_nonneg_right (inv_nonneg.mpr h.le)

lemma geomCost_pos {δ : ℝ} (hδ : 0 < δ) : 0 < geomCost δ :=
  lt_of_lt_of_le zero_lt_one (geomCost_one hδ)

lemma dyad_cost {δ X : ℝ} {k : ℕ} (hδ : 0 < δ) (h : 2^k ≤ X) :
    (k:ℝ)+1 ≤ geomCost δ * X^δ := by
  have ht : (1:ℝ) < 2^δ := Real.one_lt_rpow (by norm_num) hδ
  have hp : (0:ℝ) < 2^δ - 1 := sub_pos.mpr ht
  have he := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 2^δ by linarith) k
  have hx := Real.rpow_le_rpow (by positivity) h hδ.le
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)] at hx
  have h1 : (k:ℝ) ≤ ((2:ℝ)^δ - 1)⁻¹ * X^δ := by
    rw [← div_eq_inv_mul,le_div_iff₀ hp]
    linarith
  have h2 : 1 ≤ X^δ := le_trans (one_le_pow₀ ht.le) hx
  unfold geomCost
  linarith

lemma rpow_finprod {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i ∈ s, 0 ≤ g i)
    (δ : ℝ) : (∏ i ∈ s, g i)^δ = ∏ i ∈ s, (g i)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,Real.mul_rpow (hg a (mem_insert_self _ _))
      (prod_nonneg fun i hi => hg i (mem_insert_of_mem hi)),
      ih (fun i hi => hg i (mem_insert_of_mem hi))]

def smallCost (δ : ℝ) (p : ℕ) := if (p:ℝ)^δ < 2 then geomCost δ else 1

lemma prime_cost {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((k:ℝ)+1) ≤ smallCost δ p * ((p:ℝ)^k)^δ := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold smallCost
  split
  · exact dyad_cost hδ (pow_le_pow_left₀ (by norm_num) hp2 _)
  · rename_i h
    have ha := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 2 by norm_num) k
    rw [one_mul,← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul_natCast (by positivity)]
    exact le_trans (by linarith : (k:ℝ)+1 ≤ 2^k) (pow_le_pow_left₀ (by norm_num) (not_lt.mp h) k)

lemma divisor_cost {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^δ := by
  let P := ⌈(2:ℝ)^(1/δ)⌉₊
  refine ⟨geomCost δ ^ P,one_le_pow₀ (geomCost_one hδ),?_⟩
  intro n hn
  have hcard : (n.divisors.card:ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1) := by
    rw [Nat.card_divisors hn.ne']
    push_cast
    rfl
  have hp : (n:ℝ)^δ =
      ∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^δ := by
    have hf := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod,Nat.support_factorization] at hf
    rw [← rpow_finprod _ _ (fun i _ => by positivity)]
    exact congrArg (fun x : ℝ => x^δ) (by exact_mod_cast hf.symm)
  have hc : (∏ p ∈ n.primeFactors, smallCost δ p) ≤ geomCost δ ^ P := by
    let T := n.primeFactors.filter (fun p : ℕ => (p:ℝ)^δ < 2)
    have ht : T ⊆ range P := by
      intro p h
      have hx := (mem_filter.mp h).2
      rw [mem_range]
      by_contra! hh
      have hr : (2:ℝ)^(1/δ) ≤ p := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hh)
      have hz := Real.rpow_le_rpow (by positivity) hr hδ.le
      rw [← Real.rpow_mul (by norm_num),one_div_mul_cancel hδ.ne',Real.rpow_one] at hz
      exact not_lt.mpr hz hx
    unfold smallCost
    rw [← prod_filter,prod_const]
    exact pow_le_pow_right₀ (geomCost_one hδ) ((card_le_card ht).trans_eq (card_range _))
  rw [hcard,hp]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, smallCost δ p * ((p:ℝ)^n.factorization p)^δ :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun p h => prime_cost hδ (Nat.prime_of_mem_primeFactors h) _)
    _ ≤ _ := by
      rw [prod_mul_distrib]
      exact mul_le_mul_of_nonneg_right hc (prod_nonneg fun _ _ => by positivity)

end

end WangSieve

end SourceProjLoss

/- ProjStart -/
section SourceProjStart

namespace WangSieve

open Finset RPoint
open scoped Classical ArithmeticFunction.Moebius ComplexConjugate

noncomputable section

lemma psi_le_tau (q : ℕ) [NeZero q] : psi q ≤ (q:ℝ) * q.divisors.card := by
  rw [psi_euler,Nat.card_divisors (NeZero.ne q),Nat.cast_prod]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have hp1 := Nat.pos_of_mem_primeFactors hp
  have hp2 : 1 ≤ q.factorization p := by
    rw [Nat.one_le_iff_ne_zero,← Finsupp.mem_support_iff,Nat.support_factorization]
    exact hp
  have ht : (1:ℝ) ≤ q.factorization p := by exact_mod_cast hp2
  have hu : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp1)
  push_cast
  linarith

lemma psi_lower (q : ℕ) [NeZero q] : (q:ℝ) ≤ psi q := by
  have hp : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [psi,le_div_iff₀ hp]
  exact mass_lower q

lemma psi_nonneg (q : ℕ) : 0 ≤ psi q := by
  by_cases h : q = 0
  · simp [h]
  have : NeZero q := ⟨h⟩
  exact (psi_pos q).le

def divsAt (Q : ℝ) (D : ℤ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter fun d : ℕ => (d:ℤ) ∣ D

lemma mem_divsAt {Q : ℝ} {d : ℕ} {D : ℤ} (hd : d ∈ divsAt Q D) :
    0 < d ∧ (d:ℝ) ≤ Q ∧ (d:ℤ) ∣ D := by
  obtain ⟨hd,hdd⟩ := mem_filter.mp hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  exact ⟨h1,(Nat.le_floor_iff' (by omega)).mp h2,hdd⟩

lemma divsAt_zero (Q : ℝ) (hq : 0 ≤ Q) :
    ((divsAt Q 0).card:ℝ) ≤ Q := by
  have hc : (divsAt Q 0).card = ⌊Q⌋₊ := by simp [divsAt,Nat.card_Icc]
  rw [hc]
  exact Nat.floor_le hq

lemma divsAt_nonzero {D : ℤ} (hd : D ≠ 0) (Q : ℝ) :
    divsAt Q D ⊆ D.natAbs.divisors := by
  intro d h
  refine Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr (mem_divsAt h).2.2

lemma multiples_count {Q : ℝ} {I : Finset ℕ} (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q)
    {d : ℕ} (hd : 0 < d) (hQ : 0 ≤ Q) :
    ((I.filter fun q => d ∣ q).card:ℝ) ≤ Q/d := by
  have hh : ∀ q ∈ I.filter (fun q => d ∣ q), d*(q/d) = q :=
    fun _ h => Nat.mul_div_cancel' (mem_filter.mp h).2
  have hc : (I.filter fun q => d ∣ q).card ≤ (Icc 1 ⌊Q/d⌋₊).card := by
    refine card_le_card_of_injOn (fun q => q/d) ?_ ?_
    · intro q hq
      obtain ⟨hp,hb⟩ := hi q (mem_filter.mp hq).1
      have he := hh q hq
      refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun hz => ?_),Nat.le_floor ?_⟩
      · dsimp at hz
        rw [hz,mul_zero] at he
        exact hp.ne he
      · rw [le_div_iff₀ (by positivity : 0 < (d:ℝ)),mul_comm,← Nat.cast_mul,he]
        exact hb
    · intro x hx y hy he
      exact (hh x hx).symm.trans ((congrArg (d * ·) he).trans (hh y hy))
  have ht : (I.filter fun q => d ∣ q).card ≤ ⌊Q/d⌋₊ := by simpa [Nat.card_Icc] using hc
  exact le_trans (Nat.cast_le.mpr ht) (Nat.floor_le (by positivity))

lemma abs_kernel_le {Q : ℝ} {q : ℕ} (hq : (q:ℝ) ≤ Q) (D : ℤ) :
    |kernel q D| ≤ ∑ d ∈ divsAt Q D, if d ∣ q then psi d else 0 := by
  let J := q.divisors.filter (fun d : ℕ => (d:ℤ) ∣ D)
  have hs : J ⊆ divsAt Q D := by
    intro d hd
    obtain ⟨ht,hdd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ht,Nat.le_floor
      (le_trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ht).2)
        (Nat.dvd_of_mem_divisors ht))) hq)⟩,hdd⟩
  have he : kernel q D = ∑ d ∈ J, (μ (q/d):ℝ) * psi d := by
    rw [kernel,Nat.sum_divisorsAntidiagonal' (fun i j => (μ i:ℝ) * congrKernel j D)]
    unfold J
    simp only [sum_filter,congrKernel_dvd,mul_ite,mul_zero]
  rw [he]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => ?_))
  · refine sum_le_sum fun d hd => ?_
    have hp : |(μ (q/d):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [abs_mul,abs_of_nonneg (psi_nonneg d),ite_eq_left
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)]
    exact mul_le_of_le_one_left (psi_nonneg d) hp
  · split <;> simp [psi_nonneg]

end

end WangSieve

end SourceProjStart

/- ProjBoxCore -/
section SourceProjBoxCore

namespace WangSieve.BoxGeometry

open Finset
open scoped Classical

noncomputable section

/-- Determinant norm in the frame (v,w), integral even when that frame has
index greater than one. -/
def height (v w t : ZPoint) : ℕ := max (det v t).natAbs (det w t).natAbs

lemma abs_nat (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

lemma height_eq (v w t : ZPoint) :
    (height v w t:ℝ) = max |(det v t:ℝ)| |(det w t:ℝ)| := by
  rw [height, Nat.cast_max, abs_nat, abs_nat]

lemma height_swap (v w t : ZPoint) : height w v t = height v w t :=
  max_comm _ _

lemma det_flip (v w : ZPoint) : det w v = -det v w := by unfold det; ring

lemma abs_flip (v w : ZPoint) : |(det w v:ℝ)| = |(det v w:ℝ)| := by
  rw [det_flip v w, Int.cast_neg, abs_neg]

lemma plucker (v w x y : ZPoint) :
    det v w * det x y = det v x * det w y - det w x * det v y := by
  unfold det
  ring

lemma abs_det_le (v w x y : ZPoint) :
    |(det v w:ℝ)| * |(det x y:ℝ)| ≤ 2*(height v w x:ℝ)*(height v w y:ℝ) := by
  rw [← abs_mul, ← Int.cast_mul, plucker, Int.cast_sub, Int.cast_mul, Int.cast_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, height_eq, height_eq, two_mul, add_mul]
  exact add_le_add (mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (le_max_left _ _))) (mul_le_mul (le_max_right _ _) (le_max_left _ _)
      (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _)))

lemma basis_partner {u : ZPoint} (hu : prim u) : ∃ z : ZPoint, det u z = 1 := by
  obtain ⟨a,b,h⟩ := hu
  exact ⟨(-b,a), by simp only [det]; linear_combination h⟩

lemma partner_prim {u z : ZPoint} (h : det u z = 1) : prim z := by
  unfold det at h
  exact ⟨-u.2,u.1,by linear_combination h⟩

lemma height_pos {v w : ZPoint} (hd : 0 < |(det v w:ℝ)|) {u : ZPoint}
    (hu : prim u) : 0 < height v w u := by
  obtain ⟨z,hz⟩ := basis_partner hu
  by_contra hn
  have h0 : height v w u = 0 := Nat.eq_zero_of_not_pos hn
  have h := abs_det_le v w u z
  simp only [h0,hz,Nat.cast_zero,Int.cast_one,abs_one,mul_one,mul_zero,zero_mul] at h
  exact hd.not_ge h

lemma shortest (v w : ZPoint) (hv : prim v) :
    ∃ u : ZPoint, prim u ∧ ∀ z, prim z → height v w u ≤ height v w z := by
  let P (r : ℕ) := ∃ u : ZPoint, prim u ∧ height v w u = r
  have h : ∃ r, P r := ⟨_,v,hv,rfl⟩
  obtain ⟨u,hu,he⟩ := Nat.find_spec h
  refine ⟨u,hu,fun z hz => ?_⟩
  rw [he]
  exact Nat.find_min' h ⟨z,hz,rfl⟩

/-- Subtracting the nearest integer multiple of u from a Bézout partner avoids
any divisibility or parity proviso. -/
lemma reduced_partner {u : ZPoint} (hu : prim u) (v : ZPoint)
    (hvu : 0 < |(det v u:ℝ)|) :
    ∃ z : ZPoint, det u z = 1 ∧ |(det v z:ℝ)| ≤ |(det v u:ℝ)|/2 := by
  obtain ⟨z,hz⟩ := basis_partner hu
  let k := round ((det v z:ℝ) / (det v u:ℝ))
  let y : ZPoint := (z.1-k*u.1,z.2-k*u.2)
  have hy : det u y = det u z := by simp only [y, det]; ring
  have hv : det v y = det v z - k * det v u := by simp only [y, det]; ring
  have hb := abs_pos.mp hvu
  refine ⟨y,hy.trans hz,?_⟩
  rw [hv,Int.cast_sub,Int.cast_mul]
  calc
    _ = |((det v z:ℝ)/(det v u:ℝ)) - (k:ℝ)| * |(det v u:ℝ)| := by
      rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hb]
    _ ≤ 1/2 * |(det v u:ℝ)| :=
      mul_le_mul_of_nonneg_right (abs_sub_round _) (abs_nonneg _)
    _ = _ := by ring

lemma reduced_bound {v w u z : ZPoint} (hz : det u z = 1)
    (hv : (height v w u:ℝ) = |(det v u:ℝ)|)
    (hsmall : |(det v z:ℝ)| ≤ |(det v u:ℝ)|/2)
    (hmin : height v w u ≤ height v w z) :
    (height v w u:ℝ)*(height v w z:ℝ) ≤ 2*|(det v w:ℝ)| := by
  have hm := (Nat.cast_le (α:=ℝ)).mpr hmin
  have hw : |(det w u:ℝ)| ≤ (height v w u:ℝ) := by rw [height_eq]; exact le_max_right _ _
  rw [← hv] at hsmall
  have hl : (height v w z:ℝ) = |(det w z:ℝ)| := by
    have h := height_eq v w z
    rcases le_total |(det v z:ℝ)| |(det w z:ℝ)| with hle|hle
    · exact h.trans (max_eq_right hle)
    · rw [max_eq_left hle] at h
      linarith only [h,hsmall,hm,hle,abs_nonneg (det w z:ℝ)]
  have he : det v u * det w z = det v w + det w u * det v z := by
    have h := plucker v w u z
    rw [hz,mul_one] at h
    linear_combination -h
  have hprod : |(det w u:ℝ)| * |(det v z:ℝ)| ≤
      (height v w u:ℝ) * ((height v w z:ℝ)/2) :=
    mul_le_mul hw (hsmall.trans (by gcongr)) (abs_nonneg _) (by positivity)
  have h : (height v w u:ℝ)*(height v w z:ℝ) ≤
      |(det v w:ℝ)| + |(det w u:ℝ)| * |(det v z:ℝ)| := by
    rw [hv,hl,← abs_mul,← Int.cast_mul,he,Int.cast_add,Int.cast_mul,← abs_mul]
    exact abs_add_le _ _
  linarith only [h,hprod]

end
end WangSieve.BoxGeometry

end SourceProjBoxCore

/- ProjBox -/
section SourceProjBox

namespace WangSieve

open Finset
open scoped Classical

noncomputable section

namespace BoxGeometry

/-- A unimodular frame with small product of its determinant widths. -/
lemma exists_frame {v w : ZPoint} (hv : prim v) (hd : 0 < |(det v w:ℝ)|) :
    ∃ u z : ZPoint, det u z = 1 ∧
      (height v w u:ℝ)*(height v w z:ℝ) ≤ 2*|(det v w:ℝ)| := by
  obtain ⟨u,hu,hmin⟩ := shortest v w hv
  have hp : 0 < (height v w u:ℝ) := Nat.cast_pos.mpr (height_pos hd hu)
  rcases le_total |(det w u:ℝ)| |(det v u:ℝ)| with h|h
  · have he := (height_eq v w u).trans (max_eq_left h)
    obtain ⟨z,hz,hsmall⟩ := reduced_partner hu v (hp.trans_eq he)
    exact ⟨u,z,hz,reduced_bound hz he hsmall (hmin z (partner_prim hz))⟩
  · have he := (height_eq w v u).trans (max_eq_left h)
    have he' : (height v w u:ℝ) = |(det w u:ℝ)| := by rw [← height_swap v w u]; exact he
    obtain ⟨z,hz,hsmall⟩ := reduced_partner hu w (hp.trans_eq he')
    have hm : height w v u ≤ height w v z := by
      rw [height_swap v w u,height_swap v w z]
      exact hmin z (partner_prim hz)
    have hb := reduced_bound hz he hsmall hm
    rw [height_swap v w u,height_swap v w z,abs_flip v w] at hb
    exact ⟨u,z,hz,hb⟩

def coordinates (u z x : ZPoint) : ZPoint := (det x z,det u x)

lemma coordinates_det {u z : ZPoint} (h : det u z = 1) (x y : ZPoint) :
    det (coordinates u z x) (coordinates u z y) = det x y := by
  simp only [coordinates,det] at h ⊢
  linear_combination (x.1*y.2-x.2*y.1)*h

lemma coordinates_prim {u z : ZPoint} (h : det u z = 1) {x : ZPoint} (hx : prim x) :
    prim (coordinates u z x) := by
  obtain ⟨a,b,hx⟩ := hx
  refine ⟨a*u.1+b*u.2,a*z.1+b*z.2,?_⟩
  simp only [coordinates,det] at h ⊢
  linear_combination hx + (a*x.1 + b*x.2)*h

lemma coordinates_compress {N : ℝ} {A : Finset ZPoint} (ha : Shape N A)
    {u z : ZPoint} (hz : det u z = 1) : Compression A 1 (coordinates u z) := by
  constructor
  · exact fun x hx => coordinates_prim hz (ha.primitive x hx)
  · intro x hx y hy he
    apply ha.separate x hx y hy
    rw [← coordinates_det hz,he,det]
    ring
  · intro x _ y _
    rw [Nat.cast_one,one_mul,coordinates_det hz]

lemma width_bound {v w x : ZPoint} (hd : 0 < |(det v w:ℝ)|)
    (hx : (height v w x:ℝ) ≤ |(det v w:ℝ)|) (z : ZPoint) :
    (det x z).natAbs ≤ 2*height v w z := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [abs_nat, Nat.cast_mul, Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ 2*(height v w x:ℝ)*(height v w z:ℝ) := abs_det_le v w x z
    _ ≤ 2*|(det v w:ℝ)| *(height v w z:ℝ) := by gcongr
    _ = _ := by ring

end BoxGeometry

open BoxGeometry

/-- Normalize a primitive separated set of determinant diameter N by a
unimodular coordinate change. The minimal-height vector and a reduced Bézout
partner give a box of area ≤ 8N without a convexity or lattice theorem. -/
theorem Shape.box_eight {N : ℝ} {A : Finset ZPoint} (ha : Shape N A) (hn : 1 ≤ N) :
    ∃ (M L : ℕ) (f : ZPoint → ZPoint), 1 ≤ M ∧ 1 ≤ L ∧ (M:ℝ)*L ≤ 8*N ∧
      Compression A 1 f ∧ ∀ v ∈ A, (f v).1.natAbs ≤ M ∧ (f v).2.natAbs ≤ L := by
  by_cases hall : ∀ x ∈ A, ∀ y ∈ A, det x y = 0
  · refine ⟨1,1,fun _ => (1,0),le_rfl,le_rfl,by push_cast; linarith,?_,?_⟩
    · refine ⟨fun _ _ => isCoprime_one_left,?_,?_⟩
      · intro x hx y hy _
        exact ha.separate x hx y hy (hall x hx y hy)
      · intro x hx y hy
        rw [hall x hx y hy]
        simp [det]
    · intro x _
      norm_num
  push Not at hall
  obtain ⟨x,hx,y,hy,hxy⟩ := hall
  let f (p : ZPoint × ZPoint) := |(det p.1 p.2:ℝ)|
  obtain ⟨⟨v,w⟩,hvw,hmax⟩ := exists_max_image (A ×ˢ A) f
    ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨hv,hw⟩ := mem_product.mp hvw
  have hd : 0 < |(det v w:ℝ)| :=
    lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hxy))
      (hmax (x,y) (mem_product.mpr ⟨hx,hy⟩))
  have hN := ha.diameter v hv w hw
  obtain ⟨u,z,hz,huv⟩ := exists_frame (ha.primitive v hv) hd
  have hu : prim u := by
    unfold det at hz
    exact ⟨z.2,-z.1,by linear_combination hz⟩
  have hu0 := height_pos hd hu
  have hz0 := height_pos hd (partner_prim hz)
  refine ⟨2*height v w z,2*height v w u,coordinates u z,by omega,by omega,?_,
    coordinates_compress ha hz,?_⟩
  · push_cast
    linarith only [huv,hN]
  · intro t ht
    have ht' : (height v w t:ℝ) ≤ |(det v w:ℝ)| := by
      rw [height_eq]
      exact max_le (hmax (v,t) (mem_product.mpr ⟨hv,ht⟩))
        (hmax (w,t) (mem_product.mpr ⟨hw,ht⟩))
    refine ⟨width_bound hd ht' z,?_⟩
    change (det u t).natAbs ≤ _
    rw [det_flip t u,Int.natAbs_neg]
    exact width_bound hd ht' u

theorem Shape.box {N : ℝ} {A : Finset ZPoint} (ha : Shape N A) (hn : 1 ≤ N) :
    ∃ (M L : ℕ) (f : ZPoint → ZPoint), 1 ≤ M ∧ 1 ≤ L ∧ (M:ℝ)*L ≤ 100*N ∧
      Compression A 1 f ∧ ∀ v ∈ A, (f v).1.natAbs ≤ M ∧ (f v).2.natAbs ≤ L := by
  obtain ⟨M,L,f,hm,hl,ha,hf,hb⟩ := ha.box_eight hn
  exact ⟨M,L,f,hm,hl,by linarith,hf,hb⟩

end
end WangSieve

end SourceProjBox

/- ProjSize -/
section SourceProjSize

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

variable {Q N C δ : ℝ} {A : Finset ZPoint} {I : Finset ℕ}

lemma Shape.card_le (ha : Shape N A) (hn : 1 ≤ N) : (A.card:ℝ) ≤ 72*N := by
  obtain ⟨M,L,f,hm,hl,hM,hf,hb⟩ := ha.box_eight hn
  let S := fun n : ℕ => Icc (-(n:ℤ)) (n:ℤ)
  have hs (n : ℕ) (h : 1 ≤ n) : (S n).card ≤ 3*n := by
    rw [show S n = Icc (-(n:ℤ)) (n:ℤ) by rfl,Int.card_Icc]
    omega
  have hc : A.card ≤ ((S M) ×ˢ (S L)).card := by
    refine card_le_card_of_injOn f ?_ hf.injective
    intro v hv
    obtain ⟨h1,h2⟩ := hb v hv
    change f v ∈ S M ×ˢ S L
    rw [mem_product]
    exact ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  rw [card_product] at hc
  have hx := hc.trans (Nat.mul_le_mul (hs M hm) (hs L hl))
  have hy : (A.card:ℝ) ≤ (3*M)*(3*L) := by exact_mod_cast hx
  nlinarith

lemma kernel_entry_cost (hq : 1 ≤ Q) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q)
    (hδ : 0 < δ) (hC : 1 ≤ C)
    (ht : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^δ)
    (D : ℤ) :
    (∑ q ∈ I, |kernel q D|) ≤ (divsAt Q D).card * (Q * (C * Q^δ)) := by
  refine le_trans (sum_le_sum fun q h => abs_kernel_le (hi q h).2 D) ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd1,hd2,_⟩ := mem_divsAt hd
  have : NeZero d := ⟨hd1.ne'⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  calc
    _ ≤ (Q/d) * ((d:ℝ) * d.divisors.card) :=
      mul_le_mul (multiples_count hi hd1 (by linarith)) (psi_le_tau d)
        (psi_nonneg d) (div_nonneg (by linarith) (by positivity))
    _ = Q * d.divisors.card := by rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((ht d hd1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd2 hδ.le)
        (by linarith))) (by linarith)

lemma kernel_entry_uniform (hq : 1 ≤ Q) (hn : 1 ≤ N) (hi : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q)
    (hδ : 0 < δ) (hC : 1 ≤ C)
    (ht : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C * (n:ℝ)^δ)
    (ha : Shape N A) (v : ZPoint) (hv : v ∈ A) (w : ZPoint) (hw : w ∈ A) :
    (∑ q ∈ I, |kernel q (det v w)|) ≤
      C^2 * (Q*N)^δ * ((if v = w then Q^2 else 0) + Q) := by
  have hq0 : 0 < Q := by linarith
  have hn0 : 0 < N := by linarith
  have hc0 : 0 < C := by linarith
  refine le_trans (kernel_entry_cost hq hi hδ hC ht _) ?_
  rw [Real.mul_rpow hq0.le hn0.le]
  by_cases hz : det v w = 0
  · rw [hz,ite_eq_left (ha.separate v hv w hw hz)]
    have hcn : 1 ≤ C*N^δ := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hn hδ.le)
    calc
      _ ≤ Q * (Q * (C * Q^δ)) := mul_le_mul_of_nonneg_right (divsAt_zero Q hq0.le) (by positivity)
      _ ≤ (C*N^δ) * (Q * (Q * (C * Q^δ))) := le_mul_of_one_le_left (by positivity) hcn
      _ = C^2 * (Q^δ*N^δ) * Q^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq0.le) (by positivity)
  · have hne : v ≠ w := fun h => hz (by rw [h]; unfold det; ring)
    rw [ite_eq_right hne,zero_add]
    have hd : ((det v w).natAbs:ℝ) ≤ N := by simpa using ha.diameter v hv w hw
    have hc : ((divsAt Q (det v w)).card:ℝ) ≤ C * N^δ :=
      le_trans (Nat.cast_le.mpr (card_le_card (divsAt_nonzero hz Q)))
        ((ht _ (Int.natAbs_pos.mpr hz)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd hδ.le) hc0.le))
    refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) (le_of_eq ?_)
    ring

end

end WangSieve

end SourceProjSize

/- ProjInitial -/
section SourceProjInitial

namespace WangSieve

open Finset RPoint
open scoped Classical ComplexConjugate

noncomputable section

variable {Q N C δ : ℝ} {A : Finset ZPoint} {I : Finset ℕ}

lemma det_swap (v w : ZPoint) : det v w = -det w v := by unfold det; ring

lemma kform_raw_le (A : Finset ZPoint) (b : ZPoint → ℂ) (q : ℕ) :
    kform A b q ≤ ∑ v ∈ A, ‖b v‖^2 * ∑ w ∈ A, |kernel q (det v w)| := by
  let H := fun v w => ‖b v‖^2 * |kernel q (det v w)|
  have hh (v w) :
      2 * ((conj (b v)*b w).re * kernel q (det v w)) ≤ H v w + H w v := by
    have h1 := Complex.abs_re_le_norm (conj (b v) * b w)
    rw [norm_mul,Complex.norm_conj] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (kernel q (det v w)))
    rw [← abs_mul] at h2
    have h3 := (le_abs_self _).trans h2
    have h4 := mul_nonneg (sq_nonneg (‖b v‖-‖b w‖)) (abs_nonneg (kernel q (det v w)))
    unfold H
    rw [det_swap w v,kernel_neg]
    nlinarith
  have he : (∑ v ∈ A, ∑ w ∈ A, 2 * ((conj (b v)*b w).re * kernel q (det v w))) ≤
      ∑ v ∈ A, ∑ w ∈ A, (H v w + H w v) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => hh _ _
  simp only [sum_add_distrib,← mul_sum] at he
  have hs : (∑ v ∈ A, ∑ w ∈ A, H w v) = ∑ v ∈ A, ∑ w ∈ A, H v w := sum_comm
  rw [hs] at he
  unfold kform
  simp only [H,← mul_sum] at he
  linarith

lemma row_bound {B : ℝ} (h : ∀ v ∈ A, (∑ w ∈ A, ∑ q ∈ I, |kernel q (det v w)|) ≤ B) :
    DirectBound I A B := by
  intro b
  refine le_trans (sum_le_sum fun q _ => kform_raw_le A b q) ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [← mul_sum,sum_comm,mul_comm B]
  exact mul_le_mul_of_nonneg_left (h v hv) (sq_nonneg _)

theorem initial_estimate : FirstExp 2 := by
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := divisor_cost hδ
  have hc : 0 < C := by linarith
  refine ⟨73 * C^2, by positivity, ?_⟩
  intro Q N hq hn A ha I hi
  have hp : ∀ q ∈ I, 0 < q ∧ (q:ℝ) ≤ Q := fun q h => ⟨(hi q h).1,(hi q h).2.1⟩
  apply row_bound
  intro v hv
  refine le_trans (sum_le_sum fun w hw => kernel_entry_uniform hq hn hp hδ hC ht ha v hv w hw) ?_
  rw [← mul_sum,sum_add_distrib,sum_ite_eq_of_mem A v (fun _ => Q^2) hv,sum_const,nsmul_eq_mul,
    Real.rpow_two]
  have h0 : 0 < Q := by linarith
  have h1 : 0 < N := by linarith
  have h2 : Q^2 + A.card*Q ≤ 73*(Q^2+N^2) := by
    nlinarith [mul_le_mul_of_nonneg_right (ha.card_le hn) h0.le,sq_nonneg (Q-N)]
  exact le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) (le_of_eq (by ring))

end

end WangSieve

end SourceProjInitial
