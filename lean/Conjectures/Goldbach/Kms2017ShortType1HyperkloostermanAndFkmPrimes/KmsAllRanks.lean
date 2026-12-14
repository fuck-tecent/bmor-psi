import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsPlaneEstimate
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.KmsDistinctMoment

/- For a fixed first triple the number of exceptional fourth indices is bounded
independently of q. The weaker estimate on this set is only needed for the
constant mode. The all_ranks theorem supplies the frozen Type I estimate. -/

open Finset KmsFkm.Roots KmsFkm.Pencil
noncomputable section
namespace KmsFkm.Shift
variable {k q B : ℕ} [Fact q.Prime] {c : ZMod q}

def indexOf (b : Quad) : Four → ℕ := ![b.1.1,b.1.2,b.2.1,b.2.2]

def labels (c : ZMod q) (b : Quad) : Four → ZMod q := fun i => c * indexOf b i

lemma full_eq (k : ℕ) (c : ZMod q) (b : Quad) (u : ZMod q) :
    full k q c b u = complete k (labels c b) u := by
  rw [full,additiveSum,← units_sum_of_zero _ (by simp),complete]
  refine sum_congr rfl fun s _ => ?_
  rw [ite_eq_right s.ne_zero,corr,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  have he (i : Four) : labels c b i * s = c * (s : ZMod q) * indexOf b i :=
    mul_right_comm _ _ _
  simp only [integrand,he]
  rfl

lemma index_lt {b : Quad} (hb : b ∈ boxes B) (i : Four) : indexOf b i < B := by
  simp only [boxes,pairs,mem_product,mem_range] at hb
  fin_cases i
  · exact hb.1.1
  · exact hb.1.2
  · exact hb.2.1
  exact hb.2.2

lemma index_inj {b : Quad} (hb : separate b) : Function.Injective (indexOf b) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hb
  intro i j
  fin_cases i <;> fin_cases j <;> simp [indexOf,h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,
    h3.symm,h4.symm,h5.symm,h6.symm]

lemma labels_cancel (hc : c ≠ 0) (hB : B ≤ q) {b d : Quad}
    (hb : b ∈ boxes B) (hd : d ∈ boxes B) {i j : Four}
    (h : labels c b i = labels c d j) : indexOf b i = indexOf d j := by
  have he := congrArg ZMod.val (mul_left_cancel₀ hc h)
  rwa [ZMod.val_natCast_of_lt ((index_lt hb i).trans_le hB),
    ZMod.val_natCast_of_lt ((index_lt hd j).trans_le hB)] at he

lemma labels_inj (hc : c ≠ 0) (hB : B ≤ q) {b : Quad} (hb : b ∈ distinctBoxes B) :
    Function.Injective (labels c b) := by
  obtain ⟨hb,h⟩ := mem_filter.mp hb
  exact fun i j he => index_inj h (labels_cancel hc hB hb hb he)

def exceptional (k : ℕ) (c : ZMod q) (B : ℕ) : Finset Quad := by
  classical
  exact (distinctBoxes B).filter fun b => Outlier k (labels c b)

def triple (b : Quad) := (b.1,b.2.1)

lemma triple_mem {b : Quad} (hb : b ∈ exceptional k c B) :
    triple b ∈ pairs B ×ˢ range B := by
  classical
  have hx := mem_filter.mp (mem_filter.mp hb).1
  exact mem_product.mpr ⟨(mem_product.mp hx.1).1, (mem_product.mp (mem_product.mp hx.1).2).1⟩

lemma triple_slice (k : ℕ) (hc : c ≠ 0) (hB : B ≤ q) (t : (ℕ × ℕ) × ℕ) :
    Slice (labels c) ((exceptional k c B).filter (fun b => triple b = t)) := by
  classical
  let s := (exceptional k c B).filter (fun b => triple b = t)
  have h (b) (hb : b ∈ s) : b ∈ distinctBoxes B := (mem_filter.mp (mem_filter.mp hb).1).1
  refine ⟨fun b hb => labels_inj hc hB (h b hb),?_,?_⟩
  · intro b hb d hd i hi
    obtain ⟨h1,h2⟩ := Prod.mk.inj ((mem_filter.mp hb).2.trans (mem_filter.mp hd).2.symm)
    fin_cases i
    · change c * (b.1.1 : ZMod q) = c * (d.1.1 : ZMod q)
      rw [h1]
    · change c * (b.1.2 : ZMod q) = c * (d.1.2 : ZMod q)
      rw [h1]
    · change c * (b.2.1 : ZMod q) = c * (d.2.1 : ZMod q)
      rw [h2]
    exact (hi rfl).elim
  intro b hb d hd hbd
  have h3 : b.2.2 = d.2.2 := labels_cancel hc hB
    (mem_filter.mp (h b hb)).1 (mem_filter.mp (h d hd)).1 hbd
  obtain ⟨h1,h2⟩ := Prod.mk.inj ((mem_filter.mp hb).2.trans (mem_filter.mp hd).2.symm)
  exact Prod.ext h1 (Prod.ext h2 h3)

lemma exceptional_count (hk : 2 ≤ k) (hq : 2*k < q) (hc : c ≠ 0) (hB : B ≤ q) :
    (exceptional k c B).card ≤ (countBound k + k^4) * B^3 := by
  classical
  have ht : (pairs B ×ˢ range B).card = B^3 := by rw [card_product,pairs_card,card_range]; ring
  rw [← ht]
  refine card_le_mul_card_image_of_maps_to (fun b hb => triple_mem hb) _ fun t _ =>
    outlier_count hk hq (labels c) _ (triple_slice k hc hB t) (fun b hb => ?_)
  exact (mem_filter.mp (mem_filter.mp hb).1).2
end KmsFkm.Shift

end

open Finset KmsFkm.Roots KmsFkm.Pencil
noncomputable section
namespace KmsFkm.Shift
variable {k q B S : ℕ} [Fact q.Prime] {c : ZMod q}

/-- In the completed sum the exceptional set only affects the constant Fourier mode. -/
def Spectrum (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [Fact q.Prime] (c : ZMod q), c ≠ 0 →
    ∀ (B : ℕ), B ≤ q → ∃ bad : Finset Quad,
      (bad.card:ℝ) ≤ C * (B:ℝ)^3 ∧
      (∀ b ∈ distinctBoxes B, b ∈ bad → ‖full k q c b 0‖ ≤ C * Real.sqrt q * q) ∧
      (∀ b ∈ distinctBoxes B, ∀ u : ZMod q, (u = 0 → b ∉ bad) →
        ‖full k q c b u‖ ≤ C * q)

lemma full_small (hk : 1 ≤ k) (c : ZMod q) (b : Quad) (u : ZMod q) :
    ‖full k q c b u‖ ≤ (q * (k:ℝ)^4) * q := by
  rw [full_eq,complete,mul_comm]
  exact unit_sum_bound (by positivity) (fun s =>
    field_sum_bound (integrand_norm (traceKl_bound hk) _ _ _))

lemma spectrum (hk : 2 ≤ k) : Spectrum k := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨N,hN⟩ := plane_bound (show 0 < n by omega)
  obtain ⟨M,hM⟩ := ray_bound (show 0 < n by omega)
  let R := N+M+2*(n+1)
  let L := countBound (n+1) + (n+1)^4
  let C := 1 + (L:ℝ) + R * ((n+1:ℕ):ℝ)^4 + fine n + rough n
  have hf : 0 ≤ fine n := by unfold fine capacity; positivity
  have hr : 0 ≤ rough n := by unfold rough capacity; positivity
  have hx : 0 ≤ (R:ℝ) * ((n+1:ℕ):ℝ)^4 := by positivity
  have hl : 0 ≤ (L:ℝ) := by positivity
  have hp : 0 < C := by unfold C; positivity
  refine ⟨C,hp,?_⟩
  intro q _ c hc B hB
  by_cases hq : q ≤ R
  · refine ⟨∅, by simp only [card_empty,Nat.cast_zero]; positivity,by simp,?_⟩
    intro b _ u _
    have ht : (q:ℝ) ≤ R := by exact_mod_cast hq
    refine (full_small (Nat.succ_pos n) c b u).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    unfold C
    linarith
  have hqN : N < q := by unfold R at hq; omega
  have hqM : M < q := by unfold R at hq; omega
  have hqk : 2*(n+1) < q := by unfold R at hq; omega
  refine ⟨exceptional (n+1) c B,?_,?_,?_⟩
  · have ht : ((exceptional (n+1) c B).card : ℝ) ≤ L * (B:ℝ)^3 := by
      exact_mod_cast exceptional_count hk hqk hc hB
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold C
    linarith
  · intro b hb _
    rw [full_eq,mul_right_comm C]
    have hr' : rough n ≤ C := by unfold C; linarith
    exact (hM q hqM _ (labels_inj hc hB hb)).trans (by gcongr)
  intro b hb u hu
  rw [full_eq]
  have hg : u = 0 → ¬Outlier (n+1) (labels c b) :=
    fun he ho => hu he (mem_filter.mpr ⟨hb,ho⟩)
  refine (hN q hqN _ (labels_inj hc hB hb) u hg).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold C
  linarith
end KmsFkm.Shift

end

namespace KmsFkm

theorem kms_of_typeOne (h : ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε → TypeOne k ε) :
letI := Classical.propDecidable;
(∀ (k : ℕ), 2 ≤ k →
  ∀ (ε : ℝ), 0 < ε →
    ∃ C_kms : ℝ, 0 < C_kms ∧
      ∀ (q : ℕ), q.Prime →
        ∀ (c : ℤ), Nat.Coprime (Int.natAbs c) q →
          ∀ (M N n₀ : ℕ),
            1 ≤ M → 1 ≤ N → M ≤ N ^ 2 →
            1 ≤ n₀ → n₀ + N ≤ q →
            (M : ℝ) * (N : ℝ) < ((q : ℝ) ^ ((3 : ℝ) / 2)) →
            ∀ (α : ℕ → ℂ), (∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ 1) →
              (let Kl_k : ℤ → ℂ := fun u =>
                 (((-1 : ℂ) ^ (k - 1)) /
                   ((((q : ℝ) ^ (((k : ℝ) - 1) / 2)) : ℝ) : ℂ)) *
                 ∑ x ∈ (Finset.univ : Finset (Fin k → Fin q)).filter
                   (fun x : Fin k → Fin q =>
                     (∀ i : Fin k, 1 ≤ (x i).val) ∧
                     ((q : ℤ) ∣
                       (Finset.prod (Finset.univ : Finset (Fin k))
                         (fun i => ((x i).val : ℤ)) - u))),
                   Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                     (((∑ i : Fin k, (x i).val : ℕ) : ℂ) / (q : ℂ)));
               ‖∑ m ∈ Finset.Icc 1 M,
                 α m * ∑ n ∈ Finset.Icc n₀ (n₀ + N - 1),
                   Kl_k (c * (m : ℤ) * (n : ℤ))‖ ≤
               C_kms * ((q : ℝ) ^ ε) *
                 ((∑ m ∈ Finset.Icc 1 M, ‖α m‖) ^ ((1 : ℝ) / 2)) *
                 ((∑ m ∈ Finset.Icc 1 M, ‖α m‖ ^ 2) ^ ((1 : ℝ) / 4)) *
                 ((M : ℝ) ^ ((1 : ℝ) / 4)) * (N : ℝ) *
                 ((((M : ℝ) ^ 2 * ((N : ℝ) ^ 5)) / ((q : ℝ) ^ 3)) ^ (-((1 : ℝ) / 12))))) := by
  intro k hk ε he
  obtain ⟨C,hC,hs⟩ := h k hk ε he
  refine ⟨C,hC,?_⟩
  intro q hq c hc M N n₀ hM hN hm hn hB hb α _
  let _ : Fact q.Prime := ⟨hq⟩
  have H := hs q c hc M N n₀ hM hN hm hn hB hb α
  unfold kmsSum bilinear hyperKl rawKl tuples kmsBound mass energy gain at H
  dsimp only
  refine le_trans (le_of_eq ?_) H
  apply congrArg norm
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine congrArg (α m * ·) (Finset.sum_congr rfl (fun n _ => ?_))
  refine congrArg (fun z : ℂ => (((-1 : ℂ) ^ (k - 1)) /
    ((((q : ℝ) ^ (((k : ℝ) - 1) / 2)) : ℝ) : ℂ)) * z) ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  congr 2
  exact Subsingleton.elim _ _

end KmsFkm

open Finset KmsFkm.Roots KmsFkm.Pencil
noncomputable section
namespace KmsFkm.Shift
variable {k : ℕ}

/-- Removal of the exceptional constant modes, whose total contribution is
O_k(B³ S √q). The bounds S ≤ B² and B² ≤ 4q absorb this into q B⁴. -/
theorem separated_all (hk : 2 ≤ k) : SeparatedInput k := by
  obtain ⟨C,hc,h⟩ := spectrum hk
  intro δ hδ
  refine ⟨2 * C ^ 2 + C * (3 + 2 / δ), by positivity, ?_⟩
  intro q _ c hc0 B _ S hB hsq hS hs u
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
  have hl := Real.log_nonneg hq'
  obtain ⟨bad, hcard, hbad, hgood⟩ := h q c hc0 B hB
  have hy : 0 ≤ (S : ℝ) * (C * Real.sqrt q) := by positivity
  have hz : 0 ≤ C * (q : ℝ) * (3 + 2 * Real.log q) := by positivity
  have hv := sum_on_classes (distinctBoxes B) bad (fun b => ‖incomplete k q c S b‖)
    hy (B := C * (q:ℝ) * (3 + 2 * Real.log q))
    (fun b hb hd => incomplete_frequency hS (by positivity) (hbad _ hb hd)
      (fun v hv => hgood _ hb v (fun he => (hv he).elim)))
    (fun b hb hd => incomplete_full hS (by positivity) fun v => hgood _ hb v (fun _ => hd))
  have hcount : ((distinctBoxes B).card : ℝ) ≤ (B : ℝ) ^ 4 := by
    exact_mod_cast (card_filter_le (boxes B) separate).trans_eq (boxes_card B)
  have ha := two_costs (C := C) (L := 3 + 2 * Real.log q)
    (Nat.cast_nonneg B) (Nat.cast_nonneg q) (S := (S : ℝ)) (by exact_mod_cast hs)
    (by exact_mod_cast hsq)
  refine (separated_abs k c S u).trans (hv.trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_right hcard hy)
    (mul_le_mul_of_nonneg_right hcount hz)).trans (ha.trans ?_)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  have h1 : 3 + 2 * Real.log (q : ℝ) ≤ (3 + 2 / δ) * (q : ℝ) ^ δ := by
    have hg := Fkm2014Kl.log_le_inv_mul_rpow hδ hq'
    simp only [div_eq_mul_inv] at hg ⊢
    linarith [Real.one_le_rpow hq' hδ.le]
  rw [add_mul, mul_assoc C]
  exact add_le_add (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hq' hδ.le))
    (mul_le_mul_of_nonneg_left h1 hc.le)

theorem all_ranks (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) : TypeOne k ε :=
  typeOne_of_separated (by omega) (separated_all hk) he
end KmsFkm.Shift

end
