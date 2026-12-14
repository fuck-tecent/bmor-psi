import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailWeights
import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailCuts

/- Reindex the Kloosterman variable by u = n z. Parseval charges pairs
in one residue class of each coefficient sequence. Move the value at zero
to the class of one so that the kernel is centered and vanishes at zero.
The pointwise cost of this move is at most the inverse square root of p. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace KmsFkm.Elementary

open Fkm2014Kl

section
variable {p : ℕ} [Fact p.Prime]

noncomputable def ft (I : Finset ℕ) (w : ℕ → ℂ) (u : ZMod p) : ℂ :=
  ∑ m ∈ I, w m * ZMod.stdAddChar ((m:ZMod p)*u)

lemma ft_sq (p : ℕ) [Fact p.Prime] (I : Finset ℕ) (w : ℕ → ℂ) :
    ((∑ u : ZMod p, ‖ft I w u‖^2 : ℝ):ℂ) =
      ∑ m ∈ I, ∑ n ∈ I, w m * (starRingEnd ℂ) (w n) *
        (if (m:ZMod p) = (n:ZMod p) then (p:ℂ) else 0) := by
  simp only [Complex.ofReal_sum, Complex.sq_norm,← Complex.mul_conj,ft,map_sum,map_mul,
    conj_stdAddChar,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have he := orth_zmod ((m:ZMod p) - (n:ZMod p))
  simp only [sub_eq_zero] at he
  rw [← he,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

structure Admissible (p : ℕ) [Fact p.Prime] (H : ℝ) (M : ℕ) (I : Finset ℕ) (w : ℕ → ℂ) : Prop where
  units : ∀ m ∈ I, (m:ZMod p) ≠ 0
  total : ∑ m ∈ I, ‖w m‖ ≤ H * M
  classes : ∀ b : ZMod p, b ≠ 0 →
    (∑ m ∈ I.filter (fun m : ℕ => (m:ZMod p) = b), ‖w m‖) ≤ H * (1 + M / (p:ℝ))

lemma adm_of_regular {H : ℝ} {M : ℕ} {I : Finset ℕ} {f : ℕ → ℝ} {w : ℕ → ℂ}
    (hf : Regular p H f) (hI : I ⊆ Icc 1 M)
    (hu : ∀ m ∈ I, (m:ZMod p) ≠ 0) (hw : ∀ m ∈ I, ‖w m‖ ≤ |f m|) :
    Admissible p H M I w := by
  refine ⟨hu,?_,?_⟩
  · exact (sum_le_sum hw).trans ((sum_le_sum_of_subset_of_nonneg hI
      (fun _ _ _ => abs_nonneg _)).trans (hf.total M))
  · intro b hb
    exact (sum_le_sum fun m hm => hw m (mem_filter.mp hm).1).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hI)
        (fun _ _ _ => abs_nonneg _)).trans (hf.classes M b hb))

lemma ft_energy {H : ℝ} {M : ℕ} {I : Finset ℕ} {w : ℕ → ℂ}
    (hH : 0 ≤ H) (hw : Admissible p H M I w) :
    (∑ u : ZMod p, ‖ft I w u‖^2) ≤ p * H^2 * M * (1 + M / (p:ℝ)) := by
  rw [← Complex.norm_of_nonneg (show 0 ≤ ∑ u : ZMod p, ‖ft I w u‖^2 by positivity),ft_sq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ I, ‖w m‖ * p * (H * (1 + M / (p:ℝ))) := by
      refine sum_le_sum fun m hm => ?_
      apply (norm_sum_le _ _).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (hw.classes _ (hw.units m hm)) (by positivity))
      rw [sum_filter,mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      by_cases h : (m:ZMod p) = n
      · rw [ite_eq_left h,ite_eq_left h.symm,Complex.norm_natCast]
        exact le_of_eq (by ring)
      · simp [h,Ne.symm h]
    _ ≤ _ := by
      rw [← sum_mul,← sum_mul]
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw.total
        (Nat.cast_nonneg p)) (by positivity : 0 ≤ H * (1 + M / (p:ℝ)))).trans
      exact le_of_eq (by ring)

end

open Fkm2014Kl

section
variable {p : ℕ} [Fact p.Prime]

noncomputable def puncture (p : ℕ) [NeZero p] : Finset (ZMod p) := univ.filter (fun z => z ≠ 0)

lemma kl_product (c m n : ZMod p) (hn : n ≠ 0) :
    Kl p (c*(m*n)) =
    ∑ u ∈ puncture p, ZMod.stdAddChar (m*(c*u)) * ZMod.stdAddChar (n*u⁻¹) := by
  refine sum_bij (fun z _ => n*z) ?_ ?_ ?_ ?_
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, mul_ne_zero hn (mem_filter.mp hz).2⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ hn h
  · intro z hz
    exact ⟨n⁻¹*z,mem_filter.mpr ⟨mem_univ _,mul_ne_zero (inv_ne_zero hn)
      (mem_filter.mp hz).2⟩, mul_inv_cancel_left₀ hn z⟩
  · intro z _
    rw [← AddChar.map_add_eq_mul, mul_inv, mul_inv_cancel_left₀ hn]
    congr 1
    ring

lemma ft_product (c : ZMod p) (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hb : ∀ n ∈ J, (n:ZMod p) ≠ 0) :
    (∑ m ∈ I, ∑ n ∈ J, a m * b n * normKl p (c*((m:ZMod p)*n))) =
      ((Real.sqrt (p:ℝ)):ℂ)⁻¹ * ∑ u ∈ puncture p, ft I a (c*u) * ft J b u⁻¹ := by
  simp only [ft,sum_mul_sum]
  rw [sum_comm (s:=puncture p), mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm (s:=puncture p), mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [normKl, kl_product c _ _ (hb n hn)]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  ring

lemma fts_bound {H : ℝ} {M N : ℕ} {I J : Finset ℕ} {a b : ℕ → ℂ}
    {c : ZMod p} (hc : c ≠ 0) (hH : 0 ≤ H) (ha : Admissible p H M I a) (hb : Admissible p H N J b) :
    ‖∑ u ∈ puncture p, ft I a (c*u) * ft J b u⁻¹‖ ^ 2 ≤
      (p * H^2 * M * (1 + M / (p:ℝ))) * (p * H^2 * N * (1 + N / (p:ℝ))) := by
  have h₁ : (∑ u ∈ puncture p, ‖ft I a (c*u)‖ ^ 2) ≤ p * H^2 * M * (1 + M / (p:ℝ)) := by
    apply (sum_le_univ_sum_of_nonneg (fun u : ZMod p => sq_nonneg ‖ft I a (c*u)‖)).trans
    exact (Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u : ZMod p => ‖ft I a u‖ ^ 2)).le.trans (ft_energy hH ha)
  have h₂ : (∑ u ∈ puncture p, ‖ft J b u⁻¹‖ ^ 2) ≤ p * H^2 * N * (1 + N / (p:ℝ)) := by
    apply (sum_le_univ_sum_of_nonneg (fun u : ZMod p => sq_nonneg ‖ft J b u⁻¹‖)).trans
    exact (Equiv.sum_comp (Equiv.inv (ZMod p))
      (fun u : ZMod p => ‖ft J b u‖ ^ 2)).le.trans (ft_energy hH hb)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  exact (sum_mul_sq_le_sq_mul_sq _ (fun u => ‖ft I a (c*u)‖) (fun u => ‖ft J b u⁻¹‖)).trans
    (mul_le_mul h₁ h₂ (by positivity) (by positivity))

lemma uncentered_rect {H : ℝ} {M N : ℕ} {I J : Finset ℕ} {a b : ℕ → ℂ}
    {c : ZMod p} (hc : c ≠ 0) (hH : 0 ≤ H) (ha : Admissible p H M I a) (hb : Admissible p H N J b) :
    ‖∑ m ∈ I, ∑ n ∈ J, a m * b n * normKl p (c*((m:ZMod p)*n))‖ ^ 2 ≤
      H^4 * M * N * p * (1 + M / (p:ℝ)) * (1 + N / (p:ℝ)) := by
  have hp := (Fact.out : p.Prime).pos
  rw [ft_product _ _ _ _ _ hb.units,norm_mul,norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,inv_pow,Real.sq_sqrt (by positivity),inv_mul_le_iff₀ (by positivity : (0:ℝ)<p)]
  apply (fts_bound hc hH ha hb).trans
  exact le_of_eq (by ring)

end

open Fkm2014Kl

section
variable {p : ℕ} [Fact p.Prime]

lemma k0 (p : ℕ) [Fact p.Prime] :
    ‖normKl p 0‖ = (Real.sqrt (p:ℝ))⁻¹ := by
  have hsum : Kl p 0 = -1 := by
    refine Eq.trans ?_ (sum_units_stdAddChar (one_ne_zero : (1 : ZMod p) ≠ 0))
    refine sum_bij (fun z _ => z⁻¹) ?_ ?_ ?_ ?_
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _, inv_ne_zero (mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ h => inv_injective h
    · exact fun z hz => ⟨z⁻¹, mem_filter.mpr ⟨mem_univ _, inv_ne_zero (mem_filter.mp hz).2⟩, inv_inv z⟩
    · intro z _
      rw [zero_mul, zero_add, one_mul]
  rw [normKl, hsum, norm_mul, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg,
    norm_one, mul_one]

noncomputable def G (c x : ZMod p) : ℂ :=
  normKl p (c*x) - normKl p 0 * (point 0 x - point 1 x)

lemma G_zero (c : ZMod p) : G c 0 = 0 := by simp [G,point]

lemma G_move (c x : ZMod p) : ‖G c x - normKl p (c*x)‖ ≤ (Real.sqrt (p:ℝ))⁻¹ := by
  rw [G,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,k0]
  apply mul_le_of_le_one_right (by positivity)
  by_cases h : x = 0
  · simp [point,h]
  by_cases h' : x = 1 <;> simp [point,h,h']

lemma G_bound (c x : ZMod p) : ‖G c x‖ ≤ 4 := by
  have h := norm_normKl_le p 0
  rw [k0] at h
  exact (norm_le_norm_sub_add _ (normKl p (c*x))).trans
    ((add_le_add ((G_move c x).trans h) (norm_normKl_le _ _)).trans_eq (by norm_num))

lemma G_center {c : ZMod p} (hc : c ≠ 0) : Centered (G c) (4*p) := by
  constructor
  · exact G_zero c
  · have h := Medium.whole_period hc
    rw [Medium.sum_residues p (fun x => normKl p (c * x))] at h
    simp only [G, sum_sub_distrib, ← mul_sum,h]
    simp [point]
  · exact (sum_le_card_nsmul _ _ 4 (fun x _ => G_bound c x)).trans_eq
      (by rw [card_univ,ZMod.card,nsmul_eq_mul,mul_comm])

lemma S_change (Y : ℕ) (f : ArithmeticFunction ℝ) (c : ZMod p) :
    ‖S Y f (fun n => G c n) - S Y f (fun n => normKl p (c*n))‖ ≤
      (∑ n ∈ Icc 1 Y, |f n|) * (Real.sqrt (p:ℝ))⁻¹ := by
  rw [S,S,← sum_sub_distrib,sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n _ => ?_
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (G_move _ _) (abs_nonneg _)

end

open Fkm2014Kl

structure Box (p M N : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  modSq : r^2 ≤ p
  fst : r^2 ≤ M
  snd : r^2 ≤ N
  size : p * r^2 ≤ (M:ℝ) * N

section

variable {p M N : ℕ} [Fact p.Prime] {r H : ℝ}
    {I J : Finset ℕ} {a b : ℕ → ℂ}

lemma Box.inv_sqrt (h : Box p M N r) : (Real.sqrt (p:ℝ))⁻¹ * r ≤ 1 := by
  have hp := (Fact.out : p.Prime).pos
  rw [inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt (p:ℝ)), mul_one]
  exact Real.le_sqrt_of_sq_le h.modSq

lemma Box.scale (h : Box p M N r) :
    p * (1 + M / (p:ℝ)) * (1 + N / (p:ℝ)) * r^2 ≤ 4 * M * N := by
  have hp := (Fact.out : p.Prime).pos
  have h₁ := mul_le_mul_of_nonneg_left h.snd (Nat.cast_nonneg M)
  have h₂ := mul_le_mul_of_nonneg_left h.fst (Nat.cast_nonneg N)
  have h₃ : (M:ℝ)*N/p * r^2 ≤ (M:ℝ)*N := by
    apply (mul_le_mul_of_nonneg_left h.modSq (by positivity : 0 ≤ (M:ℝ)*N/p)).trans
    exact le_of_eq (div_mul_cancel₀ _ (by positivity))
  rw [show (p:ℝ) * (1+M/(p:ℝ)) * (1+N/(p:ℝ)) =
    p + (M:ℝ) + N + (M:ℝ)*N/p by field_simp; ring]
  linarith [h.size]

lemma scaled_rect {c : ZMod p} (hc : c ≠ 0) (h : Box p M N r) (hH : 0 ≤ H)
    (ha : Admissible p H M I a) (hb : Admissible p H N J b) :
    ‖∑ m ∈ I, ∑ n ∈ J, a m * b n * normKl p (c*((m:ZMod p)*n))‖ * r ≤
      2 * H^2 * M * N := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (uncentered_rect hc hH ha hb) (sq_nonneg r)).trans
  calc
    _ = H^4 * M * N * (p * (1 + M / (p:ℝ)) * (1 + N / (p:ℝ)) * r^2) := by ring
    _ ≤ H^4 * M * N * (4 * M * N) :=
      mul_le_mul_of_nonneg_left h.scale (by positivity)
    _ = _ := by ring

lemma G_rect {c : ZMod p} (hc : c ≠ 0) (h : Box p M N r) (hH : 0 ≤ H)
    (ha : Admissible p H M I a) (hb : Admissible p H N J b) :
    ‖∑ m ∈ I, ∑ n ∈ J, a m * b n * G c ((m:ZMod p)*n)‖ * r ≤
      3 * H^2 * M * N := by
  have hr := h.pos
  let T := ∑ m ∈ I, ∑ n ∈ J, a m * b n * normKl p (c*((m:ZMod p)*n))
  apply (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ T) hr.le).trans
  rw [add_mul]
  have ht : ‖T‖ * r ≤ 2 * H^2 * M * N := scaled_rect hc h hH ha hb
  rw [show 3 * H^2 * M * N = H^2 * M * N + 2 * H^2 * M * N by ring]
  apply add_le_add _ ht
  simp only [T, ← sum_sub_distrib, ← mul_sub]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ m ∈ I, ∑ n ∈ J, ‖a m‖ * ‖b n‖ := by
      refine sum_le_sum fun m hm => ?_
      apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans
      rw [sum_mul]
      refine sum_le_sum fun n hn => ?_
      rw [norm_mul,norm_mul,mul_assoc]
      exact mul_le_of_le_one_right (by positivity)
        ((mul_le_mul_of_nonneg_right (G_move _ _) hr.le).trans h.inv_sqrt)
    _ ≤ _ := by
      rw [← sum_mul_sum]
      exact (mul_le_mul ha.total hb.total (by positivity) (by positivity)).trans_eq (by ring)

end

section

variable {p M N : ℕ} [Fact p.Prime] {r H : ℝ}
    {I J : Finset ℕ} {f g : ℕ → ℝ}

noncomputable def term (c : ZMod p) (f g : ℕ → ℝ) (m n : ℕ) :=
  (f m : ℂ) * ((g n : ℂ) * G c ((m:ZMod p)*n))

lemma norm_term (c : ZMod p) (m n : ℕ) :
    ‖term c f g m n‖ ≤ 4 * |f m| * |g n| := by
  rw [term, norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (G_bound c _) (by positivity : 0 ≤ |f m| * |g n|)).trans_eq
    (by ring)

lemma weighted_rect {c : ZMod p} (hc : c ≠ 0) (h : Box p M N r) (hH : 0 ≤ H)
    (hf : Regular p H f) (hg : Regular p H g)
    (hI : I ⊆ Icc 1 M) (hJ : J ⊆ Icc 1 N)
    (a b : ℕ → ℂ) (ha : ∀ m ∈ I, ‖a m‖ ≤ 1) (hb : ∀ n ∈ J, ‖b n‖ ≤ 1) :
    ‖∑ m ∈ I, a m * ∑ n ∈ J, b n * term c f g m n‖ ≤
      3 * H^2 * M * N / r := by
  let s := fun n : ℕ => (n : ZMod p) ≠ 0
  rw [le_div_iff₀ h.pos]
  have he : (∑ m ∈ I, a m * ∑ n ∈ J, b n * term c f g m n) =
      ∑ m ∈ I.filter s, ∑ n ∈ J.filter s, a m * (f m:ℂ) * (b n * (g n:ℂ)) *
        G c ((m:ZMod p)*n) := by
    rw [← sum_filter_of_ne (p := s) (by
      intro m _ hn
      by_contra hx
      have hz : (m:ZMod p) = 0 := hx
      exact hn (by simp [term,hz,G_zero]))]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum,← sum_filter_of_ne (p:=s) (by
      intro n _ hn
      by_contra hx
      have hz : (n:ZMod p) = 0 := hx
      exact hn (by simp [term,hz,G_zero]))]
    refine sum_congr rfl fun n _ => ?_
    unfold term
    ring
  rw [he]
  apply G_rect hc h hH
  · apply adm_of_regular hf ((filter_subset _ _).trans hI)
      (fun m hm => (mem_filter.mp hm).2)
    intro m hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha m (mem_filter.mp hm).1)
  · apply adm_of_regular hg ((filter_subset _ _).trans hJ)
      (fun n hn => (mem_filter.mp hn).2)
    intro n hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb n (mem_filter.mp hn).1)

end

end KmsFkm.Elementary
