import Mathlib
open Finset
noncomputable section
namespace LSBlock

def phase (z : ℂ) := z / (‖z‖ : ℂ)

lemma phase_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  simp only [phase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self_le_one _

lemma phase_id (z : ℂ) : star (phase z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  rw [phase,Complex.star_def,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
    mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  field_simp

def pairs (A : Finset ℕ) (d : ℕ) :=
  (A ×ˢ A).filter (fun x => x.1 % d = x.2 % d)

lemma dual (A F : Finset ℕ) (a : ℕ → ℕ → ℂ) (d : ℕ) (q : ℝ) (hq : 0 < q)
    (ho : ∀ N ∈ A, ∀ M ∈ A,
      (∑ j ∈ F, a j N * star (a j M)) =
        (if N % d = M % d ∧ N.Coprime d then (q : ℂ) else 0))
    (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) :
    (∑ j ∈ F, ‖∑ n ∈ A, u n * a j n‖^2) ≤ q*(pairs A d).card := by
  let w := fun n m => u n * star (u m) * ∑ j ∈ F, a j n * star (a j m)
  have he : ((∑ j ∈ F, ‖∑ n ∈ A, u n * a j n‖^2 : ℝ) : ℂ) =
      ∑ n ∈ A, ∑ m ∈ A, w n m := by
    rw [Complex.ofReal_sum]
    simp_rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.star_def,
      star_sum,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    unfold w
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [star_mul]
    ring
  have hn := congrArg norm he
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hn
  rw [hn]
  apply (norm_sum_le _ _).trans
  unfold pairs
  rw [card_filter,sum_product,Nat.cast_sum,mul_sum]
  refine sum_le_sum fun n hn => (norm_sum_le _ _).trans ?_
  rw [Nat.cast_sum,mul_sum]
  refine sum_le_sum fun m hm => ?_
  unfold w
  rw [ho n hn m hm]
  by_cases e : n % d = m % d
  · simp only [e,true_and,ite_true,Nat.cast_one,mul_one]
    split
    · rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg hq.le]
      exact mul_le_of_le_one_left hq.le ((mul_le_of_le_one_left (norm_nonneg _) (hu n)).trans (hu m))
    · simp [hq.le]
  · simp [e]

lemma single (A F C : Finset ℕ) (a : ℕ → ℕ → ℂ) (d : ℕ) (q : ℝ) (hq : 0 < q)
    (hc : C ⊆ F)
    (ho : ∀ N ∈ A, ∀ M ∈ A,
      (∑ j ∈ F, a j N * star (a j M)) =
        (if N % d = M % d ∧ N.Coprime d then (q : ℂ) else 0))
    (t : ℕ → ℂ) :
    (∑ n ∈ A, ‖(∑ j ∈ C, star (a j n) * t j) / (q:ℂ)‖)^2 ≤
      (∑ j ∈ C, ‖t j‖^2) * ((pairs A d).card / q) := by
  let z := fun n => ∑ j ∈ C, star (a j n) * t j
  let u := fun n => phase (z n)
  let v := fun j => ∑ n ∈ A, u n * a j n
  have he : ((∑ n ∈ A, ‖z n‖ : ℝ) : ℂ) = ∑ j ∈ C, t j * star (v j) := by
    rw [Complex.ofReal_sum]
    simp_rw [← phase_id]
    unfold v
    simp_rw [star_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    change star (u n) * (∑ j ∈ C, star (a j n) * t j) = _
    rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [star_mul]
    ring
  have hn := congrArg norm he
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)] at hn
  have hb : (∑ n ∈ A, ‖z n‖)^2 ≤ (∑ j ∈ C, ‖t j‖^2) * (q*(pairs A d).card) := by
    rw [hn]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simp_rw [norm_mul,norm_star]
    apply (sum_mul_sq_le_sq_mul_sq C (fun j => ‖t j‖) (fun j => ‖v j‖)).trans
    exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hc
      (fun _ _ _ => sq_nonneg _)).trans (dual A F a d q hq ho u fun _ => phase_le _))
      (sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hq.le,← sum_div,div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  exact hb.trans_eq (by field_simp)
end LSBlock
end

open Finset
noncomputable section
namespace LSBlock

abbrev mark (t k b : ℕ) : Prop := b < t / 2^k ∧ t / 2^k / 2 ≤ b / 2

def bit (t k b : ℕ) : ℂ := if mark t k b then 1 else 0

lemma bits (s n t : ℕ) :
    (∑ k ∈ range s, bit t k (n/2^k)) + (if n/2^s < t/2^s then (1:ℂ) else 0) =
      (if n < t then (1:ℂ) else 0) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ,add_assoc,← ih,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    congr 1
    unfold bit mark
    split_ifs <;> first | omega | simp

lemma pref (s n t : ℕ) (ht : t ≤ 2^s) :
    (∑ k ∈ range (s+1), bit t k (n/2^k)) = if n < t then (1:ℂ) else 0 := by
  have h : t / 2^(s+1) = 0 := Nat.div_eq_of_lt (ht.trans_lt
    (by rw [pow_succ]; have : 0 < 2^s := (by positivity);omega)
    )
  simpa [h] using bits (s+1) n t

def piece (f : ℕ → ℂ) (k b n : ℕ) := if n/2^k = b then f n else 0

def coeff (l r k b : ℕ) := bit r k b - bit l k b

lemma splitFn (s l r : ℕ) (hl : l ≤ r) (hr : r ≤ 2^s) (f : ℕ → ℂ)
    (n : ℕ) (hn : n ∈ range (2^s)) :
    (if l ≤ n ∧ n < r then f n else 0) =
      ∑ k ∈ range (s+1), ∑ b ∈ range (2^s), coeff l r k b * piece f k b n := by
  have h (k : ℕ) : n / 2^k ∈ range (2^s) :=
    mem_range.mpr ((Nat.div_le_self _ _).trans_lt (mem_range.mp hn))
  simp_rw [piece,mul_ite,mul_zero,sum_ite_eq,ite_eq_left (h _),← sum_mul,coeff,
    sum_sub_distrib,pref s n r hr,pref s n l (hl.trans hr)]
  split_ifs <;> first | omega | simp

abbrev pick (l r k b : ℕ) := mark l k b ∨ mark r k b

lemma splitNorm (s l r : ℕ) (hl : l ≤ r) (hr : r ≤ 2^s) (f : ℕ → ℂ)
    (C : Finset ℕ) (a : ℕ → ℕ → ℂ) (N : ℕ) (q : ℝ) :
    let V := fun (g : ℕ → ℂ) =>
      (∑ j ∈ C, star (a j N) * ∑ n ∈ range (2^s), g n * a j n) / (q:ℂ)
    ‖V (fun n => if l ≤ n ∧ n < r then f n else 0)‖ ≤
      ∑ k ∈ range (s+1), ∑ b ∈ range (2^s), if pick l r k b then ‖V (piece f k b)‖ else 0 := by
  intro V
  have he : V (fun n => if l ≤ n ∧ n < r then f n else 0) =
      ∑ k ∈ range (s+1), ∑ b ∈ range (2^s), coeff l r k b * V (piece f k b) := by
    have hh (j : ℕ) :
        (∑ n ∈ range (2^s), (if l ≤ n ∧ n < r then f n else 0) * a j n) =
        ∑ k ∈ range (s+1), ∑ b ∈ range (2^s),
          coeff l r k b * ∑ n ∈ range (2^s), piece f k b n * a j n := by
      simp_rw [mul_sum]
      conv_rhs => enter [2,k];rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun n hn => ?_
      rw [splitFn s l r hl hr f n hn]
      simp_rw [sum_mul,mul_assoc]
    unfold V
    simp_rw [hh,mul_sum,sum_div,mul_sum]
    conv_lhs => rw [sum_comm];enter [2,k];rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [he]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun k _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  by_cases h : pick l r k b
  · rw [ite_eq_left h,norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    unfold coeff bit
    split_ifs <;> simp
  · simp [coeff,bit,not_or.mp h |>.1,not_or.mp h |>.2,h]

lemma pick_two (l r k : ℕ) (U : Finset ℕ) : (U.filter (pick l r k)).card ≤ 2 := by
  have h (t : ℕ) : (U.filter (mark t k)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    unfold mark at h1 h2
    omega
  unfold pick
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add (h l) (h r))

lemma pairs_sum (E U : Finset ℕ) (l r : ℕ → ℕ) (d k : ℕ) :
    (∑ b ∈ U, (pairs (E.filter fun n => pick (l n) (r n) k b) d).card) ≤
      2 * (pairs E d).card := by
  have h (b : ℕ) : pairs (E.filter fun n => pick (l n) (r n) k b) d ⊆
      (pairs E d).filter fun x => pick (l x.1) (r x.1) k b := by
    intro p hp
    simp only [pairs,mem_filter,mem_product] at hp ⊢
    tauto
  apply (sum_le_sum fun b _ => card_le_card (h b)).trans
  conv_lhs => enter [2,b];rw [card_filter]
  rw [sum_comm,mul_comm 2]
  apply le_trans _ (show (∑ _x ∈ pairs E d, (2:ℕ)) ≤ (pairs E d).card * 2 by simp)
  refine sum_le_sum fun x _ => ?_
  simpa only [card_filter] using pick_two (l x.1) (r x.1) k U
end LSBlock
end

open Finset
noncomputable section
namespace LSBlock

lemma combine (s : ℕ) (U D : Finset ℕ) (W G R : ℕ → ℕ → ℕ → ℝ) (X Y : ℝ)
    (hw : ∀ k b d, 0 ≤ W k b d) (hg : ∀ k b d, 0 ≤ G k b d)
    (h : ∀ k b, ∀ d ∈ D, R k b d ^ 2 ≤ G k b d * W k b d)
    (hG : ∀ k, (∑ b ∈ U, ∑ d ∈ D, G k b d) ≤ X)
    (hW : ∀ k, (∑ b ∈ U, ∑ d ∈ D, W k b d) ≤ 2*Y) :
    (∑ k ∈ range (s+1), ∑ b ∈ U, ∑ d ∈ D, R k b d)^2 ≤
      2 * ((s:ℝ)+1)^2 * X * Y := by
  have h0 : 0 ≤ X := (sum_nonneg fun b _ => sum_nonneg fun d _ => hg 0 b d).trans (hG 0)
  have h1 (k : ℕ) : (∑ b ∈ U, ∑ d ∈ D, R k b d)^2 ≤ X * (2*Y) := by
    have he := sum_sq_le_sum_mul_sum_of_sq_le_mul U
      (fun b _ => sum_nonneg fun d (_ : d ∈ D) => hg k b d)
      (fun b _ => sum_nonneg fun d (_ : d ∈ D) => hw k b d)
      (fun b _ => sum_sq_le_sum_mul_sum_of_sq_le_mul D
        (fun d _ => hg k b d) (fun d _ => hw k b d) (h k b))
    exact he.trans (mul_le_mul (hG k) (hW k)
      (sum_nonneg fun b _ => sum_nonneg fun d _ => hw k b d) h0)
  have hy : 0 ≤ 2*Y := (sum_nonneg fun b _ => sum_nonneg fun d _ => hw 0 b d).trans (hW 0)
  apply (sum_sq_le_sum_mul_sum_of_sq_le_mul (range (s+1))
    (fun _ _ => h0) (fun _ _ => hy) (fun k _ => h1 k)).trans
  rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

lemma energy (s k : ℕ) (f : ℕ → ℂ) :
    (∑ b ∈ range (2^s), ∑ n ∈ range (2^s), ‖piece f k b n‖^2) =
    ∑ n ∈ range (2^s), ‖f n‖^2 := by
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have h : n / 2^k ∈ range (2^s) :=
    mem_range.mpr ((Nat.div_le_self _ _).trans_lt (mem_range.mp hn))
  rw [sum_eq_single_of_mem _ h]
  · simp [piece]
  · intro b _ hb
    simp [piece,Ne.symm hb]

lemma regroup (I U E D : Finset ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ k b d, DecidablePred (P k b d)] (H : ℕ → ℕ → ℝ) (V : ℕ → ℕ → ℕ → ℕ → ℝ)
    (h : ∀ n ∈ E, ∀ d ∈ D, H n d ≤
      ∑ k ∈ I, ∑ b ∈ U, if P k b d n then V k b d n else 0) :
    (∑ n ∈ E, ∑ d ∈ D, H n d) ≤
      ∑ k ∈ I, ∑ b ∈ U, ∑ d ∈ D, ∑ n ∈ E.filter (P k b d), V k b d n := by
  apply (sum_le_sum fun n hn => sum_le_sum fun d hd => h n hn d hd).trans
  simp_rw [sum_filter]
  conv_lhs =>
    rw [sum_comm]
    enter [2,d]
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun _ _ => sum_comm)
end LSBlock
end

open Finset LSBlock

theorem Conjectures.Goldbach.FixedEvenTargetDependentIntervalLargeSieveTransfer : (by
  classical
  exact ∀ (s : ℕ) (D E : Finset ℕ) (F C : ℕ → Finset ℕ)
    (a : ℕ → ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B →
    (∀ d ∈ D, 0 < d ∧ C d ⊆ F d) →
    let q := fun d : ℕ => (d.totient : ℝ)
    let U := Finset.range (2^s)
    let T := fun (d j : ℕ) (g : ℕ → ℂ) => ∑ n ∈ U, g n * a d j n
    (∀ d ∈ D, ∀ N ∈ E, ∀ M ∈ E,
      (∑ j ∈ F d, a d j N * star (a d j M)) =
        (if N % d = M % d ∧ N.Coprime d then (q d : ℂ) else 0)) →
    (∀ g : ℕ → ℂ,
      (∑ d ∈ D, ∑ j ∈ C d, ‖T d j g‖^2) ≤ B * (∑ n ∈ U, ‖g n‖^2)) →
    ∀ (f : ℕ → ℂ) (l r : ℕ → ℕ → ℕ),
      (∀ N ∈ E, ∀ d ∈ D, l N d ≤ r N d ∧ r N d ≤ 2^s) →
      let H := fun N d : ℕ =>
        (∑ j ∈ C d, star (a d j N) *
          T d j (fun n => if l N d ≤ n ∧ n < r N d then f n else 0)) / (q d : ℂ)
      let K := fun d : ℕ =>
        ((E ×ˢ E).filter (fun x => x.1 % d = x.2 % d)).card
      (∑ N ∈ E, ∑ d ∈ D, ‖H N d‖)^2 ≤
        2 * ((s : ℝ)+1)^2 * B * (∑ n ∈ U, ‖f n‖^2) *
          (∑ d ∈ D, (K d : ℝ) / q d)) := by
  classical
  intro s D E F C a B _hB hD q U T ho hs f l r hI H K
  let P := fun k b d n => pick (l n d) (r n d) k b
  let A := fun k b d => E.filter (P k b d)
  let V := fun k b d n => ‖(∑ j ∈ C d, star (a d j n) * T d j (piece f k b)) / (q d : ℂ)‖
  let R := fun k b d => ∑ n ∈ A k b d, V k b d n
  let G := fun k b d => ∑ j ∈ C d, ‖T d j (piece f k b)‖^2
  let W := fun k b d => ((pairs (A k b d) d).card : ℝ) / q d
  have hq (d : ℕ) (hd : d ∈ D) : 0 < q d :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (hD d hd).1)
  have hmain : (∑ n ∈ E, ∑ d ∈ D, ‖H n d‖) ≤
      ∑ k ∈ range (s+1), ∑ b ∈ U, ∑ d ∈ D, R k b d := by
    apply regroup (range (s+1)) U E D P (fun n d => ‖H n d‖) V
    intro n hn d hd
    exact splitNorm s (l n d) (r n d) (hI n hn d hd).1 (hI n hn d hd).2
      f (C d) (a d) n (q d)
  have hpair (k b : ℕ) (d : ℕ) (hd : d ∈ D) : R k b d ^ 2 ≤ G k b d * W k b d := by
    exact single (A k b d) (F d) (C d) (a d) d (q d) (hq d hd) (hD d hd).2
      (fun n hn m hm => ho d hd n (mem_filter.mp hn).1 m (mem_filter.mp hm).1)
      (fun j => T d j (piece f k b))
  have hG (k : ℕ) : (∑ b ∈ U, ∑ d ∈ D, G k b d) ≤ B * (∑ n ∈ U, ‖f n‖^2) := by
    apply (sum_le_sum fun b (_ : b ∈ U) => hs (piece f k b)).trans
    rw [← mul_sum]
    exact le_of_eq (congrArg (B * ·) (energy s k f))
  have hW (k : ℕ) : (∑ b ∈ U, ∑ d ∈ D, W k b d) ≤ 2*(∑ d ∈ D, (K d:ℝ) / q d) := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun d hd => ?_
    unfold W
    rw [← sum_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (hq d hd).le
    rw [← Nat.cast_sum]
    exact_mod_cast (show (∑ b ∈ U, (pairs (A k b d) d).card) ≤ 2*K d from
      pairs_sum E U (fun n => l n d) (fun n => r n d) d k)
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hmain 2).trans
  apply (combine s U D W G R _ _ (fun _ _ _ => by unfold W q; positivity)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _) hpair hG hW).trans
  exact le_of_eq (by ring)
