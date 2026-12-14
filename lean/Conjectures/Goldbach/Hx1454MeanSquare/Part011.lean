import Conjectures.Goldbach.Hx1454MeanSquare.Part008
import Conjectures.Goldbach.Hx1454MeanSquare.Part010
import Conjectures.Goldbach.LinnikK3GrhOutsideL2Mass.MinorDivisorBounds

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.SignedBoxes -/
section
namespace HXMS19.Boxes

open ArithmeticFunction GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset
open scoped ComplexConjugate

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X Y : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

noncomputable def direction (z : ℂ) : ℂ := conj z / (‖z‖:ℂ)

theorem direction_mul (z : ℂ) : direction z * z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have hh : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [direction,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,div_eq_iff hh,sq]

theorem direction_unit {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  rw [direction,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

noncomputable def testWeight (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ))
    (J : Finset ℕ) (n : ℕ) : ℂ :=
  weights ψ X n * ∑ j ∈ J, direction (signal ψ X (t + sample X j)) *
    fourier (n:ℤ) (t + sample X j)

noncomputable def evaluate (Y : ℕ) (w : ℕ → ℂ) (f : ℕ → ℝ) : ℂ :=
  ∑ n ∈ range Y, (f n:ℂ) * w n

theorem pairing (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ) (f : ℕ → ℝ) :
    evaluate (4*X) (testWeight ψ X t J) f =
      ∑ j ∈ J, direction (signal ψ X (t + sample X j)) *
        ∑ n ∈ range (4*X), (f n:ℂ) * weights ψ X n * fourier (n:ℤ) (t + sample X j) := by
  simp only [evaluate,testWeight,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem prime_poly (hψ : Cutoff ψ) (hx : 0 < X) (x : AddCircle (1:ℝ)) :
    signal ψ X x = ∑ n ∈ range (4*X), (vonMangoldt n:ℂ) * weights ψ X n * fourier (n:ℤ) x := by
  rw [signal,positiveFrequencySeries,tsum_eq_sum (s := range (4*X))]
  · rfl
  intro n hn
  have hh : (4:ℝ)*X ≤ n := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hn))
  simp [primeWeights,weights,hψ.zero _ ((one_le_div (by positivity : 0 < (4:ℝ)*X)).mpr hh)]

theorem prime_pairing (hψ : Cutoff ψ) (hx : 0 < X) (t : AddCircle (1:ℝ)) (J : Finset ℕ) :
    evaluate (4*X) (testWeight ψ X t J) (fun n => vonMangoldt n) =
      ((∑ j ∈ J, ‖signal ψ X (t + sample X j)‖ : ℝ) : ℂ) := by
  rw [pairing, Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => by rw [← prime_poly hψ hx,direction_mul]

theorem block_lower (hψ : Cutoff ψ) (hx : 0 < X) (hb : Block ψ X δ t J V P) :
    (J.card:ℝ) * V ≤ ‖evaluate (4*X) (testWeight ψ X t J) (fun n => vonMangoldt n)‖ := by
  rw [prime_pairing hψ hx,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := J) (f := fun _ => V) fun j hj => (hb.2.2.2 j hj).2.2.1.1)

theorem signed_expansion (hy : 16 ≤ Y) (w : ℕ → ℂ) :
    evaluate Y w (fun n => vonMangoldt n) =
      ∑ j ∈ Icc 1 40, (scalar j:ℂ) * ∑ s : Shape Y j, evaluate Y w (piece Y j s) := by
  unfold evaluate
  calc
    _ = ∑ n ∈ range Y, ∑ j ∈ Icc 1 40,
        (scalar j:ℂ) * ∑ s : Shape Y j, (piece Y j s n:ℂ) * w n := by
      refine sum_congr rfl fun n hn => ?_
      dsimp only
      rw [expand hy (mem_range.mp hn).le, Complex.ofReal_sum,sum_mul]
      exact sum_congr rfl fun j _ => by rw [Complex.ofReal_mul, Complex.ofReal_sum,mul_assoc,sum_mul]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← mul_sum,sum_comm]

end HXMS19.Boxes
end

/- Goldbach19.PieceSupport -/
section
namespace HXMS19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

abbrev Part (j : ℕ) := Fin j ⊕ Fin (j-1) ⊕ Unit

variable {Y j n : ℕ}

theorem part_card (hj : 1 ≤ j) : Fintype.card (Part j) = 2*j := by
  simp only [Part,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  omega

def level (s : Shape Y j) : Part j → ℕ
  | .inl i => (s.1 i).val
  | .inr (.inl i) => (s.2.1 i).val
  | .inr (.inr _) => s.2.2.val

noncomputable def atom (Y j : ℕ) : Part j → ArithmeticFunction ℝ
  | .inl _ => paperMoebius ⌊Real.sqrt Y⌋₊
  | .inr (.inl _) => zeta
  | .inr (.inr _) => log

def length (s : Shape Y j) : ℕ := ∏ i, 2^(level s i)

theorem length_pos (s : Shape Y j) : 0 < length s :=
  prod_pos fun _ _ => by positivity

theorem piece_eq_prod (s : Shape Y j) :
    piece Y j s = ∏ i : Part j, band (atom Y j i) (level s i) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  rw [piece,mul_assoc]
  rfl

theorem piece_eq_tuples (s : Shape Y j) (n : ℕ) :
    piece Y j s n = ∑ m ∈ factorTuples (Part j) n,
      ∏ i, band (atom Y j i) (level s i) (m i) := by
  rw [piece_eq_prod,prod_apply_eq_sum_factorTuples]

theorem piece_witness {s : Shape Y j} (hn : piece Y j s n ≠ 0) :
    ∃ m : Part j → ℕ, (∏ i, m i) = n ∧
      ∀ i, 2^(level s i) ≤ m i ∧ m i < 2 * 2^(level s i) ∧ atom Y j i (m i) ≠ 0 := by
  rw [piece_eq_prod] at hn
  obtain ⟨m,hm,h⟩ := prod_nonzero _ hn
  exact ⟨m,hm,fun i => band_mem (h i)⟩

theorem piece_support {s : Shape Y j} (hj : 1 ≤ j) (hn : piece Y j s n ≠ 0) :
    length s ≤ n ∧ n < 2^(2*j) * length s := by
  obtain ⟨m,hm,h⟩ := piece_witness hn
  have hp (i : Part j) : 0 < m i := lt_of_lt_of_le (by positivity) (h i).1
  have hh : n < ∏ i, 2 * 2^(level s i) := by
    rw [← hm]
    apply prod_lt_prod₀ (fun i _ => hp i) (fun i _ => (h i).2.1.le)
    exact ⟨Sum.inr (Sum.inr ()),mem_univ _,(h _).2.1⟩
  rw [prod_mul_distrib,prod_const,card_univ,part_card hj] at hh
  refine ⟨?_,hh⟩
  rw [← hm]
  exact prod_le_prod fun i _ => (h i).1

theorem restricted_width {s : Shape Y j} (hn : piece Y j s n ≠ 0) (i : Fin j) :
    ((2^(s.1 i).val : ℕ) : ℝ) ≤ (⌊Real.sqrt Y⌋₊:ℝ)^(1/16:ℝ) := by
  obtain ⟨m,_,h⟩ := piece_witness hn
  obtain ⟨hi,_,hμ⟩ := h (.inl i)
  change paperMoebius ⌊Real.sqrt Y⌋₊ (m (.inl i)) ≠ 0 at hμ
  rw [paperMoebius_apply (Nat.cast_nonneg _)] at hμ
  split at hμ
  · exact le_trans (Nat.cast_le.mpr hi) (by assumption)
  contradiction

end HXMS19.Boxes
end

/- Goldbach19.SelectPiece -/
section
namespace HXMS19.Boxes

open ArcChoice ExtendedModel AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

noncomputable def total : ℝ := 1 + ∑ j ∈ Icc 1 40, ‖scalar j‖

noncomputable def loss (Y : ℕ) : ℝ := total * (depth Y : ℝ)^80

theorem total_pos : 0 < total := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => norm_nonneg _)

theorem depth_ge (Y : ℕ) : 1 ≤ (depth Y:ℝ) := by
  exact_mod_cast Nat.succ_pos (Nat.log 2 Y)

set_option maxRecDepth 4096 in
theorem loss_pos (Y : ℕ) : 0 < loss Y := by
  unfold loss
  exact mul_pos total_pos (pow_pos (zero_lt_one.trans_le (depth_ge Y)) 80)

set_option maxRecDepth 4096 in
theorem select_piece {Y : ℕ} (hy : 16 ≤ Y) (w : ℕ → ℂ) {M : ℝ} (hm : 0 < M)
    (h : M ≤ ‖evaluate Y w (fun n => ArithmeticFunction.vonMangoldt n)‖) :
    ∃ j ∈ Icc 1 40, ∃ s : Shape Y j,
      M ≤ loss Y * ‖evaluate Y w (piece Y j s)‖ := by
  have ht := total_pos
  have hd : 0 < (depth Y:ℝ) := zero_lt_one.trans_le (depth_ge Y)
  by_contra! hf
  have hi (j : ℕ) (hj : j ∈ Icc 1 40) :
      ‖∑ s : Shape Y j, evaluate Y w (piece Y j s)‖ ≤ M/total := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    have hh (s : Shape Y j) : ‖evaluate Y w (piece Y j s)‖ ≤ M / loss Y :=
      (le_div_iff₀' (loss_pos Y)).mpr (hf j hj s).le
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun s _ => hh s).trans
    rw [sum_const,nsmul_eq_mul,card_univ,shape_card Y h1,Nat.cast_pow]
    have hh' := pow_le_pow_right₀ (depth_ge Y) (show 2*j ≤ 80 by omega)
    apply (mul_le_mul_of_nonneg_right hh' (div_nonneg hm.le (loss_pos Y).le)).trans_eq
    unfold loss
    field_simp
  rw [signed_expansion hy] at h
  have hle : M ≤ (∑ j ∈ Icc 1 40, ‖scalar j‖) * (M/total) := by
    rw [sum_mul]
    apply (h.trans (norm_sum_le _ _)).trans
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hi j hj) (norm_nonneg _)
  rw [← mul_div_assoc,le_div_iff₀ ht] at hle
  unfold total at hle
  linarith

variable {ψ : ℝ → ℝ} {X : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}

def Large (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (V : ℝ) (j : ℕ) (s : Shape (4*X) j) : Prop :=
  (J.card:ℝ) * V ≤ loss (4*X) * ‖evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s)‖

theorem selected (hψ : Cutoff ψ) (hx : 4 ≤ X)
    (hb : Block ψ X δ t J V P) (hn : J.Nonempty) :
    ∃ j ∈ Icc 1 40, ∃ s : Shape (4*X) j, Large ψ X t J V j s ∧
      length s < 4*X ∧
      ∀ i : Fin j, ((2^(s.1 i).val : ℕ) : ℝ) ≤ (⌊Real.sqrt (4*X:ℕ)⌋₊:ℝ)^(1/16:ℝ) := by
  have hm : 0 < (J.card:ℝ) * V := mul_pos (Nat.cast_pos.mpr (card_pos.mpr hn)) hb.2.1
  obtain ⟨j,hj,s,hs⟩ := select_piece (show 16 ≤ 4*X by omega)
    _ hm (block_lower hψ (by omega) hb)
  have hz : evaluate (4*X) (testWeight ψ X t J) (piece (4*X) j s) ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at hs
    exact hm.not_ge hs
  obtain ⟨n,hn',hnz⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hw : piece (4*X) j s n ≠ 0 := by
    intro he
    exact hnz (by simp [he])
  exact ⟨j,hj,s,hs,(piece_support (mem_Icc.mp hj).1 hw).1.trans_lt (mem_range.mp hn'),
    restricted_width hw⟩

end HXMS19.Boxes
end

/- Goldbach19.PieceCoefficients -/
section
namespace HXMS19.Boxes

open ArithmeticFunction Finset HeathBrown
open scoped Classical

variable {Y j n : ℕ}

private theorem band_abs (f : ArithmeticFunction ℝ) (b n : ℕ) :
    |band f b n| ≤ |f n| := by
  change |if Nat.log 2 n = b then f n else 0| ≤ _
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

private theorem mu_abs (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ) : |paperMoebius Q n| ≤ 1 := by
  rw [paperMoebius_apply hQ]
  split
  · exact_mod_cast (abs_moebius_le_one (n := n))
  simp

private theorem zeta_abs (n : ℕ) : |(zeta : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [natCoe_apply,zeta_apply]
  split <;> simp

private theorem tuple_dvd {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : m ∈ factorTuples ι n) (i : ι) : m i ∈ n.divisors :=
  (Fintype.mem_piFinset.mp (mem_filter.mp hm).1) i

private theorem tuple_card (ι : Type*) [Fintype ι] (n : ℕ) :
    (factorTuples ι n).card ≤ n.divisors.card^(Fintype.card ι) := by
  unfold factorTuples
  apply (card_filter_le _ _).trans_eq
  rw [Fintype.card_piFinset,prod_const,card_univ]

private theorem tuple_abs (s : Shape Y j) (m : Part j → ℕ)
    (hm : m ∈ factorTuples (Part j) n) :
    |∏ i, band (atom Y j i) (level s i) (m i)| ≤ Real.log n := by
  rw [abs_prod]
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
    band_abs (atom Y j i) (level s i) (m i))).trans
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique (ι := Unit)]
  let i : Part j := .inr (.inr ())
  have hd : m i ∈ n.divisors := tuple_dvd hm i
  have h1 : 1 ≤ (m i : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hl : |atom Y j i (m i)| ≤ Real.log n := by
    change |log (m i)| ≤ _
    rw [log_apply,abs_of_nonneg (Real.log_nonneg h1)]
    exact Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.divisor_le hd))
  apply le_trans _ hl
  apply (mul_le_of_le_one_left (by positivity) _).trans
  · apply mul_le_of_le_one_left (abs_nonneg _)
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => zeta_abs _)
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => mu_abs _ (Nat.cast_nonneg _) _)

theorem piece_coefficient (s : Shape Y j) (hj : j ∈ Icc 1 40) (hn : 0 < n) :
    |piece Y j s n| ≤ (n.divisors.card:ℝ)^80 * Real.log n := by
  have h1 : 1 ≤ (n.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n,Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using tuple_card (Part j) n
  rw [piece_eq_tuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => tuple_abs s m hm).trans
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) hl
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

theorem coefficient_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y j : ℕ) (s : Shape Y j), j ∈ Icc 1 40 →
      ∀ n ≤ Y, |piece Y j s n| ≤ C * (Y:ℝ)^η := by
  have hd : 0 < η/2 := by positivity
  obtain ⟨C,hC,h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m := 80) (by norm_num) hd
  refine ⟨C/(η/2),by positivity,?_⟩
  intro Y j s hj n hn
  by_cases hz : n = 0
  · rw [hz,ArithmeticFunction.map_zero,abs_zero]
    positivity
  have hp := Nat.pos_of_ne_zero hz
  have hp' : 0 < (n:ℝ) := by positivity
  have hl := Real.log_le_rpow_div hp'.le hd
  apply (piece_coefficient s hj hp).trans
  apply (mul_le_mul (h n hp) hl (Real.log_nonneg (by exact_mod_cast hp)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hn) hη.le) (by positivity : 0 ≤ C/(η/2)))
  apply le_of_eq
  rw [show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by rw [← Real.rpow_add hp'];congr 1;ring]
  ring

noncomputable def other (s : Shape Y j) (i a : Part j) : ArithmeticFunction ℝ :=
  if a = i then 1 else band (atom Y j a) (level s a)

noncomputable def rest (s : Shape Y j) (i : Part j) : ArithmeticFunction ℝ :=
  ∏ a, other s i a

theorem split_piece (s : Shape Y j) (i : Part j) :
    piece Y j s = band (atom Y j i) (level s i) * rest s i := by
  rw [piece_eq_prod,rest,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (other s i) (mem_univ i)]
  have h : other s i i = 1 := by simp [other]
  rw [h,one_mul]
  congr 1
  apply prod_congr rfl
  exact fun a ha => by simp only [other,ite_eq_right (mem_erase.mp ha).1]

theorem rest_support (s : Shape Y j) (i : Part j) (hj : j ∈ Icc 1 40)
    (hn : rest s i n ≠ 0) :
    n * 2^(level s i) ≤ 2^80 * length s := by
  obtain ⟨m,hm,h⟩ := prod_nonzero (other s i) hn
  let w (a : Part j) := if a = i then 2^(level s i) else 1
  have hw : ∏ a, w a = 2^(level s i) := by simp [w]
  have hu (a) (_ : a ∈ (univ : Finset (Part j))) :
      m a * w a ≤ 2 * 2^(level s a) := by
    by_cases ha : a = i
    · subst a
      have hi := h i
      have hm1 : m i = 1 := by
        by_contra he
        simp [other,he] at hi
      simp [w,hm1]
    · have hi : band (atom Y j a) (level s a) (m a) ≠ 0 := by
        simpa only [other,ite_eq_right ha] using h a
      simpa [w,ha] using (band_mem hi).2.1.le
  have hh := prod_le_prod hu
  rw [prod_mul_distrib,hm,hw,prod_mul_distrib,prod_const,card_univ,
    part_card (mem_Icc.mp hj).1] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by have := (mem_Icc.mp hj).2; omega)))

private theorem other_bound (s : Shape Y j) (i a : Part j) (k : ℕ)
    (ha : a ≠ .inr (.inr ())) :
    |other s i a k| ≤ 1 := by
  by_cases h : a = i
  · simp only [other,ite_eq_left h,ArithmeticFunction.one_apply]
    split <;> norm_num
  simp only [other,ite_eq_right h]
  apply (band_abs _ _ _).trans
  rcases a with u|u
  · exact mu_abs _ (Nat.cast_nonneg _) _
  rcases u with u|⟨⟩
  · exact zeta_abs _
  exact (ha rfl).elim

private theorem rest_tuple (s : Shape Y j) (i : Part j)
    {m : Part j → ℕ} (hm : m ∈ factorTuples (Part j) n) :
    |∏ a, other s i a (m a)| ≤ 1 + Real.log n := by
  let l : Part j := .inr (.inr ())
  have hd := tuple_dvd hm l
  have h1 : 1 ≤ (m l:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have h2 : 1 ≤ (n:ℝ) := h1.trans (Nat.cast_le.mpr (Nat.divisor_le hd))
  rw [abs_prod, ← prod_erase_mul _ _ (mem_univ l)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one₀
    (fun _ _ => abs_nonneg _) (fun a ha => other_bound s i a (m a) (mem_erase.mp ha).1))).trans
  by_cases hl : l = i
  · simp only [other,ite_eq_left hl,ArithmeticFunction.one_apply]
    have hh := Real.log_nonneg h2
    split <;> simp <;> linarith
  simp only [other,ite_eq_right hl]
  apply (band_abs _ _ _).trans
  change |log (m l)| ≤ _
  rw [log_apply, abs_of_nonneg (Real.log_nonneg h1)]
  exact (Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.divisor_le hd))).trans
    (le_add_of_nonneg_left one_pos.le)

theorem rest_coefficient (s : Shape Y j) (i : Part j) (hj : j ∈ Icc 1 40) (hn : 0 < n) :
    |rest s i n| ≤ (n.divisors.card:ℝ)^80 * (1 + Real.log n) := by
  have h1 : 1 ≤ (n.divisors.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show n.divisors.Nonempty from ⟨n,Nat.mem_divisors_self n hn.ne'⟩)
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hc : (factorTuples (Part j) n).card ≤ n.divisors.card^(2*j) := by
    simpa only [part_card (mem_Icc.mp hj).1] using tuple_card (Part j) n
  rw [rest,prod_apply_eq_sum_factorTuples]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun m hm => rest_tuple s i hm).trans
  rw [sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_pow]
  exact pow_le_pow_right₀ h1 (by have := (mem_Icc.mp hj).2; omega)

theorem rest_bound {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y j : ℕ) (s : Shape Y j) (i : Part j), j ∈ Icc 1 40 →
      ∀ n ≤ Y, |rest s i n| ≤ C * (Y:ℝ)^η := by
  have hd : 0 < η/2 := by positivity
  obtain ⟨C,hC,h⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_pow_le_rpow
    (m := 80) (by norm_num) hd
  refine ⟨C*(1+1/(η/2)),by positivity,?_⟩
  intro Y j s i hj n hn
  by_cases hp : n = 0
  · subst n
    rw [ArithmeticFunction.map_zero,abs_zero]
    positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hp' : 0 < (n:ℝ) := by linarith
  have hl : 1 + Real.log n ≤ (n:ℝ)^(η/2) + (n:ℝ)^(η/2)/(η/2) := add_le_add (Real.one_le_rpow hn1 hd.le) (Real.log_le_rpow_div hp'.le hd)
  apply (rest_coefficient s i hj (Nat.pos_of_ne_zero hp)).trans
  apply (mul_le_mul (h n (Nat.pos_of_ne_zero hp)) hl
    (add_nonneg one_pos.le (Real.log_nonneg hn1)) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hn) hη.le) (by positivity))
  apply le_of_eq
  rw [show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by rw [← Real.rpow_add hp'];congr 1;ring]
  ring

end HXMS19.Boxes
end

/- Goldbach19.GridMass -/
section
namespace HXMS19.Boxes

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j : ℕ} {δ V P : ℝ} {t : AddCircle (1:ℝ)} {J : Finset ℕ}

private theorem restrict_grid (hx : 0 < X) (hJ : J ⊆ range (4*X)) (t : AddCircle (1:ℝ))
    (w : ℕ → ℂ) :
    (∑ i ∈ J, ‖∑ k ∈ range (4*X), w k * fourier (k:ℤ) (t + sample X i)‖^2) ≤
      4*(X:ℝ) * ∑ k ∈ range (4*X), ‖w k‖^2 := by
  apply (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => sq_nonneg _)).trans_eq
  simpa only [sample,Nat.cast_mul,Nat.cast_ofNat] using
    (parseval (show 0 < 4*X by positivity) w t)

theorem block_energy (hψ : Cutoff ψ) (hm : AntitoneOn ψ (Set.Ici 0))
    (hx : 0 < X) (hb : Block ψ X δ t J V P) :
    (J.card:ℝ) * V^2 ≤ (4*(X:ℝ))^2 * Real.log (4*(X:ℝ))^2 := by
  have hl (i : ℕ) (hi : i ∈ J) :
      V^2 ≤ ‖∑ k ∈ range (4*X), primeWeights ψ X k * fourier (k:ℤ) (t + sample X i)‖^2 := by
    have h : V ≤ ‖signal ψ X (t + sample X i)‖ := (hb.2.2.2 i hi).2.2.1.1
    rw [prime_poly hψ hx] at h
    exact pow_le_pow_left₀ hb.2.1.le h 2
  have hs := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at hs
  apply (hs.trans (restrict_grid hx hb.1 t _)).trans
  have ha := prime_energy_log hψ hm hx
  rw [series_energy (primeWeights_summable hψ hx)] at ha
  have hv (k : ℕ) (hk : k ∉ range (4*X)) : ‖primeWeights ψ X k‖^2 = 0 := by
    have hh : (4:ℝ)*X ≤ k := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hk))
    simp [primeWeights,weights,hψ.zero _ ((one_le_div (by positivity : 0 < (4:ℝ)*X)).mpr hh)]
  rw [tsum_eq_sum (s := range (4*X)) hv] at ha
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4*(X:ℝ))).trans_eq
  ring

theorem pairing_energy (hx : 0 < X) (hb : Block ψ X δ t J V P) (f : ℕ → ℝ) :
    ‖evaluate (4*X) (testWeight ψ X t J) f‖^2 ≤
      (J.card:ℝ) * (4*(X:ℝ) * ∑ k ∈ range (4*X), ‖(f k:ℂ)*weights ψ X k‖^2) := by
  let w := fun k => (f k:ℂ)*weights ψ X k
  let F := fun i => ∑ k ∈ range (4*X), w k * fourier (k:ℤ) (t + sample X i)
  have hu (i : ℕ) (hi : i ∈ J) : ‖direction (signal ψ X (t + sample X i))‖ = 1 :=
    direction_unit (norm_pos_iff.mp (hb.2.1.trans_le (hb.2.2.2 i hi).2.2.1.1))
  have ho : ‖evaluate (4*X) (testWeight ψ X t J) f‖ ≤ ∑ i ∈ J, 1 * ‖F i‖ := by
    rw [pairing]
    apply (norm_sum_le _ _).trans_eq
    exact sum_congr rfl fun i hi => by rw [norm_mul,hu i hi]
  apply (pow_le_pow_left₀ (norm_nonneg _) ho 2).trans
  apply (sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) fun i => ‖F i‖).trans
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (restrict_grid hx hb.1 t w) (Nat.cast_nonneg _)

end HXMS19.Boxes
end
