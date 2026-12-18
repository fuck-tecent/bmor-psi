import Mathlib
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg

namespace SnF
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def divs (f : F[X]) := ((range (f.natDegree+1)).biUnion (mon (F := F))).filter (fun d => d ∣ f)
lemma mem_divs {f d : F[X]} (hf : f.Monic) : d ∈ divs f ↔ d.Monic ∧ d ∣ f := by
  simp only [divs, mem_filter, mem_biUnion, mem_range, mem_mon_iff]
  exact ⟨fun ⟨⟨_, _, hm, _⟩, h⟩ => ⟨hm, h⟩, fun ⟨hm,h⟩ =>
    ⟨⟨_, Nat.lt_succ_of_le (natDegree_le_of_dvd h hf.ne_zero),hm,rfl⟩,h⟩⟩
end
end SnF

namespace Smooth
open Polynomial Finset SnF UniqueFactorizationMonoid
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
def supp (f : F[X]) := (divs f).filter Irreducible
lemma mem_supp {f d : F[X]} (hf : f.Monic) : d ∈ supp f ↔ d.Monic ∧ d ∣ f ∧ Irreducible d := by
  rw [supp, mem_filter, mem_divs hf, and_assoc]

lemma supp_eq {f : F[X]} (hf : f.Monic) : supp f = primeFactors f := by
  ext p
  rw [mem_supp hf, mem_primeFactors, Polynomial.mem_normalizedFactors_iff hf.ne_zero]
  tauto

lemma prod_supp {f : F[X]} (hf : f.Monic) (hs : Squarefree f) : (∏ p ∈ supp f, p) = f := by
  refine eq_of_monic_of_associated (monic_prod_of_monic _ _ fun p hp => ((mem_supp hf).mp hp).1) hf ?_
  rw [supp_eq hf]
  exact radical_associated hs.isRadical hf.ne_zero

omit [Fintype F] [DecidableEq F] in
lemma prod_dvd {f : F[X]} {s : Finset F[X]}
    (hs : ∀ p ∈ s, p.Monic ∧ p ∣ f ∧ Irreducible p) :
    (∏ p ∈ s, p) ∣ f ∧ Squarefree (∏ p ∈ s, p) := by
  have hc : (s : Set F[X]).Pairwise IsCoprime := by
    intro p hp q hq hpq
    refine ((hs p hp).2.2.isCoprime_or_dvd q).resolve_right (fun hd => hpq ?_)
    exact eq_of_monic_of_associated (hs p hp).1 (hs q hq).1
      ((hs p hp).2.2.associated_of_dvd (hs q hq).2.2 hd)
  exact ⟨Finset.prod_dvd_of_coprime hc (fun p hp => (hs p hp).2.1),
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq h => (hc hp hq h).isRelPrime) (fun p hp => (hs p hp).2.2.squarefree)⟩

lemma supp_prod {f : F[X]} (hf : f.Monic) {s : Finset F[X]} (hs : s ⊆ supp f) :
    supp (∏ p ∈ s, p) = s := by
  have hh := fun p hp => (mem_supp hf).mp (hs (x := p) hp)
  have hm := monic_prod_of_monic s (fun p => p) (fun p hp => (hh p hp).1)
  ext p
  rw [mem_supp hm]
  constructor
  · rintro ⟨hp,hd,hi⟩
    obtain ⟨q,hq,hpq⟩ := (hi.prime.dvd_finsetProd_iff (fun p => p)).mp hd
    rwa [eq_of_monic_of_associated hp (hh q hq).1 (hi.associated_of_dvd (hh q hq).2.2 hpq)]
  · exact fun hp => ⟨(hh p hp).1, dvd_prod_of_mem _ hp, (hh p hp).2.2⟩

lemma supp_subset {f d : F[X]} (hf : f.Monic) (hd : d.Monic) (h : d ∣ f) :
    supp d ⊆ supp f := by
  intro p hp
  obtain ⟨hm,hdv,hi⟩ := (mem_supp hd).mp hp
  exact (mem_supp hf).mpr ⟨hm,hdv.trans h,hi⟩

lemma support_sum {f : F[X]} (hf : f.Monic) (g : F[X] → ℤ) :
    ∑ d ∈ (divs f).filter Squarefree, g d = ∑ s ∈ (supp f).powerset, g (∏ p ∈ s, p) := by
  symm
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have h := fun p hp => (mem_supp hf).mp ((mem_powerset.mp hs) (x := p) hp)
    rw [mem_filter,mem_divs hf]
    exact ⟨⟨monic_prod_of_monic _ _ (fun p hp => (h p hp).1), (prod_dvd h).1⟩,(prod_dvd h).2⟩
  · intro s hs t ht h
    exact (supp_prod hf (mem_powerset.mp hs)).symm.trans
      ((congrArg supp h).trans (supp_prod hf (mem_powerset.mp ht)))
  · intro d hd
    rw [mem_filter, mem_divs hf] at hd
    exact ⟨supp d, mem_powerset.mpr (supp_subset hf hd.1.1 hd.1.2),prod_supp hd.1.1 hd.2⟩
end
end Smooth

namespace SnF
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : ℕ}
abbrev V (F : Type) (N : ℕ) := Fin N → F
def vec (N : ℕ) (f : F[X]) : V F N := fun k => f.coeff k.val
def dot (x y : V F N) : F := ∑ k, x k * y k
def chi (ψ : AddChar F ℂ) (f : F[X]) (x : V F N) := ψ (dot (vec N f) x)
def act (s : F[X]) (x : V F N) : V F N := fun k => ∑ m : Fin N,
  if k.val ≤ m.val then s.coeff (m.val - k.val) * x m else 0
def ker (i : ℕ) (x : V F N) : ℝ :=
  if ∀ k : Fin N, k.val < i → x k = 0 then ((Fintype.card F ^ i : ℕ) : ℝ) else 0
lemma ker_pos (i : ℕ) (x : V F N) : 0 ≤ ker i x := by unfold ker; split <;> positivity
lemma vec_inj : Set.InjOn (vec (F := F) N) ↑(low (F := F) N) := by
  intro f hf g hg h
  ext k
  by_cases hk : k < N
  · exact congrFun h ⟨k,hk⟩
  rw [mem_low_iff.mp hf k (by omega),mem_low_iff.mp hg k (by omega)]
lemma vec_full : (low N).image (vec (F := F) N) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn vec_inj,card_low]
  simp [V]
variable (ψ : AddChar F ℂ)
lemma chi_add (f g : F[X]) (x : V F N) : chi ψ (f+g) x = chi ψ f x * chi ψ g x := by
  simp only [chi,dot,vec,coeff_add,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]
lemma chi_sub (f : F[X]) (x y : V F N) :
    chi ψ f (x-y) = chi ψ f x * star (chi ψ f y) := by
  simp only [chi,dot,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg,
    AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
  rfl
lemma adj (s f : F[X]) (x : V F N) : chi ψ (s*f) x = chi ψ f (act s x) := by
  unfold chi dot vec act
  congr 1
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_comm s f, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_mul]
  let u := fun k : ℕ => f.coeff k * (if k ≤ m.val then s.coeff (m.val-k) * x m else 0)
  change _ = ∑ k : Fin N, u k.val
  rw [Fin.sum_univ_eq_sum_range u, ← sum_range_add_sum_Ico u m.isLt]
  have hz : ∑ k ∈ Ico (m.val+1) N, u k = 0 := by
    refine sum_eq_zero fun k hk => ?_
    simp [u,show ¬ k ≤ m.val by have := mem_Ico.mp hk; omega]
  rw [hz,add_zero]
  refine sum_congr rfl fun k hk => ?_
  simp [u, Nat.le_of_lt_succ (mem_range.mp hk),mul_assoc]
lemma orth (hp : ψ ≠ 1) (i : ℕ) (x : V F N) :
    ∑ f ∈ low i, chi ψ f x = (ker i x : ℂ) := by
  unfold ker
  split
  next hx =>
    have h : ∀ f ∈ low i, chi ψ f x = 1 := by
      intro f hf
      have hz : dot (vec N f) x = 0 := by
        refine sum_eq_zero fun k _ => ?_
        by_cases hk : k.val < i
        · rw [hx k hk,mul_zero]
        · exact mul_eq_zero_of_left (mem_low_iff.mp hf k.val (le_of_not_gt hk)) _
      rw [chi,hz,AddChar.map_zero_eq_one]
    rw [sum_congr rfl h,sum_const,card_low]
    simp
  next hx =>
    push Not at hx
    obtain ⟨k,hk,hx⟩ := hx
    obtain ⟨a,ha⟩ : ∃ a, ψ a ≠ 1 := by
      by_contra! h
      exact hp (by ext z; exact h z)
    let t := C (a / x k) * X ^ k.val
    have ht : t ∈ low i := mem_low_iff.mpr (by
      intro j hj
      simp [t,coeff_X_pow,show j ≠ k.val by omega])
    have ht' : chi ψ t x = ψ a := by
      unfold chi dot vec
      rw [sum_eq_single k]
      · simp [t,coeff_X_pow,hx]
      · intro b _ hb
        simp [t,coeff_X_pow,show b.val ≠ k.val from fun e => hb (Fin.ext e)]
      · simp
    have he : (∑ f ∈ low i, chi ψ f x) * ψ a = ∑ f ∈ low i, chi ψ f x := by
      rw [sum_mul]
      refine sum_equiv (Equiv.addRight t) ?_ ?_
      · intro f
        change f ∈ low i ↔ f+t ∈ low i
        simp only [mem_low_iff,coeff_add]
        constructor <;> intro h j hj <;> simpa [mem_low_iff.mp ht j hj] using h j hj
      · intro f _
        change _ = chi ψ (f+t) x
        rw [chi_add,ht']
    rw [Complex.ofReal_zero]
    exact (mul_eq_zero.mp (show (∑ f ∈ low i, chi ψ f x) * (ψ a-1) = 0 by
      rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ha)
lemma mon_sum (hp : ψ ≠ 1) (i : ℕ) (x : V F N) :
    ∑ f ∈ mon i, chi ψ f x = chi ψ (X^i) x * (ker i x : ℂ) := by
  rw [mon,sum_image (show Set.InjOn (fun f : F[X] => X^i + f) _ from
    fun _ _ _ _ h => add_left_cancel h),← orth ψ hp,mul_sum]
  exact sum_congr rfl fun f _ => chi_add ψ _ _ _
lemma gram (hp : ψ ≠ 1) (i : ℕ) (s t : F[X]) (x y : V F N) :
    ‖∑ u ∈ mon i, chi ψ (s*u) x * star (chi ψ (t*u) y)‖ = ker i (act s x - act t y) := by
  simp_rw [adj, ← chi_sub]
  rw [mon_sum ψ hp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ker_pos _ _)]
  simp [chi,AddChar.norm_apply]
lemma full (hp : ψ ≠ 1) (x : V F N) :
    ∑ y : V F N, ψ (dot x y) = if x = 0 then ((Fintype.card F ^ N : ℕ) : ℂ) else 0 := by
  rw [← vec_full, sum_image vec_inj]
  have hh : ∀ f : F[X], ψ (dot x (vec N f)) = chi ψ f x := by
    intro f
    unfold chi dot
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hh]
  rw [orth ψ hp]
  have he : (∀ k : Fin N, k.val < N → x k = 0) ↔ x = 0 :=
    ⟨fun h => funext fun k => h k k.isLt, by rintro rfl; simp⟩
  rw [ker,if_congr he rfl rfl]; split <;> simp
def hat (p : V F N → ℝ) (x : V F N) := ∑ y : V F N, (p y : ℂ) * ψ (dot y x)
def rho (p : V F N → ℝ) (f : F[X]) := ∑ x : V F N, p x * p (x + vec N f)
lemma rho_pos {p : V F N → ℝ} (hn : ∀ x, 0 ≤ p x) (f : F[X]) : 0 ≤ rho p f :=
  sum_nonneg fun _ _ => mul_nonneg (hn _) (hn _)
lemma phase (x y z t : V F N) :
    ψ (dot y t) * star (ψ (dot x t)) * star (ψ (dot z t)) =
      ψ (dot (y - (x+z)) t) := by
  simp only [dot,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [sub_eq_add_neg,neg_add,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj,AddChar.map_neg_eq_conj,mul_assoc]
  rfl
lemma corr (hp : ψ ≠ 1) (p : V F N → ℝ) (f : F[X]) :
    ∑ y : V F N, ((‖hat ψ p y‖ ^ 2 : ℝ) : ℂ) * star (chi ψ f y) =
      ((Fintype.card F ^ N : ℕ) : ℂ) * (rho p f : ℂ) := by
  have hc : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [mul_comm,Complex.sq_norm]; exact (Complex.mul_conj _).symm
  simp only [hc,hat,star_sum,star_mul',Complex.star_def,Complex.conj_ofReal,
    sum_mul_sum,chi]
  simp only [sum_mul]
  rw [sum_comm]
  unfold rho
  rw [Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have term (y t : V F N) :
      (↑(p x) * conj (ψ (dot x t)) * (↑(p y) * ψ (dot y t))) * conj (ψ (dot (vec N f) t)) =
        (↑(p x) * ↑(p y)) * ψ (dot (y - (x+vec N f)) t) := by
    rw [← phase]
    simp only [Complex.star_def]
    ring
  simp_rw [term,← mul_sum,full ψ hp,sub_eq_zero]
  rw [sum_eq_single (x + vec N f)]
  · simp; ring
  · intro y _ hy
    simp [hy]
  · simp
end
end SnF

namespace SnF
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : ℕ}
variable (ψ : AddChar F ℂ)
def weight (i j : ℕ) (p : V F N → ℝ) (B : Finset F[X]) (x : V F N) : ℝ :=
  ((Fintype.card F ^ N : ℕ) : ℝ)⁻¹ * ∑ y : V F N, ‖hat ψ p y‖ ^ 2 *
    ∑ s ∈ mon j, ∑ t ∈ B, ker i (act s x - act t y)
lemma kernel_expand (hp : ψ ≠ 1) (i j : ℕ) (B : Finset F[X]) (x y : V F N) :
    ∑ s ∈ mon j, ∑ t ∈ B, (ker i (act s x - act t y) : ℂ) =
      ∑ v ∈ low i, (∑ s ∈ mon j, chi ψ s (act v x)) * ∑ t ∈ B, star (chi ψ (t*v) y) := by
  symm
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← orth ψ hp]
  refine sum_congr rfl fun v _ => ?_
  rw [chi_sub,← adj ψ v s,mul_comm v s,adj ψ s,adj ψ t]
lemma avg (hp : ψ ≠ 1) (p : V F N → ℝ) (B : Finset F[X]) (v : F[X]) (z : ℂ) :
    (↑(Fintype.card F ^ N : ℕ) : ℂ)⁻¹ *
        ∑ y : V F N, ((‖hat ψ p y‖ ^ 2 : ℝ) : ℂ) *
          (z * ∑ t ∈ B, star (chi ψ (t*v) y)) =
      z * ↑(∑ t ∈ B, rho p (t*v)) := by
  simp only [mul_sum,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp_rw [mul_left_comm ((‖hat ψ p _‖ ^ 2 : ℝ) : ℂ) z, ← mul_sum,corr ψ hp]
  have h : (↑(Fintype.card F ^ N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero N (Fintype.card_pos (α := F)).ne')
  field_simp
lemma weight_eq (hp : ψ ≠ 1) (i j : ℕ) (p : V F N → ℝ) (B : Finset F[X]) (x : V F N) :
    (weight ψ i j p B x : ℂ) =
      ∑ v ∈ low i, (∑ s ∈ mon j, chi ψ s (act v x)) * ↑(∑ t ∈ B, rho p (t*v)) := by
  simp only [weight,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sum,kernel_expand ψ hp]
  conv_lhs =>
    arg 2
    arg 2
    ext y
    rw [mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← Complex.ofReal_sum,← avg ψ hp]
lemma row (hp : ψ ≠ 1) (i j : ℕ) (p : V F N → ℝ) (B : Finset F[X])
    (hn : ∀ x, 0 ≤ p x) (x : V F N) :
    weight ψ i j p B x / ((Fintype.card F ^ j : ℕ) : ℝ) ≤
      (B.card : ℝ) * (∑ y, p y ^ 2) + ∑ v ∈ (low i).erase 0,
        (if ∀ k : Fin N, k.val < j → act v x k = 0 then (1 : ℝ) else 0) *
          ∑ t ∈ B, rho p (t*v) := by
  have hq : 0 < ((Fintype.card F ^ j : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Fintype.card_pos (α := F)) j
  have hz : (0 : F[X]) ∈ low i := mem_low_iff.mpr (by simp)
  have h0 : rho p 0 = ∑ y, p y ^ 2 := by
    have hv : vec N (0 : F[X]) = 0 := by ext; simp [vec]
    simp [rho,hv,sq]
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ ‖(weight ψ i j p B x : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∑ v ∈ low i, ker j (act v x) * ∑ t ∈ B, rho p (t*v) := by
      rw [weight_eq ψ hp]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun v _ => ?_))
      rw [mon_sum ψ hp, norm_mul, norm_mul, Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (ker_pos _ _),Real.norm_of_nonneg (sum_nonneg fun _ _ => rho_pos hn _)]
      simp [chi,AddChar.norm_apply]
    _ = _ := by
      rw [← sum_erase_add _ _ hz,add_mul,add_comm, sum_mul]
      congr 1
      · have ha : act (0 : F[X]) x = 0 := by ext; simp [act]
        rw [ha]
        simp [ker,h0,mul_assoc,mul_left_comm,mul_comm]
      · refine sum_congr rfl fun v _ => ?_
        unfold ker
        split <;> simp [mul_comm]
end
end SnF

namespace High
open SnF Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : ℕ}

lemma rho_mass (p : V F N → ℝ) (hs : ∑ x, p x = 1) :
    ∑ f ∈ low N, rho p f = 1 := by
  have hp (x : V F N) : (∑ f ∈ low N, p (x + vec N f)) = 1 := by
    calc
      _ = ∑ y ∈ (low N).image (vec (F := F) N), p (x + y) := (sum_image vec_inj).symm
      _ = ∑ y, p y := by rw [vec_full]; exact Equiv.sum_comp (Equiv.addLeft x) p
      _ = 1 := hs
  unfold rho
  rw [sum_comm]
  simp_rw [← mul_sum, hp, mul_one]
  exact hs

lemma mult_image (i j : ℕ) (hij : i + j < N) (t : F[X]) (ht : t ∈ mon j) :
    ((low i).erase (0 : F[X])).image (fun v => t*v) ⊆
      ((low N).erase (0 : F[X])).filter (fun f => t ∣ f) := by
  obtain ⟨htm, hd⟩ := mem_mon_iff.mp ht
  intro f hf
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
  obtain ⟨hn,hm⟩ := mem_erase.mp hv
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨mul_ne_zero htm.ne_zero hn, ?_⟩, dvd_mul_right _ _⟩
  have hvd : v.natDegree < i := by
    rw [mem_low_iff_degree_lt, degree_eq_natDegree hn] at hm
    exact_mod_cast hm
  rw [mem_low_iff_degree_lt, degree_eq_natDegree (mul_ne_zero htm.ne_zero hn),
    natDegree_mul htm.ne_zero hn, hd]
  exact_mod_cast (show j + v.natDegree < N by omega)

lemma divisor_bound (i j : ℕ) (hij : i+j < N) (p : V F N → ℝ) (B : Finset F[X])
    (hn : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hB : B ⊆ mon j) (D : ℝ)
    (hd : 1 ≤ D) (hc : ∀ f ∈ (low N).erase 0, ((B.filter (fun t => t ∣ f)).card : ℝ) ≤ D) :
    (∑ v ∈ (low i).erase 0, ∑ t ∈ B, rho p (t * v)) ≤ D := by
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ B, ∑ f ∈ ((low N).erase 0).filter (fun f => t ∣ f), rho p f := by
      refine sum_le_sum fun t ht => ?_
      have ht0 := (mem_mon_iff.mp (hB ht)).1.ne_zero
      refine le_trans (b := ∑ f ∈ ((low i).erase (0 : F[X])).image (fun v => t*v), rho p f)
        ?_ (sum_le_sum_of_subset_of_nonneg (mult_image i j hij t (hB ht))
          fun f _ _ => rho_pos hn f)
      rw [sum_image (mul_right_injective₀ ht0).injOn]
    _ = ∑ f ∈ (low N).erase 0, ((B.filter (fun t => t ∣ f)).card : ℝ) * rho p f := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← sum_boole, sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    _ ≤ D * (∑ f ∈ (low N).erase 0, rho p f) := by
      rw [mul_sum]
      exact sum_le_sum fun f hf => mul_le_mul_of_nonneg_right (hc f hf) (rho_pos hn f)
    _ ≤ D * (∑ f ∈ low N, rho p f) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun f _ _ => rho_pos hn f)
        (le_trans zero_le_one hd)
    _ = D := by rw [rho_mass p hs, mul_one]

lemma pigeon {ι : Type} (U : Finset ι) (A R : ι → ℝ) (t d : ℝ) (ht : 0 < t) (hd : 0 < d)
    (ha : ∀ i ∈ U, 0 ≤ A i) (hr : ∀ i ∈ U, 0 ≤ R i) (hs : ∑ i ∈ U, R i ≤ d)
    (hl : t ≤ ∑ i ∈ U, A i * R i) : ∃ i ∈ U, t / d ≤ A i := by
  obtain ⟨j,hj,_⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_le hl).ne'
  obtain ⟨i,hi,hm⟩ := exists_max_image U A ⟨j,hj⟩
  refine ⟨i,hi,(div_le_iff₀ hd).mpr (hl.trans ?_)⟩
  refine le_trans (b := A i * ∑ j ∈ U, R j) ?_ (mul_le_mul_of_nonneg_left hs (ha i hi))
  rw [mul_sum]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hm j hj) (hr j hj)

set_option maxHeartbeats 700000 in
lemma main (i j : ℕ) (hij : i+j < N) (p : V F N → ℝ) (B : Finset F[X])
    (hn : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hB : B ⊆ mon j)
    (W : V F N → ℝ) (hw :
        ∀ α : Fin N → F,
          W α / (((Fintype.card F) ^ j : ℕ) : ℝ) ≤
            (B.card : ℝ) * (∑ x, p x ^ 2) +
              ((low i).erase 0).sum (fun v =>
                (if ∀ k : Fin N, (k : ℕ) < j → act v α k = 0 then (1 : ℝ) else 0) *
                  B.sum (fun s' => rho p (s' * v)))) :
        (∀ (G : Finset (Fin N → F)) (lam Dstar : ℝ) (ν : (Fin N → F) → ℝ),
          0 < lam →
          (∀ α ∈ G, lam * (((Fintype.card F) ^ j : ℕ) : ℝ) ≤ W α) →
          (B.card : ℝ) * (∑ x, p x ^ 2) ≤ lam / 2 →
          1 ≤ Dstar →
          (∀ f ∈ (low N).erase 0, ((B.filter (fun s' => s' ∣ f)).card : ℝ) ≤ Dstar) →
          (∀ α ∈ G, 0 ≤ ν α) →
          0 < G.sum ν →
          ∃ v ∈ (low i).erase 0,
            (lam / (2 * Dstar)) * G.sum ν ≤
              G.sum (fun α =>
                if ∀ k : Fin N, (k : ℕ) < j → act v α k = 0 then ν α else 0)) := by
  intro G lam D ν hl hG hb hd hc hv hν
  let U := (low i).erase (0 : F[X])
  let R (v : F[X]) := ∑ t ∈ B, rho p (t*v)
  let P (v : F[X]) (x : V F N) : Prop := ∀ k : Fin N, k.val < j → act v x k = 0
  let A (v : F[X]) := ∑ x ∈ G, if P v x then ν x else 0
  have hA (v : F[X]) (_ : v ∈ U) : 0 ≤ A v := by
    refine sum_nonneg fun x hx => ?_
    split
    · exact hv x hx
    · exact le_rfl
  have hR (v : F[X]) (_ : v ∈ U) : 0 ≤ R v := sum_nonneg fun _ _ => rho_pos hn _
  have hlarge (x : V F N) (hx : x ∈ G) :
      lam / 2 ≤ ∑ v ∈ U, (if P v x then (1 : ℝ) else 0) * R v := by
    have hpos : 0 < ((Fintype.card F ^ j : ℕ) : ℝ) := by positivity
    have h := ((le_div_iff₀ hpos).mpr (hG x hx)).trans (hw x)
    change lam ≤ _ + ∑ v ∈ U, (if P v x then (1 : ℝ) else 0) * R v at h
    linarith only [hb,h]
  have htot : lam / 2 * (∑ x ∈ G, ν x) ≤ ∑ v ∈ U, A v * R v := by
    dsimp only [A]
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun x hx => (mul_le_mul_of_nonneg_right (hlarge x hx) (hv x hx)).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    split <;> ring
  have hd' : 0 < D := lt_of_lt_of_le zero_lt_one hd
  obtain ⟨v,hv',ha⟩ := pigeon U A R _ D (mul_pos (half_pos hl) hν) hd' hA hR
    (divisor_bound i j hij p B hn hs hB D hd hc) htot
  refine ⟨v,hv',le_trans (le_of_eq ?_) ha⟩
  ring

end
end High

namespace Schur

open Finset FqtBezoutUnitsAndProgressionAvgAux

noncomputable section
variable {ι κ : Type}

def gram (U : Finset ι) (f g : ι → ℂ) : ℝ :=
  ‖∑ u ∈ U, f u * star (g u)‖

lemma gram_symm (U : Finset ι) (f g : ι → ℂ) :
    gram U f g = gram U g f := by
  unfold gram
  rw [← norm_star, star_sum]
  simp only [star_mul, star_star]

lemma gram_self (U : Finset ι) (f : ι → ℂ) :
    gram U f f = ∑ u ∈ U, ‖f u‖ ^ 2 := by
  unfold gram
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_sum]
  exact Complex.norm_of_nonneg (sum_nonneg fun u _ => sq_nonneg _)

lemma gram_bound (U : Finset ι) (E : Finset κ) (c : κ → ℂ) (f g : κ → ι → ℂ) :
    gram U (fun u => ∑ x ∈ E, c x * f x u) (fun u => ∑ y ∈ E, c y * g y u) ≤
      ∑ x ∈ E, ∑ y ∈ E, ‖c x‖ * ‖c y‖ * gram U (f x) (g y) := by
  have he : (∑ u ∈ U, (∑ x ∈ E, c x * f x u) * star (∑ y ∈ E, c y * g y u)) =
      ∑ x ∈ E, ∑ y ∈ E, c x * star (c y) * ∑ u ∈ U, f x u * star (g y u) := by
    simp only [star_sum, star_mul, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
    ring
  unfold gram
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  simp only [norm_mul, norm_star, le_refl]

lemma schur_dual (U : Finset ι) (E : Finset κ) (c : κ → ℂ) (f : κ → ι → ℂ)
    (d M : ℝ) (hd : 0 ≤ d)
    (hr : ∀ x ∈ E, d * (∑ y ∈ E, gram U (f x) (f y)) ≤ M) :
    d * (∑ u ∈ U, ‖∑ x ∈ E, c x * f x u‖ ^ 2) ≤ (∑ x ∈ E, ‖c x‖ ^ 2) * M := by
  let W (x y : κ) := ‖c x‖ ^ 2 * gram U (f x) (f y)
  have he : (∑ x ∈ E, ∑ y ∈ E, W y x) = ∑ x ∈ E, ∑ y ∈ E, W x y := sum_comm
  have hb := gram_bound U E c f f
  rw [gram_self] at hb
  calc
    _ ≤ d * (∑ x ∈ E, ∑ y ∈ E, (W x y + W y x) / 2) := by
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) hd
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      dsimp only [W]
      rw [gram_symm U (f y) (f x), ← add_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c x‖ - ‖c y‖)])
        (norm_nonneg _)
    _ = d * (∑ x ∈ E, ∑ y ∈ E, W x y) := by
      simp only [← sum_div, sum_add_distrib, he]
      ring
    _ ≤ _ := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun x hx => ?_
      dsimp only [W]
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hr x hx) (sq_nonneg _)

lemma schur_bound (U : Finset ι) (E : Finset κ) (a : ι → ℂ) (f : κ → ι → ℂ)
    (d M : ℝ) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hr : ∀ x ∈ E, d * (∑ y ∈ E, gram U (f x) (f y)) ≤ M) :
    d * (∑ x ∈ E, ‖∑ u ∈ U, a u * f x u‖ ^ 2) ≤ (∑ u ∈ U, ‖a u‖ ^ 2) * M := by
  let T (x : κ) := ∑ u ∈ U, a u * f x u
  let c (x : κ) := star (T x)
  let H (u : ι) := ∑ x ∈ E, c x * f x u
  let L := ∑ x ∈ E, ‖T x‖ ^ 2
  have hL : 0 ≤ L := sum_nonneg fun _ _ => sq_nonneg _
  have he : L = ‖∑ u ∈ U, a u * H u‖ := by
    dsimp only [L]
    rw [← gram_self]
    unfold gram
    congr 1
    dsimp only [H]
    simp only [mul_sum]
    rw [sum_comm (s := U)]
    refine sum_congr rfl fun x _ => ?_
    change (∑ u ∈ U, a u * f x u) * c x = _
    rw [sum_mul]
    exact sum_congr rfl fun u _ => by ring
  have hs : L ^ 2 ≤ (∑ u ∈ U, ‖a u‖ ^ 2) * ∑ u ∈ U, ‖H u‖ ^ 2 := by
    refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq U (fun u => ‖a u‖) (fun u => ‖H u‖))
    refine pow_le_pow_left₀ hL ?_ 2
    rw [he]
    simpa only [norm_mul] using (norm_sum_le U (fun u => a u * H u))
  have hD : d * (∑ u ∈ U, ‖H u‖ ^ 2) ≤ L * M := by
    simpa only [c, H, L, norm_star] using schur_dual U E c f d M hd hr
  change d * L ≤ _
  rcases hL.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hM
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = d * L ^ 2 := by ring
    _ ≤ d * ((∑ u ∈ U, ‖a u‖ ^ 2) * ∑ u ∈ U, ‖H u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hs hd
    _ = (∑ u ∈ U, ‖a u‖ ^ 2) * (d * ∑ u ∈ U, ‖H u‖ ^ 2) := by ring
    _ ≤ (∑ u ∈ U, ‖a u‖ ^ 2) * (L * M) :=
      mul_le_mul_of_nonneg_left hD (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

variable {τ : Type}

lemma gram_kernel (U : Finset ι) (B S : Finset τ) (b : τ → ℂ) (f g : τ → ι → ℂ)
    (K : τ → τ → ℝ) (Mb : ℝ) (hB : B ⊆ S)
    (hn : ∀ s t, 0 ≤ K s t)
    (hk : ∀ s t, gram U (f s) (g t) = K s t)
    (hm : ∀ s ∈ B, ‖b s‖ ^ 2 ≤ Mb) (hMb : 0 ≤ Mb) :
    gram U (fun u => ∑ s ∈ B, b s * f s u) (fun u => ∑ t ∈ B, b t * g t u) ≤
      Mb * (∑ s ∈ S, ∑ t ∈ B, K s t) := by
  refine (gram_bound U B b f g).trans ?_
  refine le_trans (b := Mb * (∑ s ∈ B, ∑ t ∈ B, K s t)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [hk]
    refine mul_le_mul_of_nonneg_right ?_ (hn s t)
    nlinarith [hm s hs, hm t ht, sq_nonneg (‖b s‖ - ‖b t‖)]
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hB fun s _ _ => sum_nonneg fun t _ => hn s t) hMb

lemma row_bound [Fintype κ] (E : Finset κ) (P : κ → ℂ) (R L : κ → ℝ)
    (σ d Mb Mw : ℝ) (hσ : 0 < σ) (hd : 0 ≤ d) (hMb : 0 ≤ Mb)
    (hP : ∀ x ∈ E, σ ≤ ‖P x‖) (hL : ∀ x, 0 ≤ L x) (hR : ∀ x, R x ≤ Mb * L x)
    (hW : d * (∑ x, ‖P x‖ ^ 2 * L x) ≤ Mw) :
    d * (∑ x ∈ E, R x) ≤ σ⁻¹ ^ 2 * Mb * Mw := by
  have hs : 0 ≤ σ⁻¹ ^ 2 * Mb := mul_nonneg (sq_nonneg _) hMb
  calc
    _ ≤ d * (∑ x ∈ E, σ⁻¹ ^ 2 * Mb * (‖P x‖ ^ 2 * L x)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => (hR x).trans ?_) hd
      calc
        _ = σ⁻¹ ^ 2 * Mb * (σ ^ 2 * L x) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le (hP x hx) 2) (hL x)) hs
    _ ≤ d * (∑ x, σ⁻¹ ^ 2 * Mb * (‖P x‖ ^ 2 * L x)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ E)
        fun x _ _ => mul_nonneg hs (mul_nonneg (sq_nonneg _) (hL x))) hd
    _ ≤ _ := by
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hW hs

set_option maxHeartbeats 700000 in
lemma main (F : Type) [Field F] [Fintype F] [DecidableEq F] (N i j : ℕ)
    (χ : Polynomial F → (Fin N → F) → ℂ) (K : (Fin N → F) → ℝ)
    (act : Polynomial F → (Fin N → F) → (Fin N → F)) (phat : (Fin N → F) → ℂ)
    (B : Finset (Polynomial F)) (hB : B ⊆ mon j) (hK : ∀ x, 0 ≤ K x)
    (horth : ∀ (s t : Polynomial F) (x y : Fin N → F),
      ‖∑ u ∈ mon i, χ (s*u) x * star (χ (t*u) y)‖ = K (act s x - act t y)) :
        let W : (Fin N → F) → ℝ := fun α =>
          (((Fintype.card F) ^ N : ℕ) : ℝ)⁻¹ *
            (Finset.univ : Finset (Fin N → F)).sum (fun γ =>
              ‖phat γ‖ ^ 2 *
                (mon j).sum (fun s => B.sum (fun s' => K (act s α - act s' γ))))
        (∀ (a b_s : Polynomial F → ℂ) (E : Finset (Fin N → F)) (σ Mb Mw : ℝ),
          0 < σ →
          (∀ α ∈ E, σ ≤ ‖phat α‖) →
          0 ≤ Mb →
          (∀ s ∈ B, ‖b_s s‖ ^ 2 ≤ Mb) →
          0 ≤ Mw →
          (∀ α ∈ E, W α ≤ Mw) →
          let T : (Fin N → F) → ℂ := fun α =>
            (mon i).sum (fun u => B.sum (fun s => a u * b_s s * χ (s * u) α))
          (((Fintype.card F) ^ N : ℕ) : ℝ)⁻¹ * E.sum (fun α => ‖T α‖ ^ 2) ≤
            σ⁻¹ ^ 2 * ((mon i).sum (fun u => ‖a u‖ ^ 2)) * Mb * Mw) := by
  intro W a b E σ Mb Mw hs hp hm hb hn hw T
  let d := ((Fintype.card F ^ N : ℕ) : ℝ)⁻¹
  have hd : 0 ≤ d := by unfold d; positivity
  let V := fun (x : Fin N → F) (u : Polynomial F) => ∑ s ∈ B, b s * χ (s*u) x
  have hrow : ∀ x ∈ E, d * (∑ y ∈ E, gram (mon i) (V x) (V y)) ≤ σ⁻¹ ^ 2 * Mb * Mw := by
    intro x hx
    let L (y : Fin N → F) := ∑ s ∈ mon j, ∑ t ∈ B, K (act s x - act t y)
    refine row_bound E phat _ L σ d Mb Mw hs hd hm hp ?_ ?_ (hw x hx)
    · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hK _
    · intro y
      exact gram_kernel (mon i) B (mon j) b (fun s u => χ (s*u) x) (fun t u => χ (t*u) y)
        (fun s t => K (act s x - act t y)) Mb hB (fun _ _ => hK _)
        (fun s t => horth s t x y) hb hm
  have ht : T = fun x => ∑ u ∈ mon i, a u * V x u := by
    funext x
    simp only [T, V, mul_sum, mul_assoc]
  rw [ht]
  refine (schur_bound (mon i) E a V d _ hd ?_ hrow).trans_eq ?_
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) hm) hn
  · ring

end
end Schur

namespace Vaughan
open SnF FqtBezoutUnitsAndProgressionAvgAux Polynomial Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def cv (u v : F[X] → ℤ) (f : F[X]) : ℤ := ∑ d ∈ divs f, u d * v (f / d)
def unitFn (f : F[X]) : ℤ := if f = 1 then 1 else 0
def cpow (u : F[X] → ℤ) (m : ℕ) : F[X] → ℤ :=
  Nat.rec unitFn (fun _ acc => cv acc u) m

variable {f d e : F[X]}

lemma mquot (hf : f.Monic) (hd : d ∈ divs f) :
    (f / d).Monic ∧ d * (f / d) = f := by
  obtain ⟨hm, h⟩ := (mem_divs hf).mp hd
  have eq := EuclideanDomain.mul_div_cancel' hm.ne_zero h
  refine ⟨?_,eq⟩
  have h' := congrArg leadingCoeff eq
  rw [leadingCoeff_mul, hm.leadingCoeff, one_mul, hf.leadingCoeff] at h'
  exact h'

lemma div_div (hf : f.Monic) (hd : d ∈ divs f) :
    f / (f / d) = d := by
  have ⟨h, eq⟩ := mquot hf hd
  conv => lhs; arg 1; rw [← eq, mul_comm]
  exact mul_div_cancel_left₀ _ h.ne_zero

lemma cv_comm (u v : F[X] → ℤ) (hf : f.Monic) : cv u v f = cv v u f := by
  have rev (d : F[X]) (hd : d ∈ divs f) : f / d ∈ divs f := by
    have ⟨h, eq⟩ := mquot hf hd
    exact (mem_divs hf).mpr ⟨h, d, eq.symm.trans (mul_comm _ _)⟩
  refine sum_bij' (fun x _ => f / x) (fun x _ => f / x) rev rev
    (fun _ h => div_div hf h) (fun _ h => div_div hf h) ?_
  intro x h
  rw [div_div hf h, mul_comm]

lemma div_trans (hf : f.Monic) (hd : d ∈ divs f) (he : e ∈ divs d) :
    e ∈ divs f ∧ d / e ∈ divs (f / e) ∧ (f / e) / (d / e) = f / d := by
  obtain ⟨hm, hdv⟩ := (mem_divs hf).mp hd
  obtain ⟨hem, hev⟩ := (mem_divs hm).mp he
  have he' := (mem_divs hf).mpr ⟨hem, hev.trans hdv⟩
  have ⟨hm', h'⟩ := mquot hm he
  have ⟨heq, eq⟩ := mquot hf he'
  have prod : f / e = d / e * (f / d) := by
    apply mul_left_cancel₀ hem.ne_zero
    rw [eq, ← mul_assoc, h', (mquot hf hd).2]
  refine ⟨he', (mem_divs heq).mpr ⟨hm', _, prod⟩, ?_⟩
  rw [prod, mul_div_cancel_left₀ _ hm'.ne_zero]

lemma cv_assoc (u v w : F[X] → ℤ) (hf : f.Monic) :
    cv (cv u v) w f = cv u (cv v w) f := by
  unfold cv
  simp only [sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1 / p.2⟩) (fun p _ => ⟨p.1 * p.2,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,e⟩ hp
    obtain ⟨hd, he⟩ := mem_sigma.mp hp
    have h := div_trans hf hd he
    exact mem_sigma.mpr ⟨h.1, h.2.1⟩
  · rintro ⟨e,a⟩ hp
    obtain ⟨he, ha⟩ := mem_sigma.mp hp
    have hem := ((mem_divs hf).mp he).1
    have ⟨hm, eq⟩ := mquot hf he
    have ⟨ham, hav⟩ := (mem_divs hm).mp ha
    have hmd := hem.mul ham
    exact mem_sigma.mpr ⟨(mem_divs hf).mpr ⟨hmd, eq ▸ mul_dvd_mul_left e hav⟩,
      (mem_divs hmd).mpr ⟨hem, dvd_mul_right _ _⟩⟩
  · rintro ⟨d,e⟩ hp
    obtain ⟨hd, he⟩ := mem_sigma.mp hp
    have eq := (mquot ((mem_divs hf).mp hd).1 he).2
    dsimp only at eq ⊢
    rw [eq]
  · rintro ⟨e,a⟩ hp
    obtain ⟨he, _⟩ := mem_sigma.mp hp
    have hm := ((mem_divs hf).mp he).1
    dsimp only at hm ⊢
    rw [mul_div_cancel_left₀ _ hm.ne_zero]
  · rintro ⟨d,e⟩ hp
    obtain ⟨hd, he⟩ := mem_sigma.mp hp
    have h := (div_trans hf hd he).2.2
    dsimp only at h ⊢
    rw [h, mul_assoc]

def op (u : F[X] → ℤ) : Module.End ℤ (F[X] → ℤ) where
  toFun v f := if f.Monic then cv u v f else u 1 * v f
  map_add' v w := by
    funext f
    by_cases hf : f.Monic <;> simp [cv,hf,mul_add,sum_add_distrib]
  map_smul' n v := by
    funext f
    by_cases hf : f.Monic <;> simp [cv,hf,mul_sum,mul_left_comm]

lemma eval (u v : F[X] → ℤ) (hf : f.Monic) : op u v f = cv u v f := by
  simp [op,hf]

lemma cv_one (u v : F[X] → ℤ) : cv u v 1 = u 1 * v 1 := by
  have hone : divs (1 : F[X]) = {1} := by
    ext d
    rw [mem_divs monic_one, mem_singleton]
    exact ⟨fun ⟨hm,hd⟩ => hm.natDegree_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hd one_ne_zero).trans_eq natDegree_one)), by
      rintro rfl; exact ⟨monic_one,dvd_refl _⟩⟩
  rw [cv, hone, sum_singleton, EuclideanDomain.div_one]

lemma op_mul (u v : F[X] → ℤ) : op (cv u v) = op u * op v := by
  apply LinearMap.ext
  intro w
  funext f
  rw [mul_apply_eq_comp]
  by_cases hf : f.Monic
  · rw [eval _ _ hf, eval _ _ hf, cv_assoc _ _ _ hf]
    exact sum_congr rfl (fun d hd => congrArg (u d * ·) (eval v w (mquot hf hd).1).symm)
  · simp [op,hf,cv_one,mul_assoc]

lemma op_comm (u v : F[X] → ℤ) : Commute (op u) (op v) := by
  change op u * op v = op v * op u
  rw [← op_mul, ← op_mul]
  apply LinearMap.ext
  intro w
  funext f
  by_cases hf : f.Monic
  · rw [eval _ _ hf, eval _ _ hf]
    exact sum_congr rfl (fun d hd => congrArg (· * w (f / d))
      (cv_comm u v ((mem_divs hf).mp hd).1))
  · simp [op,hf,cv_one,mul_comm]

lemma cv_unit (u : F[X] → ℤ) (hf : f.Monic) : cv unitFn u f = u f := by
  have h : (1 : F[X]) ∈ divs f := (mem_divs hf).mpr ⟨monic_one,one_dvd _⟩
  simp [cv,unitFn,ite_mul,h,EuclideanDomain.div_one]

lemma op_pow (u : F[X] → ℤ) (m : ℕ) : op (cpow u m) = op u ^ m := by
  induction m with
  | zero =>
    change op (unitFn (F := F)) = op u ^ 0
    rw [pow_zero]
    apply LinearMap.ext
    intro w
    funext f
    rw [one_apply_eq_self]
    by_cases hf : f.Monic
    · exact (eval _ _ hf).trans (cv_unit _ hf)
    · simp [op,hf,unitFn]
  | succ m ih =>
    change op (cv (cpow u m) u) = _
    rw [op_mul, ih, pow_succ]

def lam (f : F[X]) : ℤ :=
  if h : ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f = P ^ k
  then ((Classical.choose h).natDegree : ℤ)
  else 0
def mu (f : F[X]) : ℤ :=
  if f.Monic ∧ Squarefree f then (-1 : ℤ) ^ (Smooth.supp f).card else 0
def trunc (L : ℕ) (g : F[X]) : ℤ := if g.natDegree ≤ L then mu g else 0
def zeta (g : F[X]) : ℤ := if g.Monic then 1 else 0
def deg (g : F[X]) : ℤ := if g.Monic then g.natDegree else 0

lemma lam_cast (f : F[X]) : (lam f : ℝ) = Λ f := by
  unfold lam
  split
  next h =>
    obtain ⟨hm, hi, k, hk, he⟩ := Classical.choose_spec h
    have eq : Λ f = ((Classical.choose h).natDegree : ℝ) :=
      (congrArg (Λ (F := F)) he).trans (lambda_pow hm hi hk)
    exact (Int.cast_natCast _).trans eq.symm
  next h => rw [Int.cast_zero, lambda_eq_zero_of_not_prime_pow h]

lemma sum_lam (hf : f.Monic) : ∑ d ∈ divs f, lam d = (f.natDegree : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, Int.cast_natCast]
  simp only [lam_cast]
  have h := sum_lambda_monic_divisors hf
  have hd : ∀ k₁ ∈ Finset.Icc 1 f.natDegree, ∀ k₂ ∈ Finset.Icc 1 f.natDegree,
      k₁ ≠ k₂ → Disjoint (sel (mon (F := F) k₁) (fun d => d ∣ f))
        (sel (mon (F := F) k₂) (fun d => d ∣ f)) := by
    intro i _ j _ hne
    rw [disjoint_left]
    intro d hi hj
    rw [mem_sel,mem_mon_iff] at hi hj
    exact hne (hi.1.2.symm.trans hj.1.2)
  rw [← sum_biUnion hd] at h
  refine Eq.trans (Eq.symm (sum_subset ?_ ?_)) h
  · intro d hd'
    rw [mem_biUnion] at hd'
    obtain ⟨k, _, hk⟩ := hd'
    rw [mem_sel,mem_mon_iff] at hk
    exact (mem_divs hf).mpr ⟨hk.1.1, hk.2⟩
  · intro d hd' hnot
    obtain ⟨hm, hv⟩ := (mem_divs hf).mp hd'
    apply lambda_eq_zero_of_not_prime_pow
    rintro ⟨P,hP, hi, a, ha, he⟩
    apply hnot
    rw [mem_biUnion]
    refine ⟨d.natDegree, mem_Icc.mpr ⟨?_, natDegree_le_of_dvd hv hf.ne_zero⟩,
      mem_sel.mpr ⟨mem_mon_iff.mpr ⟨hm,rfl⟩, hv⟩⟩
    exact (irreducible_natDegree_pos hi).trans
      (natDegree_le_of_dvd (he.symm ▸ dvd_pow_self P (by omega : a ≠ 0)) hm.ne_zero)

lemma zeta_lam : op zeta (lam (F := F)) = deg := by
  funext f
  by_cases hf : f.Monic
  · rw [eval _ _ hf, cv_comm _ _ hf, deg, ite_eq_left hf, ← sum_lam hf]
    apply sum_congr rfl
    intro d hd
    rw [zeta, ite_eq_left (mquot hf hd).1, mul_one]
  · have hz : lam f = 0 := by
      unfold lam
      split
      next h =>
        obtain ⟨P,hP, _, a, _, he⟩ := h
        exact (hf (he.symm ▸ hP.pow a)).elim
      · rfl
    simp [op,hf,deg,hz]

lemma sum_mu (hf : f.Monic) : ∑ d ∈ divs f, mu d = unitFn f := by
  calc
    _ = ∑ d ∈ (divs f).filter Squarefree, (-1 : ℤ) ^ (Smooth.supp d).card := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      simp [mu, ((mem_divs hf).mp hd).1]
    _ = ∏ _p ∈ Smooth.supp f, (1 + (-1 : ℤ)) := by
      rw [Smooth.support_sum hf (fun d => (-1 : ℤ) ^ (Smooth.supp d).card),
          prod_one_add (f := fun _ => (-1 : ℤ))]
      apply sum_congr rfl
      intro s hs
      rw [Smooth.supp_prod hf (mem_powerset.mp hs), prod_const]
    _ = unitFn f := by
      by_cases h : f = 1
      · subst f
        have hem : Smooth.supp (1 : F[X]) = ∅ := by
          refine eq_empty_of_forall_notMem (fun p hp => ?_)
          obtain ⟨_,hd,hi⟩ := (Smooth.mem_supp monic_one).mp hp
          exact hi.not_isUnit (isUnit_of_dvd_one hd)
        simp [hem, unitFn]
      · have hp : 1 ≤ f.natDegree := Nat.pos_of_ne_zero (mt hf.natDegree_eq_zero.mp h)
        obtain ⟨P,hm,hi,hd⟩ := exists_monic_irreducible_dvd hf hp
        rw [unitFn,ite_eq_right h]
        exact prod_eq_zero ((Smooth.mem_supp hf).mpr ⟨hm,hd,hi⟩) (by simp)

lemma trunc_zeta (hf : f.Monic) {L : ℕ} (hL : f.natDegree ≤ L) :
    cv (trunc L) zeta f = unitFn f := by
  rw [← sum_mu hf]
  apply sum_congr rfl
  intro d hd
  have h := (natDegree_le_of_dvd ((mem_divs hf).mp hd).2 hf.ne_zero).trans hL
  rw [trunc, ite_eq_left h, zeta, ite_eq_left (mquot hf hd).1, mul_one]

lemma vanish (K L : ℕ) (u : F[X] → ℤ) (hf : f.Monic)
    (h : f.natDegree < K * (L + 1)) :
    ((1 - op (F := F) (trunc L) * op (F := F) zeta) ^ K) u f = 0 := by
  induction K generalizing f with
  | zero => simp at h
  | succ K ih =>
    rw [pow_succ',mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      Pi.sub_apply, ← op_mul, eval _ _ hf]
    rw [← op_mul] at ih
    generalize ((1 - op (F := F) (cv (trunc L) zeta)) ^ K) u = v at ih ⊢
    apply sub_eq_zero.mpr
    conv => lhs; rw [← cv_unit v hf]
    apply sum_congr rfl
    intro d hd
    have hm := ((mem_divs hf).mp hd).1
    by_cases hL : d.natDegree ≤ L
    · rw [trunc_zeta hm hL]
    · obtain ⟨hm',he⟩ := mquot hf hd
      have hdeg := (natDegree_mul hm.ne_zero hm'.ne_zero).symm.trans (congrArg natDegree he)
      rw [Nat.succ_mul] at h
      have hz := ih hm' (by omega)
      rw [hz,mul_zero,mul_zero]

omit [Fintype F] [DecidableEq F] in
lemma neg_action (A : Module.End ℤ (F[X] → ℤ)) (m : ℕ) (u : F[X] → ℤ) :
    ((-A) ^ m) u f = (-1 : ℤ) ^ m * (A ^ m) u f := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp,ih]
    simp

omit [Fintype F] [DecidableEq F] in
lemma expansion (A : Module.End ℤ (F[X] → ℤ)) (K : ℕ) (u : F[X] → ℤ)
    (h : ((1 - A)^K) u f = 0) :
    u f = ∑ m ∈ Icc 1 K,
      (-1 : ℤ) ^ (m-1) * (K.choose m : ℤ) * (A ^ m) u f := by
  rw [sub_eq_add_neg,add_comm,(Commute.one_right (-A)).add_pow,
    LinearMap.sum_apply, Finset.sum_apply] at h
  have he : (range (K + 1)).erase 0 = Icc 1 K := by
    ext n
    rw [mem_erase,mem_range,mem_Icc]
    omega
  rw [← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos K)), he] at h
  simp only [pow_zero,one_pow,mul_one, Nat.choose_zero_right,
    Nat.cast_one,one_apply_eq_self] at h
  rw [eq_neg_of_add_eq_zero_left h, ← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro m hm
  rw [mul_apply_eq_comp,natCast_apply_eq_smul,map_nsmul,Pi.smul_apply,
      nsmul_eq_mul,neg_action]
  have he' : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m-1) * -1 := by
    rw [← pow_succ, Nat.sub_add_cancel (mem_Icc.mp hm).1]
  rw [he']
  ring

lemma term (m L : ℕ) (hm : 1 ≤ m) (hf : f.Monic) :
    ((op (F := F) (trunc L) * op (F := F) zeta)^m) lam f =
    cv (cv (cpow (trunc L) m) (cpow zeta (m - 1))) deg f := by
  rw [(op_comm _ _).mul_pow, ← eval _ _ hf, op_mul, op_pow, op_pow]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_sub_one, pow_succ (op (F := F) zeta), ← mul_assoc, mul_apply_eq_comp, zeta_lam]

theorem main (F : Type) [Field F] [Fintype F] [DecidableEq F] :
(let Lambda : Polynomial F → ℤ := fun f =>
     if h : ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f = P ^ k
     then ((Classical.choose h).natDegree : ℤ)
     else 0
   let Mu : Polynomial F → ℤ := fun f =>
     if f.Monic ∧ Squarefree f then
       (-1 : ℤ) ^ (((divs f).filter Irreducible).card)
     else 0
   let dconv : (Polynomial F → ℤ) → (Polynomial F → ℤ) → Polynomial F → ℤ := fun u v f =>
     (divs f).sum (fun d => u d * v (f / d))
   let delta1 : Polynomial F → ℤ := fun f => if f = 1 then 1 else 0
   let dpow : (Polynomial F → ℤ) → ℕ → Polynomial F → ℤ := fun u m =>
     Nat.rec delta1 (fun _ acc => dconv acc u) m
   ∀ (K L : ℕ) (f : Polynomial F), 1 ≤ K → f.Monic → f.natDegree < K * (L + 1) →
     let ML : Polynomial F → ℤ := fun g => if g.natDegree ≤ L then Mu g else 0
     let oneFn : Polynomial F → ℤ := fun g => if g.Monic then 1 else 0
     let D0 : Polynomial F → ℤ := fun g => if g.Monic then (g.natDegree : ℤ) else 0
     Lambda f =
       (Finset.Icc 1 K).sum (fun m =>
         (-1 : ℤ) ^ (m - 1) * (Nat.choose K m : ℤ) *
           dconv (dconv (dpow ML m) (dpow oneFn (m - 1))) D0 f)) := by
  intro _ _ _ _ _ K L f _ hf hd
  refine (expansion _ K lam (vanish K L lam hf hd)).trans ?_
  apply sum_congr rfl
  intro m hm
  exact congrArg ((-1 : ℤ) ^ (m-1) * (K.choose m : ℤ) * ·)
    (term m L (mem_Icc.mp hm).1 hf)
end
end Vaughan

namespace Smooth
open Polynomial Finset SnF FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Fac (K : Type) [Field K] := {P : Polynomial K // P.Monic ∧ Irreducible P}

lemma leastFac [LinearOrder (Fac F)] {w : F[X]} (hw : w.Monic) (hh : (supp w).Nonempty) :
    ∃ P : Fac F, P.val ∣ w ∧ ∀ Q : Fac F, Q.val ∣ w → P ≤ Q := by
  let fn : ↥(supp w) → Fac F := fun d =>
    ⟨d.1, ((mem_supp hw).mp d.2).1, ((mem_supp hw).mp d.2).2.2⟩
  obtain ⟨p,_,hp⟩ := (supp w).attach.exists_min_image fn (attach_nonempty_iff.mpr hh)
  refine ⟨fn p, ((mem_supp hw).mp p.2).2.1, fun Q hq => ?_⟩
  exact hp ⟨Q.val,(mem_supp hw).mpr ⟨Q.2.1,hq,Q.2.2⟩⟩ (mem_attach _ _)

omit [Fintype F] [DecidableEq F] in
lemma least_quot [LinearOrder (Fac F)] {w : F[X]} {P : Fac F} (hp : P.val ∣ w)
    (hmin : ∀ Q : Fac F, Q.val ∣ w → P ≤ Q)
    (Q : Fac F) (hq : Q.val ∣ w) :
    (∀ U : Fac F, U.val ∣ w / Q.val → Q ≤ U) ↔ Q = P := by
  have hmul := EuclideanDomain.mul_div_cancel' Q.2.1.ne_zero hq
  constructor
  · intro h
    have hd : P.val ∣ Q.val * (w / Q.val) := hmul.symm ▸ hp
    rcases P.2.2.prime.dvd_or_dvd hd with h1|h1
    · exact Subtype.ext (eq_of_monic_of_associated P.2.1 Q.2.1
        (P.2.2.associated_of_dvd Q.2.2 h1)).symm
    · exact le_antisymm (h P h1) (hmin Q hq)
  · rintro rfl U hu
    apply hmin
    exact dvd_trans hu (show w / Q.val ∣ w from ⟨Q.val,hmul.symm.trans (mul_comm _ _)⟩)

set_option maxHeartbeats 800000 in
lemma buch (F : Type) [Field F] [Fintype F] [DecidableEq F] :
  (∀ (ord : LinearOrder {P : Polynomial F // P.Monic ∧ Irreducible P}),
    (∀ P Q : {P : Polynomial F // P.Monic ∧ Irreducible P},
      P.1.natDegree < Q.1.natDegree → ord.lt P Q) →
    let Phi : ℕ → Polynomial F → ℤ := fun m u =>
      if ∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ u → m ≤ P.natDegree then 1 else 0
    let PhiGe : {P : Polynomial F // P.Monic ∧ Irreducible P} → Polynomial F → ℤ := fun P u =>
      if ∀ Q : {Q : Polynomial F // Q.Monic ∧ Irreducible Q}, Q.1 ∣ u → ord.le P Q then 1 else 0
    ∀ (z Z : ℕ) (w : Polynomial F), 1 ≤ z → z ≤ Z → w.Monic →
      Phi Z w =
        Phi z w -
          ((divs w).filter (fun P => Irreducible P ∧ z ≤ P.natDegree ∧ P.natDegree < Z)).sum
            (fun P => if h : P.Monic ∧ Irreducible P then PhiGe ⟨P, h⟩ (w / P) else 0)) := by
  intro ord hord Phi PhiGe z Z w _ hz hw
  let inst : LinearOrder (Fac F) := ord
  let B := (divs w).filter (fun Q => Irreducible Q ∧ z ≤ Q.natDegree ∧ Q.natDegree < Z)
  have hb (Q : F[X]) : Q ∈ B ↔ (Q.Monic ∧ Q ∣ w) ∧ Irreducible Q ∧ z ≤ Q.natDegree ∧ Q.natDegree < Z :=
    by rw [show B = _ from rfl,mem_filter,mem_divs hw]
  by_cases ht : ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ w → Z ≤ Q.natDegree
  · have ht' : ∀ Q : F[X], Q.Monic → Irreducible Q → Q ∣ w → z ≤ Q.natDegree :=
      fun Q m i d => hz.trans (ht Q m i d)
    have he : B = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro Q h
      obtain ⟨⟨m,d⟩,i,_,lt⟩ := (hb Q).mp h
      exact lt.not_ge (ht Q m i d)
    unfold B at he
    simp only [Phi,ite_eq_left ht,ite_eq_left ht',he,sum_empty,sub_zero]
  have hfail := ht
  push Not at ht
  obtain ⟨Q,m,i,d,lt⟩ := ht
  obtain ⟨P,hp,hmin⟩ := leastFac hw ⟨Q,(mem_supp hw).mpr ⟨m,d,i⟩⟩
  have hdeg : P.val.natDegree < Z :=
    lt_of_le_of_lt (le_of_not_gt fun h => (hmin ⟨Q,m,i⟩ d).not_gt (hord ⟨Q,m,i⟩ P h)) lt
  have hzero : ∀ U ∈ B, U ≠ P.val →
      (if h : U.Monic ∧ Irreducible U then PhiGe ⟨U,h⟩ (w / U) else 0) = 0 := by
    intro U hu hne
    obtain ⟨⟨um,ud⟩,ui,_⟩ := (hb U).mp hu
    rw [dite_eq_left (show U.Monic ∧ Irreducible U from ⟨um,ui⟩)]
    unfold PhiGe
    exact ite_eq_right (fun h => hne (congrArg Subtype.val ((least_quot hp hmin ⟨U,um,ui⟩ ud).mp h)))
  unfold Phi
  rw [ite_eq_right hfail]
  by_cases hlow : z ≤ P.val.natDegree
  · have ht' : ∀ U : F[X], U.Monic → Irreducible U → U ∣ w → z ≤ U.natDegree :=
      fun U um ui ud => hlow.trans (le_of_not_gt fun h =>
        (hmin ⟨U,um,ui⟩ ud).not_gt (hord ⟨U,um,ui⟩ P h))
    have hmem := (hb P.val).mpr ⟨⟨P.2.1,hp⟩,P.2.2,hlow,hdeg⟩
    rw [ite_eq_left ht',sum_eq_single_of_mem P.val hmem hzero, dite_eq_left P.2]
    unfold PhiGe
    rw [ite_eq_left ((least_quot hp hmin P hp).mpr rfl),sub_self]
  · have ht' : ¬ ∀ U : F[X], U.Monic → Irreducible U → U ∣ w → z ≤ U.natDegree :=
      fun h => hlow (h P.val P.2.1 P.2.2 hp)
    rw [ite_eq_right ht',sum_eq_zero,sub_zero]
    exact fun U hu => hzero U hu (fun e => hlow (e ▸ ((hb U).mp hu).2.2.1))

set_option maxHeartbeats 500000 in
lemma point {A I : Finset F[X]} (R lam : ℝ) (hLam : 0 ≤ lam) (b : ℕ)
    (hA : ∀ d ∈ A, d.Monic ∧ Squarefree d ∧ supp d ⊆ I ∧ R ≤ (d.natDegree : ℝ)) :
    (A.card : ℝ) ^ (b+1) ≤ Real.exp (-(lam * R)) *
      ∏ p ∈ I, (1 + (((2 ^ (b+1) - 1 : ℕ) : ℝ) * Real.exp (lam * p.natDegree))) := by
  let E : F[X] → ℝ := fun p => Real.exp (lam * p.natDegree)
  let I' := A.image supp
  have hi : Set.InjOn supp (A : Set F[X]) := by
    intro d hd c hc e
    obtain ⟨m,s,_⟩ := hA d hd
    obtain ⟨m',s',_⟩ := hA c hc
    rw [← prod_supp m s, ← prod_supp m' s', e]
  have hsub : I' ⊆ I.powerset := by
    intro S h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (hA d hd).2.2.1
  have hc : (A.card : ℝ) ≤ 2 ^ I.card := by
    have e := card_le_card hsub
    rw [show I' = A.image supp from rfl, card_image_of_injOn hi, card_powerset] at e
    exact_mod_cast e
  have hwt : (A.card : ℝ) ≤ Real.exp (-(lam * R)) * ∏ p ∈ I, (1 + E p) := by
    rw [prod_one_add,mul_sum]
    have hgp (S : Finset F[X]) : 0 ≤ Real.exp (-(lam * R)) * ∏ p ∈ S, E p :=
      mul_nonneg (Real.exp_pos _).le (prod_nonneg fun p _ => (Real.exp_pos _).le)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hgp S)
    change _ ≤ ∑ S ∈ A.image supp, Real.exp (-(lam * R)) * ∏ p ∈ S, E p
    rw [sum_image hi]
    calc
      _ = ∑ _d ∈ A, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hm,hs,_,hr⟩ := hA d hd
        have hdeg := natDegree_prod (supp d) (fun p => p)
          (fun p hp => ((mem_supp hm).mp hp).1.ne_zero)
        rw [prod_supp hm hs] at hdeg
        unfold E
        rw [← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, ← hdeg, ← Real.exp_add,
          Real.one_le_exp_iff]
        linarith only [mul_le_mul_of_nonneg_left hr hLam]
  rw [pow_succ']
  calc
    _ ≤ (Real.exp (-(lam * R)) * ∏ p ∈ I, (1 + E p)) * ((2 : ℝ) ^ I.card) ^ b :=
      mul_le_mul hwt (pow_le_pow_left₀ (by positivity) hc b) (by positivity)
        ((by positivity : (0 : ℝ) ≤ A.card).trans hwt)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_mul, Nat.mul_comm, pow_mul, prod_mul_pow_card]
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (Real.exp_pos _).le
      · intro p _
        unfold E
        positivity
      · intro p _
        have h1 : 1 ≤ E p := Real.one_le_exp_iff.mpr (by positivity)
        have h2 : 1 ≤ (2 : ℝ)^b := one_le_pow₀ (by norm_num)
        rw [Nat.cast_sub (one_le_pow₀ (by norm_num) : 1 ≤ 2 ^ (b+1)),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
          pow_succ]
        change (1 + E p) * _ ≤ 1 + _ * E p
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

lemma multBound (n : ℕ) {d : F[X]} (hd : d.Monic) :
    (((Fintype.card F)^n : ℕ) : ℝ)⁻¹ *
      ((((mon (F := F) n).filter (fun w => d ∣ w)).card : ℕ) : ℝ) ≤
      (((Fintype.card F)^d.natDegree : ℕ) : ℝ)⁻¹ := by
  by_cases hk : d.natDegree ≤ n
  · have hc := card_mon_multiples hk (mem_mon_iff.mpr ⟨hd,rfl⟩)
    have he : ((mon (F := F) n).filter (fun w => d ∣ w)) =
        sel (mon (F := F) n) (fun w => d ∣ w) := by ext; rw [mem_sel,mem_filter]
    rw [he,hc]
    have ht : (Fintype.card F : ℝ) ≠ 0 := by positivity
    push_cast
    rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, pow_sub₀ _ ht hk,div_eq_mul_inv]
  · have he : ((mon (F := F) n).filter (fun w => d ∣ w)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hm,hdv⟩ := mem_filter.mp hw
      obtain ⟨hm',hn⟩ := mem_mon_iff.mp hm
      exact hk ((natDegree_le_of_dvd hdv hm'.ne_zero).trans hn.le)
    rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity

set_option maxHeartbeats 600000 in
lemma average (n : ℕ) (I : Finset F[X]) (hi : ∀ p ∈ I, p.Monic ∧ Irreducible p)
    (g : F[X] → ℝ) (hg : ∀ p, 0 ≤ g p) :
    (((Fintype.card F)^n : ℕ) : ℝ)⁻¹ *
      (∑ w ∈ mon (F := F) n, ∏ p ∈ I.filter (fun p => p ∣ w), (1 + g p)) ≤
      ∏ p ∈ I, (1 + g p / (((Fintype.card F)^p.natDegree : ℕ) : ℝ)) := by
  have eqw (w : F[X]) :
      (∏ p ∈ I.filter (fun p => p ∣ w), (1 + g p)) =
        ∑ S ∈ I.powerset, if (∏ p ∈ S, p) ∣ w then ∏ p ∈ S, g p else 0 := by
    rw [prod_one_add, ← sum_filter]
    congr 1
    ext S
    rw [mem_powerset, mem_filter, mem_powerset]
    constructor
    · intro h
      refine ⟨fun p hp => (mem_filter.mp (h hp)).1, ?_⟩
      refine (prod_dvd ?_).1
      intro p hp
      obtain ⟨i,d⟩ := mem_filter.mp (h hp)
      exact ⟨(hi p i).1,d,(hi p i).2⟩
    · rintro ⟨hs,hd⟩ p hp
      exact mem_filter.mpr ⟨hs hp,dvd_trans (dvd_prod_of_mem (fun x => x) hp) hd⟩
  simp_rw [eqw]
  rw [sum_comm, mul_sum,prod_one_add]
  refine sum_le_sum fun S hs => ?_
  have hm (p) (hp : p ∈ S) := (hi p ((mem_powerset.mp hs) hp)).1
  have h := multBound n (monic_prod_of_monic S (fun p => p) hm)
  rw [natDegree_prod _ _ (fun p hp => (hm p hp).ne_zero)] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, prod_div_distrib, div_eq_mul_inv,
    mul_comm (∏ p ∈ S, g p)]
  simp only [Nat.cast_pow, prod_pow_eq_pow_sum] at h ⊢
  exact mul_le_mul_of_nonneg_right h (prod_nonneg fun p _ => hg p)

set_option maxHeartbeats 800000 in
lemma main (F : Type) [Field F] [Fintype F] [DecidableEq F] :
  (∀ (ord : LinearOrder {P : Polynomial F // P.Monic ∧ Irreducible P}),
    (∀ P Q : {P : Polynomial F // P.Monic ∧ Irreducible P},
      P.1.natDegree < Q.1.natDegree → ord.lt P Q) →
    let Phi : ℕ → Polynomial F → ℤ := fun m u =>
      if ∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ u → m ≤ P.natDegree then 1 else 0
    let PhiGe : {P : Polynomial F // P.Monic ∧ Irreducible P} → Polynomial F → ℤ := fun P u =>
      if ∀ Q : {Q : Polynomial F // Q.Monic ∧ Irreducible Q}, Q.1 ∣ u → ord.le P Q then 1 else 0
    ∀ (z Z : ℕ) (w : Polynomial F), 1 ≤ z → z ≤ Z → w.Monic →
      Phi Z w =
        Phi z w -
          ((divs w).filter (fun P => Irreducible P ∧ z ≤ P.natDegree ∧ P.natDegree < Z)).sum
            (fun P => if h : P.Monic ∧ Irreducible P then PhiGe ⟨P, h⟩ (w / P) else 0)) ∧
  (∀ (n z b₀ : ℕ) (R lam : ℝ),
    1 ≤ z → 0 ≤ R → 1 ≤ b₀ → 0 ≤ lam →
    let QzR : Polynomial F → ℕ := fun w =>
      ((divs w).filter (fun d =>
        Squarefree d ∧
        (∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ d → P.natDegree < z) ∧
        R ≤ (d.natDegree : ℝ))).card
    let irrsLt : Finset (Polynomial F) := ((Finset.range z).biUnion (mon (F := F))).filter Irreducible
    (((Fintype.card F) ^ n : ℕ) : ℝ)⁻¹ * ((mon (F := F)) n).sum (fun w => ((QzR w : ℝ) ^ b₀)) ≤
      Real.exp (-(lam * R)) *
        irrsLt.prod (fun P =>
          1 + (((2 ^ b₀ - 1 : ℕ) : ℝ) * Real.exp (lam * (P.natDegree : ℝ)) /
            (((Fintype.card F) ^ P.natDegree : ℕ) : ℝ)))) := by
  refine ⟨buch F, ?_⟩
  intro n z b R lam _ _ hb hLam
  cases b with
  | zero => omega
  | succ b =>
    intro Q I
    let g := fun p : F[X] => (((2 ^ (b+1) - 1 : ℕ) : ℝ) * Real.exp (lam * p.natDegree))
    have hi : ∀ p ∈ I, p.Monic ∧ Irreducible p := by
      intro p hp
      obtain ⟨h,hirr⟩ := mem_filter.mp hp
      obtain ⟨k,_,hm⟩ := mem_biUnion.mp h
      exact ⟨(mem_mon_iff.mp hm).1,hirr⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (average n I hi g
      (fun p => by unfold g; positivity)) (Real.exp_pos (-(lam * R))).le)
    rw [mul_left_comm, mul_sum (a := Real.exp _)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun w hw => ?_) (by positivity)
    have hw' := (mem_mon_iff.mp hw).1
    unfold Q
    apply point R lam hLam b
    intro d hd
    obtain ⟨hd',hs,hl,hr⟩ := mem_filter.mp hd
    obtain ⟨hm,hdiv⟩ := (mem_divs hw').mp hd'
    refine ⟨hm,hs,?_,hr⟩
    intro p hp
    obtain ⟨pm,pd,pi⟩ := (mem_supp hm).mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,pi⟩,pd.trans hdiv⟩
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (hl p pm pi pd),mem_mon_iff.mpr ⟨pm,rfl⟩⟩

end
end Smooth

open scoped Classical
set_option maxHeartbeats 4000000 in
theorem SnF.regular : (
∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  let q : ℕ := Fintype.card F
  let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun k => Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
  let monics : ℕ → Finset (Polynomial F) := fun d =>
    (Finset.univ : Finset (Fin d → F)).image (fun c => Polynomial.X ^ d + ofVec d c)
  let polysLt : ℕ → Finset (Polynomial F) := fun d =>
    (Finset.univ : Finset (Fin d → F)).image (ofVec d)
  let monicsLe : ℕ → Finset (Polynomial F) := fun D =>
    (Finset.range (D + 1)).biUnion monics
  let monicDivs : Polynomial F → Finset (Polynomial F) := fun f =>
    (monicsLe f.natDegree).filter (fun d => d ∣ f)
  (∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (N i j : ℕ), i + j < N →
      let χ : Polynomial F → (Fin N → F) → ℂ := fun f α =>
        ψ ((Finset.univ : Finset (Fin N)).sum (fun k => f.coeff (k : ℕ) * α k))
      let polyAct : Polynomial F → (Fin N → F) → (Fin N → F) := fun s α k =>
        (Finset.univ : Finset (Fin N)).sum (fun m =>
          if (k : ℕ) ≤ (m : ℕ) then s.coeff ((m : ℕ) - (k : ℕ)) * α m else 0)
      let K_i : (Fin N → F) → ℝ := fun β =>
        if ∀ k : Fin N, (k : ℕ) < i → β k = 0 then ((q ^ i : ℕ) : ℝ) else 0
      (∀ β : Fin N → F, (polysLt i).sum (fun v => χ v β) = (K_i β : ℂ)) ∧
      (∀ (p : (Fin N → F) → ℝ) (B : Finset (Polynomial F)),
        (∀ x, 0 ≤ p x) →
        (Finset.univ : Finset (Fin N → F)).sum p = 1 →
        B ⊆ monics j →
        let b : ℝ := (Finset.univ : Finset (Fin N → F)).sum (fun x => (p x) ^ 2)
        let phat : (Fin N → F) → ℂ := fun α =>
          (Finset.univ : Finset (Fin N → F)).sum (fun x =>
            (p x : ℂ) * ψ ((Finset.univ : Finset (Fin N)).sum (fun k => x k * α k)))
        let rho_p : Polynomial F → ℝ := fun f =>
          (Finset.univ : Finset (Fin N → F)).sum (fun x =>
            p x * p (fun k => x k + f.coeff (k : ℕ)))
        let W : (Fin N → F) → ℝ := fun α =>
          ((q ^ N : ℕ) : ℝ)⁻¹ *
            (Finset.univ : Finset (Fin N → F)).sum (fun γ =>
              ‖phat γ‖ ^ 2 *
                (monics j).sum (fun s => B.sum (fun s' => K_i (polyAct s α - polyAct s' γ))))
        (∀ (a b_s : Polynomial F → ℂ) (E : Finset (Fin N → F)) (σ Mb Mw : ℝ),
          0 < σ →
          (∀ α ∈ E, σ ≤ ‖phat α‖) →
          0 ≤ Mb →
          (∀ s ∈ B, ‖b_s s‖ ^ 2 ≤ Mb) →
          0 ≤ Mw →
          (∀ α ∈ E, W α ≤ Mw) →
          let T : (Fin N → F) → ℂ := fun α =>
            (monics i).sum (fun u => B.sum (fun s => a u * b_s s * χ (s * u) α))
          ((q ^ N : ℕ) : ℝ)⁻¹ * E.sum (fun α => ‖T α‖ ^ 2) ≤
            σ⁻¹ ^ 2 * ((monics i).sum (fun u => ‖a u‖ ^ 2)) * Mb * Mw) ∧
        (∀ α : Fin N → F,
          W α / ((q ^ j : ℕ) : ℝ) ≤
            (B.card : ℝ) * b +
              ((polysLt i).erase 0).sum (fun v =>
                (if ∀ k : Fin N, (k : ℕ) < j → polyAct v α k = 0 then (1 : ℝ) else 0) *
                  B.sum (fun s' => rho_p (s' * v)))) ∧
        (∀ (G : Finset (Fin N → F)) (lam Dstar : ℝ) (ν : (Fin N → F) → ℝ),
          0 < lam →
          (∀ α ∈ G, lam * ((q ^ j : ℕ) : ℝ) ≤ W α) →
          (B.card : ℝ) * b ≤ lam / 2 →
          1 ≤ Dstar →
          (∀ f ∈ (polysLt N).erase 0, ((B.filter (fun s' => s' ∣ f)).card : ℝ) ≤ Dstar) →
          (∀ α ∈ G, 0 ≤ ν α) →
          0 < G.sum ν →
          ∃ v ∈ (polysLt i).erase 0,
            (lam / (2 * Dstar)) * G.sum ν ≤
              G.sum (fun α =>
                if ∀ k : Fin N, (k : ℕ) < j → polyAct v α k = 0 then ν α else 0)))) ∧
  (let Lambda : Polynomial F → ℤ := fun f =>
     if h : ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f = P ^ k
     then ((Classical.choose h).natDegree : ℤ)
     else 0
   let Mu : Polynomial F → ℤ := fun f =>
     if f.Monic ∧ Squarefree f then
       (-1 : ℤ) ^ (((monicDivs f).filter Irreducible).card)
     else 0
   let dconv : (Polynomial F → ℤ) → (Polynomial F → ℤ) → Polynomial F → ℤ := fun u v f =>
     (monicDivs f).sum (fun d => u d * v (f / d))
   let delta1 : Polynomial F → ℤ := fun f => if f = 1 then 1 else 0
   let dpow : (Polynomial F → ℤ) → ℕ → Polynomial F → ℤ := fun u m =>
     Nat.rec delta1 (fun _ acc => dconv acc u) m
   ∀ (K L : ℕ) (f : Polynomial F), 1 ≤ K → f.Monic → f.natDegree < K * (L + 1) →
     let ML : Polynomial F → ℤ := fun g => if g.natDegree ≤ L then Mu g else 0
     let oneFn : Polynomial F → ℤ := fun g => if g.Monic then 1 else 0
     let D0 : Polynomial F → ℤ := fun g => if g.Monic then (g.natDegree : ℤ) else 0
     Lambda f =
       (Finset.Icc 1 K).sum (fun m =>
         (-1 : ℤ) ^ (m - 1) * (Nat.choose K m : ℤ) *
           dconv (dconv (dpow ML m) (dpow oneFn (m - 1))) D0 f)) ∧
  (∀ (ord : LinearOrder {P : Polynomial F // P.Monic ∧ Irreducible P}),
    (∀ P Q : {P : Polynomial F // P.Monic ∧ Irreducible P},
      P.1.natDegree < Q.1.natDegree → ord.lt P Q) →
    let Phi : ℕ → Polynomial F → ℤ := fun m u =>
      if ∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ u → m ≤ P.natDegree then 1 else 0
    let PhiGe : {P : Polynomial F // P.Monic ∧ Irreducible P} → Polynomial F → ℤ := fun P u =>
      if ∀ Q : {Q : Polynomial F // Q.Monic ∧ Irreducible Q}, Q.1 ∣ u → ord.le P Q then 1 else 0
    ∀ (z Z : ℕ) (w : Polynomial F), 1 ≤ z → z ≤ Z → w.Monic →
      Phi Z w =
        Phi z w -
          ((monicDivs w).filter (fun P => Irreducible P ∧ z ≤ P.natDegree ∧ P.natDegree < Z)).sum
            (fun P => if h : P.Monic ∧ Irreducible P then PhiGe ⟨P, h⟩ (w / P) else 0)) ∧
  (∀ (n z b₀ : ℕ) (R lam : ℝ),
    1 ≤ z → 0 ≤ R → 1 ≤ b₀ → 0 ≤ lam →
    let QzR : Polynomial F → ℕ := fun w =>
      ((monicDivs w).filter (fun d =>
        Squarefree d ∧
        (∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ d → P.natDegree < z) ∧
        R ≤ (d.natDegree : ℝ))).card
    let irrsLt : Finset (Polynomial F) := ((Finset.range z).biUnion monics).filter Irreducible
    ((q ^ n : ℕ) : ℝ)⁻¹ * (monics n).sum (fun w => ((QzR w : ℝ) ^ b₀)) ≤
      Real.exp (-(lam * R)) *
        irrsLt.prod (fun P =>
          1 + (((2 ^ b₀ - 1 : ℕ) : ℝ) * Real.exp (lam * (P.natDegree : ℝ)) /
            ((q ^ P.natDegree : ℕ) : ℝ))))) := by
  intro F fieldF finiteF decF q ofVec monics
  have hm : monics = FqtBezoutUnitsAndProgressionAvgAux.mon (F := F) := by
    funext d
    unfold FqtBezoutUnitsAndProgressionAvgAux.mon FqtBezoutUnitsAndProgressionAvgAux.low
    rw [Finset.image_image]
    rfl
  rw [hm]
  intro polysLt monicsLe monicDivs
  refine ⟨?_, Vaughan.main F, Smooth.main F⟩
  intro ψ hp N i j hij χ polyAct K
  refine ⟨SnF.orth ψ hp i, ?_⟩
  intro p B hn hs hB b phat rho W
  have hw := SnF.row ψ hp i j p B hn
  exact ⟨Schur.main F N i j χ K polyAct phat B hB (SnF.ker_pos i) (SnF.gram ψ hp i),
    hw, High.main i j hij p B hn hs hB W hw⟩

set_option maxHeartbeats 4000000 in
theorem Conjectures.Goldbach.Ms18FqtBilinearSchurVaughanBuchstabAndSmoothTilt : (letI := Classical.propDecidable;
∀ (F : Type) [Field F] [Fintype F],
  let q : ℕ := Fintype.card F
  let ofVec : ∀ d : ℕ, (Fin d → F) → Polynomial F := fun d c =>
    (Finset.univ : Finset (Fin d)).sum (fun k => Polynomial.C (c k) * Polynomial.X ^ (k : ℕ))
  let monics : ℕ → Finset (Polynomial F) := fun d =>
    (Finset.univ : Finset (Fin d → F)).image (fun c => Polynomial.X ^ d + ofVec d c)
  let polysLt : ℕ → Finset (Polynomial F) := fun d =>
    (Finset.univ : Finset (Fin d → F)).image (ofVec d)
  let monicsLe : ℕ → Finset (Polynomial F) := fun D =>
    (Finset.range (D + 1)).biUnion monics
  let monicDivs : Polynomial F → Finset (Polynomial F) := fun f =>
    (monicsLe f.natDegree).filter (fun d => d ∣ f)
  (∀ (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (N i j : ℕ), i + j < N →
      let χ : Polynomial F → (Fin N → F) → ℂ := fun f α =>
        ψ ((Finset.univ : Finset (Fin N)).sum (fun k => f.coeff (k : ℕ) * α k))
      let polyAct : Polynomial F → (Fin N → F) → (Fin N → F) := fun s α k =>
        (Finset.univ : Finset (Fin N)).sum (fun m =>
          if (k : ℕ) ≤ (m : ℕ) then s.coeff ((m : ℕ) - (k : ℕ)) * α m else 0)
      let K_i : (Fin N → F) → ℝ := fun β =>
        if ∀ k : Fin N, (k : ℕ) < i → β k = 0 then ((q ^ i : ℕ) : ℝ) else 0
      (∀ β : Fin N → F, (polysLt i).sum (fun v => χ v β) = (K_i β : ℂ)) ∧
      (∀ (p : (Fin N → F) → ℝ) (B : Finset (Polynomial F)),
        (∀ x, 0 ≤ p x) →
        (Finset.univ : Finset (Fin N → F)).sum p = 1 →
        B ⊆ monics j →
        let b : ℝ := (Finset.univ : Finset (Fin N → F)).sum (fun x => (p x) ^ 2)
        let phat : (Fin N → F) → ℂ := fun α =>
          (Finset.univ : Finset (Fin N → F)).sum (fun x =>
            (p x : ℂ) * ψ ((Finset.univ : Finset (Fin N)).sum (fun k => x k * α k)))
        let rho_p : Polynomial F → ℝ := fun f =>
          (Finset.univ : Finset (Fin N → F)).sum (fun x =>
            p x * p (fun k => x k + f.coeff (k : ℕ)))
        let W : (Fin N → F) → ℝ := fun α =>
          ((q ^ N : ℕ) : ℝ)⁻¹ *
            (Finset.univ : Finset (Fin N → F)).sum (fun γ =>
              ‖phat γ‖ ^ 2 *
                (monics j).sum (fun s => B.sum (fun s' => K_i (polyAct s α - polyAct s' γ))))
        (∀ (a b_s : Polynomial F → ℂ) (E : Finset (Fin N → F)) (σ Mb Mw : ℝ),
          0 < σ →
          (∀ α ∈ E, σ ≤ ‖phat α‖) →
          0 ≤ Mb →
          (∀ s ∈ B, ‖b_s s‖ ^ 2 ≤ Mb) →
          0 ≤ Mw →
          (∀ α ∈ E, W α ≤ Mw) →
          let T : (Fin N → F) → ℂ := fun α =>
            (monics i).sum (fun u => B.sum (fun s => a u * b_s s * χ (s * u) α))
          ((q ^ N : ℕ) : ℝ)⁻¹ * E.sum (fun α => ‖T α‖ ^ 2) ≤
            σ⁻¹ ^ 2 * ((monics i).sum (fun u => ‖a u‖ ^ 2)) * Mb * Mw) ∧
        (∀ α : Fin N → F,
          W α / ((q ^ j : ℕ) : ℝ) ≤
            (B.card : ℝ) * b +
              ((polysLt i).erase 0).sum (fun v =>
                (if ∀ k : Fin N, (k : ℕ) < j → polyAct v α k = 0 then (1 : ℝ) else 0) *
                  B.sum (fun s' => rho_p (s' * v)))) ∧
        (∀ (G : Finset (Fin N → F)) (lam Dstar : ℝ) (ν : (Fin N → F) → ℝ),
          0 < lam →
          (∀ α ∈ G, lam * ((q ^ j : ℕ) : ℝ) ≤ W α) →
          (B.card : ℝ) * b ≤ lam / 2 →
          1 ≤ Dstar →
          (∀ f ∈ (polysLt N).erase 0, ((B.filter (fun s' => s' ∣ f)).card : ℝ) ≤ Dstar) →
          (∀ α ∈ G, 0 ≤ ν α) →
          0 < G.sum ν →
          ∃ v ∈ (polysLt i).erase 0,
            (lam / (2 * Dstar)) * G.sum ν ≤
              G.sum (fun α =>
                if ∀ k : Fin N, (k : ℕ) < j → polyAct v α k = 0 then ν α else 0)))) ∧
  (let Lambda : Polynomial F → ℤ := fun f =>
     if h : ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f = P ^ k
     then ((Classical.choose h).natDegree : ℤ)
     else 0
   let Mu : Polynomial F → ℤ := fun f =>
     if f.Monic ∧ Squarefree f then
       (-1 : ℤ) ^ (((monicDivs f).filter Irreducible).card)
     else 0
   let dconv : (Polynomial F → ℤ) → (Polynomial F → ℤ) → Polynomial F → ℤ := fun u v f =>
     (monicDivs f).sum (fun d => u d * v (f / d))
   let delta1 : Polynomial F → ℤ := fun f => if f = 1 then 1 else 0
   let dpow : (Polynomial F → ℤ) → ℕ → Polynomial F → ℤ := fun u m =>
     Nat.rec delta1 (fun _ acc => dconv acc u) m
   ∀ (K L : ℕ) (f : Polynomial F), 1 ≤ K → f.Monic → f.natDegree < K * (L + 1) →
     let ML : Polynomial F → ℤ := fun g => if g.natDegree ≤ L then Mu g else 0
     let oneFn : Polynomial F → ℤ := fun g => if g.Monic then 1 else 0
     let D0 : Polynomial F → ℤ := fun g => if g.Monic then (g.natDegree : ℤ) else 0
     Lambda f =
       (Finset.Icc 1 K).sum (fun m =>
         (-1 : ℤ) ^ (m - 1) * (Nat.choose K m : ℤ) *
           dconv (dconv (dpow ML m) (dpow oneFn (m - 1))) D0 f)) ∧
  (∀ (ord : LinearOrder {P : Polynomial F // P.Monic ∧ Irreducible P}),
    (∀ P Q : {P : Polynomial F // P.Monic ∧ Irreducible P},
      P.1.natDegree < Q.1.natDegree → ord.lt P Q) →
    let Phi : ℕ → Polynomial F → ℤ := fun m u =>
      if ∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ u → m ≤ P.natDegree then 1 else 0
    let PhiGe : {P : Polynomial F // P.Monic ∧ Irreducible P} → Polynomial F → ℤ := fun P u =>
      if ∀ Q : {Q : Polynomial F // Q.Monic ∧ Irreducible Q}, Q.1 ∣ u → ord.le P Q then 1 else 0
    ∀ (z Z : ℕ) (w : Polynomial F), 1 ≤ z → z ≤ Z → w.Monic →
      Phi Z w =
        Phi z w -
          ((monicDivs w).filter (fun P => Irreducible P ∧ z ≤ P.natDegree ∧ P.natDegree < Z)).sum
            (fun P => if h : P.Monic ∧ Irreducible P then PhiGe ⟨P, h⟩ (w / P) else 0)) ∧
  (∀ (n z b₀ : ℕ) (R lam : ℝ),
    1 ≤ z → 0 ≤ R → 1 ≤ b₀ → 0 ≤ lam →
    let QzR : Polynomial F → ℕ := fun w =>
      ((monicDivs w).filter (fun d =>
        Squarefree d ∧
        (∀ P : Polynomial F, P.Monic → Irreducible P → P ∣ d → P.natDegree < z) ∧
        R ≤ (d.natDegree : ℝ))).card
    let irrsLt : Finset (Polynomial F) := ((Finset.range z).biUnion monics).filter Irreducible
    ((q ^ n : ℕ) : ℝ)⁻¹ * (monics n).sum (fun w => ((QzR w : ℝ) ^ b₀)) ≤
      Real.exp (-(lam * R)) *
        irrsLt.prod (fun P =>
          1 + (((2 ^ b₀ - 1 : ℕ) : ℝ) * Real.exp (lam * (P.natDegree : ℝ)) /
            ((q ^ P.natDegree : ℕ) : ℝ))))) := by
  intro F _ _
  convert! SnF.regular F using 0
  dsimp only
  congr!
