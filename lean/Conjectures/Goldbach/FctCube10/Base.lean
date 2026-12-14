import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Finite.Basic
import Conjectures.Goldbach.FctCube10.Pair

section
-- C10PTwist
open NumberField FctCube10.PureCubic
namespace FctCube10.PCheck
noncomputable def twist (plus : Bool) : 𝓞 K := if plus then 2+A-2*A^2 else A-A^2
theorem twist_norm (plus:Bool) : (Algebra.norm ℤ (twist plus)).natAbs=2 := by
  cases plus
  · have h : Algebra.norm ℤ (twist false)= -2 := by
      simpa [twist,N,sub_eq_add_neg] using norm_z 0 1 (-1)
    rw [h];rfl
  · have h : Algebra.norm ℤ (twist true)=2 := by
      simpa [twist,N,sub_eq_add_neg] using norm_z 2 1 (-2)
    rw [h];rfl
end FctCube10.PCheck
end
section
-- C10PBound
open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real
namespace FctCube10.PCheck
noncomputable section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem bound15 {L : Type} [Field L] [NumberField L] (hf : finrank ℚ L = 15)
    (hd : (NumberField.discr L).natAbs ≤ 7174453500000000000000) :
    (4/π) ^ nrComplexPlaces L * ((Nat.factorial (finrank ℚ L) : ℝ) /
    (finrank ℚ L : ℝ) ^ finrank ℚ L * Real.sqrt |(NumberField.discr L:ℝ)|) < 1372133 := by
  have hc := (card_add_two_mul_card_eq_rank L).trans hf
  have h7 : nrComplexPlaces L ≤ 7 := by omega
  have hs : Real.sqrt |(NumberField.discr L:ℝ)| < 84702145782 := by
    rw [Real.sqrt_lt' (by norm_num)]
    rw [← Int.cast_abs,← Int.natCast_natAbs, Int.cast_natCast]
    have hh : ((NumberField.discr L).natAbs:ℝ) ≤ 7174453500000000000000 := by exact_mod_cast hd
    exact hh.trans_lt (by norm_num)
  have hu : 4/π ≤ (4:ℝ)/3.14159265358 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [Real.pi_gt_d20])
  have hw : (4/π)^nrComplexPlaces L ≤ ((4:ℝ)/3.14159265358)^7 :=
    (pow_le_pow_left₀ (by positivity) hu _).trans (pow_le_pow_right₀ (by norm_num) h7)
  rw [hf]
  refine lt_of_le_of_lt (mul_le_mul hw (mul_le_mul_of_nonneg_left hs.le (by positivity))
    (by positivity) (by positivity)) ?_
  norm_num [Nat.factorial]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem principal_of_norm {L : Type} [Field L] [NumberField L] {I : Ideal (𝓞 L)}
    (hi : I.absNorm ≠ 0) {y : 𝓞 L} (hy : y ∈ I)
    (hn : (Algebra.norm ℤ y).natAbs = I.absNorm) : Submodule.IsPrincipal I := by
  obtain ⟨J,hj⟩ := Ideal.dvd_iff_le.mpr ((I.span_singleton_le_iff_mem).mpr hy)
  rw [← Ideal.absNorm_span_singleton,hj,map_mul] at hn
  have h1 : J.absNorm = 1 := mul_left_cancel₀ hi (hn.trans (mul_one _).symm)
  have he : J=⊤ := Ideal.absNorm_eq_one_iff.mp h1
  rw [he,Ideal.mul_top] at hj
  exact ⟨⟨y,hj.symm⟩⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def Covers (L : Type) [Field L] [NumberField L] (p f : ℕ) : Prop :=
  ∀ (R : Type) [Field R] [Fintype R] [CharP R p] (_ : Fintype.card R = p ^ f)
     (qmap : 𝓞 L →+* R), ∃ y : 𝓞 L, qmap y = 0 ∧ (Algebra.norm ℤ y).natAbs = p ^ f
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pid_of_cover {L : Type} [Field L] [NumberField L] (hf : finrank ℚ L = 15)
    (hd : (NumberField.discr L).natAbs ≤ 7174453500000000000000)
    (main : ∀ p, p.Prime → 5 < p → p ≤ 1372132 → Covers L p 1)
    (small : ∀ p f, p.Prime → 0 < f → p ≤ 1171 → p ^ f ≤ 1372132 →
      (p ≤ 5 ∨ 1 < f) → Covers L p f) : IsPrincipalIdealRing (𝓞 L) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  let P : Ideal (𝓞 L) := I.val
  have h0 : P ≠ ⊥ := nonZeroDivisors.ne_zero I.prop
  letI : P.IsMaximal := hI.isMaximal h0
  obtain ⟨p,f,hf0,hp0,hp,hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hcut : (P.absNorm : ℝ) < 1372133 := hN.trans_lt (bound15 hf hd)
  have hcut' : P.absNorm < 1372133 := by exact_mod_cast hcut
  have hsize : p ^ f ≤ 1372132 := by omega
  have hpl : p ≤ 1372132 := (Nat.le_self_pow (by omega : f ≠ 0) p).trans hsize
  have H : Covers L p f := by
    by_cases h : p ≤ 5 ∨ 1 < f
    · refine small p f hp hf0 ?_ hsize h
      rcases h with h|h
      · omega
      have hs := (Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega)).trans hsize
      by_contra! hn
      have hl := (Nat.pow_le_pow_left (show 1172 ≤ p by omega) 2).trans hs
      exact absurd hl (by decide)
    · have he : f = 1 := by omega
      subst f
      exact main p hp (by omega) hpl
  letI := Ideal.Quotient.field P
  have hi : P.absNorm ≠ 0 := by rwa [ne_eq,Ideal.absNorm_eq_zero_iff]
  letI : Finite ((𝓞 L) ⧸ P) := Nat.finite_of_card_ne_zero (by rwa [←Ideal.absNorm_eq_natCard])
  letI : Fintype ((𝓞 L) ⧸ P) := Fintype.ofFinite _
  letI : CharP ((𝓞 L) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp0)
  have hc : Fintype.card ((𝓞 L) ⧸ P) = p ^ f := by
    rwa [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
  obtain ⟨y,hy,hn⟩ := H _ hc (Ideal.Quotient.mk P)
  exact principal_of_norm hi (Ideal.Quotient.eq_zero_iff_mem.mp hy) (hn.trans hq.symm)
end
end FctCube10.PCheck
end
section
-- C10PRoot
open Polynomial
namespace FctCube10.PCheck
noncomputable section
variable {R : Type} [Field R] {p : ℕ} [CharP R p]
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
theorem mod_cast' (R : Type) [Field R] (p : ℕ) [CharP R p] (n : ℕ) :
    ((Nat.mod n p : ℕ) : R) = (n:R) := (CharP.natCast_eq_natCast_mod R p n).symm
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
theorem pm_cast (R : Type) [Field R] (p : ℕ) [CharP R p] (x k n : ℕ)
    (h : n<2^k) : (pm p x k n : R) = (x:R)^n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [Nat.eq_zero_of_le_zero (by omega : n ≤ 0),pm,pow_zero,Nat.cast_one]
  | succ k ih =>
    rw [pow_succ] at h
    have ht : n/2 < 2^k := by omega
    rw [pm]
    split
    · subst n;simp
    · dsimp only;split
      · rw [mod_cast']
        change (((pm p x k (n / 2)) * pm p x k (n / 2) : ℕ) : R) = _
        rw [Nat.cast_mul,ih _ ht,←pow_add]
        congr 1
        rename_i hz
        simp only [beq_iff_eq] at hz
        change n % 2 = 0 at hz
        omega
      · rw [mod_cast']
        change (((x * (Nat.mod ((pm p x k (n / 2)) * pm p x k (n / 2)) p) : ℕ)) : R) = _
        rw [Nat.cast_mul,mod_cast',Nat.cast_mul,ih _ ht,←pow_add,←pow_succ']
        congr 1
        rename_i hz
        simp only [beq_iff_eq] at hz
        change ¬ n % 2 = 0 at hz
        omega
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
theorem noRoot_sound [Fintype R] (hc : Fintype.card R = p) (hp : 5 < p)
    (hq : p ≤ 1372132) {t n : ℕ} (hn : 1<n) (h : noRoot p t n = true)
    {z : R} (hz : z^n = (t:R)) (hz0 : z≠0) : False := by
  simp only [noRoot,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  change p % n=1 ∧ pm p t 21 ((p-1)/n) ≠ 1 at h
  have hex : n*((p-1)/n) = p-1 := by
    apply Nat.mul_div_cancel'
    exact Nat.dvd_of_mod_eq_zero (by
      have he : p = 1 + n*(p/n) := by have := Nat.mod_add_div p n;omega
      rw [he,show 1+n*(p/n)-1=n*(p/n) by omega,Nat.mul_mod_right])
  have hf : (pm p t 21 ((p-1)/n):R) = 1 := by
    rw [pm_cast R p _ _ _ (by have := Nat.div_le_self (p-1) n;omega),←hz,←pow_mul,hex,←hc]
    exact FiniteField.pow_card_sub_one_eq_one _ hz0
  have hlo : pm p t 21 ((p-1)/n)<p := by
    rw [pm];split
    · omega
    · dsimp only;split <;> exact Nat.mod_lt _ (by omega)
  exact h.2 (CharP.natCast_injOn_Iio R p hlo (by show 1<p;omega) (by rwa [Nat.cast_one]))
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
theorem unique_root [Fintype R] (hc : Fintype.card R = p) (hp : 5<p)
    {n : ℕ} (hn : n.Prime) (hnp : p % n ≠ 1)
    {z w : R} (hz : z ^ n = w ^ n) (hz0 : z ≠ 0) : z = w := by
  have hw0 : w ≠ 0 := fun h => (pow_ne_zero n hz0) (by rw [hz,h,zero_pow hn.ne_zero])
  by_contra he
  have h1 : (z/w)^n = 1 := by rw [div_pow,hz,div_self (pow_ne_zero _ hw0)]
  have h2 : z/w ≠ 1 := fun h => he ((div_eq_one_iff_eq hw0).mp h)
  letI : Fact n.Prime := ⟨hn⟩
  have h3 := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ (div_ne_zero hz0 hw0))
  rw [hc,orderOf_eq_prime h1 h2] at h3
  have hu : p = p-1+1 := by omega
  exact hnp (calc
    p % n = (p-1+1) % n := congrArg (· % n) hu
    _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h3,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hn.one_lt])
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
theorem root_list (p : ℕ) [CharP R p] {n : ℕ} (hn : 0<n) (t : R)
    (l : List ℕ) (hL : l.length = n) (hord : l.Pairwise (· < ·))
    (hv : ∀ a ∈ l, a < p ∧ (a:R)^n=t) {z : R} (hz : z^n=t) :
    ∃ a ∈ l, z=(a:R) := by
  classical
  let f : ℕ → R := fun a => a
  have hnodup : l.Nodup := hord.imp (fun h => ne_of_lt h)
  have hinj : Set.InjOn f l.toFinset := by
    intro x hx y hy h
    exact CharP.natCast_injOn_Iio R p (hv x (List.mem_toFinset.mp hx)).1
      (hv y (List.mem_toFinset.mp hy)).1 h
  have he : l.toFinset.image f = nthRootsFinset n t := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      exact (mem_nthRootsFinset hn _).mpr (hv a (List.mem_toFinset.mp ha)).2
    · rw [Finset.card_image_of_injOn hinj,List.toFinset_card_of_nodup hnodup,hL,
        nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (card_nthRoots n t)
  have hm : z ∈ l.toFinset.image f := by rw [he];exact (mem_nthRootsFinset hn _).mpr hz
  obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hm
  exact ⟨i,List.mem_toFinset.mp hi,hi'.symm⟩
end
end FctCube10.PCheck
end
section
-- C10PLists
namespace FctCube10.PCheck
noncomputable section
variable {R : Type} [Field R] {p : ℕ}
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
theorem drop_stride (v:ℕ) : Nat.mod (Nat.mod v stride) Q = Nat.mod v Q :=
  Nat.mod_mod_of_dvd _ (by decide : Q ∣ stride)
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
theorem certK_root (R : Type) [Field R] [CharP R p] {plus : Bool} {a t v : ℕ}
    (hc : certK plus p a t v = true) :
    Nat.mod v Q < p ∧ ((Nat.mod v Q : ℕ):R)^5 = (t:R) := by
  simp only [certK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at hc
  refine ⟨hc.1,?_⟩
  rw [←Nat.cast_pow,←mod_cast' R p]
  exact congrArg Nat.cast hc.2.1
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
theorem allK_sound [Fintype R] [CharP R p] (hc : Fintype.card R = p)
    (hp : 5 < p) (hq : p ≤ 1372132) {plus : Bool} {a t v : ℕ}
    (hv : allK plus p a t v = true) {z : R} (hz : z^5 = (t:R)) (hz0 : z≠0) :
    ∃ w, certK plus p a t w = true ∧ z=((Nat.mod w Q:ℕ):R) := by
  unfold allK at hv
  split at hv
  · exact (noRoot_sound hc hp hq (by decide : 1<5) hv hz hz0).elim
  split at hv
  · rename_i hneq
    refine ⟨v,hv,unique_root hc hp (by decide : Nat.Prime 5) ?_ (hz.trans (certK_root R hv).2.symm) hz0⟩
    exact bne_iff_ne.mp hneq
  let v₁:=Nat.div v stride
  let v₂:=Nat.div v₁ stride
  let v₃:=Nat.div v₂ stride
  let v₄:=Nat.div v₃ stride
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
  obtain ⟨h₁,h₂,h₃,h₄,hv₀,hv₁,hv₂,hv₃,hv₄⟩ := hv
  let l := [Nat.mod v Q,Nat.mod v₁ Q,Nat.mod v₂ Q,Nat.mod v₃ Q,Nat.mod v₄ Q]
  have hord : l.Pairwise (· < ·) := by
    simp only [l,List.pairwise_cons,List.mem_cons,List.not_mem_nil,List.Pairwise.nil]
    dsimp only [v₁,v₂,v₃,v₄]
    grind
  have hs : ∀ k ∈ l, k < p ∧ (k:R)^5=(t:R) := by
    intro k hk
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · simpa only [drop_stride] using certK_root R hv₀
    · simpa only [drop_stride] using certK_root R hv₁
    · simpa only [drop_stride] using certK_root R hv₂
    · simpa only [drop_stride] using certK_root R hv₃
    · exact certK_root R hv₄
  obtain ⟨k,hk,hz'⟩ := root_list p (by decide : 0 < 5) (t:R) l rfl hord hs hz
  simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,hv₀,by rw [drop_stride];exact hz'⟩
  · exact ⟨_,hv₁,by rw [drop_stride];exact hz'⟩
  · exact ⟨_,hv₂,by rw [drop_stride];exact hz'⟩
  · exact ⟨_,hv₃,by rw [drop_stride];exact hz'⟩
  · exact ⟨_,hv₄,hz'⟩
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
theorem certA_root (R : Type) [Field R] [CharP R p] {plus : Bool} {v : ℕ}
    (hc : certA plus p v = true) :
    Nat.mod v Q < p ∧ ((Nat.mod v Q : ℕ):R)^3 = (2:R) := by
  simp only [certA,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at hc
  refine ⟨hc.1,?_⟩
  rw [←Nat.cast_pow,←mod_cast' R p]
  exact (congrArg (fun n:ℕ => (n:R)) hc.2.1).trans (by norm_num)
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
theorem cert_sound [Fintype R] [CharP R p] (hc : Fintype.card R = p)
    (hpri : p.Prime) (hp : 5 < p) (hq : p ≤ 1372132) {plus : Bool} {row : List ℕ}
    (hv : cert plus p row = true) {z : R} (hz : z^3 = (2:R)) (hz0 : z≠0) :
    ∃ w, certA plus p w = true ∧ z=((Nat.mod w Q:ℕ):R) := by
  unfold cert at hv
  split at hv
  · exact (noRoot_sound hc hp hq (by decide : 1<3) hv (by simpa using hz) hz0).elim
  · rename_i d _
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] at hv
    rcases (Nat.dvd_prime hpri).mp (Nat.dvd_of_mod_eq_zero hv.2.2) with e|e <;> omega
  · simp only [Bool.and_eq_true,beq_iff_eq] at hv
    exact ⟨_,hv.2,unique_root hc hp (by decide : Nat.Prime 3) (by
      have he : p % 3=2 := hv.1;omega) (hz.trans (certA_root R hv.2).2.symm) hz0⟩
  · rename_i r s t
    simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hv
    obtain ⟨h₁,h₂,hr,hs,ht⟩ := hv
    let l := [Nat.mod r Q,Nat.mod s Q,Nat.mod t Q]
    have hord : l.Pairwise (· < ·) := by
      simp only [l,List.pairwise_cons,List.mem_cons,List.not_mem_nil,List.Pairwise.nil]
      grind
    have hh : ∀ k ∈ l, k < p ∧ (k:R)^3=(2:R) := by
      intro k hk
      simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl
      · exact certA_root R hr
      · exact certA_root R hs
      · exact certA_root R ht
    obtain ⟨k,hk,hz'⟩ := root_list p (by decide : 0 < 3) (2:R) l rfl hord hh hz
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    · exact ⟨_,hr,hz'⟩
    · exact ⟨_,hs,hz'⟩
    · exact ⟨_,ht,hz'⟩
  · contradiction
end
end FctCube10.PCheck
end
section
-- C10PIndex
open NumberField Module FctCube10.PureCubic
namespace FctCube10.PCheck
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
theorem index_mem {p : ℕ} (hp : p.Prime) (hl : 5<p) (hu : p ≤ 1372132) :
    ∃ n, 1 ≤ n ∧ n < 365902 ∧ index n = p := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
  have h5 : p % 5 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
  have hr : p % 30=1 ∨ p % 30=7 ∨ p % 30=11 ∨ p % 30=13 ∨ p % 30=17 ∨ p % 30=19 ∨ p % 30=23 ∨ p % 30=29 := by
    rw [← Nat.mod_mod_of_dvd p (by decide : 2∣30)] at h2
    rw [← Nat.mod_mod_of_dvd p (by decide : 3∣30)] at h3
    rw [← Nat.mod_mod_of_dvd p (by decide : 5∣30)] at h5
    have h : ∀ i:Fin 30, i.val % 2≠0 → i.val % 3≠0 → i.val % 5≠0 →
        i.val=1 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨ i.val=19 ∨ i.val=23 ∨ i.val=29 :=
      by decide +kernel
    exact h ⟨p % 30,Nat.mod_lt _ (by decide)⟩ h2 h3 h5
  have hix (i : ℕ) (hi : i < 8) (hr : p % 30=index i) :
      1 ≤ 8*(p/30)+i ∧ 8*(p/30)+i < 365902 ∧ index (8*(p/30)+i)=p := by
    have hm : (8*(p/30)+i) % 8=i := by omega
    have hd : (8*(p/30)+i)/8=p/30 := by omega
    have h : index (8*(p/30)+i)=p := by
      unfold index at *
      change 30*((8*(p/30)+i)/8)+(if (8*(p/30)+i) % 8=0 then 1 else if (8*(p/30)+i) % 8=1 then 7 else if (8*(p/30)+i) % 8=2 then 11 else if (8*(p/30)+i) % 8=3 then 13 else if (8*(p/30)+i) % 8=4 then 17 else if (8*(p/30)+i) % 8=5 then 19 else if (8*(p/30)+i) % 8=6 then 23 else 29) = p
      rw [hd,hm]
      interval_cases i
      · change p % 30 = 1 at hr; change 30*(p/30)+1 = p; omega
      · change p % 30 = 7 at hr; change 30*(p/30)+7 = p; omega
      · change p % 30 = 11 at hr; change 30*(p/30)+11 = p; omega
      · change p % 30 = 13 at hr; change 30*(p/30)+13 = p; omega
      · change p % 30 = 17 at hr; change 30*(p/30)+17 = p; omega
      · change p % 30 = 19 at hr; change 30*(p/30)+19 = p; omega
      · change p % 30 = 23 at hr; change 30*(p/30)+23 = p; omega
      · change p % 30 = 29 at hr; change 30*(p/30)+29 = p; omega
    interval_cases i
    · change p % 30 = 1 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 7 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 11 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 13 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 17 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 19 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 23 at hr; exact ⟨by omega, by omega, h⟩
    · change p % 30 = 29 at hr; exact ⟨by omega, by omega, h⟩
  rcases hr with h|h|h|h|h|h|h|h
  · exact ⟨_,hix 0 (by decide) h⟩
  · exact ⟨_,hix 1 (by decide) h⟩
  · exact ⟨_,hix 2 (by decide) h⟩
  · exact ⟨_,hix 3 (by decide) h⟩
  · exact ⟨_,hix 4 (by decide) h⟩
  · exact ⟨_,hix 5 (by decide) h⟩
  · exact ⟨_,hix 6 (by decide) h⟩
  · exact ⟨_,hix 7 (by decide) h⟩
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
def tri (R : Type) [CommRing R] (a : R) (Y : ℕ) : R :=
  ((Nat.mod Y 1024 : ℕ):R)-512 + (((Nat.mod (Nat.div Y 1024) 1024:ℕ):R)-512)*a +
    (((Nat.mod (Nat.div Y 1048576) 1024:ℕ):R)-512)*a^2
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
def elt (R : Type) [CommRing R] (a x : R) (Y : ℕ) : R :=
  tri R a Y + tri R a (Y/2^30)*x + tri R a (Y/2^60)*x^2 +
    tri R a (Y/2^90)*x^3 + tri R a (Y/2^120)*x^4
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
theorem elt_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a x : R) (Y : ℕ) :
    f (elt R a x Y) = elt S (f a) (f x) Y := by
  simp only [elt,tri,map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat]
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
theorem valA_tri {R : Type} [CommRing R] (a Y : ℕ) :
    (valA a Y:R) = tri R a Y + 512*(1+a+(a:R)*a) := by
  change (((Nat.mod Y 1024 + Nat.mod (Nat.div Y 1024) 1024*a +
     Nat.mod (Nat.div Y 1048576) 1024*(a*a) : ℕ)):R) = _
  unfold tri
  push_cast
  ring
set_option maxHeartbeats 3000000 in
set_option synthInstance.maxSize 2048 in
theorem atRoot_elt {R : Type} [CommRing R] (a k Y : ℕ) :
    (atRoot a k Y:R) - (subtr a k:R) = elt R a k Y := by
  change ((valA a Y + k*(valA a (Y/2^30)+k*(valA a (Y/2^60)+k*(valA a (Y/2^90)+k*valA a (Y/2^120)))):ℕ):R)
    - ((512*(1+(a+a*a))*(1+(k+(k*k+(k^3+k^4)))):ℕ):R) = _
  push_cast
  simp only [valA_tri,elt]
  ring
end FctCube10.PCheck
end
section
-- C10PCover
open NumberField Module FctCube10.PureCubic
namespace FctCube10.PCheck
noncomputable section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def tv (plus : Bool) {R : Type} [CommRing R] (c : R) :=
  if plus then 2+c-2*c^2 else c-c^2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem arg_cast (R : Type) [Field R] (p : ℕ) [CharP R p] (hp : 0 < p)
    (plus : Bool) (c : ℕ) : (arg plus p c:R) = tv plus (c:R) := by
  have hm (n:ℕ) : Nat.mod n p < p := Nat.mod_lt n hp
  cases plus
  · change ((Nat.mod (p+c-Nat.mod (c*c) p) p:ℕ):R) = (c:R)-c^2
    rw [mod_cast',Nat.cast_sub (by have h:=hm (c*c);omega),mod_cast',Nat.cast_add,
      CharP.cast_eq_zero R p,Nat.cast_mul]
    ring
  · change ((Nat.mod (p+c+2-Nat.mod (2*(c*c)) p) p:ℕ):R) = 2+(c:R)-2*c^2
    rw [mod_cast',Nat.cast_sub (by have h:=hm (2*(c*c));omega),mod_cast',Nat.cast_add,
      Nat.cast_add,CharP.cast_eq_zero R p,Nat.cast_mul,Nat.cast_mul]
    norm_num;ring
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem large_root {R : Type} [Field R] [Fintype R] {p : ℕ} [CharP R p]
    (hc : Fintype.card R = p) (hpri : p.Prime) (hp : 5 < p) (hq : p ≤ 1372132)
    {plus : Bool} (hs : Span plus 1 365902) (c z : R) (ha : c^3 = 2) (hz : z^5=tv plus c) :
    ∃ Y, elt R c z Y=0 ∧ nm plus Y=p := by
  obtain ⟨i,hi,hi',hi''⟩ := index_mem hpri hp hq
  obtain ⟨row,hrow⟩ := hs i hi hi'
  rw [hi''] at hrow
  have h2 : (2:R) ≠ 0 := by
    have h' : ((2:ℕ):R) ≠ 0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff R p]
      intro h
      have := Nat.le_of_dvd (by decide : 0<2) h
      omega
    simpa using h'
  have hc0 : c≠0 := by intro h;rw [h,zero_pow (by decide)] at ha;exact h2 ha.symm
  have hc1 : c≠1 := by
    intro h;rw [h,one_pow] at ha
    exact one_ne_zero (show (1:R)=0 by linear_combination -ha)
  have hz0 : z≠0 := by
    intro h;rw [h,zero_pow (by decide)] at hz
    cases plus
    · change (0:R)=c-c^2 at hz
      exact mul_ne_zero hc0 (sub_ne_zero.mpr (Ne.symm hc1)) (show c*(1-c)=0 by linear_combination -hz)
    · change (0:R)=2+c-2*c^2 at hz
      exact mul_ne_zero hc0 (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hc1)))
        (show c*(1-c)^2=0 by linear_combination ha - hz)
  obtain ⟨r,hr,hr'⟩ := cert_sound hc hpri hp hq hrow ha hc0
  simp only [certA,Bool.and_eq_true] at hr
  subst c
  rw [←arg_cast R p hpri.pos] at hz
  obtain ⟨w,hw,hw'⟩ := allK_sound hc hp hq hr.2 hz hz0
  subst z
  simp only [certK,Bool.and_eq_true,beq_iff_eq] at hw
  refine ⟨Nat.div w Q,?_,hw.2⟩
  rw [←atRoot_elt,sub_eq_zero]
  exact (CharP.natCast_eq_natCast R p).mpr hw.1.2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def IntegralNorm {L : Type} [Field L] [NumberField L] [Algebra K L]
    (plus : Bool) (x : 𝓞 L) : Prop :=
  ∀ Y, (Algebra.norm ℤ (elt (𝓞 L) (algebraMap (𝓞 K) (𝓞 L) A) x Y)).natAbs = nm plus Y
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def ResidueCheck (plus : Bool) (p f : ℕ) : Prop :=
  ∀ (R : Type) [Field R] [Fintype R] [CharP R p] (_ : Fintype.card R=p^f),
    ∀ c z : R, c^3=2 → z^5=tv plus c → ∃ Y, elt R c z Y=0 ∧ nm plus Y=p^f
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem cover {L : Type} [Field L] [NumberField L] [Algebra K L]
    {x : 𝓞 L} {plus : Bool} (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus))
    (hn : IntegralNorm plus x) {p f : ℕ} (hr : ResidueCheck plus p f) : Covers L p f := by
  intro R _ _ _ hc φ
  let i := algebraMap (𝓞 K) (𝓞 L)
  have ha : φ (i A)^3 = 2 := by rw [←map_pow,←map_pow,sub_eq_zero.mp A_relation,map_ofNat,map_ofNat]
  have hz : φ x ^ 5 = tv plus (φ (i A)) := by
    rw [←map_pow,x5]
    cases plus <;> simp only [tv,i,twist,Bool.false_eq_true,if_false,if_true,
      map_add,map_sub,map_pow,map_ofNat,map_mul]
  obtain ⟨Y,hy,he⟩ := hr R hc _ _ ha hz
  exact ⟨elt (𝓞 L) (i A) x Y, by rw [elt_map];exact hy,(hn Y).trans he⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pid_checked {L : Type} [Field L] [NumberField L] [Algebra K L]
    (hf : finrank K L = 5)
    (hd : (NumberField.discr L).natAbs ≤ 7174453500000000000000)
    {x : 𝓞 L} {plus : Bool} (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus))
    (hn : IntegralNorm plus x)
    (main : Span plus 1 365902)
    (small : ∀ p f, p.Prime → 0 < f → p ≤ 1171 → p ^ f ≤ 1372132 →
      (p ≤ 5 ∨ 1 < f) → ResidueCheck plus p f) : IsPrincipalIdealRing (𝓞 L) := by
  have h15 : finrank ℚ L = 15 := by rw [←finrank_mul_finrank ℚ K L,degree,hf]
  refine pid_of_cover h15 hd (fun p hp hl hu => cover x5 hn ?_)
    (fun p f hp hf hp' hf' hs => cover x5 hn (small p f hp hf hp' hf' hs))
  intro R _ _ _ hc c z ha hz
  rw [pow_one] at hc ⊢
  exact large_root hc hp hl hu main c z ha hz
end
end FctCube10.PCheck
end
section
-- C10PSmall
open NumberField Module FctCube10.PureCubic
namespace FctCube10.PCheck.Small
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
abbrev T := ℕ × ℕ × ℕ
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
abbrev V := T × T × T × T × T
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def zero : T := (0,0,0)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def one : T := (1,0,0)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def a : T := (0,1,0)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def ta (x y:T) : T := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def tm (x y:T) : T := (x.1*y.1+2*(x.2.1*y.2.2+x.2.2*y.2.1),
     x.1*y.2.1+x.2.1*y.1+2*x.2.2*y.2.2, x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def tr (p:ℕ) (x:T) : T := (x.1 % p,x.2.1 % p,x.2.2 % p)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def tw (plus:Bool) (p:ℕ) : T := if plus then (2,1,p-2) else (0,1,p-1)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def va (x y:V) : V :=
  (ta x.1 y.1,ta x.2.1 y.2.1,ta x.2.2.1 y.2.2.1,ta x.2.2.2.1 y.2.2.2.1,ta x.2.2.2.2 y.2.2.2.2)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def vm (t:T) (x y:V) : V :=
  ((ta (tm x.1 y.1) (tm t (ta (tm x.2.1 y.2.2.2.2) (ta (tm x.2.2.1 y.2.2.2.1) (ta (tm x.2.2.2.1 y.2.2.1) (tm x.2.2.2.2 y.2.1)))))),
   (ta (tm x.1 y.2.1) (ta (tm x.2.1 y.1) (tm t (ta (tm x.2.2.1 y.2.2.2.2) (ta (tm x.2.2.2.1 y.2.2.2.1) (tm x.2.2.2.2 y.2.2.1)))))),
   (ta (tm x.1 y.2.2.1) (ta (tm x.2.1 y.2.1) (ta (tm x.2.2.1 y.1) (tm t (ta (tm x.2.2.2.1 y.2.2.2.2) (tm x.2.2.2.2 y.2.2.2.1)))))),
   (ta (tm x.1 y.2.2.2.1) (ta (tm x.2.1 y.2.2.1) (ta (tm x.2.2.1 y.2.1) (ta (tm x.2.2.2.1 y.1) (tm t (tm x.2.2.2.2 y.2.2.2.2)))))),
   (ta (tm x.1 y.2.2.2.2) (ta (tm x.2.1 y.2.2.2.1) (ta (tm x.2.2.1 y.2.2.1) (ta (tm x.2.2.2.1 y.2.1) (tm x.2.2.2.2 y.1))))))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def vr (p:ℕ) (x:V) : V :=
  (tr p x.1,tr p x.2.1,tr p x.2.2.1,tr p x.2.2.2.1,tr p x.2.2.2.2)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def tp (p:ℕ) (x:T) : ℕ → ℕ → T
  | 0,_ => one
  | m+1,n => if n=0 then one else
    let w:=tp p x m (n/2)
    if n % 2=0 then tr p (tm w w) else tr p (tm x (tm w w))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def mono (t:T) (i:ℕ) : V :=
  if i=0 then (t,zero,zero,zero,zero)
  else if i=1 then (zero,t,zero,zero,zero)
  else if i=2 then (zero,zero,t,zero,zero)
  else if i=3 then (zero,zero,zero,t,zero)
  else (zero,zero,zero,zero,t)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def tt (p Y:ℕ) : T :=
  (p*512+Y % 1024-512,p*512+Y/1024 % 1024-512,p*512+Y/1048576 % 1024-512)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def vv (p Y:ℕ) : V :=
  (tt p Y,tt p (Y/2^30),tt p (Y/2^60),tt p (Y/2^90),tt p (Y/2^120))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def prod (t:T) (p:ℕ) : List ℕ → V
  | [] => (one,zero,zero,zero,zero)
  | y::ys => vm t (vv p y) (prod t p ys)
variable {R : Type} [Field R] {c z : R}
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def ev (c:R) (u:T) : R := u.1 + u.2.1*c + u.2.2*c^2
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def eval (c z:R) (x:V) : R :=
     ev c x.1 + ev c x.2.1*z + ev c x.2.2.1*z^2 + ev c x.2.2.2.1*z^3 + ev c x.2.2.2.2*z^4
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evt (p:ℕ) [CharP R p] (hp:2≤p) (plus:Bool) : ev c (tw plus p) = tv plus c := by
  cases plus <;> simp only [tw,ev,tv,Bool.false_eq_true,if_false,if_true]
  · rw [Nat.cast_sub (by omega),CharP.cast_eq_zero R p];push_cast;ring
  · rw [Nat.cast_sub (by omega),CharP.cast_eq_zero R p];push_cast;ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem eva (x y:T) : ev c (ta x y) = ev c x + ev c y := by simp [ev,ta];ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evm (hc:c^3=2) (x y:T) : ev c (tm x y) = ev c x * ev c y := by
  simp only [ev,tm]
  push_cast
  linear_combination -((x.2.1:R)*y.2.2+x.2.2*y.2.1+c*x.2.2*y.2.2)*hc
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evr (p:ℕ) [CharP R p] (x:T) : ev c (tr p x)=ev c x := by
  unfold ev tr;dsimp only;rw [←CharP.natCast_eq_natCast_mod R p,←CharP.natCast_eq_natCast_mod R p,←CharP.natCast_eq_natCast_mod R p]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evaV (x y:V) : eval c z (va x y)=eval c z x+eval c z y := by
  simp only [eval,va,eva];ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evmV (hc:c^3=2) {t:T} (hz:z^5=ev c t) (x y:V) :
    eval c z (vm t x y)=eval c z x*eval c z y := by
  simp only [eval,vm,eva,evm hc,←hz]
  ring
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evrV (p:ℕ) [CharP R p] (x:V) : eval c z (vr p x)=eval c z x := by
  simp only [eval,vr,evr]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem mono_ev (t:T) {i:ℕ} (hi:i<5) : eval c z (mono t i) = ev c t*z^i := by
  interval_cases i <;> norm_num [mono,eval,zero,ev]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem tp_ev (p:ℕ) [CharP R p] (hc:c^3=2) (x:T) (k n:ℕ)
    (h:n<2^k) : ev c (tp p x k n)=ev c x^n := by
  induction k generalizing n with
  | zero => rw [pow_zero] at h;have : n=0:=by omega
            rw [this,tp];simp [ev,one]
  | succ k ih =>
    rw [pow_succ] at h
    rw [tp]
    split
    · subst n;simp [ev,one]
    · dsimp only;split
      · rw [evr,evm hc,ih _ (by omega),←pow_add]
        congr 1;omega
      · rw [evr,evm hc,evm hc,ih _ (by omega),←pow_add,←pow_succ']
        congr 1;omega
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem tt_ev (p:ℕ) [CharP R p] (hp:2≤p) (Y:ℕ) :
    ev c (tt p Y)=tri R c Y := by
  simp only [ev,tt,tri]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  simp only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero R p,zero_mul,zero_add,Nat.cast_ofNat]
  rfl
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem vv_ev (p:ℕ) [CharP R p] (hp:2≤p) (Y:ℕ) :
    eval c z (vv p Y)=elt R c z Y := by
  simp only [eval,vv,tt_ev p hp,elt]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def xp (p:ℕ) (t:T) (q:ℕ) := mono (tp p t 21 (q/5)) (q % 5)
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def ap (p q:ℕ) := mono (tp p a 21 q) 0
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def goal (plus:Bool) (p q:ℕ) (l:List ℕ) (g h:V) : Bool :=
  let t:=tw plus p
  vr p (va (prod t p l) (va (vm t g (mono one 1)) (vm t h (mono a 0)))) ==
    vr p (va (vm t g (xp p t q)) (vm t h (ap p q)))
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def valid (plus:Bool) (q Y:ℕ) : Bool := 0<nm plus Y && nm plus Y≤q
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
abbrev Row := List ℕ × V × V
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def verify (plus:Bool) (p q:ℕ) (r:Row) : Bool :=
  r.1.all (valid plus q) && goal plus p q r.1 r.2.1 r.2.2
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evxp (p:ℕ) [CharP R p] (hc:c^3=2) {t:T} (hz:z^5=ev c t)
    (q:ℕ) (hq:q≤1372132) : eval c z (xp p t q)=z^q := by
  rw [xp,mono_ev _ (Nat.mod_lt _ (by decide)),tp_ev p hc _ _ _ (by omega),←hz,
    ←pow_mul,←pow_add,Nat.div_add_mod]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem evap (p:ℕ) [CharP R p] (hc:c^3=2) (q:ℕ) (hq:q≤1372132) :
    eval c z (ap p q)=c^q := by
  rw [ap,mono_ev _ (by decide),tp_ev p hc _ _ _ (by omega)]
  simp [ev,a]
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem prod_some (p:ℕ) [CharP R p] (hp:2≤p) (hc:c^3=2) {t:T} (hz:z^5=ev c t)
    {l:List ℕ} (hl:eval c z (prod t p l)=0) : ∃ Y∈l, elt R c z Y=0 := by
  induction l with
  | nil => simp [eval,prod,ev,zero,one] at hl
  | cons y ys ih =>
    rw [prod,evmV hc hz,vv_ev p hp] at hl
    rcases mul_eq_zero.mp hl with h|h
    · exact ⟨y,List.mem_cons_self,h⟩
    · obtain ⟨Y,hY,hY'⟩ := ih h
      exact ⟨Y,List.mem_cons_of_mem _ hY,hY'⟩
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
def Hit (plus:Bool) (p q:ℕ) : Prop :=
  ∀ (R : Type) [Field R] [Fintype R] [CharP R p] (_ : Fintype.card R=q),
    ∀ c z:R, c^3=2 → z^5=tv plus c → ∃ Y, elt R c z Y=0 ∧ 0<nm plus Y ∧ nm plus Y≤q
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 2048 in
theorem verify_sound {plus:Bool} {p q:ℕ} (hp:2≤p) (hq:q≤1372132) {r:Row}
    (hv : verify plus p q r = true) : Hit plus p q := by
  intro R _ _ _ hcard c z hc hz
  rw [←evt p hp] at hz
  simp only [verify,Bool.and_eq_true,goal,beq_iff_eq,List.all_eq_true] at hv
  have he := congrArg (eval c z) hv.2
  rw [evrV,evrV,evaV,evaV,evaV,evmV hc hz,evmV hc hz,evmV hc hz,evmV hc hz,
    evxp p hc hz q hq,evap p hc q hq,←hcard,FiniteField.pow_card,FiniteField.pow_card] at he
  have hh : eval c z (prod (tw plus p) p r.1)=0 := by
    rw [mono_ev _ (by decide),mono_ev _ (by decide)] at he
    have ho : ev c one=1 := by simp [ev,one]
    have ha : ev c a=c := by simp [ev,a]
    rw [ho,ha,pow_one,pow_zero,mul_one,one_mul] at he
    exact add_eq_right.mp he
  obtain ⟨Y,hY,hE⟩ := prod_some p hp hc hz hh
  exact ⟨Y,hE,by simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using hv.1 Y hY⟩
end FctCube10.PCheck.Small
end
section
-- C10PSmallBase
open NumberField Module FctCube10.PureCubic
namespace FctCube10.PCheck.Small
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
def checkRows (plus:Bool) (p:ℕ) : ℕ → List Row → Bool
  | q,[] => decide (1372132 < q)
  | q,r::rs => verify plus p q r && checkRows plus p (q*p) rs
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem rows_sound {plus:Bool} {p:ℕ} (hp:2≤p) (k:ℕ) (rs:List Row)
    (hv:checkRows plus p (p^k) rs=true) (f:ℕ) (hf:k≤f) (hq:p^f≤1372132) : Hit plus p (p^f) := by
  induction rs generalizing k with
  | nil =>
    simp only [checkRows,decide_eq_true_eq] at hv
    exact (not_lt.mpr ((Nat.pow_le_pow_right (by omega) hf).trans hq) hv).elim
  | cons r rs ih =>
    simp only [checkRows,Bool.and_eq_true] at hv
    by_cases e : k=f
    · subst k;exact verify_sound hp hq hv.1
    · apply ih (k+1) _ (by omega)
      rw [pow_succ];exact hv.2
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
abbrev Entry := ℕ × List Row
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
def checkP (plus:Bool) (p:ℕ) (r:Entry) : Bool :=
  if r.1=0 then checkRows plus p (if p≤5 then p else p*p) r.2
  else 1 < r.1 && r.1 < p && p % r.1 == 0
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
def checkRun (plus:Bool) : ℕ → List Entry → Bool
  | _,[] => true
  | p,r::rs => checkP plus p r && checkRun plus (p+1) rs
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
def Subset (plus:Bool) (lo hi:ℕ) : Prop :=
  ∀ p f, lo≤p → p<hi → p.Prime → 0<f → p^f≤1372132 → (p≤5 ∨ 1<f) → Hit plus p (p^f)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem Subset.append {plus:Bool} {i j k:ℕ} (a:Subset plus i j) (b:Subset plus j k) :
    Subset plus i k := by
  intro p f hl hu
  by_cases h : p<j
  · exact a p f hl h
  · exact b p f (by omega) hu
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem check_sound {plus:Bool} (lo hi:ℕ) (es:List Entry)
    (h:checkRun plus lo es=true) (hl:lo+es.length=hi) : Subset plus lo hi := by
  subst hi
  intro p f hlo hhi hp hf hq h5
  induction es generalizing lo with
  | nil => simp at hhi;omega
  | cons e es ih =>
    simp only [checkRun,Bool.and_eq_true] at h
    by_cases he : lo=p
    · subst lo
      have hv:=h.1
      unfold checkP at hv
      split at hv
      · split at hv
        · exact rows_sound hp.two_le 1 _ (by rw [pow_one];exact hv) f hf hq
        · exact rows_sound hp.two_le 2 _ (by rw [pow_two];exact hv) f (by omega) hq
      · simp only [Bool.and_eq_true,and_assoc,decide_eq_true_eq,beq_iff_eq] at hv
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hv.2.2) with h|h <;> omega
    · simp only [List.length_cons] at hhi
      exact ih (lo+1) h.2 (by omega) (by omega)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 2048 in
theorem pid_of_checked {L : Type} [Field L] [NumberField L] [Algebra K L]
    (hf : finrank K L = 5)
    (hd : (NumberField.discr L).natAbs ≤ 7174453500000000000000)
    {x : 𝓞 L} {plus : Bool} (x5 : x^5=algebraMap (𝓞 K) (𝓞 L) (twist plus))
    (hn : IntegralNorm plus x)
    (main : Span plus 1 365902)
    (small : Subset plus 2 1172) : IsPrincipalIdealRing (𝓞 L) := by
  have h15 : finrank ℚ L = 15 := by rw [←finrank_mul_finrank ℚ K L,degree,hf]
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hI hN
  let P : Ideal (𝓞 L) := I.val
  have h0 : P ≠ ⊥ := nonZeroDivisors.ne_zero I.prop
  letI : P.IsMaximal := hI.isMaximal h0
  obtain ⟨p,f,hf0,hp0,hp,hq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hcut : (P.absNorm : ℝ) < 1372133 := hN.trans_lt (bound15 h15 hd)
  have hcut' : P.absNorm < 1372133 := by exact_mod_cast hcut
  have hsize : p ^ f ≤ 1372132 := by omega
  have hpl : p ≤ 1372132 := (Nat.le_self_pow (by omega : f ≠ 0) p).trans hsize
  have H : Hit plus p (p^f) := by
    by_cases h : p ≤ 5 ∨ 1 < f
    · refine small p f hp.two_le ?_ hp hf0 hsize h
      rcases h with h|h
      · omega
      have hs := (Nat.pow_le_pow_right hp.pos (show 2 ≤ f by omega)).trans hsize
      by_contra! he
      have hl := (Nat.pow_le_pow_left (show 1172 ≤ p by omega) 2).trans hs
      exact absurd hl (by decide)
    · have he : f=1 := by omega
      rw [he,pow_one]
      intro R _ _ _ hc c z ha hz
      obtain ⟨Y,hy,hy'⟩:=large_root hc hp (by omega) hpl main c z ha hz
      exact ⟨Y,hy,hy'.symm ▸ hp.pos,hy'.le⟩
  letI := Ideal.Quotient.field P
  have hi : P.absNorm ≠ 0 := by rwa [ne_eq,Ideal.absNorm_eq_zero_iff]
  letI : Finite ((𝓞 L) ⧸ P) := Nat.finite_of_card_ne_zero (by rwa [←Ideal.absNorm_eq_natCard])
  letI : Fintype ((𝓞 L) ⧸ P) := Fintype.ofFinite _
  letI : CharP ((𝓞 L) ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp0)
  have hc : Fintype.card ((𝓞 L) ⧸ P) = p ^ f := by
    rwa [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
  let φ := Ideal.Quotient.mk P
  let i := algebraMap (𝓞 K) (𝓞 L)
  have ha : φ (i A)^3 = 2 := by rw [←map_pow,←map_pow,sub_eq_zero.mp A_relation,map_ofNat,map_ofNat]
  have hz : φ x ^ 5 = tv plus (φ (i A)) := by
    rw [←map_pow,x5]
    cases plus <;> simp only [tv,i,twist,Bool.false_eq_true,ite_false,ite_true,
      map_add,map_sub,map_pow,map_ofNat,map_mul]
  obtain ⟨Y,hy,hy0,hyn⟩ := H _ hc _ _ ha hz
  let y:=elt (𝓞 L) (i A) x Y
  have hmem : y ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp (show φ y=0 by rw [show y=elt _ (i A) x Y from rfl,elt_map];exact hy)
  have hdv := Ideal.absNorm_dvd_absNorm_of_le ((P.span_singleton_le_iff_mem).mpr hmem)
  rw [Ideal.absNorm_span_singleton,show (Algebra.norm ℤ y).natAbs=nm plus Y from hn Y] at hdv
  exact principal_of_norm hi hmem ((hn Y).trans (le_antisymm (hyn.trans hq.ge) (Nat.le_of_dvd hy0 hdv)))
end FctCube10.PCheck.Small
end
