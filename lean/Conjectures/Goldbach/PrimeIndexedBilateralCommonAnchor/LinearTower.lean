import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearIteration
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.LinearStart

open Finset

namespace BilateralAnchor.Linear

theorem divisor_submul (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let f (p : ℕ × ℕ) := p.1*p.2
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image f := by
    intro d hd
    obtain ⟨hd',hp⟩ := Nat.mem_divisors.mp hd
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd'
    exact mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul hp⟩,
        Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hp⟩⟩,rfl⟩
  rw [← card_product]
  exact (card_le_card hs).trans card_image_le

theorem divisor_average (M : ℕ) :
    (∑ m ∈ band M, (m.divisors.card:ℝ)) ≤ 2*M*(1+Real.log (2*M)) := by
  have lediv {d m : ℕ} (hd : d ∈ m.divisors) : d ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
      (Nat.dvd_of_mem_divisors hd)
  have he : ∀ m ∈ band M, m.divisors ⊆ Icc 1 (2*M) := by
    intro m hm d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (lediv hd).trans (mem_Ico.mp hm).2.le⟩
  have hc (d : ℕ) (hd : d ∈ Icc 1 (2*M)) :
      (((band M).filter fun m => d ∈ m.divisors).card:ℝ) ≤ 2*M*(d:ℝ)⁻¹ := by
    have hp := (mem_Icc.mp hd).1
    have hs : ((band M).filter fun m => d ∈ m.divisors).card ≤ (Icc 1 (2*M/d)).card := by
      refine card_le_card_of_injOn (fun m => m/d) ?_ ?_
      · intro m hm
        obtain ⟨hmb,hmd⟩ := mem_filter.mp hm
        have hh := (mem_Ico.mp hmb).2
        exact mem_Icc.mpr ⟨Nat.div_pos (lediv hmd) hp,
          Nat.div_le_div_right hh.le⟩
      · intro m hm n hn hmn
        have hu := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hm).2)
        have hv := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (mem_filter.mp hn).2)
        change m/d = n/d at hmn
        rw [hmn] at hu
        exact hu.symm.trans hv
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hs
    rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < (d:ℝ) by exact_mod_cast hp)]
    exact_mod_cast (Nat.mul_le_mul_right _ hs).trans (Nat.div_mul_le_self (2*M) d)
  have hlog : (∑ d ∈ Icc 1 (2*M), (d:ℝ)⁻¹) ≤ 1+Real.log (2*M) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      Nat.cast_mul,Nat.cast_ofNat] using harmonic_le_one_add_log (2*M)
  rw [← Nat.cast_sum,sum_count (band M) _ _ he,Nat.cast_sum]
  refine (sum_le_sum hc).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

theorem prune (M D B : ℕ) (S : Finset ℕ) (hs : S ⊆ band M)
    (hd : M ≤ D*S.card) (hb : 0 < B)
    (hB : 4*(D:ℝ)*(1+Real.log (2*M)) ≤ B) :
    M ≤ 2*D*(S.filter fun m => m.divisors.card ≤ B).card := by
  let T := S.filter fun m => ¬ m.divisors.card ≤ B
  have hm : (T.card:ℝ)*B ≤ 2*M*(1+Real.log (2*M)) := by
    refine le_trans ?_ (divisor_average M)
    calc
      _ = ∑ _ ∈ T, (B:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ m ∈ T, (m.divisors.card:ℝ) :=
        sum_le_sum fun m hm => by exact_mod_cast (not_le.mp (mem_filter.mp hm).2).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hs)
        (fun _ _ _ => by positivity)
  have ht : 2*D*T.card ≤ M := by
    have hu : 2*(D:ℝ)*T.card ≤ M := by
      apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hb)
      linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg D),
        mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg M)]
    exact_mod_cast hu
  have he : (S.filter fun m => m.divisors.card ≤ B).card + T.card = S.card :=
    card_filter_add_card_filter_not ..
  nlinarith only [hd,ht,congrArg (fun x => D*x) he]

end BilateralAnchor.Linear

open Finset
open scoped Classical

namespace BilateralAnchor.Linear

def products (T : Finset ℕ) (V : ℕ → Finset ℕ) :=
  T.biUnion fun m => (V m).image fun d => m*d

theorem mem_products {T : Finset ℕ} {V : ℕ → Finset ℕ} {d : ℕ} :
    d ∈ products T V ↔ ∃ m ∈ T, ∃ n ∈ V m, m*n = d := by
  simp [products]

theorem products_many (M D R P B : ℕ) (T : Finset ℕ) (V : ℕ → Finset ℕ)
    (ht : ∀ m ∈ T, 0 < m) (hd : M ≤ D*T.card) (hr : ∀ m ∈ T, R ≤ P*(V m).card)
    (hb : ∀ d ∈ products T V, 0 < d ∧ d.divisors.card ≤ B) :
    R*M ≤ D*P*B*(products T V).card := by
  let F (m : ℕ) := (V m).image fun d => m*d
  have h₁ (m : ℕ) (hm : m ∈ T) : R ≤ P*(F m).card := by
    have hinj : Set.InjOn (fun d => m*d) (↑(V m) : Set ℕ) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left (ht m hm) he
    unfold F
    rw [card_image_of_injOn hinj]
    exact hr _ hm
  have h₂ (d : ℕ) (hd : d ∈ products T V) :
      (T.filter fun m => d ∈ F m).card ≤ B := by
    refine le_trans (card_le_card ?_) (hb d hd).2
    intro m hm
    obtain ⟨n,_,he⟩ := mem_image.mp (mem_filter.mp hm).2
    exact Nat.mem_divisors.mpr ⟨⟨n,he.symm⟩,(hb d hd).1.ne'⟩
  have h₃ := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum,
    sum_count T (products T V) F (fun i hi _ h => mem_biUnion.mpr ⟨i,hi,h⟩)] at h₃
  have h₄ := sum_le_sum h₂
  rw [sum_const,smul_eq_mul] at h₄
  nlinarith only [Nat.mul_le_mul_right R hd, Nat.mul_le_mul_left D h₃,
    Nat.mul_le_mul_left (D*P) h₄]

/-- A collection of distinct products returning to the original support. -/
structure Return (M k Q P B : ℕ) (E : ℝ) (g : ℕ → ℝ) (U : Finset ℕ)
    (y : ℕ) (c : ℝ) (T : Finset ℕ) : Prop where
  many : M^k ≤ P*T.card
  bounds : ∀ d ∈ T, M^k ≤ d ∧ d ≤ (2*M)^k ∧ d.divisors.card ≤ B^k
  back : ∀ d ∈ T, y/d ∈ U ∧ Near (Q*g (y/d)-d*c) E

theorem return_zero (M B : ℕ) (g : ℕ → ℝ) (U : Finset ℕ) (y : ℕ) (hy : y ∈ U) :
    Return M 0 1 1 B 0 g U y (g y) {1} := by
  constructor
  · simp
  · simp
  · intro d hd
    rw [mem_singleton.mp hd,Nat.div_one,Nat.cast_one,sub_self]
    exact ⟨hy,Near.of_abs (by simp)⟩

theorem return_step (M k Q P D q B : ℕ) (E ε : ℝ)
    (f h g : ℕ → ℝ) (S V U : Finset ℕ) (Y : ℕ)
    (hl : Layer Y M D q ε f h S V)
    (hr : ∀ y ∈ V, ∃ T, Return M k Q P B E g U y (h y) T)
    (hm : 0 < M) (hb : 0 < B) (hB : 4*(D:ℝ)*(1+Real.log (2*M)) ≤ B)
    (he : 0 ≤ ε) (y : ℕ) (hy : y ∈ S) :
    ∃ T, Return M (k+1) (q*Q) (2*D*P*B^(k+1)) B
      (q*E+(2*M:ℝ)^k*ε) g U y (f y) T := by
  let L := links M q ε f h V y
  let R := L.filter fun m => m.divisors.card ≤ B
  have hR : M ≤ 2*D*R.card := prune M D B L (filter_subset ..) (hl.deg _ hy) hb hB
  have h₁ (m : ℕ) (hm' : m ∈ R) :
      m ∈ band M ∧ y/m ∈ V ∧ Near (m*f y-q*h (y/m)) ε :=
    mem_filter.mp (mem_filter.mp hm').1
  have hp (m : ℕ) (hm' : m ∈ R) : 0 < m :=
    hm.trans_le (mem_Ico.mp (h₁ m hm').1).1
  choose! W hw using fun m hm' => hr (y/m) (h₁ m hm').2.1
  have hs (d : ℕ) (hd : d ∈ products R W) :
      M^(k+1) ≤ d ∧ d ≤ (2*M)^(k+1) ∧ d.divisors.card ≤ B^(k+1) := by
    obtain ⟨m,hm',n,hn,rfl⟩ := mem_products.mp hd
    obtain ⟨ha,hc⟩ := mem_Ico.mp (h₁ m hm').1
    obtain ⟨hu,hv,hz⟩ := (hw m hm').bounds _ hn
    rw [pow_succ', pow_succ' (2*M), pow_succ' B]
    exact ⟨Nat.mul_le_mul ha hu, Nat.mul_le_mul hc.le hv,
      (divisor_submul m n).trans (Nat.mul_le_mul (mem_filter.mp hm').2 hz)⟩
  refine ⟨products R W,?_,hs,?_⟩
  · rw [pow_succ]
    exact products_many M (2*D) (M^k) P (B^(k+1)) R W hp hR
      (fun m hm' => (hw m hm').many) (fun d hd =>
        ⟨(pow_pos hm _).trans_le (hs _ hd).1,(hs _ hd).2.2⟩)
  · intro d hd
    obtain ⟨m,hm',n,hn,rfl⟩ := mem_products.mp hd
    obtain ⟨hu,hv⟩ := (hw m hm').back n hn
    rw [← Nat.div_div_eq_div_mul]
    refine ⟨hu,?_⟩
    have ht : (n:ℝ) ≤ (2*M:ℝ)^k := by exact_mod_cast ((hw m hm').bounds n hn).2.1
    have hn' := ((hv.scale q).sub ((h₁ m hm').2.2.scale n)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht he))
    convert hn' using 1
    push_cast
    ring

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def Paths (M k B : ℕ) (E : ℝ) (f g : ℕ → ℝ) (S U : Finset ℕ) : Prop :=
  ∃ (Q P : ℕ) (η : ℝ), 0 < Q ∧ Q ≤ B^k ∧ P ≤ (2*B^(k+1))^k ∧
    η ≤ (2*B:ℝ)^k*E ∧ ∀ y ∈ S, ∃ T, Return M k Q P B η g U y (f y) T

theorem paths_zero (M B : ℕ) (E : ℝ) (g : ℕ → ℝ) (U : Finset ℕ) (he : 0 ≤ E) :
    Paths M 0 B E g g U U := by
  exact ⟨1,1,0,by decide,by simp,by simp,by simpa using he,
    fun y hy => ⟨{1},return_zero M B g U y hy⟩⟩

theorem Paths.step {M k B Y D q : ℕ} {E ε : ℝ} {f h g : ℕ → ℝ} {S V U : Finset ℕ}
    (hr : Paths M k B E h g V U) (hl : Layer Y M D q ε f h S V)
    (hm : 0 < M) (hb : 0 < B) (hd : D ≤ B)
    (hB : 4*(D:ℝ)*(1+Real.log (2*M)) ≤ B)
    (he : 0 ≤ ε) (hE : 0 ≤ E) (ht : (2*M:ℝ)^k*ε ≤ E) :
    Paths M (k+1) B E f g S U := by
  obtain ⟨Q,P,η,hq,hQ,hP,hη,hT⟩ := hr
  have hq' := hl.small.trans hd
  refine ⟨q*Q,2*D*P*B^(k+1),q*η+(2*M:ℝ)^k*ε,Nat.mul_pos hl.pos hq,?_,?_,?_,
    return_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hT hm hb hB he⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul hq' hQ
  · rw [show 2*D*P*B^(k+1) = P*(2*B^(k+1)*D) by ring, pow_succ (2*B^(k+1+1))]
    apply Nat.mul_le_mul
    · exact hP.trans (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (Nat.le_succ _))) _)
    · rw [pow_succ B (k+1),← mul_assoc]
      exact Nat.mul_le_mul_left _ hd
  · have hbr : (1:ℝ) ≤ B := by exact_mod_cast hb
    have hq₀ : (q:ℝ) ≤ B := by exact_mod_cast hq'
    have hle : E ≤ B*((2*B:ℝ)^k*E) :=
      (le_mul_of_one_le_left hE (one_le_pow₀ (by linarith only [hbr] : 1 ≤ 2*(B:ℝ)))).trans
        (le_mul_of_one_le_left (by positivity) hbr)
    calc
      _ ≤ B*((2*B:ℝ)^k*E) + B*((2*B:ℝ)^k*E) := add_le_add ((mul_le_mul_of_nonneg_left hη (by positivity)).trans
          (mul_le_mul_of_nonneg_right hq₀ (by positivity))) (ht.trans hle)
      _ = _ := by ring

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def entry (D J : ℕ) : ℕ → ℕ
  | 0 => D
  | i+1 => Layer.loss (budget (entry D J i) J)

noncomputable def tolerance (M D J : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | i+1 => 2 * (precisionGain (entry D J i) J (tolerance M D J ε i) / M)

noncomputable def accuracy (M D J : ℕ) (ε : ℝ) (i : ℕ) :=
  precisionGain (entry D J i) J (tolerance M D J ε i) / M

structure Iterations (M D J B k : ℕ) (ε E : ℝ) : Prop where
  pos : 0 < B
  err : 0 ≤ E
  ready : ∀ i < k, Ready M (entry D J i) J (tolerance M D J ε i)
  bound : ∀ i < k, budget (entry D J i) J ≤ B
  divs : ∀ i < k, 4*(budget (entry D J i) J:ℝ)*(1+Real.log (2*M)) ≤ B
  acc : ∀ i < k, (2*M:ℝ)^i * accuracy M D J ε i ≤ E

theorem tower (X M D J B k : ℕ) (ε E : ℝ) (g : ℕ → ℝ) (U : Finset ℕ)
    (hm : 0 < M) (hx : 0 < X) (hk : 0 < k) (hu : U ⊆ range X)
    (hi : 2*M*X*M^2 ≤ D * incidence (2*M*X) M ε g U)
    (hr : Iterations M D J B k ε E) :
    ∃ (f : ℕ → ℝ) (S : Finset ℕ), S.Nonempty ∧ S ⊆ range ((2*M)^k*X) ∧
      Paths M k B E f g S U := by
  have hp : ∀ i : ℕ, 0 < (2*M)^i*X := fun _ => by positivity
  have run (i : ℕ) (h : i < k) :
      ∃ (f h' : ℕ → ℝ) (S V : Finset ℕ) (q : ℕ), V ⊆ range ((2*M)^i*X) ∧
        Layer (2*M*((2*M)^i*X)) M (budget (entry D J i) J) q
          (accuracy M D J ε i) f h' S V ∧ Paths M i B E h' g V U := by
    induction i with
    | zero =>
      have hz : Ready M D J ε := hr.ready 0 h
      obtain ⟨q,f,S,hl⟩ := lift_once (2*M*X) M D J ε g U hz hi
      rw [pow_zero, one_mul]
      exact ⟨f,g,S,U,q,hu,hl,paths_zero M B E g U hr.err⟩
    | succ i ih =>
      have hi' : i < k := by omega
      obtain ⟨h',h'',V,W,q,hw,hl,ht⟩ := ih hi'
      have he : 0 ≤ accuracy M D J ε i := by
        have := (hr.ready i hi').nonneg
        unfold accuracy precisionGain
        positivity
      have ht' := ht.step hl hm hr.pos (hr.bound i hi') (hr.divs i hi') he hr.err
        (hr.acc i hi')
      have hn : Ready M (Layer.loss (budget (entry D J i) J)) J
          (2 * accuracy M D J ε i) := hr.ready (i+1) h
      obtain ⟨q',f,S,hs⟩ := hl.extend hm (hp i) hw hn
      rw [pow_succ' (2*M),mul_assoc (2*M) ((2*M)^i)]
      exact ⟨f,h',S,V,q',hl.sub,hs,ht'⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨f,h',S,V,q,_,hl,ht⟩ := run k (Nat.lt_succ_self _)
    have he : 0 ≤ accuracy M D J ε k := by
      have := (hr.ready k (Nat.lt_succ_self _)).nonneg
      unfold accuracy precisionGain
      positivity
    have hs : S.Nonempty := by
      by_contra h
      have hh := hl.dense
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero] at hh
      exact (show 0 < 2*M*((2*M)^k*X) by positivity).not_ge hh
    rw [pow_succ' (2*M),mul_assoc (2*M) ((2*M)^k)]
    exact ⟨f,S,hs,hl.sub,ht.step hl hm hr.pos (hr.bound _ (Nat.lt_succ_self _))
      (hr.divs _ (Nat.lt_succ_self _)) he hr.err (hr.acc _ (Nat.lt_succ_self _))⟩

end BilateralAnchor.Linear
