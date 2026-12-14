import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JMass
/- Adapted from our CenteredJordanProof/Peel and Euler, with reciprocal weights only. -/
open Real Finset
open scoped Classical
noncomputable section
namespace JHarmonic
variable {x p n : ℕ} {s : Finset ℕ}
def g (_x n : ℕ) := (n:ℝ)⁻¹
lemma gn (x n : ℕ) : 0≤g x n := by unfold g; positivity
lemma peel (hp : p.Prime) (_hn : 0<n) (x : ℕ) : (p:ℝ)*g x (p*n) = g x n := by
  have h : (0:ℝ)<p := by exact_mod_cast hp.pos
  unfold g
  rw [Nat.cast_mul,mul_inv,mul_inv_cancel_left₀ h.ne']

def rows (x : ℕ) (s : Finset ℕ) := (Icc 1 x).filter fun n => n.primeFactors ⊆ s
def total (x : ℕ) (s : Finset ℕ) := ∑ n ∈ rows x s, g x n
def hit (x : ℕ) (s : Finset ℕ) (p : ℕ) := ∑ n ∈ (rows x s).filter (p ∣ ·), g x n

lemma excluded (hp : p.Prime) (x : ℕ) (s : Finset ℕ) :
    (rows x s).filter (fun n => ¬p∣n) = rows x (s.erase p) := by
  ext n
  simp only [rows,mem_filter]
  constructor
  · rintro ⟨⟨hn,hs⟩,hd⟩
    exact ⟨hn,fun q hq => mem_erase.mpr ⟨fun eq =>
      hd (eq ▸ (Nat.mem_primeFactors.mp hq).2.1),hs hq⟩⟩
  rintro ⟨hn,hs⟩
  refine ⟨⟨hn,hs.trans (erase_subset _ _)⟩,fun hd => ?_⟩
  exact notMem_erase _ _ (hs (Nat.mem_primeFactors.mpr ⟨hp,hd,by have := (mem_Icc.mp hn).1;omega⟩))

lemma split_total (hp : p.Prime) (x : ℕ) (s : Finset ℕ) :
    hit x s p+total x (s.erase p)=total x s := by
  unfold hit total
  rw [←excluded hp,sum_filter_add_sum_filter_not]

lemma mark (hp : p.Prime) (x : ℕ) (s : Finset ℕ) :
    (p:ℝ)*hit x s p ≤ total x s := by
  let f := g x
  have hf (n : ℕ) : 0≤f n := gn x n
  have h (n : ℕ) (hn : n ∈ (rows x s).filter (p∣·)) :
      n/p ∈ rows x s ∧ p*(n/p)=n ∧ 0<n/p := by
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    have h3 := Nat.div_pos (Nat.le_of_dvd h1 hd) hp.pos
    have h4 := Nat.mul_div_cancel' hd
    have hd' : n/p∣n := ⟨p,by rw [Nat.mul_comm,h4]⟩
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,(Nat.div_le_self _ _).trans h2⟩,
      (Nat.primeFactors_mono hd' (by omega)).trans hs⟩,h4,h3⟩
  rw [hit,mul_sum]
  apply le_trans (b:=∑ n ∈ rows x s, f n)
  · apply sum_le_sum_of_injOn (fun n => n/p)
    · intro i hi j hj e
      exact (h i hi).2.1.symm.trans ((congrArg (p*·) e).trans (h j hj).2.1)
    · intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      exact (h n hn).1
    · intro n hn
      have e := peel hp (h n hn).2.2 x
      rw [(h n hn).2.1] at e

      exact e.le
    exact fun n _ _ => hf n
  exact le_rfl

def base (p : ℕ) := 1-1/(p:ℝ)
lemma lower (hp : p.Prime) : 1/2 ≤ base p := by
  have hu : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ)<p := by linarith
  unfold base
  field_simp
  linarith

lemma cascade (x : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    total x s * ∏ p ∈ s, base p ≤ 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : rows x ∅ ⊆ {1} := by
      intro n hn
      obtain ⟨hn,he⟩ := mem_filter.mp hn
      have h1 := (mem_Icc.mp hn).1
      have hn1 : n = 1 := by
        by_contra h'
        exact notMem_empty _ (he (Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime h',Nat.minFac_dvd _,by omega⟩))
      exact mem_singleton.mpr hn1
    rw [prod_empty,mul_one]
    exact (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => gn x i)).trans_eq (by simp [g])
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have h1 := mark hp x (insert p s)
    have h2 := split_total hp x (insert p s)
    rw [erase_insert h] at h2
    have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
    have h3 : total x (insert p s)*base p ≤ total x s := by
      unfold base
      field_simp
      nlinarith only [h1,congrArg ((p:ℝ)*·) h2]
    rw [prod_insert h,←mul_assoc]
    apply le_trans _ (ih (fun q hq => hs q (mem_insert_of_mem hq)))
    exact mul_le_mul_of_nonneg_right h3 (prod_nonneg fun q hq =>
      (by norm_num : (0:ℝ)≤1/2).trans (lower (hs q (mem_insert_of_mem hq))))

lemma all (x : ℕ) : ((harmonic x):ℝ)*(∏ p ∈ x.primesLE, base p) ≤ 1 := by
  have hr : rows x x.primesLE=Icc 1 x := by
    apply filter_true_of_mem
    intro i hi p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (mem_Icc.mp hi).1
      (Nat.mem_primeFactors.mp hp).2.1).trans (mem_Icc.mp hi).2, Nat.prime_of_mem_primeFactors hp⟩
  have he := cascade x x.primesLE (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simpa only [total,hr,harmonic_eq_sum_Icc,g,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using he

end JHarmonic
namespace JT
open JHarmonic

lemma base_pool {y : ℝ} (hy : 0<y) : (∏ p ∈ pool y,base p) ≤ 32/y := by
  let x := ⌊exp y⌋₊
  let T := x.primesLE.filter (fun p => ¬5≤p)
  have ht : T⊆range 5 := fun p hp => mem_range.mpr (lt_of_not_ge (mem_filter.mp hp).2)
  have hb : T.card ≤ 5 := (card_le_card ht).trans_eq (card_range _)
  have hc : (1:ℝ) ≤ 32 * ∏ p ∈ T, base p := by
    have hl : (1/2:ℝ)^5 ≤ (1/2:ℝ)^T.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    have h : (1/2:ℝ)^T.card ≤ ∏ p ∈ T,base p := by
      rw [←prod_const]
      exact prod_le_prod₀ (fun _ _ => by norm_num) fun p hp =>
        lower (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    linarith only [hl,h]
  have hm := JHarmonic.all x
  rw [←prod_filter_mul_prod_filter_not x.primesLE (fun p => 5≤p)] at hm
  have hq := log_le_harmonic_floor (exp y) (exp_pos _).le
  rw [log_exp] at hq
  have hp : 0≤ ∏ p ∈ pool y,base p := prod_nonneg fun p hp =>
    (by norm_num : (0:ℝ)≤1/2).trans (lower (RootPrime.valid _ p hp).1)
  rw [le_div_iff₀ hy]
  apply le_trans (mul_le_mul_of_nonneg_left hq hp)
  apply le_trans (le_mul_of_one_le_right (mul_nonneg hp (hy.le.trans hq)) hc)
  change _*((∏ p ∈ pool y,base p)*∏ p ∈ T,base p)≤1 at hm
  linarith only [hm]

end JT
