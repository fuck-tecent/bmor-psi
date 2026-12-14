import Mathlib

namespace PrimeComplement

open Filter Topology

def packet (X q r : ℕ) :=
  (Finset.Ioc 0 X).filter (fun p : ℕ => p.Prime ∧ Nat.ModEq q p r)

def usable (X q b a : ℕ) :=
  (Finset.Ioc 0 X).filter (fun p : ℕ => p.Prime ∧ Nat.ModEq q (a+p) b)

theorem uniformAP (q : ℕ) (hq : 0 < q) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ Finset.range q, r.Coprime q →
      ((packet X q r).card:ℝ) * Real.log X ≤ ((q.totient:ℝ)⁻¹+η) * X := by
  let : NeZero q := ⟨hq.ne'⟩
  apply (eventually_all_finset _).mpr
  intro r _
  by_cases hr : r.Coprime q
  · have ap := Nat.tendsto_card_prime_modEq_mul_log_div_atTop hr
    have lim := ap.eventually_lt_const (show (q.totient:ℝ)⁻¹ < (q.totient:ℝ)⁻¹+η by linarith)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually lim,
      eventually_gt_atTop 0] with X hx hX
    intro _
    rw [Nat.floor_natCast, div_lt_iff₀ (by positivity : (0:ℝ) < X)] at hx
    exact hx.le
  · exact Eventually.of_forall fun _ h => False.elim (hr h)

theorem distance_coprime {a b p q : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hbig : q < p) (hm : Nat.ModEq q (a+p) b) :
    Nat.Coprime (Nat.dist a b) q := by
  apply Nat.coprime_of_dvd
  intro d hd hab hdq
  have e : a ≡ b [MOD d] := by
    rcases le_total a b with le|le
    · rw [Nat.dist_eq_sub_of_le le] at hab
      exact (Nat.modEq_iff_dvd' le).mpr hab
    · rw [Nat.dist_eq_sub_of_le_right le] at hab
      exact ((Nat.modEq_iff_dvd' le).mpr hab).symm
  have z : a+p ≡ a+0 [MOD d] := (hm.of_dvd hdq).trans e.symm
  have dd : d ∣ p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' a z)
  have dq := Nat.le_of_dvd hq hdq
  rcases (Nat.dvd_prime hp).mp dd with h|h
  · exact hd.ne_one h
  · omega

theorem single (X q b a : ℕ) (hX : 1 ≤ X) (hq : 0 < q)
    (K : ℝ) (hk : 0 ≤ K)
    (ap : ∀ r ∈ Finset.range q, r.Coprime q →
      ((packet X q r).card:ℝ) * Real.log X ≤ K * X) :
    ((usable X q b a).card:ℝ) * Real.log X ≤
      (q:ℝ) * Real.log X + if Nat.Coprime (Nat.dist a b) q then K * X else 0 := by
  have hl : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  by_cases big : ∃ p ∈ usable X q b a, q < p
  · obtain ⟨p,hp,gt⟩ := big
    obtain ⟨_,pr,hm⟩ := Finset.mem_filter.mp hp
    have co : p.Coprime q := pr.coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt gt) (Nat.le_of_dvd hq hd))
    have cop : (p % q).Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq p q).gcd_eq]
      exact co
    have sub : usable X q b a ⊆ packet X q (p % q) := by
      intro l hh
      obtain ⟨hl',hpr,he⟩ := Finset.mem_filter.mp hh
      have r : l ≡ p [MOD q] := Nat.ModEq.add_left_cancel' a (he.trans hm.symm)
      exact Finset.mem_filter.mpr ⟨hl',hpr,r.trans (Nat.mod_modEq p q).symm⟩
    rw [ite_eq_left (distance_coprime pr hq gt hm)]
    have bound := ap _ (Finset.mem_range.mpr (Nat.mod_lt p hq)) cop
    have sz := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card sub)
    exact (mul_le_mul_of_nonneg_right sz hl).trans
      (bound.trans (le_add_of_nonneg_left (by positivity)))
  · have sub : usable X q b a ⊆ Finset.Ioc 0 q := by
      intro p hp
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1,
        le_of_not_gt fun e => big ⟨p,hp,e⟩⟩
    have sz : (usable X q b a).card ≤ q :=
      (Finset.card_le_card sub).trans (by simp)
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr sz) hl).trans ?_
    exact le_add_of_nonneg_right (by split <;> positivity)

theorem coverage (X q b N : ℕ) (hq : 0 < q) (hb : b < q) (S : Finset ℕ)
    (cover : ∀ n : ℕ, N ≤ n → n ≤ X → ∃ a ∈ S, ∃ p : ℕ, p.Prime ∧ a+p=n) :
    (X:ℝ) / q ≤ (∑ a ∈ S, ((usable X q b a).card:ℝ)) + N + 1 := by
  let I := Finset.Ico N (X/q)
  let f (i : ℕ) := i*q+b
  let T (a : ℕ) := (usable X q b a).image (fun p => a+p)
  have sub : I.image f ⊆ S.biUnion T := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    have low : N ≤ f i := lo.trans ((Nat.le_mul_of_pos_right i hq).trans (Nat.le_add_right _ _))
    have high : f i ≤ X := by
      have v := Nat.mul_le_mul_right q (Nat.succ_le_of_lt up)
      rw [Nat.succ_mul] at v
      exact (Nat.add_le_add_left hb.le _).trans (v.trans (Nat.div_mul_le_self X q))
    obtain ⟨a,ha,p,hp,e⟩ := cover (f i) low high
    refine Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_image.mpr ⟨p,?_,e⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,by omega⟩, hp,?_⟩
    rw [e, Nat.ModEq]
    simp [f,Nat.add_mod]
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e)
  have count : X/q - N ≤ ∑ a ∈ S, (usable X q b a).card := by
    calc
      _ = (I.image f).card := by rw [Finset.card_image_of_injOn inj]; exact (Nat.card_Ico N (X/q)).symm
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ ∑ a ∈ S, (T a).card := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.card_image_le
  have small : X ≤ ((∑ a ∈ S, (usable X q b a).card)+N+1)*q := by
    have up : X/q+1 ≤ (∑ a ∈ S, (usable X q b a).card)+N+1 := by omega
    refine le_trans ?_ (Nat.mul_le_mul_right q up)
    rw [Nat.add_mul, one_mul, Nat.mul_comm (X/q)]
    have := Nat.mod_add_div X q
    have := Nat.mod_lt X hq
    omega
  rw [div_le_iff₀ (by exact_mod_cast hq : 0 < (q:ℝ))]
  exact_mod_cast small

theorem total (X q b : ℕ) (hX : 1 ≤ X) (hq : 0 < q)
    (K : ℝ) (hk : 0 ≤ K)
    (ap : ∀ r ∈ Finset.range q, r.Coprime q →
      ((packet X q r).card:ℝ) * Real.log X ≤ K * X) (S : Finset ℕ) :
    (∑ a ∈ S, ((usable X q b a).card:ℝ)) * Real.log X ≤
      (S.card:ℝ)*q*Real.log X +
      ((S.filter fun a => Nat.Coprime (Nat.dist a b) q).card:ℝ)*(K*X) := by
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun a _ => single X q b a hX hq K hk ap) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_assoc]

theorem conclude (X q f N A D Y L ε η : ℝ)
    (hx : 0 < X) (hq : 0 < q) (hf : 0 < f) (hle : f ≤ q)
    (hl : 0 ≤ L) (he : 0 < ε) (hh : η = ε/(4*f))
    (hs : A ≤ η/q * X) (hN : N+1 ≤ η*X)
    (cov : X/q ≤ Y+N+1) (tot : Y*L ≤ A*q*L + D*((f⁻¹+η)*X)) :
    (f/q-ε)*L ≤ D := by
  have pos : 0 < η := hh.symm ▸ (by positivity : 0 < ε/(4*f))
  have cost : A*q ≤ η*X := by
    rw [← le_div_iff₀ hq, mul_div_right_comm]
    exact hs
  have coeff : (f/q-ε)*(f⁻¹+η)+2*η ≤ 1/q := by
    have c1 : f/q*f⁻¹ = 1/q := by field_simp
    have c2 : ε*f⁻¹ = 4*η := by rw [hh]; field_simp
    have c3 : (f/q-ε) * η ≤ 1 * η :=
      mul_le_mul_of_nonneg_right (by linarith [(div_le_one hq).mpr hle]) pos.le
    linarith only [c1,c2,c3,pos]
  have bot : X/q * L ≤ 2*(η*X*L)+D*((f⁻¹+η)*X) := by
    linarith only [mul_le_mul_of_nonneg_right cov hl,
      mul_le_mul_of_nonneg_right cost hl, mul_le_mul_of_nonneg_right hN hl,tot]
  apply le_of_mul_le_mul_right _ (show 0 < (f⁻¹+η)*X by positivity)
  have c4 := mul_le_mul_of_nonneg_right coeff (mul_nonneg hx.le hl)
  rw [show X/q * L = 1/q * (X*L) by ring] at bot
  linarith only [bot, c4]

end PrimeComplement

open PrimeComplement Filter

theorem Conjectures.Erdos.SparsePrimeComplementUnitClasses : (by
  classical
  exact
    ∀ A : Set ℕ,
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N,
        (((Finset.range (X+1)).filter fun a => a ∈ A).card : ℝ) ≤ ε*X) →
      (∃ N : ℕ, ∀ n ≥ N, ∃ a ∈ A, ∃ p : ℕ, Nat.Prime p ∧ a+p=n) →
      ∀ q : ℕ, 0 < q → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N,
        ∀ b ∈ Finset.range q, ((Nat.totient q : ℝ)/q-ε)*Real.log X ≤
          (((Finset.range (X+1)).filter fun a => a ∈ A ∧ Nat.Coprime (Nat.dist a b) q).card : ℝ)) := by
  classical
  intro A sparse hc q hq ε he
  obtain ⟨N,cover⟩ := hc
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  let η : ℝ := ε / (4 * (q.totient:ℝ))
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨N₀,hs⟩ := sparse (η/q) (by positivity)
  have ht : Tendsto (fun n : ℕ => η*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop pos
  apply eventually_atTop.mp
  filter_upwards [uniformAP q hq η pos, eventually_ge_atTop N₀, eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop ((N:ℝ)+1))] with X hap hx₀ hx hn
  intro b hb
  let S := (Finset.range (X+1)).filter (fun a => a ∈ A)
  have cv (n : ℕ) (low : N ≤ n) (up : n ≤ X) :
      ∃ a ∈ S, ∃ p : ℕ, p.Prime ∧ a+p=n := by
    obtain ⟨a,ha,p,hp,e⟩ := cover n low
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha⟩,p,hp,e⟩
  have tot := total X q b hx hq ((q.totient:ℝ)⁻¹+η) (by positivity) hap S
  have low := coverage X q b N hq (Finset.mem_range.mp hb) S cv
  have hel := conclude (X:ℝ) (q:ℝ) (q.totient:ℝ) N (S.card:ℝ)
    (((S.filter fun a => Nat.Coprime (Nat.dist a b) q).card):ℝ) _ (Real.log X) ε η
    (by exact_mod_cast hx) hq' hf (by exact_mod_cast Nat.totient_le q)
    (Real.log_nonneg (by exact_mod_cast hx)) he rfl (hs X hx₀) hn low tot
  simpa only [S, Finset.filter_filter] using hel
