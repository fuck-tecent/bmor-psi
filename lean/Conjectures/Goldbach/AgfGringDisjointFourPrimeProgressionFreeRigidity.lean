import Mathlib
import Conjectures.Goldbach.OddPrimeInterpolation

/- The repair, sieve and Fourier comparison are from OddPrimeInterpolation.
   The walk and estimates below adapt its arguments to count triples
   outside an arbitrary set of fourteen forbidden starting points. -/
namespace FreeFour
open Finset Filter OddRepair OddPrimeTransfer OddSieve PolynomialTransfer
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc GoldbachMajorArc.Polylog
open scoped Classical Topology
noncomputable section
variable {H : Type} [AddCommGroup H]

def Strict (g : ℕ → H) : Prop :=
  ∀ a b c d : ℕ, OddP a → OddP b → OddP c → OddP d →
    a < b → b < c → c < d → b-a ≠ c-b → a+d = b+c → g a + g d = g b + g c

def Rich (d : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ 14 → ∃ z ∉ S, OddP z ∧ OddP (z+6*d)

def Many (a b : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.card ≤ 14 →
    ∃ z ∉ S, OddP z ∧ OddP (z+6*a) ∧ OddP (z+6*(a+b))

def row (N a : ℕ) := (range (N+1)).filter fun b => ¬ Many a b

def avoid (p d : ℕ) : Finset ℕ :=
  [p,p+3*d,p-3*d,p+6*d,p-6*d,p+12*d,p-12*d].toFinset

lemma avoid_card (p d : ℕ) : (avoid p d).card ≤ 7 :=
  List.toFinset_card_le _

lemma compare (g : ℕ → H) (hg : Strict g) {p z d : ℕ}
    (hp : OddP p) (hq : OddP (p+6*d)) (hz : OddP z) (hw : OddP (z+6*d))
    (hne : z ∉ avoid p d) :
    g (p+6*d) - g p = g (z+6*d) - g z := by
  by_cases hd : d = 0
  · simp [hd]
  simp [avoid] at hne
  rw [sub_eq_sub_iff_add_eq_add]
  rcases lt_or_ge p z with h|h
  · rw [add_comm, add_comm (g (z+6*d))]
    by_cases hlt : z < p+6*d
    · exact (hg p z (p+6*d) (z+6*d) hp hz hq hw h hlt (by omega) (by omega) (by omega)).symm
    · rw [add_comm (g z)]
      exact (hg p (p+6*d) z (z+6*d) hp hq hz hw (by omega) (by omega)
        (by omega) (by omega) (by omega)).symm
  · rw [add_comm]
    by_cases hlt : p < z+6*d
    · rw [add_comm (g (z+6*d))]
      exact hg z p (z+6*d) (p+6*d) hz hp hw hq (by omega) hlt
        (by omega) (by omega) (by omega)
    · exact hg z (z+6*d) p (p+6*d) hz hw hp hq (by omega) (by omega)
        (by omega) (by omega) (by omega)

lemma at_gap (g : ℕ → H) (hg : Strict g) {p d : ℕ}
    (hr : Rich d) (hp : OddP p) (hq : OddP (p+6*d)) :
    diff6 g d = g (p+6*d) - g p := by
  have hx : ∃ z : ℕ, OddP z ∧ OddP (z+6*d) := ⟨p,hp,hq⟩
  let y := Classical.choose hx
  have hy : OddP y ∧ OddP (y+6*d) := Classical.choose_spec hx
  obtain ⟨z,hz,hz₁,hz₂⟩ := hr (avoid y d ∪ avoid p d)
    ((card_union_le _ _).trans (Nat.add_le_add (avoid_card y d) (avoid_card p d)))
  rw [diff6, dite_eq_left hx]
  exact (compare g hg hy.1 hy.2 hz₁ hz₂ (fun h => hz (mem_union_left _ h))).trans
    (compare g hg hp hq hz₁ hz₂ (fun h => hz (mem_union_right _ h))).symm

def marked (g : ℕ → H) (x : ℕ) : H × ℤ :=
  (diff6 g x, if Rich x then 0 else 1)

lemma add_marked (g : ℕ → H) (hg : Strict g) {a b : ℕ} (ht : Many a b) :
    marked g (a+b) = marked g a + marked g b := by
  have ra : Rich a := by
    intro S hS
    obtain ⟨p,hp,h,q,_⟩ := ht S hS
    exact ⟨p,hp,h,q⟩
  have rb : Rich b := by
    intro S hS
    obtain ⟨p,hp,_,q,r⟩ := ht (forbid S (6*a)) ((forbid_le _ _).trans hS)
    refine ⟨p+6*a, by rw [Nat.add_comm]; exact skip hp, q, ?_⟩
    rwa [show p+6*a+6*b=p+6*(a+b) by omega]
  have rab : Rich (a+b) := by
    intro S hS
    obtain ⟨p,hp,h,_,r⟩ := ht S hS
    exact ⟨p,hp,h,r⟩
  obtain ⟨p,_,hp,hq,hr⟩ := ht ∅ (by simp)
  have he : p+6*a+6*b=p+6*(a+b) := by omega
  have hw : OddP (p+6*a+6*b) := by rwa [he]
  ext
  · simp only [marked, Prod.fst_add, at_gap g hg rab hp hr, at_gap g hg ra hp hq,
      at_gap g hg rb hq hw, he]
    abel
  · simp [marked,ra,rb,rab]

lemma linear (g : ℕ → H) (hg : Strict g) {N r : ℕ}
    (hr : 128*r ≤ N) (herr : (∑ a ∈ range (N+1), (row N a).card) ≤ N*r) :
    ∃ c : H, ∃ P : Finset ℕ, P.card ≤ 8*r ∧
      ∀ x ≤ N/4, 2 ≤ x → x ∉ P → Rich x ∧ diff6 g x = x • c := by
  have hsum : (∑ a ∈ range (N+1), (misses (marked g) N a).card) ≤ N*r := by
    refine le_trans (sum_le_sum fun a _ => card_le_card ?_) herr
    intro b hb
    simp only [misses, mem_filter] at hb
    obtain ⟨h,h'⟩ := hb
    exact mem_filter.mpr ⟨h,fun ht => h' (add_marked g hg ht)⟩
  obtain ⟨c,P,hP,hl⟩ := repair _ hr hsum
  refine ⟨c.1,P,hP,fun x hx h2 h => ⟨?_,congrArg Prod.fst (hl x hx h)⟩⟩
  by_contra hn
  have e := congrArg Prod.snd (hl x hx h)
  change (if Rich x then (0:ℤ) else 1) = x • c.2 at e
  rw [ite_eq_right hn, nsmul_eq_mul] at e
  have hd : (x : ℤ) ∣ 1 := ⟨_, e⟩
  have : x ∣ 1 := by exact_mod_cast hd
  have := Nat.le_of_dvd (by decide : 0 < 1) this
  omega

lemma walk (g : ℕ → H) (hg : Strict g)
    {K N r : ℕ} {c : H} {P : Finset ℕ}
    (hP : P.card ≤ 8*r)
    (hlin : ∀ x ≤ N/4, 2 ≤ x → x ∉ P → Rich x ∧ diff6 g x = x • c)
    (p a d : ℕ) (hp : OddP p) (ha : OddP a)
    (hpK : p + 12 ≤ K) (hpa : p = a + 6*d)
    (hmany : 16*r < (classPrimes K N a).card) :
    g p = g a + d • c := by
  classical
  let W : ℕ → Finset ℕ := fun x => P.image (fun i => x + 6*i)
  have hW (x : ℕ) : (W x).card ≤ P.card := card_image_le
  have ex : ∃ t ∈ classPrimes K N a, t ∉ W p ∪ W a := by
    by_contra! h
    have hsub : classPrimes K N a ⊆ W p ∪ W a := fun t ht => h t ht
    have hle := card_le_card hsub
    have huni := card_union_le (W p) (W a)
    have hp' := hW p
    have ha' := hW a
    omega
  obtain ⟨t,ht,htbad⟩ := ex
  obtain ⟨htI,htprime,htmod⟩ := mem_filter.mp ht
  obtain ⟨htK,htN⟩ := mem_Icc.mp htI
  let m := t/6 - (a/6+d)
  have htp : t = p + 6*m := by
    have hdivt := Nat.mod_add_div t 6
    have hdiva := Nat.mod_add_div a 6
    dsimp [m]
    omega
  have hta : t = a + 6*(d+m) := by omega
  have hto : Odd t := by
    obtain ⟨k,hk⟩ := hp.2
    exact ⟨k + 3*m, by omega⟩
  have htOP : OddP t := ⟨htprime,hto⟩
  have hmP : m ∉ P := by
    intro hm
    apply htbad
    exact mem_union.mpr (Or.inl (mem_image.mpr ⟨m,hm,htp.symm⟩))
  have hdmP : d+m ∉ P := by
    intro hdm
    apply htbad
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨d+m,hdm,hta.symm⟩))
  have hmt : OddP (p + 6*m) := by rwa [← htp]
  have hdmt : OddP (a + 6*(d+m)) := by rwa [← hta]
  have ep : g t - g p = m • c := by
    have e := at_gap g hg (hlin m (by omega) (by omega) hmP).1 hp hmt
    rw [← htp] at e
    exact e.symm.trans ((hlin m (by omega) (by omega) hmP).2)
  have ea : g t - g a = d • c + m • c := by
    have e := at_gap g hg (hlin (d+m) (by omega) (by omega) hdmP).1 ha hdmt
    rw [← hta] at e
    rw [← e, (hlin (d+m) (by omega) (by omega) hdmP).2, add_nsmul]
  calc
    g p = g a + ((g t - g a) - (g t - g p)) := by abel
    _ = _ := by rw [ea,ep]; abel

lemma anchors (g : ℕ → H) (hg : Strict g) (c : H)
    (h11 : g 11 = g 5 + c) :
    g 7 = g 3 + (2:ℕ) • (g 5 - g 3) ∧
    c = (3:ℕ) • (g 5 - g 3) := by
  have p13 : OddP 13 := ⟨Nat.prime_iff.mp (by decide), ⟨6,rfl⟩⟩
  have p17 : OddP 17 := ⟨Nat.prime_iff.mp (by decide), ⟨8,rfl⟩⟩
  have e7 : g 3 + g 7 = g 5 + g 5 := by
    have h1 := hg 3 5 11 13 oddP_three oddP_five oddP_eleven p13
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 := hg 5 7 11 13 oddP_five oddP_seven oddP_eleven p13
      (by decide) (by decide) (by decide) (by decide) (by decide)
    calc
      _ = (g 3 + g 13) + (g 7 + g 11) - (g 13 + g 11) := by abel
      _ = _ := by rw [h1, ← h2]; abel
  have e11 : g 3 + g 11 = g 7 + g 7 := by
    have h1 := hg 3 7 13 17 oddP_three oddP_seven p13 p17
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h2 := hg 7 11 13 17 oddP_seven oddP_eleven p13 p17
      (by decide) (by decide) (by decide) (by decide) (by decide)
    calc
      _ = (g 3 + g 17) + (g 11 + g 13) - (g 17 + g 13) := by abel
      _ = _ := by rw [h1, ← h2]; abel
  have h7 : g 7 = g 3 + (2:ℕ) • (g 5 - g 3) := by
    calc
      g 7 = (g 3 + g 7) - g 3 := by abel
      _ = _ := by rw [e7]; abel
  refine ⟨h7, ?_⟩
  calc
    c = (g 3 + g 11) - (g 3 + g 5) := by rw [h11]; abel
    _ = _ := by rw [e11,h7]; abel

theorem obtain_supply
    (hbad : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (row N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4) :
    ∀ K : ℕ, ∃ N r : ℕ, K ≤ N ∧ 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (row N a).card) ≤ N*r ∧
      16*r < (classPrimes K N 5).card ∧ 16*r < (classPrimes K N 7).card := by
  intro K
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hratio : Tendsto
      (fun N : ℕ => (Real.log N)^2 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall := hratio.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  suffices h : ∀ᶠ N : ℕ in atTop, ∃ r : ℕ, K ≤ N ∧ 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (row N a).card) ≤ N*r ∧
      16*r < (classPrimes K N 5).card ∧
      16*r < (classPrimes K N 7).card by
    exact h.exists
  filter_upwards [hbad, OddSieve.tiny_classes 2,
    eventually_ge_atTop (8 : ℕ), eventually_ge_atTop (4*K),
    hlog.eventually_ge_atTop 128, hsmall] with N hb hc h8 hK hL hs
  change (128 : ℝ) ≤ Real.log N at hL
  change (Real.log N)^2 / (N : ℝ) < 1 at hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlarge : (Real.log N)^2 < (N : ℝ) := (div_lt_one hn).mp hs
  let r := ⌊(N : ℝ)/(Real.log N)^2⌋₊
  have hb' : 128*r ≤ N ∧
      (∑ a ∈ range (N+1), (row N a).card) ≤ N*r ∧
      (r : ℝ) * (Real.log N)^2 ≤ N :=
    floor_budget hn hL hlarge hb
  have hcut := six_le_cutoff h8
  have many (a : ℕ) (ha : (a % 6).Coprime 6) :
      16*r < (classPrimes K N a).card := by
    apply class_many6 (K:=K) (N:=N) (r:=r) (a:=a)
      hK hn hL hb'.2.2 ha
    · exact hc 6 (a % 6) (N+1) (by decide) hcut
        (Nat.mod_lt _ (by decide)) le_rfl
    · exact hc 6 (a % 6) K (by decide) hcut
        (Nat.mod_lt _ (by decide)) (by omega)
  exact ⟨r,by omega,hb'.1,hb'.2.1,
    many 5 (by decide),many 7 (by decide)⟩

lemma sparse {N a b : ℕ} {f : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (ha : a ≤ N) (hb : b ≤ N)
    (hf : ∀ k, f k ≠ 0 → Nat.Prime k)
    (hf2 : ∀ k ≤ 24*N, (f k)^2 ≤ L^2)
    (ht : ¬ Many a b) :
    tr3 (pad24 N f) (pad24 N f) (pad24 N f)
      (sam6 (64*N+1) (a,b)).1 (sam6 (64*N+1) (a,b)).2 ≤
      15 * L^3 / ((64*N+1 : ℕ) : ℝ) := by
  rw [pad24_tr3_exact N f ha hb]
  unfold Many at ht
  push Not at ht
  obtain ⟨S,hS,hs⟩ := ht
  let T : Finset ℕ := insert 2 S
  have hT : T.card ≤ 15 := (card_insert_le _ _).trans (by omega)
  have pcut (k : ℕ) (hk : cut24 N f k ≠ 0) : k.Prime := by
    apply hf
    intro h
    exact hk (by simp [cut24,h])
  have hcut (k : ℕ) : |cut24 N f k| ≤ L := by
    unfold cut24
    split
    · rename_i hk
      exact abs_le_of_sq_le_sq (hf2 k hk) hL.le
    · simpa using hL.le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ k ∈ range (24*N+1), if k ∈ T then L^3 else 0 := by
      refine sum_le_sum fun k _ => ?_
      split
      · refine (le_abs_self _).trans ?_
        rw [abs_mul,abs_mul,pow_succ,sq]
        exact mul_le_mul (mul_le_mul (hcut k) (hcut _) (abs_nonneg _) hL.le)
          (hcut _) (abs_nonneg _) (by positivity)
      · rename_i hn
        have hn' := not_or.mp (mt mem_insert.mpr hn)
        by_cases h₀ : cut24 N f k = 0
        · simp [h₀]
        by_cases h₁ : cut24 N f (k+6*a) = 0
        · simp [h₁]
        by_cases h₂ : cut24 N f (k+6*(a+b)) = 0
        · simp [h₂]
        have p := pcut k h₀
        have q := pcut _ h₁
        have r := pcut _ h₂
        have h3 := p.two_le
        exact (hs k hn'.2 ⟨p.prime,p.odd_of_ne_two hn'.1⟩
          ⟨q.prime,q.odd_of_ne_two (by omega)⟩ ⟨r.prime,r.odd_of_ne_two (by omega)⟩).elim
    _ ≤ 15 * L^3 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card (show ((range (24*N+1)).filter fun k => k ∈ T) ⊆ T from
        fun k h => (mem_filter.mp h).2)).trans hT

theorem count_sparse (N : ℕ) (f g : ℕ → ℝ) (D A L : ℝ)
    (hfourier : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ k ∈ range (24*N+1),
        ((f k - g k : ℝ) : ℂ) *
          GoldbachMajorArc.phase ((k : ℝ) * θ)‖ ≤ D)
    (hf : ∀ k, f k ≠ 0 → Nat.Prime k)
    (hg : ∀ k, 0 ≤ g k)
    (hf2 : ∀ k ≤ 24*N, (f k)^2 ≤ L^2)
    (hg2 : ∀ k ≤ 24*N, (g k)^2 ≤ L^2)
    (hmodel : ∀ a b : ℕ,
      A ≤ ∑ k ∈ range N, g k * g (k+6*a) * g (k+6*(a+b)))
    (hL : 0 < L) (hsmall : 15*L^3 ≤ A/2) (hA : 0 ≤ A) :
    ((∑ a ∈ range (N+1),
        (row N a).card : ℕ) : ℝ) *
      (A / 2 / ((64*N+1 : ℕ) : ℝ))^2 ≤
    9 * (D / ((64*N+1 : ℕ) : ℝ))^2 *
      (L^2)^2 * ((64*N+1 : ℕ) : ℝ)^2 := by
  have hs : ∀ p ∈ range (N+1) ×ˢ range (N+1),
      6*(p.1+p.2) < 64*N+1 := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ := mem_range.mp hp₁
    have h₂ := mem_range.mp hp₂
    omega
  have htr := transfer_sample6 (pad24 N f) (pad24 N g)
    (pad24_fourier_le N f g hfourier)
    (pad24_square_bound N f L hf2)
    (pad24_square_bound N g L hg2)
    (range (N+1) ×ˢ range (N+1)) hs
  refine le_trans ?_ htr
  rw [Finset.sum_product, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : a ≤ N := Nat.le_of_lt_succ (mem_range.mp ha)
  calc
    _ = ∑ b ∈ range (N+1),
        if ¬ Many a b then
          (A / 2 / ((64*N+1 : ℕ) : ℝ))^2 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hb' : b ≤ N := Nat.le_of_lt_succ (mem_range.mp hb)
      split
      · rename_i ht
        have hi := sparse hL ha' hb' hf hf2 ht
        have lo := pad24_tr3_lower N g ha' hb' hg (hmodel a b)
        rw [← neg_sq (_ - _), neg_sub]
        apply pow_le_pow_left₀ (by positivity)
        have hs' := div_le_div_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) (64*N+1))
        have he : A / 2 / ((64*N+1 : ℕ) : ℝ) + A / 2 / ((64*N+1 : ℕ) : ℝ) =
            A / ((64*N+1 : ℕ) : ℝ) := by ring
        linarith only [hi,lo,hs',he]
      · exact sq_nonneg _

lemma budget {A n L M : ℝ} (hn : 0 < n) (hM : 0 < M)
    (hm : M ≤ 65*n) (hl : 100000 ≤ L)
    (h : A*(n/L^12/M)^2 ≤ 36*(24*n/L^20/M)^2*(L^2)^2*M^2) :
    A ≤ n^2/L^4 := by
  have hl0 : 0 < L := by linarith
  have hb : 36*24^2*M^2 ≤ n^2*L^8 := by
    calc
      _ ≤ 36*24^2*(65*n)^2 := by gcongr
      _ = n^2 * 87609600 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact le_trans (by norm_num : (87609600:ℝ) ≤ 100000^8)
          (pow_le_pow_left₀ (by norm_num) hl 8)
  apply le_of_mul_le_mul_right _ (show 0 < (n/L^12/M)^2 by positivity)
  refine h.trans ?_
  calc
    _ = (36*24^2*M^2)*(n^2/(L^36*M^2)) := by field_simp
    _ ≤ (n^2*L^8)*(n^2/(L^36*M^2)) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

theorem many_triples : ∀ᶠ N : ℕ in atTop,
      ((∑ a ∈ range (N+1), (row N a).card : ℕ) : ℝ)
        ≤ (N : ℝ)^2 / (Real.log N)^4 := by
  have ht : Tendsto (fun N : ℕ => 24*N) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by dsimp;omega) tendsto_id
  have hratio : Tendsto
      (fun n : ℕ => (Real.log n)^15 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 15 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hsmall := ht.eventually (hratio.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/720)))
  filter_upwards [hsmall,eventually_ge_atTop (2:ℕ),ht.eventually room_at,ht.eventually all_circle]
    with N hsm hN h he
  let X := 24*N
  let Q := cutoff 64 X
  let L := Real.log X
  let f := fun k => rho (ps Q) * primeWeight k
  have hL : 1 ≤ L := h.hl
  have hl0 : 0 < L := h.pl
  have hn : (0:ℝ)<N := by positivity
  have f0 (k : ℕ) (hk : f k ≠ 0) : Nat.Prime k := by
    by_contra hnk
    exact hk (by simp [f,primeWeight,hnk])
  have g0 (k : ℕ) : 0 ≤ weight Q k := by unfold weight; split <;> norm_num
  have f2 (k : ℕ) (hk : k ≤ 24*N) : (f k)^2 ≤ L^2 := by
    by_cases hp : k.Prime
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hp.one_le
      have hk0 : (0:ℝ) < k := by linarith
      have hlog := Real.log_nonneg hk1
      simp only [f,primeWeight,hp,ite_true]
      apply pow_le_pow_left₀ (mul_nonneg (rho_bound Q).1.le hlog)
      exact (mul_le_of_le_one_left hlog (rho_bound Q).2).trans
        (Real.log_le_log hk0 (by exact_mod_cast hk))
    · simpa [f,primeWeight,hp] using sq_nonneg L
  have g2 (k : ℕ) (_ : k ≤ 24*N) : (weight Q k)^2 ≤ L^2 := by
    exact pow_le_pow_left₀ (g0 k) (le_trans (by unfold weight; split <;> norm_num) hL) _
  have hbudget : 15*L^3 ≤ (N:ℝ)/L^12/2 := by
    change L^15 / (X:ℝ) < 1/720 at hsm
    have hx : (0:ℝ) < X := by unfold X; positivity
    have hq := (div_lt_div_iff₀ hx (by norm_num : (0:ℝ) < 720)).mp hsm
    rw [show (X:ℝ) = 24*(N:ℝ) by simp [X]] at hq
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), le_div_iff₀ (by positivity)]
    linarith only [hq]
  have hh := count_sparse N f (weight Q) ((X:ℝ)/L^20) ((N:ℝ)/L^12) L
    he f0 g0 f2 g2 (three_mass h) hl0 hbudget (by positivity)
  have hnlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hxlog : Real.log N ≤ L := Real.log_le_log hn
    (by exact_mod_cast (show N ≤ X by unfold X;omega))
  refine le_trans (b:=(N:ℝ)^2/L^4) ?_
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hnlog.le hxlog _))
  apply budget (L:=L) hn (M:=((64*N+1:ℕ):ℝ)) (by positivity) _ h.large
  · have e : (X:ℝ) = 24*(N:ℝ) := by simp [X]
    rw [e] at hh
    rw [div_right_comm _ (2:ℝ) (↑(64*N+1 : ℕ) : ℝ)] at hh
    linarith only [hh]
  · exact_mod_cast (show 64*N+1 ≤ 65*N by omega)

lemma conclude (g : ℕ → H) (hg : Strict g) (p : ℕ) (hp : Prime p) (ho : Odd p) :
    g p = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3) := by
  have hs := obtain_supply many_triples
  have hpOP : OddP p := ⟨hp,ho⟩
  by_cases heq : p = 3
  · subst p
    norm_num
  obtain ⟨N,r,hN,hr,herr,h5many,h7many⟩ := hs (p+24)
  obtain ⟨c,P,hP,hlin⟩ := linear g hg hr herr
  have h11 : g 11 = g 5 + c := by
    simpa only [one_nsmul] using
      (walk g hg (K:=p+24) hP hlin 11 5 1
        oddP_eleven oddP_five (by omega) (by omega) h5many)
  obtain ⟨h7,hc⟩ := anchors g hg c h11
  have hpNat : Nat.Prime p := Nat.prime_iff.mpr hp
  have hp2 := hpNat.two_le
  have hn3 : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hpNat).mp hd with h | h <;> omega
  have hmod3 : p % 3 ≠ 0 := by
    intro h
    exact hn3 (Nat.dvd_of_mod_eq_zero h)
  have hdiv := Nat.mod_add_div p 6
  have hclass : p % 6 = 5 ∨ p % 6 = 1 := by
    obtain ⟨k,hk⟩ := ho
    have hn : p % 6 ≠ 3 := by
      intro h
      exact hn3 ⟨2*(p/6)+1, by omega⟩
    omega
  rcases hclass with h5 | h1
  · let d := p/6
    have hpd : p = 5 + 6*d := by dsimp [d]; omega
    have hw : g p = g 5 + d • c :=
      walk g hg (K:=p+24) hP hlin p 5 d hpOP oddP_five
        (by omega) hpd h5many
    have he : ((p:ℤ)-3)/2 = ((1+3*d : ℕ) : ℤ) := by omega
    rw [he, natCast_zsmul, add_nsmul, one_nsmul, mul_nsmul, ← hc, hw]
    abel
  · let d := p/6-1
    have hpd : p = 7 + 6*d := by dsimp [d]; omega
    have hw : g p = g 7 + d • c :=
      walk g hg (K:=p+24) hP hlin p 7 d hpOP oddP_seven
        (by omega) hpd h7many
    have he : ((p:ℤ)-3)/2 = ((2+3*d : ℕ) : ℤ) := by omega
    rw [he, natCast_zsmul, add_nsmul, mul_nsmul, ← hc, hw, h7]
    abel


end
end FreeFour


theorem Conjectures.Goldbach.AgfGringDisjointFourPrimeProgressionFreeRigidity : (by
  classical
  exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
    (∀ p₁ p₂ p₃ p₄ : ℕ,
      p₁.Prime → p₂.Prime → p₃.Prime → p₄.Prime →
      Odd p₁ → Odd p₂ → Odd p₃ → Odd p₄ →
      p₁ < p₂ → p₂ < p₃ → p₃ < p₄ →
      p₂ - p₁ ≠ p₃ - p₂ →
      p₁ + p₄ = p₂ + p₃ →
      g p₁ + g p₄ = g p₂ + g p₃) →
    ∀ p : ℕ, p.Prime → Odd p →
      g p = g 3 + ((p - 3) / 2) • (g 5 - g 3)) := by
  intro H _ g h p hp ho
  have hg : FreeFour.Strict g := by
    intro a b c d ha hb hc hd
    exact h a b c d (Nat.prime_iff.mpr ha.1) (Nat.prime_iff.mpr hb.1)
      (Nat.prime_iff.mpr hc.1) (Nat.prime_iff.mpr hd.1) ha.2 hb.2 hc.2 hd.2
  have e := FreeFour.conclude g hg p hp.prime ho
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  rwa [show ((p : ℤ) - 3) / 2 = (((p-3)/2 : ℕ) : ℤ) by omega, natCast_zsmul] at e
