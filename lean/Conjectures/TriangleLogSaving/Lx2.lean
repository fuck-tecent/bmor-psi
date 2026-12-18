import Mathlib

/- A finite computation for degrees 2 through 6, and a summable
   divisor bound for the increments from degree 7 onwards. -/
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
namespace LxMean
noncomputable section
abbrev F := ZMod 2
abbrev P := Polynomial F
def mon (n : ℕ) := (Finset.univ : Finset (Fin n → F)).image fun a =>
 (X:P)^n + Polynomial.ofFn n a
def S (j : ℕ) := (mon j).filter Irreducible
def r (j : ℕ) := 2^j-1
def hits (j h : ℕ) := (S j).filter (fun f => f ∣ (X:P)^h-1)

lemma monicF {f : P} (hf : f ≠ 0) : f.Monic := by
  have h : ∀ a : F, a ≠ 0 → a = 1 := by decide
  exact h _ (leadingCoeff_ne_zero.mpr hf)

local instance : Subsingleton Pˣ := by
  refine ⟨fun a b => Units.ext ?_⟩
  have hh (u : Pˣ) : (u:P) = 1 :=
    eq_one_of_monic_natDegree_zero (monicF u.ne_zero) (natDegree_eq_zero_of_isUnit u.isUnit)
  rw [hh a,hh b]

lemma memS {j : ℕ} (hj : 0 < j) {f : P} :
    f ∈ S j ↔ Irreducible f ∧ f.natDegree = j := by
  simp only [S,mem_filter,mon,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    refine ⟨h,?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]
    exact ofFn_natDegree_lt hj a
  · rintro ⟨h,e⟩
    have d : IsMonicOfDegree f j := ⟨e,monicF h.ne_zero⟩
    obtain ⟨g,eq,hg⟩ := d.exists_natDegree_lt hj.ne'
    exact ⟨⟨toFn j g,by rw [ofFn_comp_toFn_eq_id_of_natDegree_lt hg,eq]⟩,h⟩

lemma card_formula {j : ℕ} (hj : 0 < j) :
    ∑ i ∈ j.divisors, i * (S i).card = 2^j := by
  let f : P := X^(2^j)-X
  have he : 1 < (2:ℕ)^j := Nat.one_lt_pow hj.ne' (by decide)
  have hf : f ≠ 0 := X_pow_sub_X_ne_zero he
  have sep : f.Separable := by
    have hz : ((2:ℕ)^j : F) = 0 := by
      rw [Nat.cast_ofNat,show (2:F) = 0 by decide, zero_pow hj.ne']
    unfold Polynomial.Separable f
    rw [map_sub,derivative_X_pow,derivative_X, Nat.cast_pow,hz]
    simp
    exact ⟨0,-1,by ring⟩
  let T := (normalizedFactors f).toFinset
  have ht (g : P) : g ∈ T ↔ Irreducible g ∧ g.natDegree ∣ j := by
    rw [show T = _ from rfl, Multiset.mem_toFinset,mem_normalizedFactors_iff hf]
    have hd : Nat.card F = 2 := by simp [F]
    constructor
    · rintro ⟨hg, dvd⟩
      refine ⟨hg.irreducible,hg.irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr ?_⟩
      rw [hd]; exact dvd
    · rintro ⟨hg,dvd⟩
      exact ⟨hg.prime, by simpa [hd,f] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd⟩
  have hmem : ∀ g ∈ T, g.natDegree ∈ j.divisors := fun g hg =>
    Nat.mem_divisors.mpr ⟨((ht g).mp hg).2,hj.ne'⟩
  have hsum := sum_fiberwise_of_maps_to (g := fun g : P => g.natDegree) hmem (fun g => g.natDegree)
  calc
    _ = ∑ i ∈ j.divisors, ∑ g ∈ T with g.natDegree = i, g.natDegree := by
      apply sum_congr rfl
      intro i hi
      have hi' := Nat.pos_of_mem_divisors hi
      have heq : (T.filter (fun g => g.natDegree = i)) = S i := by
        ext g
        rw [mem_filter,ht,memS hi']
        have := Nat.dvd_of_mem_divisors hi
        grind
      rw [heq, sum_congr rfl (show ∀ g ∈ S i, g.natDegree = i from fun g hg => ((memS hi').mp hg).2)]
      simp [mul_comm]
    _ = ∑ g ∈ T, g.natDegree := hsum
    _ = (∏ g ∈ T, g).natDegree := (natDegree_prod_of_monic _ _ (fun g hg => monicF ((ht g).mp hg).1.ne_zero)).symm
    _ = 2^j := by
      have hn := (squarefree_iff_nodup_normalizedFactors hf).mp sep.squarefree
      have ep : (∏ g ∈ T, g) = (normalizedFactors f).prod := by
        simp only [Finset.prod, T,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hn,Multiset.map_id']
      rw [ep,natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))]
      exact natDegree_X_pow_sub_X he

lemma card_upper {j : ℕ} (hj : 0 < j) : j * (S j).card ≤ 2^j := by
  rw [← card_formula hj]
  exact single_le_sum (f := fun i => i * (S i).card) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ hj.ne')

lemma small_cards :
    (S 2).card = 1 ∧ (S 3).card = 2 ∧ (S 4).card = 3 ∧ (S 5).card = 6 ∧ (S 6).card = 9 := by
  have h1 := card_formula (j:=1) (by decide)
  have h2 := card_formula (j:=2) (by decide)
  have h3 := card_formula (j:=3) (by decide)
  have h4 := card_formula (j:=4) (by decide)
  have h5 := card_formula (j:=5) (by decide)
  have h6 := card_formula (j:=6) (by decide)
  simp [show Nat.divisors 1 = {1} by decide,show Nat.divisors 2 = {1,2} by decide,
    show Nat.divisors 3 = {1,3} by decide,show Nat.divisors 4 = {1,2,4} by decide,
    show Nat.divisors 5 = {1,5} by decide,show Nat.divisors 6 = {1,2,3,6} by decide] at *
  omega

lemma hits_upper (j h : ℕ) (hj : 2 ≤ j) :
    j * (hits j h).card ≤ Nat.gcd (r j) h := by
  let v := Nat.gcd (r j) h
  have hpos : 0 < j := by omega
  have hr : 0 < r j := Nat.sub_pos_of_lt (Nat.one_lt_pow hpos.ne' (by decide))
  have hv : 0 < v := Nat.gcd_pos_of_pos_left _ hr
  have ht (f : P) (hf : f ∈ hits j h) : Irreducible f ∧ f.natDegree = j :=
    (memS hpos).mp (mem_filter.mp hf).1
  have hd (f : P) (hf : f ∈ hits j h) : f ∣ X^v-1 := by
    obtain ⟨hi,he⟩ := ht f hf
    have hd₁ : f ∣ X^(2^j)-X := by
      simpa [F] using hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show f.natDegree ∣ j by rw [he])
    have hd₂ : f ∣ X^(r j)-1 := by
      have hm : f ∣ X * (X^(r j)-1) := by
        rw [mul_sub, ← pow_succ',mul_one,r,Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.one_lt_pow hpos.ne' (show 1 < (2:ℕ) by decide)))]
        exact hd₁
      refine (hi.prime.dvd_or_dvd hm).resolve_left (fun hk => ?_)
      have hrk := natDegree_le_of_dvd hk X_ne_zero
      rw [natDegree_X,he] at hrk
      omega
    have test (n : ℕ) : f ∣ X^n-1 ↔ orderOf (AdjoinRoot.root f) ∣ n := by
      rw [← AdjoinRoot.mk_eq_zero,map_sub,map_pow,map_one,AdjoinRoot.mk_X,
        sub_eq_zero,orderOf_dvd_iff_pow_eq_one]
    exact (test v).mpr (Nat.dvd_gcd ((test _).mp hd₂) ((test _).mp (mem_filter.mp hf).2))
  have prod : (∏ f ∈ hits j h, f) ∣ X^v-1 := by
    refine prod_dvd_of_coprime (fun f hf g hg hne => ?_) hd
    refine (ht f hf).1.coprime_iff_not_dvd.mpr fun e => hne ?_
    obtain ⟨u,hu⟩ := (ht f hf).1.associated_of_dvd (ht g hg).1 e
    simpa [Subsingleton.elim u 1] using hu
  have ne : (X:P)^v-1 ≠ 0 := by
    rw [sub_ne_zero]
    exact fun e => hv.ne' (by simpa using congrArg natDegree e)
  have he := natDegree_le_of_dvd prod ne
  rw [natDegree_prod_of_monic _ _ (fun f hf => monicF (ht f hf).1.ne_zero),
    sum_congr rfl (show ∀ f ∈ hits j h, f.natDegree = j from fun f hf => (ht f hf).2),
    sum_const,smul_eq_mul,mul_comm, ← C_1,natDegree_X_pow_sub_C] at he
  exact he

def val (j t u : ℕ) : ℝ :=
  let q : ℝ := 2^j
  (q/(q-1))^t * (q*(q-2)/(q-1)^2)^(u-t)
def W (j h : ℕ) : ℝ := val j (hits j h).card (S j).card
def B (d h : ℕ) := ∏ j ∈ Icc 2 d, W j h
def cap (d : ℕ) : ℝ := ∏ j ∈ Icc 2 d, ((2:ℝ)^j/(2^j-1))^(S j).card

lemma qbig {j : ℕ} (hj : 2 ≤ j) : 4 ≤ (2:ℝ)^j := by
  exact (show 4 ≤ (2:ℝ)^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj)

lemma val_nonneg {j : ℕ} (hj : 2 ≤ j) (t u : ℕ) : 0 ≤ val j t u := by
  have h := qbig hj
  have h₁ : 0 < (2:ℝ)^j - 1 := by linarith
  have h₂ : 0 < (2:ℝ)^j - 2 := by linarith
  unfold val
  dsimp
  positivity

lemma val_mono {j t t' u : ℕ} (hj : 2 ≤ j) (ht : t ≤ t') (_hu : t' ≤ u) :
    val j t u ≤ val j t' u := by
  let q : ℝ := 2^j
  have h : 4 ≤ q := qbig hj
  have h₁ : 0 < q - 1 := by linarith
  have h₂ : 0 < q - 2 := by linarith
  have hp : 0 < q := by linarith
  have ha : 1 ≤ q/(q-1) := (one_le_div h₁).mpr (by linarith)
  have hb : q*(q-2)/(q-1)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  exact mul_le_mul (pow_le_pow_right₀ ha ht)
    (pow_le_pow_of_le_one (by positivity) hb (Nat.sub_le_sub_left ht u)) (by positivity) (by positivity)

lemma hits_le (j h : ℕ) : (hits j h).card ≤ (S j).card := card_filter_le _ _

lemma low_bound (h : ℕ) :
    B 6 h ≤ ∏ j ∈ Icc 2 6, val j
      (min ((Nat.gcd (r j) (Nat.gcd 9765 h))/j) (S j).card) (S j).card := by
  apply Finset.prod_le_prod₀ (fun _ hj => val_nonneg (mem_Icc.mp hj).1 _ _)
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  have hr : r j ∣ 9765 := by interval_cases j <;> decide
  rw [← Nat.gcd_assoc, Nat.gcd_eq_left_iff_dvd.mpr hr]
  exact val_mono h₁ (le_min ((Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr
    (by rw [mul_comm];exact hits_upper j h h₁)) (hits_le _ _)) (min_le_right _ _)

lemma cap_le {d : ℕ} (hd : 6 ≤ d) : cap d ≤ (d:ℝ)/2 := by
  induction d,hd using Nat.le_induction with
  | base =>
    obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := small_cards
    unfold cap
    norm_num [prod_Icc_succ_top,h₂,h₃,h₄,h₅,h₆]
  | succ d hd ih =>
    let q : ℝ := 2^(d+1)
    have hq : 4 ≤ q := qbig (by omega)
    have hp : 0 < q := by linarith
    have hm : 0 < q-1 := by linarith
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
    let s := (S (d+1)).card
    have hu : ((d:ℝ)+1)*s ≤ q := by
      unfold q s
      exact_mod_cast card_upper (Nat.succ_pos d)
    have hbr : (d:ℝ)/(d+1) ≤ ((q-1)/q)^s := by
      rw [show (q-1)/q = 1 + -(1/q) by field_simp;ring]
      apply le_trans _ (one_add_mul_le_pow (by rw [neg_le_neg_iff];exact (div_le_iff₀ hp).mpr (by linarith)) s)
      field_simp
      linarith
    have hw : (q/(q-1))^s ≤ ((d:ℝ)+1)/d := by
      rw [← inv_div,inv_pow,← inv_div (a := (d:ℝ)) (b := d+1)]
      exact inv_anti₀ (by positivity) hbr
    unfold cap
    rw [prod_Icc_succ_top (by omega)]
    refine (mul_le_mul ih hw (by positivity) (by positivity)).trans ?_
    push_cast
    exact le_of_eq (by field_simp)

lemma Wupper {j : ℕ} (hj : 2 ≤ j) (h : ℕ) :
    W j h ≤ ((2:ℝ)^j/(2^j-1))^(hits j h).card := by
  let q : ℝ := 2^j
  have hq : 4 ≤ q := qbig hj
  have hm : 0 < q-1 := by linarith
  have hm' : 0 < q-2 := by linarith
  have hp : 0 < q := by linarith
  have ha : q*(q-2)/(q-1)^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ha)

lemma Wcap {j : ℕ} (hj : 2 ≤ j) (h : ℕ) :
    W j h ≤ ((2:ℝ)^j/(2^j-1))^(S j).card := by
  have hq := qbig hj
  exact (Wupper hj h).trans (pow_le_pow_right₀ ((one_le_div (by linarith)).mpr (by linarith)) (hits_le j h))

lemma Bcap {d : ℕ} (hd : 6 ≤ d) (h : ℕ) : B d h ≤ (d:ℝ)/2 :=
  le_trans (Finset.prod_le_prod₀ (fun _ hj => val_nonneg (mem_Icc.mp hj).1 _ _)
    (fun _ hj => Wcap (mem_Icc.mp hj).1 h)) (cap_le hd)

lemma sum_period {n L : ℕ} (dvd : n ∣ L) (f : ℕ → ℝ) :
    (∑ h ∈ range L, f (Nat.gcd n h)) = (L/n:ℕ) * (∑ h ∈ range n, f (Nat.gcd n h)) := by
  by_cases h0 : n = 0
  · subst n; simp [Nat.eq_zero_of_zero_dvd dvd]
  obtain ⟨k,rfl⟩ := dvd
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [show ∀ x : ℕ, n.gcd (n*k+x) = n.gcd x from fun x => by rw [add_comm,Nat.gcd_add_mul_left_right]]
    push_cast
    ring

def D (j : ℕ) := (r j).divisors.filter fun m => j ≤ m
def E (j : ℕ) : ℝ := ((D j).card : ℝ)/(2*2^j)
def G (j m : ℕ) : ℝ := if j ≤ m then m else 0
def low (m : ℕ) := ∏ j ∈ Icc 2 6, val j (min ((Nat.gcd (r j) m)/j) (S j).card) (S j).card

lemma gcd_sum {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    (∑ h ∈ range n, f (n.gcd h)) =
    ∑ m ∈ n.divisors, ((n/m).totient:ℝ) * f m := by
  rw [← sum_fiberwise_of_maps_to (g := fun h : ℕ => n.gcd h) (t := n.divisors)
    (fun h _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hn.ne'⟩)]
  apply sum_congr rfl
  intro m hm
  rw [sum_congr rfl (show ∀ h ∈ (range n).filter (fun h => n.gcd h = m), f (n.gcd h) = f m
      from fun h hh => congrArg f (mem_filter.mp hh).2),
      sum_const,Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hm),nsmul_eq_mul]

lemma period_upper {n L : ℕ} (hn : 0 < n) (hd : n ∣ L) (f : ℕ → ℝ) (c : ℝ)
    (hc : (∑ m ∈ n.divisors, ((n/m).totient:ℝ) * f m) ≤ (n:ℝ)*c) :
    (∑ h ∈ range L, f (Nat.gcd n h)) ≤ (L:ℝ)*c := by
  rw [sum_period hd,gcd_sum hn]
  refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_
  rw [← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel hd]

lemma annulus_mean {j L : ℕ} (hj : 7 ≤ j) (hd : r j ∣ L) :
    (∑ h ∈ range L, G j ((r j).gcd h)) ≤ (L:ℝ)*(D j).card := by
  have hj' : 0 < j := by omega
  have hr : 0 < r j := Nat.sub_pos_of_lt (Nat.one_lt_pow hj'.ne' (by decide))
  apply period_upper hr hd
  calc
    _ ≤ ∑ m ∈ (r j).divisors, if j ≤ m then (r j:ℝ) else 0 := by
      apply sum_le_sum
      intro m hm
      unfold G
      split
      · exact_mod_cast (Nat.mul_le_mul_right m (Nat.totient_le (r j/m))).trans_eq
          (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hm))
      · simp
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

lemma increment {j h : ℕ} (hj : 7 ≤ j) :
    B j h ≤ B (j-1) h + G j ((r j).gcd h) / (2 * (2:ℝ)^j) := by
  let t := (hits j h).card
  let q : ℝ := 2^j
  have hq : 4 ≤ q := qbig (by omega)
  have hp : 0 < q := by linarith
  have hm : 0 < q-1 := by linarith
  have eq : B j h = B (j-1) h * W j h := by
    cases j with
    | zero => omega
    | succ k => exact prod_Icc_succ_top (by omega) _
  have ha : 0 ≤ B (j-1) h := prod_nonneg (fun _ hu => val_nonneg (mem_Icc.mp hu).1 _ _)
  have hb : 0 ≤ B j h := prod_nonneg (fun _ hu => val_nonneg (mem_Icc.mp hu).1 _ _)
  have hc : (1 - (t:ℝ)/q) ≤ ((q-1)/q)^t := by
    rw [show (q-1)/q = 1 + -(1/q) by field_simp;ring,
      show 1 - (t:ℝ)/q = 1+(t:ℝ)* -(1/q) by ring]
    exact one_add_mul_le_pow (by rw [neg_le_neg_iff]; exact (div_le_iff₀ hp).mpr (by linarith)) _
  have hv : B j h * (1 - (t:ℝ)/q) ≤ B (j-1) h := by
    refine (mul_le_mul_of_nonneg_left hc hb).trans ?_
    rw [eq]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Wupper (by omega : 2 ≤ j) h) ha)
      (by positivity : 0 ≤ ((q-1)/q)^t)).trans_eq ?_
    change B (j-1) h * (q/(q-1))^t * ((q-1)/q)^t = _
    rw [mul_assoc,← mul_pow,show q/(q-1)*((q-1)/q)=1 by field_simp,one_pow,mul_one]
  have hh : (j:ℝ)*t ≤ G j ((r j).gcd h) := by
    have huu : j*t ≤ (r j).gcd h := hits_upper j h (by omega)
    unfold G
    split
    · exact_mod_cast huu
    · have ht : t = 0 := by
        by_contra hn
        have := Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hn)
        omega
      simp [ht]
  have hlim := mul_le_mul_of_nonneg_right (Bcap (by omega : 6 ≤ j) h) (show 0 ≤ (t:ℝ) by positivity)
  change B j h ≤ B (j-1) h + _ / (2 * q)
  field_simp at hv ⊢
  nlinarith

lemma mean_step {j L : ℕ} (hj : 7 ≤ j) (hd : r j ∣ L) :
    (∑ h ∈ range L, B j h) ≤ (∑ h ∈ range L, B (j-1) h) + (L:ℝ)*E j := by
  refine (sum_le_sum (s := range L) fun h _ => increment (h := h) hj).trans ?_
  rw [sum_add_distrib,← sum_div,E,← mul_div_assoc]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (annulus_mean hj hd) (by positivity))


/-- Grouping by gcd with 9765 leaves just 24 terms. -/
lemma small_divisors : Nat.divisors 9765 = {1,3,5,7,9,15,21,31,35,45,63,93,105,155,217,279,315,465,651,1085,1395,1953,3255,9765} := by
  have c : (Nat.divisors 9765).card = 24 := by
    rw [show 9765 = 3^2*5*7*31 by decide,
      (show Nat.Coprime (3^2*5*7) 31 by decide).card_divisors_mul,
      (show Nat.Coprime (3^2*5) 7 by decide).card_divisors_mul,
      (show Nat.Coprime (3^2) 5 by decide).card_divisors_mul,
      Nat.divisors_prime_pow (show Nat.Prime 3 by norm_num) 2,
      (show Nat.Prime 5 by norm_num).divisors,
      (show Nat.Prime 7 by norm_num).divisors,
      (show Nat.Prime 31 by norm_num).divisors]
    norm_num
  symm
  apply eq_of_subset_of_card_le
  · intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [Nat.mem_divisors] <;> decide
  · rw [c];norm_num

lemma low_eval (m : ℕ) : low m =
   val 2 (min (Nat.gcd 3 m / 2) 1) 1*
    val 3 (min (Nat.gcd 7 m / 3) 2) 2*
    val 4 (min (Nat.gcd 15 m / 4) 3) 3*
    val 5 (min (Nat.gcd 31 m / 5) 6) 6*
    val 6 (min (Nat.gcd 63 m / 6) 9) 9 := by
  obtain ⟨h₂,h₃,h₄,h₅,h₆⟩ := small_cards
  unfold low
  norm_num [prod_Icc_succ_top,h₂,h₃,h₄,h₅,h₆,r]

lemma small1 : (((9765/1:ℕ).totient):ℝ) * low 1 ≤ 3605124/1000 := by
  have ht : Nat.totient 9765 = 4320 := by
    rw [show 9765 = 3^2*5*7*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2*5*7) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (3^2*5) 7 by decide),
      Nat.totient_mul (show Nat.Coprime (3^2) 5 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]; norm_num
  rw [show (9765/1:ℕ) = 9765 by decide,ht,low_eval,
    show min (Nat.gcd 3 1 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 1 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 1 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 1 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 1 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small3 : (((9765/3:ℕ).totient):ℝ) * low 3 ≤ 1802562/1000 := by
  have ht : Nat.totient 3255 = 1440 := by
    rw [show 3255 = 3*5*7*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3*5*7) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (3*5) 7 by decide),
      Nat.totient_mul (show Nat.Coprime (3) 5 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/3:ℕ) = 3255 by decide,ht,low_eval,
    show min (Nat.gcd 3 3 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 3 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 3 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 3 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 3 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small5 : (((9765/5:ℕ).totient):ℝ) * low 5 ≤ 965659/1000 := by
  have ht : Nat.totient 1953 = 1080 := by
    rw [show 1953 = 3^2*7*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2*7) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (3^2) 7 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 7 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]; norm_num
  rw [show (9765/5:ℕ) = 1953 by decide,ht,low_eval,
    show min (Nat.gcd 3 5 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 5 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 5 / 4) 3 = 1 by decide,
    show min (Nat.gcd 31 5 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 5 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small7 : (((9765/7:ℕ).totient):ℝ) * low 7 ≤ 831020/1000 := by
  have ht : Nat.totient 1395 = 720 := by
    rw [show 1395 = 3^2*5*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2*5) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (3^2) 5 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]; norm_num
  rw [show (9765/7:ℕ) = 1395 by decide,ht,low_eval,
    show min (Nat.gcd 3 7 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 7 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 7 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 7 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 7 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small9 : (((9765/9:ℕ).totient):ℝ) * low 9 ≤ 915818/1000 := by
  have ht : Nat.totient 1085 = 720 := by
    rw [show 1085 = 5*7*31 by decide,
      Nat.totient_mul (show Nat.Coprime (5*7) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (5) 7 by decide),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/9:ℕ) = 1085 by decide,ht,low_eval,
    show min (Nat.gcd 3 9 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 9 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 9 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 9 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 9 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small15 : (((9765/15:ℕ).totient):ℝ) * low 15 ≤ 554269/1000 := by
  have ht : Nat.totient 651 = 360 := by
    rw [show 651 = 3*7*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3*7) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (3) 7 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/15:ℕ) = 651 by decide,ht,low_eval,
    show min (Nat.gcd 3 15 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 15 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 15 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 15 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 15 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small21 : (((9765/21:ℕ).totient):ℝ) * low 21 ≤ 429022/1000 := by
  have ht : Nat.totient 465 = 240 := by
    rw [show 465 = 3*5*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3*5) 31 by decide),
      Nat.totient_mul (show Nat.Coprime (3) 5 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/21:ℕ) = 465 by decide,ht,low_eval,
    show min (Nat.gcd 3 21 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 21 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 21 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 21 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 21 / 6) 9 = 3 by decide]
  norm_num [val]

lemma small31 : (((9765/31:ℕ).totient):ℝ) * low 31 ≤ 146300/1000 := by
  have ht : Nat.totient 315 = 144 := by
    rw [show 315 = 3^2*5*7 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2*5) 7 by decide),
      Nat.totient_mul (show Nat.Coprime (3^2) 5 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num)]; norm_num
  rw [show (9765/31:ℕ) = 315 by decide,ht,low_eval,
    show min (Nat.gcd 3 31 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 31 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 31 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 31 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 31 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small35 : (((9765/35:ℕ).totient):ℝ) * low 35 ≤ 222595/1000 := by
  have ht : Nat.totient 279 = 180 := by
    rw [show 279 = 3^2*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2) 31 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]; norm_num
  rw [show (9765/35:ℕ) = 279 by decide,ht,low_eval,
    show min (Nat.gcd 3 35 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 35 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 35 / 4) 3 = 1 by decide,
    show min (Nat.gcd 31 35 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 35 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small45 : (((9765/45:ℕ).totient):ℝ) * low 45 ≤ 281604/1000 := by
  have ht : Nat.totient 217 = 180 := by
    rw [show 217 = 7*31 by decide,
      Nat.totient_mul (show Nat.Coprime (7) 31 by decide),
      Nat.totient_prime (show Nat.Prime 7 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/45:ℕ) = 217 by decide,ht,low_eval,
    show min (Nat.gcd 3 45 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 45 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 45 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 45 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 45 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small63 : (((9765/63:ℕ).totient):ℝ) * low 63 ≤ 236126/1000 := by
  have ht : Nat.totient 155 = 120 := by
    rw [show 155 = 5*31 by decide,
      Nat.totient_mul (show Nat.Coprime (5) 31 by decide),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/63:ℕ) = 155 by decide,ht,low_eval,
    show min (Nat.gcd 3 63 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 63 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 63 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 63 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 63 / 6) 9 = 9 by decide]
  norm_num [val]

lemma small93 : (((9765/93:ℕ).totient):ℝ) * low 93 ≤ 73150/1000 := by
  have ht : Nat.totient 105 = 48 := by
    rw [show 105 = 3*5*7 by decide,
      Nat.totient_mul (show Nat.Coprime (3*5) 7 by decide),
      Nat.totient_mul (show Nat.Coprime (3) 5 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num)]
  rw [show (9765/93:ℕ) = 105 by decide,ht,low_eval,
    show min (Nat.gcd 3 93 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 93 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 93 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 93 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 93 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small105 : (((9765/105:ℕ).totient):ℝ) * low 105 ≤ 131920/1000 := by
  have ht : Nat.totient 93 = 60 := by
    rw [show 93 = 3*31 by decide,
      Nat.totient_mul (show Nat.Coprime (3) 31 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/105:ℕ) = 93 by decide,ht,low_eval,
    show min (Nat.gcd 3 105 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 105 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 105 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 105 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 105 / 6) 9 = 3 by decide]
  norm_num [val]

lemma small155 : (((9765/155:ℕ).totient):ℝ) * low 155 ≤ 39188/1000 := by
  have ht : Nat.totient 63 = 36 := by
    rw [show 63 = 3^2*7 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2) 7 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 7 by norm_num)]; norm_num
  rw [show (9765/155:ℕ) = 63 by decide,ht,low_eval,
    show min (Nat.gcd 3 155 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 155 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 155 / 4) 3 = 1 by decide,
    show min (Nat.gcd 31 155 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 155 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small217 : (((9765/217:ℕ).totient):ℝ) * low 217 ≤ 33724/1000 := by
  have ht : Nat.totient 45 = 24 := by
    rw [show 45 = 3^2*5 by decide,
      Nat.totient_mul (show Nat.Coprime (3^2) 5 by decide),
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2),
      Nat.totient_prime (show Nat.Prime 5 by norm_num)]; norm_num
  rw [show (9765/217:ℕ) = 45 by decide,ht,low_eval,
    show min (Nat.gcd 3 217 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 217 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 217 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 217 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 217 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small279 : (((9765/279:ℕ).totient):ℝ) * low 279 ≤ 37165/1000 := by
  have ht : Nat.totient 35 = 24 := by
    rw [show 35 = 5*7 by decide,
      Nat.totient_mul (show Nat.Coprime (5) 7 by decide),
      Nat.totient_prime (show Nat.Prime 5 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num)]
  rw [show (9765/279:ℕ) = 35 by decide,ht,low_eval,
    show min (Nat.gcd 3 279 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 279 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 279 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 279 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 279 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small315 : (((9765/315:ℕ).totient):ℝ) * low 315 ≤ 72606/1000 := by
  have ht : Nat.totient 31 = 30 := by
    rw [Nat.totient_prime (show Nat.Prime 31 by norm_num)]
  rw [show (9765/315:ℕ) = 31 by decide,ht,low_eval,
    show min (Nat.gcd 3 315 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 315 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 315 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 315 / 5) 6 = 0 by decide,
    show min (Nat.gcd 63 315 / 6) 9 = 9 by decide]
  norm_num [val]

lemma small465 : (((9765/465:ℕ).totient):ℝ) * low 465 ≤ 22493/1000 := by
  have ht : Nat.totient 21 = 12 := by
    rw [show 21 = 3*7 by decide,
      Nat.totient_mul (show Nat.Coprime (3) 7 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 7 by norm_num)]
  rw [show (9765/465:ℕ) = 21 by decide,ht,low_eval,
    show min (Nat.gcd 3 465 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 465 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 465 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 465 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 465 / 6) 9 = 0 by decide]
  norm_num [val]

lemma small651 : (((9765/651:ℕ).totient):ℝ) * low 651 ≤ 17411/1000 := by
  have ht : Nat.totient 15 = 8 := by
    rw [show 15 = 3*5 by decide,
      Nat.totient_mul (show Nat.Coprime (3) 5 by decide),
      Nat.totient_prime (show Nat.Prime 3 by norm_num),
      Nat.totient_prime (show Nat.Prime 5 by norm_num)]
  rw [show (9765/651:ℕ) = 15 by decide,ht,low_eval,
    show min (Nat.gcd 3 651 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 651 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 651 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 651 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 651 / 6) 9 = 3 by decide]
  norm_num [val]

lemma small1085 : (((9765/1085:ℕ).totient):ℝ) * low 1085 ≤ 9034/1000 := by
  have ht : Nat.totient 9 = 6 := by
    rw [show 9 = 3^2 by decide,
      Nat.totient_prime_pow (show Nat.Prime 3 by norm_num) (by decide : 0 < 2)]; norm_num
  rw [show (9765/1085:ℕ) = 9 by decide,ht,low_eval,
    show min (Nat.gcd 3 1085 / 2) 1 = 0 by decide,
    show min (Nat.gcd 7 1085 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 1085 / 4) 3 = 1 by decide,
    show min (Nat.gcd 31 1085 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 1085 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small1395 : (((9765/1395:ℕ).totient):ℝ) * low 1395 ≤ 11428/1000 := by
  have ht : Nat.totient 7 = 6 := by
    rw [Nat.totient_prime (show Nat.Prime 7 by norm_num)]
  rw [show (9765/1395:ℕ) = 7 by decide,ht,low_eval,
    show min (Nat.gcd 3 1395 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 1395 / 3) 2 = 0 by decide,
    show min (Nat.gcd 15 1395 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 1395 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 1395 / 6) 9 = 1 by decide]
  norm_num [val]

lemma small1953 : (((9765/1953:ℕ).totient):ℝ) * low 1953 ≤ 9583/1000 := by
  have ht : Nat.totient 5 = 4 := by
    rw [Nat.totient_prime (show Nat.Prime 5 by norm_num)]
  rw [show (9765/1953:ℕ) = 5 by decide,ht,low_eval,
    show min (Nat.gcd 3 1953 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 1953 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 1953 / 4) 3 = 0 by decide,
    show min (Nat.gcd 31 1953 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 1953 / 6) 9 = 9 by decide]
  norm_num [val]

lemma small3255 : (((9765/3255:ℕ).totient):ℝ) * low 3255 ≤ 5354/1000 := by
  have ht : Nat.totient 3 = 2 := by
    rw [Nat.totient_prime (show Nat.Prime 3 by norm_num)]
  rw [show (9765/3255:ℕ) = 3 by decide,ht,low_eval,
    show min (Nat.gcd 3 3255 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 3255 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 3255 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 3255 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 3255 / 6) 9 = 3 by decide]
  norm_num [val]

lemma small9765 : (((9765/9765:ℕ).totient):ℝ) * low 9765 ≤ 2947/1000 := by
  have ht : Nat.totient 1 = 1 := by
    norm_num
  rw [show (9765/9765:ℕ) = 1 by decide,ht,low_eval,
    show min (Nat.gcd 3 9765 / 2) 1 = 1 by decide,
    show min (Nat.gcd 7 9765 / 3) 2 = 2 by decide,
    show min (Nat.gcd 15 9765 / 4) 3 = 3 by decide,
    show min (Nat.gcd 31 9765 / 5) 6 = 6 by decide,
    show min (Nat.gcd 63 9765 / 6) 9 = 9 by decide]
  norm_num [val]

set_option maxHeartbeats 1500000 in
lemma low_total : (∑ m ∈ (9765:ℕ).divisors, ((9765/m).totient:ℝ) * low m) ≤ (9765:ℝ)*(1071/1000) := by
  rw [small_divisors]
  simp (disch := decide) only [sum_insert,sum_singleton]
  exact (add_le_add small1 (add_le_add small3 (add_le_add small5 (add_le_add small7 (add_le_add small9 (add_le_add small15 (add_le_add small21 (add_le_add small31 (add_le_add small35 (add_le_add small45 (add_le_add small63 (add_le_add small93 (add_le_add small105 (add_le_add small155 (add_le_add small217 (add_le_add small279 (add_le_add small315 (add_le_add small465 (add_le_add small651 (add_le_add small1085 (add_le_add small1395 (add_le_add small1953 (add_le_add small3255 small9765))))))))))))))))))))))).trans (by norm_num)

lemma subtract_count {a b c e f : ℕ} (eq : a+b=c) (hc : c=e) (hb : f ≤ b) : a ≤ e-f := by omega

lemma med7 : (D 7).card ≤ 1 := by
  change ((Nat.divisors 127).filter (fun m => 7 ≤ m)).card ≤ _
  have c : (Nat.divisors 127).card = 2 := by
    rw [(show Nat.Prime 127 by norm_num).divisors]
    norm_num
  have hs : ({1} : Finset ℕ) ⊆ (Nat.divisors 127).filter (fun m => ¬ 7 ≤ m) := by
    intro m hm
    simp only [mem_singleton] at hm
    rcases hm with rfl <;> rw [mem_filter,Nat.mem_divisors] <;> decide
  have hc := card_le_card hs
  rw [show ({1} : Finset ℕ).card = 1 by decide] at hc
  have := card_filter_add_card_filter_not (s:=Nat.divisors 127) (fun m => 7 ≤ m)
  exact subtract_count this c hc

lemma med8 : (D 8).card ≤ 5 := by
  change ((Nat.divisors 255).filter (fun m => 8 ≤ m)).card ≤ _
  have c : (Nat.divisors 255).card = 8 := by
    rw [show 255 = 3*5*17 by decide,
      (show Nat.Coprime (3*5) 17 by decide).card_divisors_mul,
      (show Nat.Coprime (3) 5 by decide).card_divisors_mul,
      (show Nat.Prime 3 by norm_num).divisors,
      (show Nat.Prime 5 by norm_num).divisors,
      (show Nat.Prime 17 by norm_num).divisors]
    norm_num
  have hs : ({1,3,5} : Finset ℕ) ⊆ (Nat.divisors 255).filter (fun m => ¬ 8 ≤ m) := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> rw [mem_filter,Nat.mem_divisors] <;> decide
  have hc := card_le_card hs
  rw [show ({1,3,5} : Finset ℕ).card = 3 by decide] at hc
  have := card_filter_add_card_filter_not (s:=Nat.divisors 255) (fun m => 8 ≤ m)
  exact subtract_count this c hc

lemma med9 : (D 9).card ≤ 2 := by
  change ((Nat.divisors 511).filter (fun m => 9 ≤ m)).card ≤ _
  have c : (Nat.divisors 511).card = 4 := by
    rw [show 511 = 7*73 by decide,
      (show Nat.Coprime (7) 73 by decide).card_divisors_mul,
      (show Nat.Prime 7 by norm_num).divisors,
      (show Nat.Prime 73 by norm_num).divisors]
    norm_num
  have hs : ({1,7} : Finset ℕ) ⊆ (Nat.divisors 511).filter (fun m => ¬ 9 ≤ m) := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl <;> rw [mem_filter,Nat.mem_divisors] <;> decide
  have hc := card_le_card hs
  rw [show ({1,7} : Finset ℕ).card = 2 by decide] at hc
  have := card_filter_add_card_filter_not (s:=Nat.divisors 511) (fun m => 9 ≤ m)
  exact subtract_count this c hc

lemma med10 : (D 10).card ≤ 6 := by
  change ((Nat.divisors 1023).filter (fun m => 10 ≤ m)).card ≤ _
  have c : (Nat.divisors 1023).card = 8 := by
    rw [show 1023 = 3*11*31 by decide,
      (show Nat.Coprime (3*11) 31 by decide).card_divisors_mul,
      (show Nat.Coprime (3) 11 by decide).card_divisors_mul,
      (show Nat.Prime 3 by norm_num).divisors,
      (show Nat.Prime 11 by norm_num).divisors,
      (show Nat.Prime 31 by norm_num).divisors]
    norm_num
  have hs : ({1,3} : Finset ℕ) ⊆ (Nat.divisors 1023).filter (fun m => ¬ 10 ≤ m) := by
    intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl <;> rw [mem_filter,Nat.mem_divisors] <;> decide
  have hc := card_le_card hs
  rw [show ({1,3} : Finset ℕ).card = 2 by decide] at hc
  have := card_filter_add_card_filter_not (s:=Nat.divisors 1023) (fun m => 10 ≤ m)
  exact subtract_count this c hc


lemma d_upper {n j b : ℕ} (en : r j = n) (ec : n.divisors.card = b) :
    (D j).card ≤ b := by
  unfold D
  rw [en]
  exact (card_filter_le _ _).trans_eq ec

lemma p_card {n : ℕ} (h : n.Prime) : n.divisors.card = 2 := by
  rw [h.divisors]
  simp [h.ne_one.symm]

lemma pc_card {p a : ℕ} (h : p.Prime) : (p^a).divisors.card = a+1 := by
  rw [Nat.divisors_prime_pow h,card_map,card_range]

lemma m_card {m n a b : ℕ} (h : m.Coprime n) (hm : m.divisors.card = a)
    (hn : n.divisors.card = b) : (m*n).divisors.card = a*b :=
  h.card_divisors_mul.trans (congrArg₂ (· * ·) hm hn)

lemma med11 : (D 11).card ≤ 4 :=
  d_upper (show r 11 = 23*89 by decide) (m_card (show Nat.Coprime (23) 89 by decide) (p_card (show Nat.Prime 23 by norm_num)) (p_card (show Nat.Prime 89 by norm_num)))

lemma med12 : (D 12).card ≤ 24 :=
  d_upper (show r 12 = 3^2*5*7*13 by decide) (m_card (show Nat.Coprime (3^2*5*7) 13 by decide) (m_card (show Nat.Coprime (3^2*5) 7 by decide) (m_card (show Nat.Coprime (3^2) 5 by decide) (pc_card (a:=2) (show Nat.Prime 3 by norm_num)) (p_card (show Nat.Prime 5 by norm_num))) (p_card (show Nat.Prime 7 by norm_num))) (p_card (show Nat.Prime 13 by norm_num)))

lemma med13 : (D 13).card ≤ 2 :=
  d_upper (show r 13 = 8191 by decide) (p_card (show Nat.Prime 8191 by norm_num))

lemma med14 : (D 14).card ≤ 8 :=
  d_upper (show r 14 = 3*43*127 by decide) (m_card (show Nat.Coprime (3*43) 127 by decide) (m_card (show Nat.Coprime (3) 43 by decide) (p_card (show Nat.Prime 3 by norm_num)) (p_card (show Nat.Prime 43 by norm_num))) (p_card (show Nat.Prime 127 by norm_num)))

lemma med15 : (D 15).card ≤ 8 :=
  d_upper (show r 15 = 7*31*151 by decide) (m_card (show Nat.Coprime (7*31) 151 by decide) (m_card (show Nat.Coprime (7) 31 by decide) (p_card (show Nat.Prime 7 by norm_num)) (p_card (show Nat.Prime 31 by norm_num))) (p_card (show Nat.Prime 151 by norm_num)))

lemma med16 : (D 16).card ≤ 16 :=
  d_upper (show r 16 = 3*5*17*257 by decide) (m_card (show Nat.Coprime (3*5*17) 257 by decide) (m_card (show Nat.Coprime (3*5) 17 by decide) (m_card (show Nat.Coprime (3) 5 by decide) (p_card (show Nat.Prime 3 by norm_num)) (p_card (show Nat.Prime 5 by norm_num))) (p_card (show Nat.Prime 17 by norm_num))) (p_card (show Nat.Prime 257 by norm_num)))

lemma med17 : (D 17).card ≤ 2 :=
  d_upper (show r 17 = 131071 by decide) (p_card (show Nat.Prime 131071 by norm_num))

lemma med18 : (D 18).card ≤ 32 :=
  d_upper (show r 18 = 3^3*7*19*73 by decide) (m_card (show Nat.Coprime (3^3*7*19) 73 by decide) (m_card (show Nat.Coprime (3^3*7) 19 by decide) (m_card (show Nat.Coprime (3^3) 7 by decide) (pc_card (a:=3) (show Nat.Prime 3 by norm_num)) (p_card (show Nat.Prime 7 by norm_num))) (p_card (show Nat.Prime 19 by norm_num))) (p_card (show Nat.Prime 73 by norm_num)))

lemma medium_total : (∑ i ∈ Icc 7 18, E i) ≤ 235/10000 := by
  have e7 : E 7 ≤ 1/(2 * 2^7) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med7) (by positivity)
  have e8 : E 8 ≤ 5/(2 * 2^8) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med8) (by positivity)
  have e9 : E 9 ≤ 2/(2 * 2^9) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med9) (by positivity)
  have e10 : E 10 ≤ 6/(2 * 2^10) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med10) (by positivity)
  have e11 : E 11 ≤ 4/(2 * 2^11) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med11) (by positivity)
  have e12 : E 12 ≤ 24/(2 * 2^12) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med12) (by positivity)
  have e13 : E 13 ≤ 2/(2 * 2^13) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med13) (by positivity)
  have e14 : E 14 ≤ 8/(2 * 2^14) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med14) (by positivity)
  have e15 : E 15 ≤ 8/(2 * 2^15) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med15) (by positivity)
  have e16 : E 16 ≤ 16/(2 * 2^16) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med16) (by positivity)
  have e17 : E 17 ≤ 2/(2 * 2^17) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med17) (by positivity)
  have e18 : E 18 ≤ 32/(2 * 2^18) := by
    unfold E
    exact div_le_div_of_nonneg_right (by exact_mod_cast med18) (by positivity)
  norm_num [sum_Icc_succ_top]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e7 e8) e9) e10) e11) e12) e13) e14) e15) e16) e17) e18).trans (by norm_num)

lemma divisor_sqrt (n : ℕ) : n.divisors.card ≤ 2*n.sqrt := by
  let I := Icc 1 n.sqrt
  have hc : I.card = n.sqrt := by simp [I]
  have hs : n.divisors ⊆ I ∪ I.image (fun x => n/x) := by
    intro m hm
    have hd := Nat.dvd_of_mem_divisors hm
    have hn := (Nat.mem_divisors.mp hm).2
    have hmpos : 0 < m := Nat.pos_of_mem_divisors hm
    by_cases hl : m ≤ n.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hmpos,hl⟩)
    have hlarge : n/m ≤ n.sqrt := by
      by_contra! hi
      have := Nat.mul_le_mul (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt (lt_of_not_ge hl))
      rw [Nat.div_mul_cancel hd] at this
      exact (Nat.lt_succ_sqrt n).not_ge this
    have hp : 0 < n/m := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hmpos
    exact mem_union_right _ (mem_image.mpr ⟨n/m, mem_Icc.mpr ⟨hp,hlarge⟩,Nat.div_div_self hd hn⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by
    rw [two_mul,← hc];exact Nat.add_le_add_left card_image_le _))

lemma tail (k : ℕ) : E (19+k) ≤ (71/100:ℝ)^k / 700 := by
  have hp : (700:ℝ)^2 ≤ 2^(19+k)*((71/100:ℝ)^k)^2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ (2:ℝ) (19+k),pow_succ (71/100:ℝ) k]
      linarith
  let j := 19+k
  let q : ℝ := 2^j
  let y : ℝ := (71/100:ℝ)^k
  have hsq : ((r j).sqrt:ℝ) * (r j).sqrt ≤ q := by
    unfold q
    exact_mod_cast (Nat.sqrt_le (r j)).trans (Nat.sub_le _ _)
  have hh : (700:ℝ)*(r j).sqrt ≤ q*y := by
    have pq : 0 < q := by unfold q; positivity
    have py : 0 < y := by unfold y; positivity
    have hn : (700:ℝ)^2 ≤ q*y^2 := hp
    apply le_of_sq_le_sq _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hn pq.le]
  have hc : ((D j).card:ℝ) ≤ 2*(r j).sqrt := by
    exact_mod_cast (show (D j).card ≤ (r j).divisors.card from card_filter_le _ _).trans (divisor_sqrt _)
  change ((D j).card:ℝ)/(2*q) ≤ y/700
  have pq : 0 < q := by unfold q; positivity
  field_simp
  nlinarith

lemma sum_error (k : ℕ) :
    (∑ j ∈ Icc 7 (18+k), E j) ≤ 235/10000 + (1-(71/100:ℝ)^k)/203 := by
  induction k with
  | zero => simpa using medium_total
  | succ k ih =>
    rw [← Nat.add_assoc,sum_Icc_succ_top (by omega),show 18+k+1 = 19+k by omega,pow_succ]
    linarith [tail k]

lemma mean_low {L : ℕ} (hd : 9765 ∣ L) :
    (∑ h ∈ range L, B 6 h) ≤ (L:ℝ)*(1071/1000) := by
  refine (sum_le_sum (s:=range L) fun h _ => low_bound h).trans ?_
  exact period_upper (by decide) hd low _ low_total

lemma mean_total (d L : ℕ) (hd : 6 ≤ d) (hy : 9765 ∣ L)
    (hl : ∀ j, 2 ≤ j → j ≤ d → r j ∣ L) :
    (∑ h ∈ range L, B d h) ≤ (L:ℝ)*(1071/1000+(∑ j ∈ Icc 7 d, E j)) := by
  induction d,hd using Nat.le_induction with
  | base => simpa using mean_low hy
  | succ d hd ih =>
    have h := mean_step (show 7 ≤ d+1 by omega) (hl _ (by omega) le_rfl)
    rw [sum_Icc_succ_top (by omega)]
    simp only [Nat.add_sub_cancel] at h
    have hi := ih (fun j hj hjd => hl j hj (by omega))
    linarith

def realWeight (h : ℕ) (f : P) :=
  let q : ℝ := 2^f.natDegree
  if f ∣ X^h-1 then q/(q-1) else q*(q-2)/(q-1)^2

lemma annulus_formula (j h : ℕ) (hj : 2 ≤ j) :
    (∏ f ∈ S j, realWeight h f) = W j h := by
  let p := fun f : P => f ∣ (X:P)^h-1
  have hs (f : P) (hf : f ∈ S j) : f.natDegree = j :=
    ((memS (by omega : 0 < j)).mp hf).2
  rw [← prod_filter_mul_prod_filter_not (S j) p]
  have eq₁ (f : P) (hf : f ∈ (S j).filter p) :
      realWeight h f = (2:ℝ)^j/(2^j-1) := by
    obtain ⟨ht,hv⟩ := mem_filter.mp hf
    simp only [realWeight,hs f ht,ite_eq_left (show f ∣ X^h-1 from hv)]
  have eq₂ (f : P) (hf : f ∈ (S j).filter (fun f => ¬p f)) :
      realWeight h f = (2:ℝ)^j*(2^j-2)/(2^j-1)^2 := by
    obtain ⟨ht,hv⟩ := mem_filter.mp hf
    simp only [realWeight,hs f ht,ite_eq_right (show ¬ f ∣ X^h-1 from hv)]
  have eq₃ : ((S j).filter (fun f => ¬p f)).card = (S j).card-((S j).filter p).card := by
    have := card_filter_add_card_filter_not (s:=S j) p
    rw [add_comm] at this
    exact (Nat.sub_eq_of_eq_add this.symm).symm
  rw [prod_congr rfl eq₁,prod_congr rfl eq₂,prod_const,prod_const,eq₃]
  rfl

lemma full_formula (d h : ℕ) :
    (∏ f ∈ ((Icc 2 d).biUnion mon).filter Irreducible, realWeight h f) = B d h := by
  have he : ((Icc 2 d).biUnion mon).filter Irreducible = (Icc 2 d).biUnion S := by
    ext f
    simp [S]
    aesop
  have hd : (↑(Icc 2 d) : Set ℕ).PairwiseDisjoint S := by
    intro j hj k hk nej
    refine Finset.disjoint_left.mpr ?_
    intro f hf hg
    exact nej (((memS (by have := (mem_Icc.mp hj).1; omega : 0<j)).mp hf).2.symm.trans
      ((memS (by have := (mem_Icc.mp hk).1; omega : 0<k)).mp hg).2)
  rw [he,prod_biUnion hd]
  exact prod_congr rfl (fun j hj => annulus_formula j h (mem_Icc.mp hj).1)

lemma conclusion (d : ℕ) (hd : 18 ≤ d) :
    (∑ h ∈ range ((Icc 2 d).lcm r), B d h) / ((((Icc 2 d).lcm r):ℕ):ℝ) ≤ 11/10-1/2000 := by
  let L := (Icc 2 d).lcm r
  have hp : 0 < L := by
    apply Nat.pos_of_ne_zero
    refine lcm_ne_zero_iff.mpr ?_
    intro j hj
    have hh := (mem_Icc.mp hj).1
    exact (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < (2:ℕ)))).ne'
  have hl : ∀ j, 2 ≤ j → j ≤ d → r j ∣ L := fun j h h' =>
    dvd_lcm (f:=r) (mem_Icc.mpr ⟨h,h'⟩)
  have hx : 9765 ∣ L := by
    have u := Nat.lcm_dvd (hl 4 (by decide) (by omega)) (hl 5 (by decide) (by omega))
    have v := Nat.lcm_dvd u (hl 6 (by decide) (by omega))
    exact v
  have he := sum_error (d-18)
  rw [Nat.add_sub_of_le hd] at he
  have hn : 0 ≤ (71/100:ℝ)^(d-18) := by positivity
  rw [div_le_iff₀ (by exact_mod_cast hp : 0 < (L:ℝ)), mul_comm (11/10-1/2000:ℝ)]
  refine (mean_total d L (by omega) hx hl).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end LxMean

theorem Conjectures.TriangleLogSaving.Lx2 :
(
open scoped Classical in
let X := (Polynomial.X : Polynomial (ZMod 2))
let mon := fun n : ℕ => (Finset.univ : Finset (Fin n → ZMod 2)).image fun a =>
 X^n + Polynomial.ofFn n a
∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
let J := Finset.Icc 2 d
let A := (J.biUnion mon).filter Irreducible
let L := J.lcm fun j => (2:ℕ)^j-1
let w := fun (h : ℕ) (f : Polynomial (ZMod 2)) =>
 let q : ℝ := 2^f.natDegree
 if f ∣ X^h-1 then q/(q-1) else q*(q-2)/(q-1)^2
(∑ h ∈ Finset.range L, ∏ f ∈ A, w h f)/(L:ℝ) ≤ 11/10-c
) := by
  classical
  intro X mon
  refine ⟨1/2000, by norm_num, 18, by decide, ?_⟩
  intro d hd J A L w
  change (∑ h ∈ range L, ∏ f ∈ ((Icc 2 d).biUnion LxMean.mon).filter Irreducible,
    LxMean.realWeight h f) / (L:ℝ) ≤ _
  simp_rw [LxMean.full_formula]
  exact LxMean.conclusion d hd
