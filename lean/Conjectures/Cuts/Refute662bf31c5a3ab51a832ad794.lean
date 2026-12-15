import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

private def checkRows (n r code : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 =>
    let t := code % 512
    (1 < t && t < r-2 && (n+1) % t == 0 &&
      (r % t == 0 || (r-1) % t == 0)) &&
      checkRows n (r+1) (code / 512) m

private theorem rows {n r code m x : ℕ} (h : checkRows n r code m = true)
    (lo : r ≤ x) (hi : x < r+m) :
    ∃ t : ℕ, 1 < t ∧ t < x-2 ∧ t ∣ n+1 ∧ (t ∣ x ∨ t ∣ x-1) := by
  induction m generalizing r code with
  | zero => omega
  | succ m ih =>
    rw [checkRows, Bool.and_eq_true] at h
    by_cases e : r = x
    · subst x
      refine ⟨code % 512, ?_⟩
      simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, Nat.dvd_iff_mod_eq_zero, and_assoc] using h.1
    · exact ih h.2 (by omega) (by omega)

private theorem impossible {n p q t : ℕ} (hp : Nat.Prime p)
    (hs : p+q = n) (ht : 1 < t) (hl : t < p)
    (hd : t ∣ n+1) (hq : t ∣ q+1) : False := by
  have hh : t ∣ p := by
    have he : n+1 - (q+1) = p := by omega
    rw [← he]
    exact Nat.dvd_sub hd hq
  rcases (Nat.dvd_prime hp).mp hh with h | h <;> omega

private def num : ℕ := 2802167548766831028554534529603978314764832352885753113097578224218042895289996845341437933753116358700390524

private theorem coverAll (x : ℕ) (lo : 360 ≤ x) (hi : x ≤ 1080) :
    ∃ t : ℕ, 1 < t ∧ t < x-2 ∧ t ∣ num+1 ∧ (t ∣ x ∨ t ∣ x-1) := by
  by_cases h0 : x < 450
  · exact rows (r := 360) (m := 90) (code := 93430495970580946705559501209192190056135275202221728591670325214400589505550597245475985689909627423386080351097306900915412340243767429173205293540652612289600249574354853068302307558810676847812843887739313470127193952782069781853687776771) (by rfl) (by omega) h0
  by_cases h90 : x < 540
  · exact rows (r := 450) (m := 90) (code := 93430495970580942263769610059550302745186649869203472692825831842481421012319847994809197989869114556350142788891267501254643911957719618828172234507344380660344762470144696119707490031750405679060631473364524119025620856246665902572268422659) (by rfl) (by omega) h90
  by_cases h180 : x < 630
  · exact rows (r := 540) (m := 90) (code := 226790784628178027745366645873975047740018395565258613465426771411367226249921939484336037529565840259872253689507260396701769005065350387061747124655743891764316438008023863954718303874010787999454122567455388101382034035113486136838301943299) (by rfl) (by omega) h180
  by_cases h270 : x < 720
  · exact rows (r := 630) (m := 90) (code := 4787712656717998363060758313793026861310577471982332100107386704488721511736493374327011949990597880895352361337602546914513822749686257980014302688594839532011348338716890185083420923016163678290438566117258571975998730065634111991722056353283) (by rfl) (by omega) h270
  by_cases h360 : x < 810
  · exact rows (r := 720) (m := 90) (code := 1347017209351993548751975007481582117945008852617318583674078128710362112505587986199521983252481422371981974382059919669107335172568222683254533036120499874236032371448272216307878217160174079762216252203996793194810136190909157376644364371459) (by rfl) (by omega) h360
  by_cases h450 : x < 900
  · exact rows (r := 810) (m := 90) (code := 386823131017294539206862871150586762452043487437945719601112935625342009054082977887763960733073542838766545770284981773696058046517170502405223819074907019296009544996774200569326849788470197975859661072693450148119789697665545394897750328835) (by rfl) (by omega) h450
  by_cases h540 : x < 990
  · exact rows (r := 900) (m := 90) (code := 173446669165139551857112384285979484272561092795473729726657621765598631495963245916775508652713206465170735809175462099034018108167402583862970456574896708487474109361548902811978450552566473298122990205837432673112829953629138408181307540995) (by rfl) (by omega) h540
  by_cases h630 : x < 1080
  · exact rows (r := 990) (m := 90) (code := 93430495970580958550332544274903341621276441723116991795839763101078010748065885388456324562639029906656512882564656415263308311145415470691215217883938957653523107105336341000692860661860229997944988663201236481795182760931016769657911379459) (by rfl) (by omega) h630
  by_cases h720 : x < 1081
  · exact rows (r := 1080) (m := 1) (code := 3) (by rfl) (by omega) h720
  omega

theorem Conjectures.Cuts.Refute662bf31c5a3ab51a832ad794 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∃ r ∈ Finset.Icc k (3*k), ∃ b c p q : ℕ,
          1 < b ∧ 1 < c ∧ Nat.Coprime r b ∧ Nat.Coprime (r+1) c ∧
          p+r+b = r*b ∧ q+(r+1)+c = (r+1)*c ∧
          Nat.Prime p ∧ Nat.Prime q ∧ p+q = n) := by
  intro h
  have hn : 2^360 ≤ num := by unfold num; omega
  have hu : num < 2*2^360 := by unfold num; omega
  have he : Even num := by exact ⟨1401083774383415514277267264801989157382416176442876556548789112109021447644998422670718966876558179350195262, rfl⟩
  obtain ⟨r,hr,b,c,p,q,hb,hc,_,_,ep,eq,hp,hq,hs⟩ :=
    h 360 (by omega) num hn hu he
  rw [Finset.mem_Icc] at hr
  obtain ⟨t,ht,hl,hd,hdv⟩ := coverAll r hr.1 hr.2
  have bp := Nat.mul_le_mul_left (r-1) (show 1 ≤ b-1 by omega)
  have bq := Nat.mul_le_mul_left r (show 1 ≤ c-1 by omega)
  have fp : p+1 = (r-1)*(b-1) := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
    omega
  have fq : q+1 = r*(c-1) := by
    rw [Nat.add_mul, Nat.one_mul] at eq
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [← fp, Nat.mul_one] at bp
  rw [← fq, Nat.mul_one] at bq
  rcases hdv with h1 | h2
  · exact impossible hp hs ht (by omega) hd (fq.symm ▸ dvd_mul_of_dvd_left h1 (c-1))
  · exact impossible hq (by omega : q+p = num) ht (by omega) hd (fp.symm ▸ dvd_mul_of_dvd_left h2 (b-1))
