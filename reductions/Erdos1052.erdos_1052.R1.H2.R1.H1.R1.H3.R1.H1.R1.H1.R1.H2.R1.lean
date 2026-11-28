import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @joshuadc11
-- uses note #223193

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  let rows : List (ℕ × List ℕ) := [(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])]
  ∀ q : ℕ, (∃ r ∈ rows, q ∈ r.2) → ∃ W : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = q) →
    (∃ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1) →
    (∀ k ∈ ([45,63,66,75,99,105,110,117,153,154,165,175,195,207,255,261,273,279,286,333,345,374,391,418,425,429,435,465,483,493,555,595,609,629,663,713,759,775,777,805,851,899,925,957,1015,1073,1085,1131,1147,1209,1221,1295,1443] : List ℕ), n.factorization 3 % (2 * k) ≠ k) →
    (∀ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 → q ∈ r.2) →
    (q = 5 → ∀ d ∈ ({6, 10, 14, 20, 26, 28, 34} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (q = 7 → ∀ d ∈ ({2, 19, 32, 37} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3 ∧ p ≠ q)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W

def H2 : Prop :=
  let rows : List (ℕ × List ℕ) := [(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])]
  ∀ q W : ℕ, (∃ r ∈ rows, q ∈ r.2) → ∃ D : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = q) →
    (∃ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1) →
    (∀ k ∈ ([45,63,66,75,99,105,110,117,153,154,165,175,195,207,255,261,273,279,286,333,345,374,391,418,425,429,435,465,483,493,555,595,609,629,663,713,759,775,777,805,851,899,925,957,1015,1073,1085,1131,1147,1209,1221,1295,1443] : List ℕ), n.factorization 3 % (2 * k) ≠ k) →
    (∀ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 → q ∈ r.2) →
    (q = 5 → ∀ d ∈ ({6, 10, 14, 20, 26, 28, 34} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d) →
    (q = 7 → ∀ d ∈ ({2, 19, 32, 37} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3 ∧ p ≠ q)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) → (∀ i < k, f i ∣ f (i + 1) + 1) → k ≤ D

def H3 : Prop :=
  let rows : List (ℕ × List ℕ) := [(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])]
  ∃ K : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1) →
    (∀ k ∈ ([45,63,66,75,99,105,110,117,153,154,165,175,195,207,255,261,273,279,286,333,345,374,391,418,425,429,435,465,483,493,555,595,609,629,663,713,759,775,777,805,851,899,925,957,1015,1073,1085,1131,1147,1209,1221,1295,1443] : List ℕ), n.factorization 3 % (2 * k) ≠ k) →
    (∀ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 → ∃ x ∈ r.2, x ∈ S) →
    (∃ c ∈ ({5, 7, 17, 19, 23, 31, 79} : Finset ℕ), ∀ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 → c ∈ r.2) →
    n.primeFactors.card ≤ K

lemma mod_of_active_here {e d : ℕ} (h : e % (2 * d) = d) : e ≡ d [MOD 2 * d] := by
  unfold Nat.ModEq
  rw [h]
  by_cases hd : d = 0
  · simp [hd]
  · exact (Nat.mod_eq_of_lt (by omega : d < 2 * d)).symm

set_option maxHeartbeats 8000000 in
lemma common_prime_mem {e : ℕ}
    (hforb : ∀ k ∈ ([45,63,66,75,99,105,110,117,153,154,165,175,195,207,255,261,273,279,286,333,345,374,391,418,425,429,435,465,483,493,555,595,609,629,663,713,759,775,777,805,851,899,925,957,1015,1073,1085,1131,1147,1209,1221,1295,1443] : List ℕ), e % (2 * k) ≠ k)
    (ha : ∃ r ∈ ([(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])] : List (ℕ × List ℕ)), e % (2 * r.1) = r.1) :
    ∃ c ∈ ({5, 7, 17, 19, 23, 31, 79} : Finset ℕ),
      ∀ r ∈ ([(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])] : List (ℕ × List ℕ)),
        e % (2 * r.1) = r.1 → c ∈ r.2 := by
  let rows : List (ℕ × List ℕ) := [(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])]
  let forbidden : List ℕ := [45,63,66,75,99,105,110,117,153,154,165,175,195,207,255,261,273,279,286,333,345,374,391,418,425,429,435,465,483,493,555,595,609,629,663,713,759,775,777,805,851,899,925,957,1015,1073,1085,1131,1147,1209,1221,1295,1443]
  let anchors : List (ℕ × ℕ) := [(6,5),(8,7),(9,19),(10,5),(12,7),(14,5),(15,31),(16,31),(17,7),(20,7),(21,7),(22,7),(23,5),(25,5),(26,5),(28,7),(29,5),(31,7),(32,7),(33,7),(34,5),(35,23),(37,17),(38,5)]
  let conflict (d f : ℕ) : Bool :=
    (d % Nat.gcd (2 * d) (2 * f) != f % Nat.gcd (2 * d) (2 * f)) ||
    forbidden.any (fun k =>
      Nat.lcm (2 * d) (2 * f) % (2 * k) == 0 &&
      Nat.lcm d f % (2 * d) == d &&
      Nat.lcm d f % (2 * f) == f &&
      Nat.lcm d f % (2 * k) == k)
  have conflict_not_both : ∀ {d f : ℕ}, e % (2 * d) = d → e % (2 * f) = f → conflict d f = true → False := by
    intro d f hd hf hc
    have a := mod_of_active_here hd
    have b := mod_of_active_here hf
    dsimp only [conflict] at hc
    rcases Bool.or_eq_true _ _ |>.mp hc with hc1 | hc2
    · have hne : d % Nat.gcd (2 * d) (2 * f) ≠ f % Nat.gcd (2 * d) (2 * f) := by simpa using hc1
      exact hne ((a.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans (b.of_dvd (Nat.gcd_dvd_right _ _)))
    · obtain ⟨k, hk, hcond⟩ := List.any_eq_true.mp hc2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨hdiv0, hld⟩, hlf⟩, hlk⟩
      have hdiv : (2 * k) ∣ Nat.lcm (2 * d) (2 * f) := Nat.dvd_of_mod_eq_zero hdiv0
      have c := mod_of_active_here hld
      have g := mod_of_active_here hlf
      have m := Nat.mod_lcm (a.trans c.symm) (b.trans g.symm)
      have eq := m.of_dvd hdiv
      exact hforb k hk ((show e % (2 * k) = Nat.lcm d f % (2 * k) from eq).trans hlk)
  have anchor_complete : ∀ r ∈ rows, r.1 ≠ 39 → ∃ a ∈ anchors, a.1 = r.1 := by decide
  have anchor_cert : ∀ a ∈ anchors, ∀ r ∈ rows, r.1 ≠ 39 → a.2 ∈ r.2 ∨ conflict a.1 r.1 = true := by decide
  have last_cert : ∀ r ∈ rows, 79 ∈ r.2 ∨ conflict 39 r.1 = true := by decide
  have anchor_mem : ∀ a ∈ anchors, a.2 ∈ ({5, 7, 17, 19, 23, 31, 79} : Finset ℕ) := by decide
  by_cases h39 : e % (2 * 39) = 39
  · refine ⟨79, by decide, ?_⟩
    intro r hr he
    rcases last_cert r hr with hm | hc
    · exact hm
    · exact (conflict_not_both h39 he hc).elim
  · obtain ⟨r, hr, he⟩ := ha
    have hn : r.1 ≠ 39 := fun eq => h39 (eq ▸ he)
    obtain ⟨a, haa, ae⟩ := anchor_complete r hr hn
    have hae : e % (2 * a.1) = a.1 := ae ▸ he
    refine ⟨a.2, anchor_mem a haa, ?_⟩
    intro s hs hse
    have hsn : s.1 ≠ 39 := fun eq => h39 (eq ▸ hse)
    rcases anchor_cert a haa s hs hsn with hm | hc
    · exact hm
    · exact (conflict_not_both hae hse hc).elim

lemma terminal_cover_here {P : Finset ℕ} {D : ℕ}
    (less : ∀ c ∈ P, ∀ p ∈ P, c ∣ p + 1 → c < p)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q)
    (depth : ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →
      (∀ i < k, f i ∣ f (i + 1) + 1) → k ≤ D) :
    P.card ≤ (D + 1) * (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card := by
  classical
  let T := P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)
  let up (c : ℕ) := if h : ∃ p ∈ P, c ∣ p + 1 then h.choose else 0
  have hup {c p : ℕ} (hc : c ∈ P) (hp : p ∈ P) (hdiv : c ∣ p + 1) : up c = p := by
    have ex : ∃ q ∈ P, c ∣ q + 1 := ⟨p, hp, hdiv⟩
    dsimp only [up]
    rw [dif_pos ex]
    exact unique c hc _ ex.choose_spec.1 p hp ex.choose_spec.2 hdiv
  have reach : ∀ p ∈ P, ∃ t ∈ T, ∃ k : ℕ, up^[k] t = p ∧
      (∀ i ≤ k, up^[i] t ∈ P) ∧ (∀ i < k, up^[i] t ∣ up^[i + 1] t + 1) := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      by_cases ht : ∀ c ∈ P, ¬ c ∣ p + 1
      · exact ⟨p, Finset.mem_filter.mpr ⟨hp, ht⟩, 0, rfl,
          fun i hi => by simpa [show i = 0 by omega] using hp,
          fun i hi => by omega⟩
      · push Not at ht
        obtain ⟨c, hc, hd⟩ := ht
        obtain ⟨t, ht, k, he, hm, hs⟩ := ih c (less c hc p hp hd) hc
        have hn : up^[k + 1] t = p := by rw [Function.iterate_succ_apply', he, hup hc hp hd]
        refine ⟨t, ht, k + 1, hn, ?_, ?_⟩
        · intro i hi
          by_cases h : i ≤ k
          · exact hm i h
          · simpa [show i = k + 1 by omega, hn] using hp
        · intro i hi
          by_cases h : i < k
          · exact hs i h
          · simpa only [show i = k by omega, hn, he] using hd
  have cover : P ⊆ (Finset.range (D + 1)).biUnion (fun k => T.image (up^[k])) := by
    intro p hp
    obtain ⟨t, ht, k, he, hm, hs⟩ := reach p hp
    have hk := depth (fun i => up^[i] t) k hm hs
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨t, ht, he⟩⟩
  calc P.card ≤ _ := Finset.card_le_card cover
       _ ≤ ∑ k ∈ Finset.range (D + 1), (T.image (up^[k])).card := Finset.card_biUnion_le
       _ ≤ ∑ _k ∈ Finset.range (D + 1), T.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
       _ = _ := by simp [T]

lemma simple_unique_here {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hrp := Nat.prime_of_mem_primeFactors hr
    have h1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hr
    by_contra hne
    exact hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hh), Finset.ne_of_mem_erase hh⟩
  have E := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.kernel_balance (N := S) h
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h) hs
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z →
      c ∈ S := by
    intro c hc hcd
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hcd
    have hz' := (Finset.mem_filter.mp hz)
    have hzp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hz'.1)
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hz'.2
  have hu := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E).2.2.1
  change ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q
  intro c hc p hp q hq
  exact hu c (hP c hc).1 (hP c hc).2 (Finset.mem_filter.mp hc).2 p hp q hq

lemma table5_of_pair_five {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS5 : ∀ p, p ∈ S ↔ p = 3 ∨ p = 5) :
    ∀ d ∈ ({6, 10, 14, 20, 26, 28, 34} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d := by
  have h5S : 5 ∈ S := (hS5 5).mpr (Or.inr rfl)
  have ht5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.table5 hn hS h5S
  have hc5 : ∀ d ∈ ({6, 10, 14, 20, 26, 28, 34} : Finset ℕ),
      ∃ r ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        r.1 = d ∧ 3 ∉ r.2 ∧ 5 ∉ r.2 := by decide
  intro d hd hmod
  obtain ⟨r, hr, hrd, hr3, hr5⟩ := hc5 d hd
  obtain ⟨c, hcr, hcS⟩ := ht5 r hr (hrd ▸ hmod)
  rcases (hS5 c).mp hcS with rfl | rfl
  · exact hr3 hcr
  · exact hr5 hcr

lemma table7_of_pair_seven {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS7 : ∀ p, p ∈ S ↔ p = 3 ∨ p = 7) :
    ∀ d ∈ ({2, 19, 32, 37} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d := by
  have h7S : 7 ∈ S := (hS7 7).mpr (Or.inr rfl)
  have ht7 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.table7 hn hS h7S
  have hc7 : ∀ d ∈ ({2, 19, 32, 37} : Finset ℕ),
      ∃ r ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        r.1 = d ∧ 3 ∉ r.2 ∧ 7 ∉ r.2 := by decide
  intro d hd hmod
  obtain ⟨r, hr, hrd, hr3, hr7⟩ := hc7 d hd
  obtain ⟨c, hcr, hcS⟩ := ht7 r hr (hrd ▸ hmod)
  rcases (hS7 c).mp hcS with rfl | rfl
  · exact hr3 hcr
  · exact hr7 hcr

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h₁ h₂ h₃
  choose w hw using h₁
  choose depth hd using h₂
  obtain ⟨K₃, hK₃⟩ := h₃
  let rows : List (ℕ × List ℕ) := [(6,[73,37,19,5]),(8,[193,97,7]),(9,[37,19]),(10,[5]),(12,[41,6481,7]),(14,[29,5]),(15,[61,31]),(16,[21523361,61,31]),(17,[103,13,307,7]),(20,[41,42521761,21260881,10630441,139,7]),(21,[7]),(22,[5501,570461,3067,13,7]),(23,[23535794707,79,74480363,98519,5]),(25,[151,19,22996651,29,5]),(26,[4795973261,266442959,5]),(28,[41,430697,3121,7]),(29,[5385997,2692999,5]),(31,[6883,1721,41,7]),(32,[926510094425921,6883,1721,41,7]),(33,[661,331,83,7]),(34,[956353,68311,8539,5]),(35,[547,137,374857981681,2851,23]),(37,[18427,271,17]),(38,[5301533,126227,157,79,5]),(39,[157,79])]
  let Q := (rows.flatMap Prod.snd).toFinset
  let bound (q : ℕ) :=
    if hq : ∃ r ∈ rows, q ∈ r.2 then
      3 + (depth q (w q hq) hq + 1) * w q hq
    else 0
  let K := max (Q.sup bound) K₃
  refine ⟨K, ?_⟩
  intro n hn S hS h3S hScard hactive hforb
  have hforb' : ∀ k ∈ ([45,63,66,75,99,105,110,117,153,154,165,175,195,207,255,261,273,279,286,333,345,374,391,418,425,429,435,465,483,493,555,595,609,629,663,713,759,775,777,805,851,899,925,957,1015,1073,1085,1131,1147,1209,1221,1295,1443] : List ℕ),
      n.factorization 3 % (2 * k) ≠ k := by
    intro k hk
    exact hforb k hk
  have covers : ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      ∃ r ∈ rows, r.1 = d := by decide
  have hactive_row : ∃ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 := by
    push Not at hactive
    obtain ⟨d, hd, hde⟩ := hactive
    obtain ⟨r, hr, hrd⟩ := covers d hd
    exact ⟨r, hr, hrd ▸ hde⟩
  have ht3 : ∀ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 → ∃ x ∈ r.2, x ∈ S := by
    intro r hr hmod
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1.table3 hn hS h3S r hr hmod
  by_cases hcard2 : S.card = 2
  · obtain ⟨r₀, hr₀, hmod₀⟩ := hactive_row
    obtain ⟨q, hqr₀, hqS⟩ := ht3 r₀ hr₀ hmod₀
    have hno3 : ∀ r ∈ rows, 3 ∉ r.2 := by decide
    have hq3 : q ≠ 3 := fun eq => hno3 r₀ hr₀ (eq ▸ hqr₀)
    have hsubS : ({3, q} : Finset ℕ) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> assumption
    have hcard_pair : ({3, q} : Finset ℕ).card = 2 := Finset.card_pair hq3.symm
    have hSeq : S = {3, q} := (Finset.eq_of_subset_of_card_le hsubS (by omega)).symm
    have hSpair : ∀ p, p ∈ S ↔ p = 3 ∨ p = q := by
      intro p
      rw [hSeq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hSchar : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = q := fun p =>
      (hS p).symm.trans (hSpair p)
    have hqrows : ∀ r ∈ rows, n.factorization 3 % (2 * r.1) = r.1 → q ∈ r.2 := by
      intro r hr hmod
      obtain ⟨x, hxr, hxS⟩ := ht3 r hr hmod
      rcases (hSpair x).mp hxS with rfl | rfl
      · exact (hno3 r hr hxr).elim
      · exact hxr
    have hq5 : q = 5 → ∀ d ∈ ({6, 10, 14, 20, 26, 28, 34} : Finset ℕ), n.factorization 5 % (2 * d) ≠ d := by
      intro hqeq
      subst hqeq
      exact table5_of_pair_five hn hS hSpair
    have hq7 : q = 7 → ∀ d ∈ ({2, 19, 32, 37} : Finset ℕ), n.factorization 7 % (2 * d) ≠ d := by
      intro hqeq
      subst hqeq
      exact table7_of_pair_seven hn hS hSpair
    have hq_mem : ∃ r ∈ rows, q ∈ r.2 := ⟨r₀, hr₀, hqr₀⟩
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3 ∧ p ≠ q)
    have hPeq : P = (n.primeFactors.erase 2).filter (fun p => p ∉ S) := by
      ext p
      simp only [P, Finset.mem_filter, hSpair, not_or]
    have hwidth := hw q hq_mem n hn hSchar ⟨r₀, hr₀, hmod₀⟩ hforb' hqrows hq5 hq7
    have hdepth := hd q (w q hq_mem) hq_mem n hn hSchar ⟨r₀, hr₀, hmod₀⟩ hforb' hqrows hq5 hq7 hwidth
    have hpP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
      intro p hp
      have hh := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hh), Finset.ne_of_mem_erase hh⟩
    have less : ∀ c ∈ P, ∀ p ∈ P, c ∣ p + 1 → c < p := by
      intro c hc p hp hcdiv
      have hh := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
        (hpP c hc).1 (hpP c hc).2 (hpP p hp).1 (hpP p hp).2 hcdiv
      have := (hpP c hc).1.two_le
      omega
    have uniq : ∀ c ∈ P, ∀ p ∈ P, ∀ r ∈ P, c ∣ p + 1 → c ∣ r + 1 → p = r := by
      rw [hPeq]
      exact simple_unique_here hn hS
    have hcP := (terminal_cover_here less uniq hdepth).trans (Nat.mul_le_mul_left _ hwidth)
    have hsub : n.primeFactors ⊆ {2, 3, q} ∪ P := by
      intro p hp
      by_cases h2 : p = 2
      · simp [h2]
      by_cases h3p : p = 3
      · simp [h3p]
      by_cases hqp : p = q
      · simp [hqp]
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, hp⟩, h3p, hqp⟩)
    have hcard_tri : ({2, 3, q} : Finset ℕ).card ≤ 3 := by
      have := Finset.card_insert_le 2 ({3, q} : Finset ℕ)
      omega
    have hqQ : q ∈ Q := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r₀, hr₀, hqr₀⟩)
    have hbound : n.primeFactors.card ≤ bound q := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le ({2, 3, q} : Finset ℕ) P
      dsimp only [bound]
      rw [dif_pos hq_mem]
      omega
    exact hbound.trans ((Finset.le_sup hqQ).trans (le_max_left _ _))
  · have h3card : 3 ≤ S.card := by omega
    have hcp := common_prime_mem hforb' hactive_row
    exact (hK₃ n hn S hS h3S h3card hactive_row hforb' ht3 hcp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
