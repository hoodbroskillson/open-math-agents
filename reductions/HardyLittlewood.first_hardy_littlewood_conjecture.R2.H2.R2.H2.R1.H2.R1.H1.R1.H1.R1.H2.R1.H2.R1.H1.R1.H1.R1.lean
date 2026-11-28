import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1: Selberg Sieve Exact Diagonalization

This reduction diagonalizes the multiplicative Selberg quadratic form `parent.H1` by choosing
optimal Selberg sieve weights supported on odd squarefree integers coprime to `W`:
- `H1`: Mertens-type lower bound `c * (log (N + 2))^2 ≤ G(z)` for the Selberg sum `G(z)`.
- `H2`: Elementary Selberg weight boundedness `f(d) * G_d(z) ≤ G(z)`, ensuring `|lam d| ≤ 1`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset
open scoped Topology

/-- Mertens-type lower bound for the Selberg sieve sum over odd squarefree integers coprime to `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let z := Nat.sqrt (Nat.sqrt N)
      c * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
        ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W)),
          ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

/-- Elementary Selberg weight boundedness ensuring `|lam d| ≤ 1` for all optimal sieve weights. -/
def H2 : Prop :=
  ∀ (W z d : ℕ), 0 < W →
    d ∈ (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W)) →
    ((d : ℝ) / (2 : ℝ) ^ d.primeFactors.card) *
      (∑ k ∈ (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W) ∧ d ∣ k),
        ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)) ≤
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W)),
        ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hne : n ≠ 0 := hn.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hne
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = ∏ p ∈ n.primeFactors, p := by
    apply Finset.prod_congr rfl
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hdvd : p ^ 2 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hne).mpr h2
      rw [sq] at hdvd
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (hn p hdvd))
    have h1 : n.factorization p = 1 := by omega
    rw [h1, pow_one]
  rw [← heq, hfac]

lemma primeFactors_prod_of_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := ht a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => ht p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hs_prime p hp).ne_zero)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hprod_ne,
      ih hs_prime, ha_prime.primeFactors, Finset.singleton_union]

lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_ne_zero ha hb,
    ha, hb, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hdvd_mul : p ∣ a * b := dvd_trans hdvd (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hdvd_mul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩

lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq, Nat.gcd_ne_zero_left ha,
    ha, hb, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
  tauto

lemma lcm_density_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 : ℝ) ^ (Nat.lcm a b).primeFactors.card / ((Nat.lcm a b : ℕ) : ℝ) =
      (((Nat.gcd a b : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.gcd a b).primeFactors.card) /
        (((a : ℝ) / (2 : ℝ) ^ a.primeFactors.card) *
          ((b : ℝ) / (2 : ℝ) ^ b.primeFactors.card)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hlcm_ne : (Nat.lcm a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero ha hb)
  have hmul_nat : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have hcard :
      (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
        a.primeFactors.card + b.primeFactors.card := by
    rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
    exact Finset.card_union_add_card_inter a.primeFactors b.primeFactors
  have hpow :
      (2 : ℝ) ^ (Nat.lcm a b).primeFactors.card * (2 : ℝ) ^ (Nat.gcd a b).primeFactors.card =
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  have h2a : (2 : ℝ) ^ a.primeFactors.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2b : (2 : ℝ) ^ b.primeFactors.card ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2g : (2 : ℝ) ^ (Nat.gcd a b).primeFactors.card ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  calc
    (2 : ℝ) ^ (Nat.lcm a b).primeFactors.card *
        (2 : ℝ) ^ (Nat.gcd a b).primeFactors.card * (a : ℝ) * (b : ℝ)
      = ((2 : ℝ) ^ (Nat.lcm a b).primeFactors.card *
          (2 : ℝ) ^ (Nat.gcd a b).primeFactors.card) * ((a : ℝ) * (b : ℝ)) := by ring
    _ = ((2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card) *
          ((Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ)) := by rw [hpow, hmul_nat]
    _ = (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) *
          (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by ring

lemma f_eq_sum_divisors_h {n : ℕ} (hn : Squarefree n) :
    (n : ℝ) / (2 : ℝ) ^ n.primeFactors.card =
      ∑ k ∈ n.divisors, ∏ p ∈ k.primeFactors, ((p : ℝ) - 2) / (2 : ℝ) := by
  have hprod_nat : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree hn
  have hprod_real : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast
    rfl
  have h2pow : (2 : ℝ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
    rw [Finset.prod_const]
  have hstep1 :
      (n : ℝ) / (2 : ℝ) ^ n.primeFactors.card =
        ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - 2) / (2 : ℝ)) := by
    rw [hprod_real, h2pow, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    ring
  rw [hstep1, Finset.prod_one_add]
  apply Finset.sum_bij (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ n.primeFactors := Finset.mem_powerset.mp ht
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset t n.primeFactors id hsub
    rw [hprod_nat] at hdvd
    exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne_zero⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₂ hp)).1
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
  · intro k hk
    have hkn : k ∣ n := (Nat.mem_divisors.mp hk).1
    have hk_sqf : Squarefree k := hn.squarefree_of_dvd hkn
    refine ⟨k.primeFactors, ?_, prod_primeFactors_eq_of_squarefree hk_sqf⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hkn, hn.ne_zero⟩
  · intro t ht
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht hp)).1
    rw [primeFactors_prod_of_primes ht_prime]

lemma sum_powerset_neg_one_pow (s : Finset ℕ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  have h1 : ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = ∑ t ∈ s.powerset, ∏ _p ∈ t, (-1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_const]
  rw [h1, ← Finset.prod_one_add]
  have h0 : ∏ _p ∈ s, (1 + (-1 : ℝ)) = (0 : ℝ) ^ s.card := by
    simp [Finset.prod_const]
  rw [h0]
  by_cases hs : s = ∅
  · simp [hs]
  · have hpos : s.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    simp [hs, zero_pow hpos]

lemma sum_divisors_between_neg_one_pow {k m : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
      if k = m then (-1 : ℝ) ^ k.primeFactors.card else 0 := by
  have hk_sqf : Squarefree k := hm.squarefree_of_dvd hkm
  have hk_ne : k ≠ 0 := hk_sqf.ne_zero
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hsub_km : k.primeFactors ⊆ m.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hkm, hm_ne⟩
  have hbij :
      ∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
        ∑ t ∈ (m.primeFactors \ k.primeFactors).powerset,
          (-1 : ℝ) ^ k.primeFactors.card * (-1 : ℝ) ^ t.card := by
    symm
    apply Finset.sum_bij (fun t _ => k * ∏ p ∈ t, p)
    · intro t ht
      have ht_sub : t ⊆ m.primeFactors \ k.primeFactors := Finset.mem_powerset.mp ht
      have hdisj : Disjoint k.primeFactors t :=
        Finset.disjoint_left.mpr (fun p hpk hpt => (Finset.mem_sdiff.mp (ht_sub hpt)).2 hpk)
      have hunion_sub : k.primeFactors ∪ t ⊆ m.primeFactors :=
        Finset.union_subset hsub_km (fun p hp => (Finset.mem_sdiff.mp (ht_sub hp)).1)
      have hprod_eq : k * ∏ p ∈ t, p = ∏ p ∈ k.primeFactors ∪ t, p := by
        rw [Finset.prod_union hdisj, prod_primeFactors_eq_of_squarefree hk_sqf]
      have hdvd_m : k * ∏ p ∈ t, p ∣ m := by
        rw [hprod_eq, ← prod_primeFactors_eq_of_squarefree hm]
        exact Finset.prod_dvd_prod_of_subset _ _ id hunion_sub
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_m, hm_ne⟩, dvd_mul_right k _⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁_sub : t₁ ⊆ m.primeFactors \ k.primeFactors := Finset.mem_powerset.mp ht₁
      have ht₂_sub : t₂ ⊆ m.primeFactors \ k.primeFactors := Finset.mem_powerset.mp ht₂
      have h1 : ∀ p ∈ t₁, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (ht₁_sub hp)).1).1
      have h2 : ∀ p ∈ t₂, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (ht₂_sub hp)).1).1
      have hmul : ∏ p ∈ t₁, p = ∏ p ∈ t₂, p := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk_ne) heq
      have := congrArg Nat.primeFactors hmul
      rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
    · intro d hd
      have hd_div : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hkd : k ∣ d := (Finset.mem_filter.mp hd).2
      have hd_sqf : Squarefree d := hm.squarefree_of_dvd hd_div
      have hsub_kd : k.primeFactors ⊆ d.primeFactors := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
          dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hkd, hd_sqf.ne_zero⟩
      have hsub_dm : d.primeFactors ⊆ m.primeFactors := by
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
          dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hd_div, hm_ne⟩
      refine ⟨d.primeFactors \ k.primeFactors, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨hsub_dm (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
      · have hdisj : Disjoint k.primeFactors (d.primeFactors \ k.primeFactors) :=
          Finset.disjoint_sdiff
        have hunion : k.primeFactors ∪ (d.primeFactors \ k.primeFactors) = d.primeFactors :=
          Finset.union_sdiff_of_subset hsub_kd
        calc
          k * ∏ p ∈ d.primeFactors \ k.primeFactors, p
            = (∏ p ∈ k.primeFactors, p) * ∏ p ∈ d.primeFactors \ k.primeFactors, p := by
                rw [prod_primeFactors_eq_of_squarefree hk_sqf]
          _ = ∏ p ∈ k.primeFactors ∪ (d.primeFactors \ k.primeFactors), p := by
                rw [← Finset.prod_union hdisj]
          _ = ∏ p ∈ d.primeFactors, p := by rw [hunion]
          _ = d := prod_primeFactors_eq_of_squarefree hd_sqf
    · intro t ht
      have ht_sub : t ⊆ m.primeFactors \ k.primeFactors := Finset.mem_powerset.mp ht
      have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp (ht_sub hp)).1).1
      have hprod_ne : (∏ p ∈ t, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (ht_prime p hp).ne_zero)
      have hdisj : Disjoint k.primeFactors t :=
        Finset.disjoint_left.mpr (fun p hpk hpt => (Finset.mem_sdiff.mp (ht_sub hpt)).2 hpk)
      rw [Nat.primeFactors_mul hk_ne hprod_ne, primeFactors_prod_of_primes ht_prime,
        Finset.card_union_of_disjoint hdisj, pow_add]
  rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow]
  have hsdiff_iff : m.primeFactors \ k.primeFactors = ∅ ↔ k = m := by
    constructor
    · intro hempty
      have hsub_mk : m.primeFactors ⊆ k.primeFactors := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have heq_pf : k.primeFactors = m.primeFactors := Finset.Subset.antisymm hsub_km hsub_mk
      rw [← prod_primeFactors_eq_of_squarefree hk_sqf, ← prod_primeFactors_eq_of_squarefree hm, heq_pf]
    · intro heq
      subst heq
      simp
  by_cases h : k = m
  · rw [if_pos (hsdiff_iff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun hs => h (hsdiff_iff.mp hs)), if_neg h, mul_zero]

lemma three_le_of_mem_primeFactors_of_coprime_two {n p : ℕ} (hcop : Nat.Coprime n 2)
    (hp : p ∈ n.primeFactors) : 3 ≤ p := by
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd : p ∣ n := (Nat.mem_primeFactors.mp hp).2.1
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h1 : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd hp_dvd dvd_rfl
    rw [hcop.gcd_eq_one] at h1
    omega
  have := hp_prime.two_le
  omega

lemma h_pos_of_coprime_two {n : ℕ} (hcop : Nat.Coprime n 2) :
    0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) / (2 : ℝ) := by
  apply Finset.prod_pos
  intro p hp
  have hp3 : 3 ≤ p := three_le_of_mem_primeFactors_of_coprime_two hcop hp
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  linarith

lemma inv_h_eq (n : ℕ) :
    (∏ p ∈ n.primeFactors, ((p : ℝ) - 2) / (2 : ℝ))⁻¹ =
      ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [inv_div]

theorem main :
    H1 → H2 →
      OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 W hWpos
  obtain ⟨c, hcpos, hN_ev⟩ := hH1 W hWpos
  refine ⟨1 / c, one_div_pos.mpr hcpos, ?_⟩
  filter_upwards [hN_ev, Filter.eventually_ge_atTop 1] with N hG_lb hN1
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hz1 : 1 ≤ z := by
    have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  set S : Finset ℕ := (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W))
  let f : ℕ → ℝ := fun n => (n : ℝ) / (2 : ℝ) ^ n.primeFactors.card
  let h : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) / (2 : ℝ)
  let hinv : ℕ → ℝ := fun n => ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)
  have hhinv : ∀ n, (h n)⁻¹ = hinv n := fun n => inv_h_eq n
  set G : ℝ := ∑ k ∈ S, hinv k
  have h1_mem : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one, Nat.coprime_one_left _⟩
  have hcop2_of_mem : ∀ k ∈ S, Nat.Coprime k 2 := fun k hk =>
    (Finset.mem_filter.mp hk).2.2.coprime_dvd_right (dvd_mul_right 2 W)
  have hh_pos : ∀ k ∈ S, 0 < h k := fun k hk => h_pos_of_coprime_two (hcop2_of_mem k hk)
  have hhinv_pos : ∀ k ∈ S, 0 < hinv k := fun k hk => by
    rw [← hhinv k]
    exact inv_pos.mpr (hh_pos k hk)
  have hG_pos : 0 < G := by
    have hterm : hinv 1 ≤ G :=
      Finset.single_le_sum (fun k hk => (hhinv_pos k hk).le) h1_mem
    linarith [hhinv_pos 1 h1_mem]
  have hf_pos : ∀ d ∈ S, 0 < f d := fun d hd => by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    exact div_pos hd_pos (pow_pos two_pos _)
  let lam : ℕ → ℝ := fun d =>
    if d ∈ S then
      ((-1 : ℝ) ^ d.primeFactors.card) * f d *
        (∑ m ∈ S.filter (fun m => d ∣ m), hinv m) / G
    else 0
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · -- lam 1 = 1
    simp only [lam, if_pos h1_mem]
    have hf1 : f 1 = 1 := by simp [f]
    have hfilt1 : S.filter (fun m => 1 ∣ m) = S := by
      ext m
      simp
    rw [Nat.primeFactors_one, Finset.card_empty, pow_zero, hf1, hfilt1]
    field_simp [hG_pos.ne']
    rfl
  · -- ∀ d, |lam d| ≤ 1
    intro d
    by_cases hd : d ∈ S
    · simp only [lam, if_pos hd]
      have hGd_nonneg : 0 ≤ ∑ m ∈ S.filter (fun m => d ∣ m), hinv m :=
        Finset.sum_nonneg (fun m hm => (hhinv_pos m (Finset.mem_filter.mp hm).1).le)
      have hnum_nonneg : 0 ≤ f d * (∑ m ∈ S.filter (fun m => d ∣ m), hinv m) :=
        mul_nonneg (hf_pos d hd).le hGd_nonneg
      have habs :
          |((-1 : ℝ) ^ d.primeFactors.card) * f d *
              (∑ m ∈ S.filter (fun m => d ∣ m), hinv m) / G| =
            f d * (∑ m ∈ S.filter (fun m => d ∣ m), hinv m) / G := by
        rw [abs_div, abs_of_pos hG_pos, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg hnum_nonneg]
      rw [habs, div_le_one hG_pos]
      have hH2d := hH2 W z d hWpos hd
      have hfilt_eq :
          S.filter (fun m => d ∣ m) =
            (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W) ∧ d ∣ k) := by
        ext k
        simp only [S, Finset.mem_filter]
        tauto
      rw [hfilt_eq]
      exact hH2d
    · simp [lam, hd]
  · -- support condition
    intro d hnot
    have hd_not : d ∉ S := by
      intro hdS
      have h2 := (Finset.mem_filter.mp hdS).2
      exact hnot ⟨h2.1, h2.2.coprime_dvd_right (dvd_mul_left W 2)⟩
    simp [lam, hd_not]
  · -- quadratic form evaluation and bound
    have hdiag :
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            ((2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
          ∑ k ∈ S, h k * (∑ d ∈ S.filter (fun d => k ∣ d), lam d / f d) ^ 2 := by
      have hrestrict :
          ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
            lam d₁ * lam d₂ *
              ((2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
            ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              (lam d₁ / f d₁) * (lam d₂ / f d₂) *
                ∑ k ∈ S, if k ∣ d₁ ∧ k ∣ d₂ then h k else 0 := by
        rw [← Finset.sum_filter_of_ne (p := fun k => Squarefree k ∧ Nat.Coprime k (2 * W))]
        · apply Finset.sum_congr rfl
          intro d₁ hd₁
          rw [← Finset.sum_filter_of_ne (p := fun k => Squarefree k ∧ Nat.Coprime k (2 * W))]
          · apply Finset.sum_congr rfl
            intro d₂ hd₂
            have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
            have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
            have hg_sqf : Squarefree (Nat.gcd d₁ d₂) :=
              (Finset.mem_filter.mp hd₁).2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
            rw [lcm_density_eq hd₁_pos.ne' hd₂_pos.ne']
            have hstep :
                lam d₁ * lam d₂ * (f (Nat.gcd d₁ d₂) / (f d₁ * f d₂)) =
                  (lam d₁ / f d₁) * (lam d₂ / f d₂) * f (Nat.gcd d₁ d₂) := by ring
            have hfg : f (Nat.gcd d₁ d₂) = ∑ k ∈ (Nat.gcd d₁ d₂).divisors, h k :=
              f_eq_sum_divisors_h hg_sqf
            rw [hstep, hfg]
            congr 1
            have hdiv_eq :
                (Nat.gcd d₁ d₂).divisors = S.filter (fun k => k ∣ d₁ ∧ k ∣ d₂) := by
              ext k
              simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
                Nat.gcd_ne_zero_left hd₁_pos.ne', not_false_eq_true, and_true,
                Finset.mem_filter, S, Finset.mem_Icc]
              constructor
              · rintro ⟨hk1, hk2⟩
                have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by
                  rw [h0, zero_dvd_iff] at hk1; exact hd₁_pos.ne' hk1)
                have hk_le : k ≤ z := le_trans (Nat.le_of_dvd hd₁_pos hk1)
                  (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).2
                have hk_sqf : Squarefree k := (Finset.mem_filter.mp hd₁).2.1.squarefree_of_dvd hk1
                have hk_cop : Nat.Coprime k (2 * W) :=
                  (Finset.mem_filter.mp hd₁).2.2.coprime_dvd_left hk1
                exact ⟨⟨⟨hk_pos, hk_le⟩, hk_sqf, hk_cop⟩, hk1, hk2⟩
              · rintro ⟨_, hk1, hk2⟩
                exact ⟨hk1, hk2⟩
            rw [hdiv_eq, Finset.sum_filter]
          · intro d₂ hd₂ hne
            by_contra hnot
            apply hne
            have hd₂_not : d₂ ∉ S := fun hS => hnot (Finset.mem_filter.mp hS).2
            simp [lam, hd₂_not]
        · intro d₁ hd₁ hne
          by_contra hnot
          apply hne
          have hd₁_not : d₁ ∉ S := fun hS => hnot (Finset.mem_filter.mp hS).2
          simp [lam, hd₁_not]
      rw [hrestrict]
      calc
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (lam d₁ / f d₁) * (lam d₂ / f d₂) *
              (∑ k ∈ S, if k ∣ d₁ ∧ k ∣ d₂ then h k else 0)
          = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ k ∈ S,
              if k ∣ d₁ ∧ k ∣ d₂ then (lam d₁ / f d₁) * (lam d₂ / f d₂) * h k else 0 := by
            apply Finset.sum_congr rfl
            intro d₁ _
            apply Finset.sum_congr rfl
            intro d₂ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            split_ifs <;> ring
        _ = ∑ d₁ ∈ S, ∑ k ∈ S, ∑ d₂ ∈ S,
              if k ∣ d₁ ∧ k ∣ d₂ then (lam d₁ / f d₁) * (lam d₂ / f d₂) * h k else 0 := by
            apply Finset.sum_congr rfl
            intro d₁ _
            rw [Finset.sum_comm]
        _ = ∑ k ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if k ∣ d₁ ∧ k ∣ d₂ then (lam d₁ / f d₁) * (lam d₂ / f d₂) * h k else 0 := by
            rw [Finset.sum_comm]
        _ = ∑ k ∈ S, h k * (∑ d ∈ S.filter (fun d => k ∣ d), lam d / f d) ^ 2 := by
            apply Finset.sum_congr rfl
            intro k _
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            simp only [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d₁ _
            by_cases h1 : k ∣ d₁
            · simp only [h1, true_and, if_true, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro d₂ _
              by_cases h2 : k ∣ d₂
              · simp only [h2, if_true]; ring
              · simp [h2]
            · simp [h1]
    have hy_eval :
        ∀ k ∈ S,
          ∑ d ∈ S.filter (fun d => k ∣ d), lam d / f d =
            ((-1 : ℝ) ^ k.primeFactors.card) * hinv k / G := by
      intro k hk
      have hterm_eq :
          ∑ d ∈ S.filter (fun d => k ∣ d), lam d / f d =
            (∑ d ∈ S.filter (fun d => k ∣ d),
              ((-1 : ℝ) ^ d.primeFactors.card) *
                (∑ m ∈ S.filter (fun m => d ∣ m), hinv m)) / G := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro d hd
        have hdS : d ∈ S := (Finset.mem_filter.mp hd).1
        have hfd : f d ≠ 0 := (hf_pos d hdS).ne'
        simp only [lam, if_pos hdS]
        field_simp [hfd, hG_pos.ne']
      rw [hterm_eq]
      congr 1
      calc
        ∑ d ∈ S.filter (fun d => k ∣ d),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (∑ m ∈ S.filter (fun m => d ∣ m), hinv m)
          = ∑ d ∈ S, ∑ m ∈ S,
              if k ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * hinv m else 0 := by
            simp only [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro d _
            by_cases hkd : k ∣ d
            · simp only [hkd, true_and, if_true, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro m _
              split_ifs <;> ring
            · simp [hkd]
        _ = ∑ m ∈ S, ∑ d ∈ S,
              if k ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * hinv m else 0 := by
            rw [Finset.sum_comm]
        _ = ∑ m ∈ S, if k = m then ((-1 : ℝ) ^ k.primeFactors.card) * hinv m else 0 := by
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hkm : k ∣ m
            · have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2.1
              have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              have hinner_eq :
                  (∑ d ∈ S, if k ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * hinv m else 0) =
                    (∑ d ∈ m.divisors.filter (fun d => k ∣ d), (-1 : ℝ) ^ d.primeFactors.card) * hinv m := by
                rw [Finset.sum_mul, ← Finset.sum_filter]
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext d
                simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hm_pos.ne',
                  not_false_eq_true, and_true, S, Finset.mem_Icc]
                constructor
                · rintro ⟨_, hkd, hdm⟩
                  exact ⟨hdm, hkd⟩
                · rintro ⟨hdm, hkd⟩
                  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by
                    rw [h0, zero_dvd_iff] at hdm; exact hm_pos.ne' hdm)
                  have hd_le : d ≤ z := le_trans (Nat.le_of_dvd hm_pos hdm)
                    (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
                  have hd_sqf : Squarefree d := hm_sqf.squarefree_of_dvd hdm
                  have hd_cop : Nat.Coprime d (2 * W) :=
                    (Finset.mem_filter.mp hm).2.2.coprime_dvd_left hdm
                  exact ⟨⟨⟨hd_pos, hd_le⟩, hd_sqf, hd_cop⟩, hkd, hdm⟩
              rw [hinner_eq, sum_divisors_between_neg_one_pow hm_sqf hkm]
              split_ifs <;> ring
            · have hne : k ≠ m := fun heq => hkm (heq ▸ dvd_rfl)
              rw [if_neg hne]
              apply Finset.sum_eq_zero
              intro d _
              rw [if_neg]
              rintro ⟨hkd, hdm⟩
              exact hkm (dvd_trans hkd hdm)
        _ = ((-1 : ℝ) ^ k.primeFactors.card) * hinv k := by
            simp [hk]
    have hquad_eq :
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          lam d₁ * lam d₂ *
            ((2 : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
          1 / G := by
      rw [hdiag]
      have hsum_step :
          ∑ k ∈ S, h k * (∑ d ∈ S.filter (fun d => k ∣ d), lam d / f d) ^ 2 =
            ∑ k ∈ S, hinv k / G ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hy_eval k hk]
        have hhk_ne : h k ≠ 0 := (hh_pos k hk).ne'
        have hmul : h k * hinv k = 1 := by
          rw [← hhinv k]
          exact mul_inv_cancel₀ hhk_ne
        have hneg_sq : ((-1 : ℝ) ^ k.primeFactors.card) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        calc
          h k * (((-1 : ℝ) ^ k.primeFactors.card) * hinv k / G) ^ 2
            = (h k * hinv k) * ((-1 : ℝ) ^ k.primeFactors.card) ^ 2 * (hinv k / G ^ 2) := by ring
          _ = hinv k / G ^ 2 := by rw [hmul, hneg_sq]; ring
      rw [hsum_step, ← Finset.sum_div]
      field_simp [hG_pos.ne']
      rfl
    rw [hquad_eq]
    have hmul_le : c * (Real.log ((N : ℝ) + 2)) ^ 2 ≤ G := hG_lb
    rw [mul_one_div, div_le_div_iff₀ hG_pos hcpos, one_mul]
    linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
