import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of H2 for the Level-8 Selberg Quadratic-Form Sieve Reduction

Unconditional proof of the uniform Selberg remainder-term bound at level `z = Nat.sqrt (Nat.sqrt N)`.
-/

open HardyLittlewood Filter Finset
open scoped Topology

private lemma card_Ioc_mod_bounds (N M x : ℕ) (hM : 0 < M) (hx : x < M) :
    N / M ≤ ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card ∧
    ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card ≤ N / M + 1 := by
  constructor
  · by_cases hx0 : x = 0
    · subst hx0
      have hinj : Set.InjOn (fun k => (k + 1) * M) (Finset.range (N / M) : Set ℕ) := by
        intro k₁ _ k₂ _ h
        have h1 : k₁ + 1 = k₂ + 1 := Nat.eq_of_mul_eq_mul_right hM h
        omega
      have hsub :
          (Finset.range (N / M)).image (fun k => (k + 1) * M) ⊆
            (Finset.Ioc 0 N).filter (fun n => n % M = 0) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < N / M := Finset.mem_range.mp hk
        have hle : (k + 1) * M ≤ N :=
          le_trans (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hklt)) (Nat.div_mul_le_self N M)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos (Nat.succ_pos k) hM, hle⟩, ?_⟩
        exact Nat.mul_mod_left (k + 1) M
      calc
        N / M = (Finset.range (N / M)).card := (Finset.card_range _).symm
        _ = ((Finset.range (N / M)).image (fun k => (k + 1) * M)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ioc 0 N).filter (fun n => n % M = 0)).card := Finset.card_le_card hsub
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hinj : Set.InjOn (fun k => k * M + x) (Finset.range (N / M) : Set ℕ) := by
        intro k₁ _ k₂ _ h
        have h1 : k₁ * M = k₂ * M := Nat.add_right_cancel h
        exact Nat.eq_of_mul_eq_mul_right hM h1
      have hsub :
          (Finset.range (N / M)).image (fun k => k * M + x) ⊆
            (Finset.Ioc 0 N).filter (fun n => n % M = x) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < N / M := Finset.mem_range.mp hk
        have hlt : k * M + x < (k + 1) * M := by
          rw [Nat.succ_mul]
          omega
        have hle : k * M + x ≤ N :=
          le_trans (le_of_lt hlt)
            (le_trans (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hklt)) (Nat.div_mul_le_self N M))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hle⟩, ?_⟩
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      calc
        N / M = (Finset.range (N / M)).card := (Finset.card_range _).symm
        _ = ((Finset.range (N / M)).image (fun k => k * M + x)).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card := Finset.card_le_card hsub
  · have hmaps :
        ∀ n ∈ (Finset.Ioc 0 N).filter (fun n => n % M = x),
          n / M ∈ Finset.range (N / M + 1) := by
      intro n hn
      have hnN : n ≤ N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
    have hinj :
        Set.InjOn (fun n => n / M) (((Finset.Ioc 0 N).filter (fun n => n % M = x) : Finset ℕ) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      have h1 : n₁ % M = x := (Finset.mem_filter.mp hn₁).2
      have h2 : n₂ % M = x := (Finset.mem_filter.mp hn₂).2
      have heq1 := Nat.div_add_mod n₁ M
      have heq2 := Nat.div_add_mod n₂ M
      rw [h1] at heq1
      rw [h2] at heq2
      rw [← heq1, ← heq2, hdiv]
    calc
      ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card
          ≤ (Finset.range (N / M + 1)).card :=
        Finset.card_le_card_of_injOn (fun n => n / M) hmaps hinj
      _ = N / M + 1 := Finset.card_range _

private lemma card_Ioc_periodic_sub_le (N M : ℕ) (hM : 0 < M) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ n, P n ↔ P (n % M)) :
    |((((Finset.Ioc 0 N).filter P).card : ℝ) -
      ((N : ℝ) / (M : ℝ)) * (((Finset.range M).filter P).card : ℝ))| ≤
      (((Finset.range M).filter P).card : ℝ) := by
  set R := (Finset.range M).filter P
  have hpart :
      (Finset.Ioc 0 N).filter P =
        R.biUnion (fun x => (Finset.Ioc 0 N).filter (fun n => n % M = x)) := by
    ext n
    simp only [R, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro ⟨hn, hPn⟩
      exact ⟨n % M, ⟨Nat.mod_lt n hM, (hP n).mp hPn⟩, hn, rfl⟩
    · rintro ⟨x, ⟨_, hPx⟩, hn, rfl⟩
      exact ⟨hn, (hP n).mpr hPx⟩
  have hdisj :
      Set.PairwiseDisjoint (R : Set ℕ)
        (fun x => (Finset.Ioc 0 N).filter (fun n => n % M = x)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  have hcard_eq :
      ((Finset.Ioc 0 N).filter P).card =
        ∑ x ∈ R, ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  have hlow_nat : R.card * (N / M) ≤ ((Finset.Ioc 0 N).filter P).card := by
    rw [hcard_eq]
    calc
      R.card * (N / M) = ∑ _x ∈ R, (N / M) := by simp
      _ ≤ ∑ x ∈ R, ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact (card_Ioc_mod_bounds N M x hM (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)).1
  have hhigh_nat : ((Finset.Ioc 0 N).filter P).card ≤ R.card * (N / M + 1) := by
    rw [hcard_eq]
    calc
      ∑ x ∈ R, ((Finset.Ioc 0 N).filter (fun n => n % M = x)).card
          ≤ ∑ _x ∈ R, (N / M + 1) := by
        apply Finset.sum_le_sum
        intro x hx
        exact (card_Ioc_mod_bounds N M x hM (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)).2
      _ = R.card * (N / M + 1) := by simp
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_le : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMposR]
    exact_mod_cast Nat.div_mul_le_self N M
  have hdiv_ge : (N : ℝ) / (M : ℝ) - 1 ≤ ((N / M : ℕ) : ℝ) := by
    have hlt : N < M * (N / M + 1) := Nat.lt_mul_div_succ N hM
    have hltR : (N : ℝ) < (M : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv_lt : (N : ℝ) / (M : ℝ) < ((N / M : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hMposR]
      linarith
    linarith
  have hlowR : (R.card : ℝ) * ((N / M : ℕ) : ℝ) ≤ (((Finset.Ioc 0 N).filter P).card : ℝ) := by
    exact_mod_cast hlow_nat
  have hhighR : (((Finset.Ioc 0 N).filter P).card : ℝ) ≤ (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast hhigh_nat
  have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · have h1 : (R.card : ℝ) * ((N : ℝ) / (M : ℝ) - 1) ≤ (R.card : ℝ) * ((N / M : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge hRnn
    linarith
  · have h2 : (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) ≤ (R.card : ℝ) * ((N : ℝ) / (M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hRnn
    linarith

private lemma card_divisors_le_two_sqrt (q : ℕ) (hq : 0 < q) :
    q.divisors.card ≤ 2 * Nat.sqrt q := by
  have hsub_union :
      q.divisors ⊆
        (q.divisors.filter (fun d => d ≤ Nat.sqrt q)) ∪
          (q.divisors.filter (fun d => q / d ≤ Nat.sqrt q)) := by
    intro d hd
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hle : d ≤ Nat.sqrt q
    · exact Or.inl ⟨hd, hle⟩
    · refine Or.inr ⟨hd, ?_⟩
      by_contra hgt
      have hle' : Nat.sqrt q < d := Nat.lt_of_not_le hle
      have hgt' : Nat.sqrt q < q / d := Nat.lt_of_not_le hgt
      have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hmul : (Nat.sqrt q + 1) * (Nat.sqrt q + 1) ≤ d * (q / d) :=
        Nat.mul_le_mul (Nat.succ_le_of_lt hle') (Nat.succ_le_of_lt hgt')
      rw [Nat.mul_div_cancel' hdvd] at hmul
      exact absurd hmul (not_le_of_gt (Nat.lt_succ_sqrt q))
  have hcard1 : (q.divisors.filter (fun d => d ≤ Nat.sqrt q)).card ≤ Nat.sqrt q := by
    have hsub : q.divisors.filter (fun d => d ≤ Nat.sqrt q) ⊆ Finset.Icc 1 (Nat.sqrt q) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd.1
      exact Finset.mem_Icc.mpr ⟨hdpos, hd.2⟩
    calc
      (q.divisors.filter (fun d => d ≤ Nat.sqrt q)).card
          ≤ (Finset.Icc 1 (Nat.sqrt q)).card := Finset.card_le_card hsub
      _ = Nat.sqrt q := by simp
  have hcard2 : (q.divisors.filter (fun d => q / d ≤ Nat.sqrt q)).card ≤ Nat.sqrt q := by
    have hmaps :
        ∀ d ∈ q.divisors.filter (fun d => q / d ≤ Nat.sqrt q),
          q / d ∈ Finset.Icc 1 (Nat.sqrt q) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd.1
      have hdle : d ≤ q := Nat.le_of_dvd hq hdvd
      have hqdiv_pos : 0 < q / d := Nat.div_pos hdle (Nat.pos_of_mem_divisors hd.1)
      exact Finset.mem_Icc.mpr ⟨hqdiv_pos, hd.2⟩
    have hinj :
        Set.InjOn (fun d => q / d)
          ((q.divisors.filter (fun d => q / d ≤ Nat.sqrt q) : Finset ℕ) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 : d₁ ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
      have h2 : d₂ ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
      have hqdiv_pos : 0 < q / d₁ :=
        Nat.div_pos (Nat.le_of_dvd hq h1) (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd₁).1)
      have hmul : d₁ * (q / d₁) = d₂ * (q / d₁) := by
        rw [Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
      exact Nat.eq_of_mul_eq_mul_right hqdiv_pos hmul
    calc
      (q.divisors.filter (fun d => q / d ≤ Nat.sqrt q)).card
          ≤ (Finset.Icc 1 (Nat.sqrt q)).card :=
        Finset.card_le_card_of_injOn (fun d => q / d) hmaps hinj
      _ = Nat.sqrt q := by simp
  calc
    q.divisors.card
        ≤ ((q.divisors.filter (fun d => d ≤ Nat.sqrt q)) ∪
            (q.divisors.filter (fun d => q / d ≤ Nat.sqrt q))).card :=
      Finset.card_le_card hsub_union
    _ ≤ (q.divisors.filter (fun d => d ≤ Nat.sqrt q)).card +
          (q.divisors.filter (fun d => q / d ≤ Nat.sqrt q)).card :=
      Finset.card_union_le _ _
    _ ≤ Nat.sqrt q + Nat.sqrt q := Nat.add_le_add hcard1 hcard2
    _ = 2 * Nat.sqrt q := by ring

private lemma not_dvd_of_isUnit_zmod {W y p : ℕ} (hp : p.Prime) (hpW : p ∣ W)
    (hunit : IsUnit (y : ZMod W)) : ¬ (p ∣ y) := by
  intro hpy
  have : Fact p.Prime := ⟨hp⟩
  let f : ZMod W →+* ZMod p := ZMod.castHom hpW (ZMod p)
  have hf_unit : IsUnit (f (y : ZMod W)) := hunit.map f
  have hf_zero : f (y : ZMod W) = 0 := by
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    exact hpy
  rw [hf_zero] at hf_unit
  exact not_isUnit_zero hf_unit

private lemma root_count_le_two_sqrt {W q a b : ℕ} {r : ZMod W}
    (hq : 0 < q) (hab : a ≠ b)
    (hunit_a : IsUnit (r + (a : ZMod W))) (hunit_b : IsUnit (r + (b : ZMod W)))
    (hprimes : ∀ p : ℕ, p.Prime → p ≤ a + b → p ∣ W) :
    ((Finset.range (W * q)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ q ∣ (x + a) * (x + b))).card ≤ 2 * Nat.sqrt q := by
  set R := (Finset.range (W * q)).filter (fun x : ℕ =>
    (x : ZMod W) = r ∧ q ∣ (x + a) * (x + b))
  by_cases hcop : Nat.Coprime q W
  · have hmaps : ∀ x ∈ R, Nat.gcd q (x + a) ∈ q.divisors := by
      intro x _
      exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q (x + a), hq.ne'⟩
    have hdiv_b : ∀ x ∈ R, q / Nat.gcd q (x + a) ∣ x + b := by
      intro x hx
      set u := Nat.gcd q (x + a)
      have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left (x + a) hq
      have huq : u ∣ q := Nat.gcd_dvd_left q (x + a)
      have hua : u ∣ x + a := Nat.gcd_dvd_right q (x + a)
      have hcop_uv : Nat.Coprime (q / u) ((x + a) / u) :=
        Nat.coprime_div_gcd_div_gcd hu_pos
      have hdvd_prod : q ∣ (x + a) * (x + b) := (Finset.mem_filter.mp hx).2.2
      have hmul_dvd : u * (q / u) ∣ u * (((x + a) / u) * (x + b)) := by
        rw [Nat.mul_div_cancel' huq, ← mul_assoc, Nat.mul_div_cancel' hua]
        exact hdvd_prod
      have hv_dvd : q / u ∣ ((x + a) / u) * (x + b) :=
        (Nat.mul_dvd_mul_iff_left hu_pos).mp hmul_dvd
      exact hcop_uv.dvd_of_dvd_mul_left hv_dvd
    have hcop_uv : ∀ x ∈ R, Nat.Coprime (Nat.gcd q (x + a)) (q / Nat.gcd q (x + a)) := by
      intro x hx
      set u := Nat.gcd q (x + a)
      set v := q / u
      by_contra hnc
      have hgcd_ne1 : Nat.gcd u v ≠ 1 := hnc
      have hu_pos : 0 < u := Nat.gcd_pos_of_pos_left (x + a) hq
      have hgcd_ne0 : Nat.gcd u v ≠ 0 := (Nat.gcd_pos_of_pos_left v hu_pos).ne'
      obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
      have hpu : p ∣ u := dvd_trans hpgcd (Nat.gcd_dvd_left u v)
      have hpv : p ∣ v := dvd_trans hpgcd (Nat.gcd_dvd_right u v)
      have hpq : p ∣ q := dvd_trans hpu (Nat.gcd_dvd_left q (x + a))
      have hpa : p ∣ x + a := dvd_trans hpu (Nat.gcd_dvd_right q (x + a))
      have hpb : p ∣ x + b := dvd_trans hpv (hdiv_b x hx)
      have hnpW : ¬ (p ∣ W) := by
        intro hpW
        have hpdvd1 : p ∣ Nat.gcd q W := Nat.dvd_gcd hpq hpW
        rw [hcop.gcd_eq_one] at hpdvd1
        exact hp.not_dvd_one hpdvd1
      have hpgt : a + b < p := by
        by_contra hle
        exact hnpW (hprimes p hp (Nat.le_of_not_lt hle))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hsub : p ∣ (x + b) - (x + a) := Nat.dvd_sub hpb hpa
        have heq : (x + b) - (x + a) = b - a := by omega
        rw [heq] at hsub
        have hle : p ≤ b - a := Nat.le_of_dvd (by omega) hsub
        omega
      · have hsub : p ∣ (x + a) - (x + b) := Nat.dvd_sub hpa hpb
        have heq : (x + a) - (x + b) = a - b := by omega
        rw [heq] at hsub
        have hle : p ≤ a - b := Nat.le_of_dvd (by omega) hsub
        omega
    have hinj_aux : ∀ x₁ ∈ R, ∀ x₂ ∈ R,
        Nat.gcd q (x₁ + a) = Nat.gcd q (x₂ + a) → x₁ ≤ x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hgcd hle
      set u := Nat.gcd q (x₁ + a)
      set v := q / u
      have hu1 : u ∣ x₁ + a := Nat.gcd_dvd_right q (x₁ + a)
      have hu2 : u ∣ x₂ + a := hgcd ▸ Nat.gcd_dvd_right q (x₂ + a)
      have hv1 : v ∣ x₁ + b := hdiv_b x₁ hx₁
      have hv2 : v ∣ x₂ + b := by
        dsimp only [v]
        rw [hgcd]
        exact hdiv_b x₂ hx₂
      have hu_sub : u ∣ x₂ - x₁ := by
        have h := Nat.dvd_sub hu2 hu1
        have heq : (x₂ + a) - (x₁ + a) = x₂ - x₁ := by omega
        rwa [heq] at h
      have hv_sub : v ∣ x₂ - x₁ := by
        have h := Nat.dvd_sub hv2 hv1
        have heq : (x₂ + b) - (x₁ + b) = x₂ - x₁ := by omega
        rwa [heq] at h
      have hq_sub : q ∣ x₂ - x₁ := by
        have h := (hcop_uv x₁ hx₁).mul_dvd_of_dvd_of_dvd hu_sub hv_sub
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left q (x₁ + a))] at h
      have hW_sub : W ∣ x₂ - x₁ := by
        rw [← ZMod.natCast_eq_zero_iff]
        rw [Nat.cast_sub hle]
        rw [(Finset.mem_filter.mp hx₂).2.1, (Finset.mem_filter.mp hx₁).2.1, sub_self]
      have hWq_sub : W * q ∣ x₂ - x₁ := hcop.symm.mul_dvd_of_dvd_of_dvd hW_sub hq_sub
      have hx2_lt : x₂ < W * q := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
      have hzero : x₂ - x₁ = 0 := Nat.eq_zero_of_dvd_of_lt hWq_sub (by omega)
      omega
    have hinj : Set.InjOn (fun x => Nat.gcd q (x + a)) (R : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ hgcd
      rcases le_total x₁ x₂ with hle | hle
      · exact hinj_aux x₁ hx₁ x₂ hx₂ hgcd hle
      · exact (hinj_aux x₂ hx₂ x₁ hx₁ hgcd.symm hle).symm
    calc
      R.card ≤ q.divisors.card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 2 * Nat.sqrt q := card_divisors_le_two_sqrt q hq
  · have hgcd_ne1 : Nat.gcd q W ≠ 1 := hcop
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hgcd_ne1
    have hpq : p ∣ q := dvd_trans hpgcd (Nat.gcd_dvd_left q W)
    have hpW : p ∣ W := dvd_trans hpgcd (Nat.gcd_dvd_right q W)
    have hR_empty : R = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxr, hqdvd⟩
      have hpdvd : p ∣ (x + a) * (x + b) := dvd_trans hpq hqdvd
      rcases hp.dvd_mul.mp hpdvd with hpa | hpb
      · have hua : IsUnit ((x + a : ℕ) : ZMod W) := by
          rw [Nat.cast_add, hxr]
          exact hunit_a
        exact not_dvd_of_isUnit_zmod hp hpW hua hpa
      · have hub : IsUnit ((x + b : ℕ) : ZMod W) := by
          rw [Nat.cast_add, hxr]
          exact hunit_b
        exact not_dvd_of_isUnit_zmod hp hpW hub hpb
    rw [hR_empty, Finset.card_empty]
    exact Nat.zero_le _

private lemma remainder_asymptotic_le_one {W N : ℕ} (hN : max 2 (2 * (512 * W) ^ 8) ≤ N) :
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
      (2 * ((Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) ^ 3) ≤ 1 := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNW : 2 * (512 * W) ^ 8 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2))))
  have hu_pos : 0 < u := by
    dsimp only [u]
    positivity
  have hu16 : u ^ 16 = (N : ℝ) + 2 := by
    dsimp only [u]
    have h1 : 0 ≤ (N : ℝ) + 2 := by linarith
    have h2 : 0 ≤ Real.sqrt ((N : ℝ) + 2) := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt (Real.sqrt ((N : ℝ) + 2)) := Real.sqrt_nonneg _
    have h4 : 0 ≤ Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2))) := Real.sqrt_nonneg _
    calc
      (Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2))))) ^ 16
          = ((((Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2))))) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = (((Real.sqrt (Real.sqrt (Real.sqrt ((N : ℝ) + 2)))) ^ 2) ^ 2) ^ 2 := by rw [Real.sq_sqrt h4]
      _ = ((Real.sqrt (Real.sqrt ((N : ℝ) + 2))) ^ 2) ^ 2 := by rw [Real.sq_sqrt h3]
      _ = (Real.sqrt ((N : ℝ) + 2)) ^ 2 := by rw [Real.sq_sqrt h2]
      _ = (N : ℝ) + 2 := Real.sq_sqrt h1
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlog_le : Real.log ((N : ℝ) + 2) ≤ 16 * u := by
    have hlu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    calc
      Real.log ((N : ℝ) + 2) = Real.log (u ^ 16) := by rw [hu16]
      _ = 16 * Real.log u := by rw [Real.log_pow]; norm_num
      _ ≤ 16 * u := by linarith
  have hlog_sq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 256 * u ^ 2 := by
    calc
      (Real.log ((N : ℝ) + 2)) ^ 2 ≤ (16 * u) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 256 * u ^ 2 := by ring
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hz4_nat : z ^ 4 ≤ N := by
    have h1 : z * z ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
    have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    calc
      z ^ 4 = (z * z) * (z * z) := by ring
      _ ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      _ ≤ N := h2
  have hz4 : (z : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast hz4_nat
  have hNW_real : 2 * (512 * (W : ℝ)) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hNW
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hpow8 : (512 * (W : ℝ) * u ^ 2 * (z : ℝ) ^ 3) ^ 8 ≤ (N : ℝ) ^ 8 := by
    have h_eq :
        (512 * (W : ℝ) * u ^ 2 * (z : ℝ) ^ 3) ^ 8 =
          (512 * (W : ℝ)) ^ 8 * u ^ 16 * ((z : ℝ) ^ 4) ^ 6 := by ring
    rw [h_eq, hu16]
    have hfac1 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
    have hz24 : ((z : ℝ) ^ 4) ^ 6 ≤ (N : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hz4 6
    calc
      (512 * (W : ℝ)) ^ 8 * ((N : ℝ) + 2) * ((z : ℝ) ^ 4) ^ 6
          ≤ (512 * (W : ℝ)) ^ 8 * (2 * (N : ℝ)) * (N : ℝ) ^ 6 := by
            have h1 :
                (512 * (W : ℝ)) ^ 8 * ((N : ℝ) + 2) ≤ (512 * (W : ℝ)) ^ 8 * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac1 (by positivity)
            exact mul_le_mul h1 hz24 (by positivity) (by positivity)
      _ = (2 * (512 * (W : ℝ)) ^ 8) * (N : ℝ) ^ 7 := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ 7 :=
            mul_le_mul_of_nonneg_right hNW_real (by positivity)
      _ = (N : ℝ) ^ 8 := by ring
  have hleN : 512 * (W : ℝ) * u ^ 2 * (z : ℝ) ^ 3 ≤ (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) hNpos.le hpow8
  have hstep :
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (2 * (z : ℝ) ^ 3) ≤
        (W : ℝ) / (N : ℝ) * (256 * u ^ 2) * (2 * (z : ℝ) ^ 3) := by
    have h1 :
        (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
          (W : ℝ) / (N : ℝ) * (256 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (2 * (z : ℝ) ^ 3)
        ≤ (W : ℝ) / (N : ℝ) * (256 * u ^ 2) * (2 * (z : ℝ) ^ 3) := hstep
    _ = (512 * (W : ℝ) * u ^ 2 * (z : ℝ) ^ 3) / (N : ℝ) := by ring
    _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hleN hNpos.le
    _ = 1 := div_self hNpos.ne'

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k m _ _ hinj _ i₁ i₂ h12
  have hab : m i₁ ≠ m i₂ := fun h => h12 (hinj h)
  let primesFin : Finset ℕ :=
    (Finset.range (m i₁ + m i₂ + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)
  let toPrime : {p : ℕ // p ∈ primesFin} ↪ {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => q.1) h)⟩
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} := primesFin.attach.map toPrime
  filter_upwards [eventually_ge_atTop s₀] with s hs
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  have hprimes : ∀ p : ℕ, p.Prime → p ≤ m i₁ + m i₂ → p ∣ W := by
    intro p hp hple
    by_cases hp2 : p = 2
    · subst hp2
      exact dvd_mul_right 2 _
    · have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        omega
      let qsub : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp, hp3⟩
      have hmem0 : qsub ∈ s₀ := by
        dsimp only [s₀]
        rw [Finset.mem_map]
        have hfilt : p ∈ primesFin :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hple), hp, hp3⟩
        exact ⟨⟨p, hfilt⟩, Finset.mem_attach _ _, rfl⟩
      have hmem : qsub ∈ s := hs hmem0
      have hdvd_prod : (qsub : ℕ) ∣ ∏ q ∈ s, (q : ℕ) :=
        Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hmem
      exact dvd_mul_of_dvd_right hdvd_prod 2
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (2 * (512 * W) ^ 8))] with N hNbig
  set z : ℕ := Nat.sqrt (Nat.sqrt N)
  have hterm_le : ∀ d₁ ∈ Finset.Icc 1 z, ∀ d₂ ∈ Finset.Icc 1 z,
      |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
        ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
          (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
            (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))| ≤
        2 * (z : ℝ) := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
    have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
    have hd₁_le : d₁ ≤ z := (Finset.mem_Icc.mp hd₁).2
    have hd₂_le : d₂ ≤ z := (Finset.mem_Icc.mp hd₂).2
    set q := Nat.lcm d₁ d₂
    have hq_pos : 0 < q := Nat.lcm_pos hd₁_pos hd₂_pos
    have hM_pos : 0 < W * q := Nat.mul_pos hWpos hq_pos
    have hper : ∀ n : ℕ,
        ((n : ZMod W) = r ∧ q ∣ (n + m i₁) * (n + m i₂)) ↔
        (((n % (W * q) : ℕ) : ZMod W) = r ∧ q ∣ (n % (W * q) + m i₁) * (n % (W * q) + m i₂)) := by
      intro n
      have hdiv_mod := Nat.div_add_mod n (W * q)
      have hzmod : ((n % (W * q) : ℕ) : ZMod W) = (n : ZMod W) := by
        have hcast : ((W * q * (n / (W * q)) + n % (W * q) : ℕ) : ZMod W) = (n : ZMod W) := by
          rw [hdiv_mod]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul,
          zero_add] at hcast
        exact hcast
      have hmodeq : n % (W * q) ≡ n [MOD q] := by
        have h1 : q ∣ W * q * (n / (W * q)) := dvd_mul_of_dvd_left (dvd_mul_left q W) _
        have h2 : n % (W * q) + 0 ≡ n % (W * q) + W * q * (n / (W * q)) [MOD q] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr h1).symm
        rw [add_zero, add_comm, hdiv_mod] at h2
        exact h2
      have hprod_modeq :
          (n % (W * q) + m i₁) * (n % (W * q) + m i₂) ≡ (n + m i₁) * (n + m i₂) [MOD q] :=
        (hmodeq.add_right (m i₁)).mul (hmodeq.add_right (m i₂))
      rw [hzmod, Nat.ModEq.dvd_iff hprod_modeq dvd_rfl]
    have hbound1 :=
      card_Ioc_periodic_sub_le N (W * q) hM_pos
        (fun n => (n : ZMod W) = r ∧ q ∣ (n + m i₁) * (n + m i₂)) hper
    rw [Nat.cast_mul] at hbound1
    have hbound2 :
        (((Finset.range (W * q)).filter (fun x : ℕ =>
          (x : ZMod W) = r ∧ q ∣ (x + m i₁) * (x + m i₂))).card : ℝ) ≤
          2 * (Nat.sqrt q : ℝ) := by
      exact_mod_cast root_count_le_two_sqrt hq_pos hab (hr i₁) (hr i₂) hprimes
    have hq_le : q ≤ z * z := by
      calc
        q = Nat.lcm d₁ d₂ := rfl
        _ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hd₁_pos hd₂_pos) (Nat.lcm_dvd_mul d₁ d₂)
        _ ≤ z * z := Nat.mul_le_mul hd₁_le hd₂_le
    have hsqrt_le : Nat.sqrt q ≤ z := by
      calc
        Nat.sqrt q ≤ Nat.sqrt (z * z) := Nat.sqrt_le_sqrt hq_le
        _ = z := Nat.sqrt_eq z
    have hsqrt_leR : (Nat.sqrt q : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsqrt_le
    linarith
  have hsum_le :
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
          ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
            (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
              (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))| ≤
        2 * (z : ℝ) ^ 3 := by
    calc
      ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
            ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|
          ≤ ∑ _d₁ ∈ Finset.Icc 1 z, ∑ _d₂ ∈ Finset.Icc 1 z, (2 * (z : ℝ)) := by
            apply Finset.sum_le_sum
            intro d₁ hd₁
            apply Finset.sum_le_sum
            intro d₂ hd₂
            exact hterm_le d₁ hd₁ d₂ hd₂
      _ = 2 * (z : ℝ) ^ 3 := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
            ring
  have hcN0 : 0 ≤ (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 := by positivity
  calc
    (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          |((((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (n + m i₁) * (n + m i₂))).card : ℝ) -
            ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
              (((Finset.range (W * Nat.lcm d₁ d₂)).filter (fun x : ℕ =>
                (x : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ (x + m i₁) * (x + m i₂))).card : ℝ))|
        ≤ (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 * (2 * (z : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hsum_le hcN0
    _ ≤ 1 := remainder_asymptotic_le_one hNbig
