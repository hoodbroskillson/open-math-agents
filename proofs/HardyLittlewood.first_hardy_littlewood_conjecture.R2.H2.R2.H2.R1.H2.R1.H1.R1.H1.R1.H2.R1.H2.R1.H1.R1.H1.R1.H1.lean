import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of H1: Selberg Mertens Quadratic Lower Bound

Unconditional elementary proof of `H1` for Level-10 Exact Selberg Diagonalization,
using the quadratic lcm grouping bound, squarefree-times-square decomposition, and the
harmonic lower bound on arithmetic progressions.
-/

namespace OMA.SelbergMertensH1

open Filter Finset
open OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  intro d hdd
  by_contra hnu
  have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have hd_ne0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_dvd_iff] at hdd
    exact hlcm_ne hdd
  have hd_ne1 : d ≠ 1 := fun h1 => hnu (by simp [h1])
  obtain ⟨p, hp_prime, hpd⟩ := Nat.exists_prime_and_dvd hd_ne1
  have hpp : p * p ∣ Nat.lcm a b := dvd_trans (mul_dvd_mul hpd hpd) hdd
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · rcases hpa with ⟨a', rfl⟩
      rcases hpb with ⟨b', rfl⟩
      have hpg : p ∣ Nat.gcd (p * a') (p * b') :=
        Nat.dvd_gcd (dvd_mul_right p a') (dvd_mul_right p b')
      have hmul : p * (p * p) ∣ Nat.gcd (p * a') (p * b') * Nat.lcm (p * a') (p * b') :=
        mul_dvd_mul hpg hpp
      rw [Nat.gcd_mul_lcm] at hmul
      have hmul' : p * p * p ∣ p * p * (a' * b') := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      have hpab : p ∣ a' * b' := (mul_dvd_mul_iff_left (mul_ne_zero hp_prime.ne_zero hp_prime.ne_zero)).mp hmul'
      rcases hp_prime.dvd_mul.mp hpab with ha' | hb'
      · exact hp_prime.ne_one (Nat.isUnit_iff.mp (ha p (mul_dvd_mul_left p ha')))
      · exact hp_prime.ne_one (Nat.isUnit_iff.mp (hb p (mul_dvd_mul_left p hb')))
    · have hcop : Nat.Coprime (p * p) b :=
        (hp_prime.coprime_iff_not_dvd.mpr hpb).mul_left (hp_prime.coprime_iff_not_dvd.mpr hpb)
      have hdiv : p * p ∣ a * b := dvd_trans hpp (Nat.lcm_dvd_mul a b)
      have hdiv_a : p * p ∣ a := hcop.dvd_of_dvd_mul_right hdiv
      exact hp_prime.ne_one (Nat.isUnit_iff.mp (ha p hdiv_a))
  · have hcop : Nat.Coprime (p * p) a :=
      (hp_prime.coprime_iff_not_dvd.mpr hpa).mul_left (hp_prime.coprime_iff_not_dvd.mpr hpa)
    have hdiv : p * p ∣ a * b := dvd_trans hpp (Nat.lcm_dvd_mul a b)
    have hdiv_b : p * p ∣ b := hcop.dvd_of_dvd_mul_left hdiv
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hb p hdiv_b))

private lemma lcm_mul_of_coprime {a₁ a₂ b₁ b₂ p k : ℕ}
    (hcop : Nat.Coprime p k) (ha₁ : a₁ ∣ p) (hb₁ : b₁ ∣ p) (ha₂ : a₂ ∣ k) (hb₂ : b₂ ∣ k) :
    Nat.lcm (a₁ * a₂) (b₁ * b₂) = Nat.lcm a₁ b₁ * Nat.lcm a₂ b₂ := by
  have h1 : Nat.Coprime a₁ b₂ := (hcop.coprime_dvd_left ha₁).coprime_dvd_right hb₂
  have h2 : Nat.Coprime a₂ b₁ := ((hcop.coprime_dvd_left hb₁).coprime_dvd_right ha₂).symm
  have h12 : Nat.Coprime (Nat.lcm a₁ b₁) (Nat.lcm a₂ b₂) := by
    have hl1 : Nat.lcm a₁ b₁ ∣ p := Nat.lcm_dvd ha₁ hb₁
    have hl2 : Nat.lcm a₂ b₂ ∣ k := Nat.lcm_dvd ha₂ hb₂
    exact (hcop.coprime_dvd_left hl1).coprime_dvd_right hl2
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (mul_dvd_mul (Nat.dvd_lcm_left a₁ b₁) (Nat.dvd_lcm_left a₂ b₂))
      (mul_dvd_mul (Nat.dvd_lcm_right a₁ b₁) (Nat.dvd_lcm_right a₂ b₂))
  · apply h12.mul_dvd_of_dvd_of_dvd
    · exact Nat.lcm_dvd (dvd_trans (dvd_mul_right a₁ a₂) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_right b₁ b₂) (Nat.dvd_lcm_right _ _))
    · exact Nat.lcm_dvd (dvd_trans (dvd_mul_left a₂ a₁) (Nat.dvd_lcm_left _ _))
        (dvd_trans (dvd_mul_left b₂ b₁) (Nat.dvd_lcm_right _ _))

private lemma lcm_pairs_sum_eq_prod {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    let k := ∏ p ∈ t, p
    ∑ ab ∈ (k.divisors ×ˢ k.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = k),
      (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
    ∏ p ∈ t, ((2 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [Finset.filter_singleton]
  | insert p s hps ih =>
    have hp : p.Prime := ht p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (Finset.mem_insert_of_mem hq)
    set k' := ∏ q ∈ s, q
    have hk'_ne : k' ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hs q hq).ne_zero)
    have hk'_pos : 0 < k' := Nat.pos_of_ne_zero hk'_ne
    have hcop : Nat.Coprime p k' := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_prime : q.Prime := hs q hq
      have hpq : p ≠ q := fun h => hps (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hpq ((hq_prime.dvd_iff_eq hp.ne_one).mp hdvd).symm)
    have hk_eq : ∏ q ∈ insert p s, q = p * k' := Finset.prod_insert hps
    have hpk_ne : p * k' ≠ 0 := mul_ne_zero hp.ne_zero hk'_ne
    set F : ℕ → Finset (ℕ × ℕ) := fun n =>
      (n.divisors ×ˢ n.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = n)
    change ∑ ab ∈ F (∏ q ∈ insert p s, q), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
      ∏ q ∈ insert p s, ((2 : ℝ) / (q : ℝ) + 1 / (q : ℝ) ^ 2)
    rw [hk_eq, Finset.prod_insert hps, ← ih hs]
    let f1 : ℕ × ℕ → ℕ × ℕ := fun ab => (ab.1, p * ab.2)
    let f2 : ℕ × ℕ → ℕ × ℕ := fun ab => (p * ab.1, ab.2)
    let f3 : ℕ × ℕ → ℕ × ℕ := fun ab => (p * ab.1, p * ab.2)
    have hmem_F : ∀ {n} {ab : ℕ × ℕ}, n ≠ 0 →
        (ab ∈ F n ↔ ab.1 ∣ n ∧ ab.2 ∣ n ∧ Nat.lcm ab.1 ab.2 = n) := by
      intro n ab hn
      simp only [F, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, ne_eq, hn,
        not_false_eq_true, and_true, and_assoc]
    have hdecomp : F (p * k') = (F k').image f1 ∪ (F k').image f2 ∪ (F k').image f3 := by
      ext ⟨a, b⟩
      rw [hmem_F hpk_ne, Finset.mem_union, Finset.mem_union,
        Finset.mem_image, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨ha, hb, hlcm⟩
        have hpa_cases : p ∣ a ∨ ¬ p ∣ a := em (p ∣ a)
        have hpb_cases : p ∣ b ∨ ¬ p ∣ b := em (p ∣ b)
        rcases hpa_cases with hpa | hpa
        · rcases hpb_cases with hpb | hpb
          · -- both divisible by p -> f3
            rcases hpa with ⟨a', rfl⟩
            rcases hpb with ⟨b', rfl⟩
            have ha' : a' ∣ k' := (mul_dvd_mul_iff_left hp.ne_zero).mp ha
            have hb' : b' ∣ k' := (mul_dvd_mul_iff_left hp.ne_zero).mp hb
            have hlcm' : Nat.lcm a' b' = k' := by
              have h := lcm_mul_of_coprime hcop dvd_rfl dvd_rfl ha' hb'
              rw [Nat.lcm_self, hlcm] at h
              exact Nat.eq_of_mul_eq_mul_left hp.pos h.symm
            exact Or.inr ⟨(a', b'), (hmem_F hk'_ne).mpr ⟨ha', hb', hlcm'⟩, rfl⟩
          · -- p ∣ a, ¬ p ∣ b -> f2
            rcases hpa with ⟨a', rfl⟩
            have ha' : a' ∣ k' := (mul_dvd_mul_iff_left hp.ne_zero).mp ha
            have hb' : b ∣ k' := (hp.coprime_iff_not_dvd.mpr hpb).symm.dvd_of_dvd_mul_left hb
            have hlcm' : Nat.lcm a' b = k' := by
              have h := lcm_mul_of_coprime hcop dvd_rfl (one_dvd p) ha' hb'
              rw [one_mul, Nat.lcm_one_right, hlcm] at h
              exact Nat.eq_of_mul_eq_mul_left hp.pos h.symm
            exact Or.inl (Or.inr ⟨(a', b), (hmem_F hk'_ne).mpr ⟨ha', hb', hlcm'⟩, rfl⟩)
        · rcases hpb_cases with hpb | hpb
          · -- ¬ p ∣ a, p ∣ b -> f1
            rcases hpb with ⟨b', rfl⟩
            have ha' : a ∣ k' := (hp.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left ha
            have hb' : b' ∣ k' := (mul_dvd_mul_iff_left hp.ne_zero).mp hb
            have hlcm' : Nat.lcm a b' = k' := by
              have h := lcm_mul_of_coprime hcop (one_dvd p) dvd_rfl ha' hb'
              rw [one_mul, Nat.lcm_one_left, hlcm] at h
              exact Nat.eq_of_mul_eq_mul_left hp.pos h.symm
            exact Or.inl (Or.inl ⟨(a, b'), (hmem_F hk'_ne).mpr ⟨ha', hb', hlcm'⟩, rfl⟩)
          · -- ¬ p ∣ a, ¬ p ∣ b -> impossible
            exfalso
            have ha' : a ∣ k' := (hp.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left ha
            have hb' : b ∣ k' := (hp.coprime_iff_not_dvd.mpr hpb).symm.dvd_of_dvd_mul_left hb
            have hpk_dvd : p * k' ∣ k' := hlcm ▸ Nat.lcm_dvd ha' hb'
            have hle : p * k' ≤ k' := Nat.le_of_dvd hk'_pos hpk_dvd
            have hp2 : 2 ≤ p := hp.two_le
            nlinarith
      · rintro ((⟨⟨a', b'⟩, hmem, hEq⟩ | ⟨⟨a', b'⟩, hmem, hEq⟩) | ⟨⟨a', b'⟩, hmem, hEq⟩)
        · rcases (hmem_F hk'_ne).mp hmem with ⟨ha', hb', hlcm'⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          refine ⟨dvd_mul_of_dvd_right ha' p, mul_dvd_mul_left p hb', ?_⟩
          have h := lcm_mul_of_coprime hcop (one_dvd p) dvd_rfl ha' hb'
          simpa [Nat.lcm_one_left, hlcm'] using h
        · rcases (hmem_F hk'_ne).mp hmem with ⟨ha', hb', hlcm'⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          refine ⟨mul_dvd_mul_left p ha', dvd_mul_of_dvd_right hb' p, ?_⟩
          have h := lcm_mul_of_coprime hcop dvd_rfl (one_dvd p) ha' hb'
          simpa [Nat.lcm_one_right, hlcm'] using h
        · rcases (hmem_F hk'_ne).mp hmem with ⟨ha', hb', hlcm'⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          refine ⟨mul_dvd_mul_left p ha', mul_dvd_mul_left p hb', ?_⟩
          have h := lcm_mul_of_coprime hcop dvd_rfl dvd_rfl ha' hb'
          simpa [Nat.lcm_self, hlcm'] using h
    have hnot_dvd_of_mem : ∀ x ∈ F k', ¬ p ∣ x.1 ∧ ¬ p ∣ x.2 := by
      intro x hx
      rcases (hmem_F hk'_ne).mp hx with ⟨h1, h2, _⟩
      constructor
      · intro hpx
        exact hp.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hpx h1))))
      · intro hpx
        exact hp.not_isUnit (Nat.isUnit_iff.mpr (Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_trans hpx h2))))
    have hdisj12 : Disjoint ((F k').image f1) ((F k').image f2) := by
      rw [Finset.disjoint_left]
      intro ab h1 h2
      rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨y, _, hy⟩
      have hx1 : x.1 = p * y.1 := (Prod.mk.inj hy).1.symm
      exact (hnot_dvd_of_mem x hx).1 ⟨y.1, hx1⟩
    have hdisj12_3 : Disjoint ((F k').image f1 ∪ (F k').image f2) ((F k').image f3) := by
      rw [Finset.disjoint_left]
      intro ab h12 h3
      rcases Finset.mem_image.mp h3 with ⟨z, _, rfl⟩
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨x, hx, hxEq⟩
        have hx1 : x.1 = p * z.1 := (Prod.mk.inj hxEq).1
        exact (hnot_dvd_of_mem x hx).1 ⟨z.1, hx1⟩
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, hyEq⟩
        have hy2 : y.2 = p * z.2 := (Prod.mk.inj hyEq).2
        exact (hnot_dvd_of_mem y hy).2 ⟨z.2, hy2⟩
    have hinj1 : Set.InjOn f1 (F k') := by
      intro x _ y _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hp.pos h2)
    have hinj2 : Set.InjOn f2 (F k') := by
      intro x _ y _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos h1) h2
    have hinj3 : Set.InjOn f3 (F k') := by
      intro x _ y _ hEq
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos h1) (Nat.eq_of_mul_eq_mul_left hp.pos h2)
    rw [hdecomp, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12,
      Finset.sum_image hinj1, Finset.sum_image hinj2, Finset.sum_image hinj3]
    have hsum1 : ∑ x ∈ F k', (1 : ℝ) / ((f1 x).1 * (f1 x).2 : ℝ) =
        (1 / (p : ℝ)) * ∑ x ∈ F k', (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [f1, Nat.cast_mul]
      ring
    have hsum2 : ∑ x ∈ F k', (1 : ℝ) / ((f2 x).1 * (f2 x).2 : ℝ) =
        (1 / (p : ℝ)) * ∑ x ∈ F k', (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [f2, Nat.cast_mul]
      ring
    have hsum3 : ∑ x ∈ F k', (1 : ℝ) / ((f3 x).1 * (f3 x).2 : ℝ) =
        (1 / (p : ℝ) ^ 2) * ∑ x ∈ F k', (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      simp only [f3, Nat.cast_mul]
      ring
    rw [hsum1, hsum2, hsum3]
    ring

private lemma quadratic_selberg_bound {W z : ℕ} :
    let M := Nat.sqrt z
    let A := (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a (2 * W))
    let S := (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W))
    (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ∑ k ∈ S, ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  intro M A S
  have hsq : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 =
      ∑ ab ∈ A ×ˢ A, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro ab _
    ring
  rw [hsq]
  have hmaps : ∀ ab ∈ A ×ˢ A, Nat.lcm ab.1 ab.2 ∈ S := by
    intro ab hab
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rcases Finset.mem_filter.mp ha with ⟨haI, ha_sqf, ha_cop⟩
    rcases Finset.mem_filter.mp hb with ⟨hbI, hb_sqf, hb_cop⟩
    rcases Finset.mem_Icc.mp haI with ⟨ha1, haM⟩
    rcases Finset.mem_Icc.mp hbI with ⟨hb1, hbM⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, squarefree_lcm ha_sqf hb_sqf, ?_⟩
    · exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    · have hlcm_le : Nat.lcm ab.1 ab.2 ≤ ab.1 * ab.2 :=
        Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul ab.1 ab.2)
      have hmul_le : ab.1 * ab.2 ≤ M * M := Nat.mul_le_mul haM hbM
      exact le_trans hlcm_le (le_trans hmul_le (Nat.sqrt_le z))
    · exact (ha_cop.mul_left hb_cop).coprime_dvd_left (Nat.lcm_dvd_mul ab.1 ab.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro k hk
  rcases Finset.mem_filter.mp hk with ⟨hkI, hk_sqf, hk_cop⟩
  have hk_ne : k ≠ 0 := hk_sqf.ne_zero
  have hsub : (A ×ˢ A).filter (fun ab => Nat.lcm ab.1 ab.2 = k) ⊆
      (k.divisors ×ˢ k.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = k) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨_, hlcm⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hlcm⟩
    · exact Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_left ab.1 ab.2, hk_ne⟩
    · exact Nat.mem_divisors.mpr ⟨hlcm ▸ Nat.dvd_lcm_right ab.1 ab.2, hk_ne⟩
  have hle1 :
      ∑ ab ∈ (A ×ˢ A).filter (fun ab => Nat.lcm ab.1 ab.2 = k), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤
        ∑ ab ∈ (k.divisors ×ˢ k.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = k),
          (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro ab _ _
    positivity
  have hprod_k : ∏ p ∈ k.primeFactors, p = k := prod_primeFactors_eq_of_squarefree hk_sqf
  have heval :
      ∑ ab ∈ (k.divisors ×ˢ k.divisors).filter (fun ab => Nat.lcm ab.1 ab.2 = k),
          (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
        ∏ p ∈ k.primeFactors, ((2 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
    have h := lcm_pairs_sum_eq_prod (t := k.primeFactors)
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    simpa [hprod_k] using h
  have hle2 :
      ∏ p ∈ k.primeFactors, ((2 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2) ≤
        ∏ p ∈ k.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      have hcop2 : Nat.Coprime k 2 := hk_cop.coprime_dvd_right (dvd_mul_right 2 W)
      have hp3 : 3 ≤ p := three_le_of_mem_primeFactors_of_coprime_two hcop2 hp
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [show (2 : ℝ) / (p : ℝ) + 1 / (p : ℝ) ^ 2 = (2 * (p : ℝ) + 1) / (p : ℝ) ^ 2 by
        field_simp [hp_pos.ne']]
      rw [div_le_div_iff₀ (pow_pos hp_pos 2) hp2_pos]
      nlinarith
  exact le_trans hle1 (heval.le.trans hle2)

private lemma exists_squarefree_mul_sq (n : ℕ) (hn : 0 < n) :
    ∃ a s : ℕ, Squarefree a ∧ 1 ≤ s ∧ n = a * s ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, le_rfl, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨d, hdvd, hnu⟩
      have hd_ne0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_dvd_iff] at hdvd
        omega
      have hd_ne1 : d ≠ 1 := fun h1 => hnu (by simp [h1])
      have hd2 : 2 ≤ d := by omega
      rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hn
      have hdd : 4 ≤ d * d := by nlinarith
      have hm_lt : m < d * d * m := by nlinarith
      rcases ih m hm_lt hm_pos with ⟨a, s, ha, hs, rfl⟩
      refine ⟨a, d * s, ha, by nlinarith, ?_⟩
      ring

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ Finset.Icc 1 n, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have h1 := h M hM
      have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have ihm := ih hm
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']
          ring
        rw [hdiff, div_le_div_iff₀ (pow_pos hm1_pos 2) (mul_pos hm_pos hm1_pos)]
        nlinarith
      push_cast
      linarith

private lemma harmonic_coprime_le_two_mul_squarefree (W M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n (2 * W)), (1 : ℝ) / (n : ℝ) ≤
      2 * ∑ a ∈ (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a (2 * W)),
        (1 : ℝ) / (a : ℝ) := by
  classical
  set B := (Finset.Icc 1 M).filter (fun n => Nat.Coprime n (2 * W))
  set A := (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a (2 * W))
  have hex : ∀ n ∈ B, ∃ p ∈ A ×ˢ Finset.Icc 1 M, p.1 * p.2 ^ 2 = n := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hncop⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hn1, hnM⟩
    rcases exists_squarefree_mul_sq n (by omega) with ⟨a, s, ha_sqf, hs1, hEq⟩
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp at hEq
      omega
    have haM : a ≤ M := by
      have : a ≤ a * s ^ 2 := Nat.le_mul_of_pos_right a (by positivity)
      omega
    have hsM : s ≤ M := by
      have h1 : s ≤ s ^ 2 := by nlinarith
      have h2 : s ^ 2 ≤ a * s ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have ha_cop : Nat.Coprime a (2 * W) := hncop.coprime_dvd_left ⟨s ^ 2, hEq⟩
    refine ⟨(a, s), Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hs1, hsM⟩⟩, hEq.symm⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩, ha_sqf, ha_cop⟩
  let φ : ℕ → ℕ × ℕ := fun n =>
    if h : n ∈ B then Classical.choose (hex n h) else (0, 0)
  have hφ_mem : ∀ n ∈ B, φ n ∈ A ×ˢ Finset.Icc 1 M := fun n hn => by
    simp only [φ, dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).1
  have hφ_eq : ∀ n ∈ B, (φ n).1 * (φ n).2 ^ 2 = n := fun n hn => by
    simp only [φ, dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).2
  have hφ_inj : Set.InjOn φ B := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1 := hφ_eq n₁ hn₁
    have h2 := hφ_eq n₂ hn₂
    rw [hEq] at h1
    omega
  have hstep1 : ∑ n ∈ B, (1 : ℝ) / (n : ℝ) =
      ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    rw [Finset.sum_image hφ_inj]
    apply Finset.sum_congr rfl
    intro n hn
    have hnat : ((φ n).1 * (φ n).2 ^ 2 : ℝ) = (n : ℝ) := by exact_mod_cast hφ_eq n hn
    rw [← hnat]
  have hsub : B.image φ ⊆ A ×ˢ Finset.Icc 1 M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩
    exact hφ_mem n hn
  have hstep2 : ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) ≤
      ∑ p ∈ A ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    positivity
  have hstep3 : ∑ p ∈ A ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) =
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hA_nonneg : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_nonneg (fun a _ => by positivity)
  have hsq_le : ∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := sum_inv_sq_le_two M
  calc
    ∑ n ∈ B, (1 : ℝ) / (n : ℝ)
      = ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := hstep1
    _ ≤ ∑ p ∈ A ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := hstep2
    _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ Finset.Icc 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := hstep3
    _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * 2 := mul_le_mul_of_nonneg_left hsq_le hA_nonneg
    _ = 2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by ring

private lemma log_le_harmonic (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_step : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    rw [Real.log_div hk2_pos.ne' hk1_pos.ne'] at hlog_step
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma ap_harmonic_lower_bound {W M : ℕ} (hW : 0 < W) :
    (1 / (2 * (W : ℝ))) * Real.log (((M / (2 * W) : ℕ) : ℝ) + 1) ≤
      ∑ n ∈ (Finset.Icc 1 M).filter (fun n => Nat.Coprime n (2 * W)), (1 : ℝ) / (n : ℝ) := by
  set K := M / (2 * W)
  set B := (Finset.Icc 1 M).filter (fun n => Nat.Coprime n (2 * W))
  let g : ℕ → ℕ := fun m => 2 * W * m + 1
  have hg_inj : Set.InjOn g (Finset.range K) := by
    intro m₁ _ m₂ _ hEq
    dsimp [g] at hEq
    have h2W : 0 < 2 * W := by omega
    have hmul : 2 * W * m₁ = 2 * W * m₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left h2W hmul
  have hg_sub : (Finset.range K).image g ⊆ B := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    dsimp [g]
    have hmK : m < K := Finset.mem_range.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have h1 : 2 * W * m + 1 ≤ 2 * W * (m + 1) := by nlinarith
      have h2 : 2 * W * (m + 1) ≤ 2 * W * K := Nat.mul_le_mul_left (2 * W) hmK
      have h3 : 2 * W * K ≤ M := Nat.mul_div_le M (2 * W)
      omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hd1 : Nat.gcd (2 * W * m + 1) (2 * W) ∣ 2 * W * m + 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 * W * m + 1) (2 * W) ∣ 2 * W * m :=
        dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) m
      exact (Nat.dvd_add_right hd2).mp hd1
  have hstep1 : ∑ m ∈ Finset.range K, (1 : ℝ) / ((g m : ℕ) : ℝ) ≤ ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
    have himg : ∑ n ∈ (Finset.range K).image g, (1 : ℝ) / (n : ℝ) =
        ∑ m ∈ Finset.range K, (1 : ℝ) / ((g m : ℕ) : ℝ) := Finset.sum_image hg_inj
    rw [← himg]
    apply Finset.sum_le_sum_of_subset_of_nonneg hg_sub
    intro n _ _
    positivity
  have h2W_pos : (0 : ℝ) < 2 * (W : ℝ) := by positivity
  have hstep2 : (1 / (2 * (W : ℝ))) * ∑ m ∈ Finset.range K, (1 : ℝ) / ((m : ℝ) + 1) ≤
      ∑ m ∈ Finset.range K, (1 : ℝ) / ((g m : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hg_pos : (0 : ℝ) < ((g m : ℕ) : ℝ) := by
      dsimp [g]
      positivity
    have hg_le : ((g m : ℕ) : ℝ) ≤ 2 * (W : ℝ) * ((m : ℝ) + 1) := by
      dsimp [g]
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      push_cast
      nlinarith
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le hg_pos hg_le
  have hstep3 := mul_le_mul_of_nonneg_left (log_le_harmonic K) (by positivity : (0 : ℝ) ≤ 1 / (2 * (W : ℝ)))
  exact le_trans hstep3 (le_trans hstep2 hstep1)

theorem H1_proof :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro W hW
  refine ⟨(1 / (64 * (W : ℝ))) ^ 2, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop ((8 * W ^ 2) ^ 8)] with N hN
  set z := Nat.sqrt (Nat.sqrt N)
  set M := Nat.sqrt z
  set K := M / (2 * W)
  have h2W_pos : 0 < 2 * W := by omega
  -- Lower bound K ≥ 4 * W from N ≥ (8 * W ^ 2) ^ 8
  have hsqrtN : (8 * W ^ 2) ^ 4 ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.mpr
    calc
      (8 * W ^ 2) ^ 4 * (8 * W ^ 2) ^ 4 = (8 * W ^ 2) ^ 8 := by ring
      _ ≤ N := hN
  have hz_ge : (8 * W ^ 2) ^ 2 ≤ z := by
    apply Nat.le_sqrt.mpr
    calc
      (8 * W ^ 2) ^ 2 * (8 * W ^ 2) ^ 2 = (8 * W ^ 2) ^ 4 := by ring
      _ ≤ Nat.sqrt N := hsqrtN
  have hM_ge : 8 * W ^ 2 ≤ M := by
    apply Nat.le_sqrt.mpr
    calc
      8 * W ^ 2 * (8 * W ^ 2) = (8 * W ^ 2) ^ 2 := by ring
      _ ≤ z := hz_ge
  have hK_ge : 4 * W ≤ K := by
    rw [Nat.le_div_iff_mul_le h2W_pos]
    nlinarith
  -- Upper bound N + 2 ≤ (K + 1) ^ 16
  have hM_lt : M + 1 ≤ (2 * W) * (K + 1) := by
    have hlt : M < (2 * W) * (K + 1) := Nat.lt_mul_div_succ M h2W_pos
    omega
  have hz_le : z + 1 ≤ (2 * W) ^ 2 * (K + 1) ^ 2 := by
    have hlt : z < (M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt z
    have hpow : (M + 1) ^ 2 ≤ ((2 * W) * (K + 1)) ^ 2 := Nat.pow_le_pow_left hM_lt 2
    calc
      z + 1 ≤ (M + 1) ^ 2 := hlt
      _ ≤ ((2 * W) * (K + 1)) ^ 2 := hpow
      _ = (2 * W) ^ 2 * (K + 1) ^ 2 := by ring
  have hsqrtN_le : Nat.sqrt N + 1 ≤ (2 * W) ^ 4 * (K + 1) ^ 4 := by
    have hlt : Nat.sqrt N < (z + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
    have hpow : (z + 1) ^ 2 ≤ ((2 * W) ^ 2 * (K + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hz_le 2
    calc
      Nat.sqrt N + 1 ≤ (z + 1) ^ 2 := hlt
      _ ≤ ((2 * W) ^ 2 * (K + 1) ^ 2) ^ 2 := hpow
      _ = (2 * W) ^ 4 * (K + 1) ^ 4 := by ring
  have hN_le : N + 1 ≤ (2 * W) ^ 8 * (K + 1) ^ 8 := by
    have hlt : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have hpow : (Nat.sqrt N + 1) ^ 2 ≤ ((2 * W) ^ 4 * (K + 1) ^ 4) ^ 2 :=
      Nat.pow_le_pow_left hsqrtN_le 2
    calc
      N + 1 ≤ (Nat.sqrt N + 1) ^ 2 := hlt
      _ ≤ ((2 * W) ^ 4 * (K + 1) ^ 4) ^ 2 := hpow
      _ = (2 * W) ^ 8 * (K + 1) ^ 8 := by ring
  have hN2_le : N + 2 ≤ (K + 1) ^ 16 := by
    have h4W : 2 * (2 * W) ≤ K + 1 := by omega
    have hpow8 : 2 * (2 * W) ^ 8 ≤ (K + 1) ^ 8 := by
      have h1 : (2 * (2 * W)) ^ 8 ≤ (K + 1) ^ 8 := Nat.pow_le_pow_left h4W 8
      have h2 : 2 * (2 * W) ^ 8 ≤ (2 * (2 * W)) ^ 8 := by
        calc
          2 * (2 * W) ^ 8 ≤ 2 ^ 8 * (2 * W) ^ 8 :=
            Nat.mul_le_mul_right ((2 * W) ^ 8) (by norm_num : 2 ≤ 2 ^ 8)
          _ = (2 * (2 * W)) ^ 8 := by ring
      exact le_trans h2 h1
    calc
      N + 2 ≤ 2 * (N + 1) := by omega
      _ ≤ 2 * ((2 * W) ^ 8 * (K + 1) ^ 8) := Nat.mul_le_mul_left 2 hN_le
      _ = (2 * (2 * W) ^ 8) * (K + 1) ^ 8 := by ring
      _ ≤ (K + 1) ^ 8 * (K + 1) ^ 8 := Nat.mul_le_mul_right _ hpow8
      _ = (K + 1) ^ 16 := by ring
  have hN2_leR : (N : ℝ) + 2 ≤ ((K : ℝ) + 1) ^ 16 := by
    exact_mod_cast hN2_le
  have hlog_le : (1 / 16 : ℝ) * Real.log ((N : ℝ) + 2) ≤ Real.log ((K : ℝ) + 1) := by
    have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h := Real.log_le_log hN2_pos hN2_leR
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  -- Combine Steps 1, 2, 3
  set A := (Finset.Icc 1 M).filter (fun a => Squarefree a ∧ Nat.Coprime a (2 * W))
  have hstep3 := ap_harmonic_lower_bound (M := M) hW
  have hstep2 := harmonic_coprime_le_two_mul_squarefree W M
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hA_lb : (1 / (64 * (W : ℝ))) * Real.log ((N : ℝ) + 2) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    have h1 : (1 / (2 * (W : ℝ))) * ((1 / 16 : ℝ) * Real.log ((N : ℝ) + 2)) ≤
        (1 / (2 * (W : ℝ))) * Real.log ((K : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : (1 / (2 * (W : ℝ))) * ((1 / 16 : ℝ) * Real.log ((N : ℝ) + 2)) ≤
        2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
      le_trans h1 (le_trans hstep3 hstep2)
    have h3 : (1 / (2 * (W : ℝ))) * ((1 / 16 : ℝ) * Real.log ((N : ℝ) + 2)) =
        2 * ((1 / (64 * (W : ℝ))) * Real.log ((N : ℝ) + 2)) := by
      field_simp [hW_posR.ne']
      ring
    linarith
  have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ) + 2)
  have hLHS_nonneg : 0 ≤ (1 / (64 * (W : ℝ))) * Real.log ((N : ℝ) + 2) :=
    mul_nonneg (by positivity) hlog_nonneg
  have hsq_lb :
      ((1 / (64 * (W : ℝ))) ^ 2) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
        (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    have hsq := mul_le_mul hA_lb hA_lb hLHS_nonneg (le_trans hLHS_nonneg hA_lb)
    calc
      ((1 / (64 * (W : ℝ))) ^ 2) * (Real.log ((N : ℝ) + 2)) ^ 2
        = ((1 / (64 * (W : ℝ))) * Real.log ((N : ℝ) + 2)) *
            ((1 / (64 * (W : ℝ))) * Real.log ((N : ℝ) + 2)) := by ring
      _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) := hsq
      _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 := by ring
  exact le_trans hsq_lb (quadratic_selberg_bound (W := W) (z := z))

end OMA.SelbergMertensH1

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.SelbergMertensH1.H1_proof
