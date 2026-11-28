import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Proof of H2: Elementary Selberg Weight Boundedness

Proves `f(d) * G_d(z) ≤ G(z)` for every odd squarefree `d ≤ z` coprime to `2 * W`
via the classic Selberg (1947) divisor-product injection `(e, m) ↦ e * m`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

private noncomputable def selbergG (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

private lemma selbergG_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    selbergG (a * b) = selbergG a * selbergG b := by
  unfold selbergG
  rw [Nat.primeFactors_mul ha hb]
  apply Finset.prod_union
  refine Finset.disjoint_left.mpr ?_
  intro p hpa hpb
  have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hpa).1
  have hdvd : p ∣ Nat.gcd a b :=
    Nat.dvd_gcd (Nat.mem_primeFactors.mp hpa).2.1 (Nat.mem_primeFactors.mp hpb).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp_prime.ne_one (Nat.dvd_one.mp hdvd)

private lemma selbergG_nonneg_of_coprime_two {n : ℕ} (hcop : Nat.Coprime n 2) :
    0 ≤ selbergG n := by
  unfold selbergG
  apply Finset.prod_nonneg
  intro p hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast three_le_of_mem_primeFactors_of_coprime_two hcop hp
  exact div_nonneg (by norm_num) (by linarith)

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) := by
  intro x hx
  have hga_sq : Nat.gcd x a * Nat.gcd x a ∣ a := by
    have h1 : Nat.gcd x a * Nat.gcd x a ∣ a * b :=
      dvd_trans (mul_dvd_mul (Nat.gcd_dvd_left x a) (Nat.gcd_dvd_left x a)) hx
    have hcop_ga_b : Nat.Coprime (Nat.gcd x a * Nat.gcd x a) b :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right x a)).mul_left
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right x a))
    exact hcop_ga_b.dvd_of_dvd_mul_right h1
  have hgb_sq : Nat.gcd x b * Nat.gcd x b ∣ b := by
    have h1 : Nat.gcd x b * Nat.gcd x b ∣ a * b :=
      dvd_trans (mul_dvd_mul (Nat.gcd_dvd_left x b) (Nat.gcd_dvd_left x b)) hx
    have hcop_gb_a : Nat.Coprime (Nat.gcd x b * Nat.gcd x b) a :=
      (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b)).mul_left
        (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right x b))
    exact hcop_gb_a.dvd_of_dvd_mul_left h1
  have hxa : Nat.Coprime x a := Nat.isUnit_iff.mp (ha _ hga_sq)
  have hxb : Nat.Coprime x b := Nat.isUnit_iff.mp (hb _ hgb_sq)
  have hxab : Nat.Coprime x (a * b) := hxa.mul_right hxb
  have hxdvd : x ∣ Nat.gcd x (a * b) :=
    Nat.dvd_gcd dvd_rfl (dvd_trans (dvd_mul_right x x) hx)
  rw [hxab.gcd_eq_one] at hxdvd
  exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp hxdvd)

private lemma gcd_mul_eq_left_of_dvd_of_coprime {e m d : ℕ}
    (hed : e ∣ d) (hdm : Nat.Coprime d m) :
    Nat.gcd (e * m) d = e := by
  apply Nat.dvd_antisymm
  · have hcop : Nat.Coprime (Nat.gcd (e * m) d) m :=
      hdm.coprime_dvd_left (Nat.gcd_dvd_right (e * m) d)
    exact hcop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (e * m) d)
  · exact Nat.dvd_gcd (dvd_mul_right e m) hed

private lemma f_mul_selbergG_eq_sum_divisors {d : ℕ} (hd_sqf : Squarefree d)
    (hd_cop2 : Nat.Coprime d 2) :
    ((d : ℝ) / (2 : ℝ) ^ d.primeFactors.card) * selbergG d =
      ∑ e ∈ d.divisors, selbergG e := by
  have hprod_nat : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree hd_sqf
  have hprod_real : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast
    rfl
  have h2pow : (2 : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (2 : ℝ) := by
    rw [Finset.prod_const]
  have hstep :
      ((d : ℝ) / (2 : ℝ) ^ d.primeFactors.card) * selbergG d =
        ∏ p ∈ d.primeFactors, (1 + (2 : ℝ) / ((p : ℝ) - 2)) := by
    unfold selbergG
    rw [hprod_real, h2pow, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast three_le_of_mem_primeFactors_of_coprime_two hd_cop2 hp
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hstep, Finset.prod_one_add]
  apply Finset.sum_bij (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ d.primeFactors := Finset.mem_powerset.mp ht
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset t d.primeFactors id hsub
    rw [hprod_nat] at hdvd
    exact Nat.mem_divisors.mpr ⟨hdvd, hd_sqf.ne_zero⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht₂ hp)).1
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
  · intro e he
    have hed : e ∣ d := (Nat.mem_divisors.mp he).1
    have he_sqf : Squarefree e := hd_sqf.squarefree_of_dvd hed
    refine ⟨e.primeFactors, ?_, prod_primeFactors_eq_of_squarefree he_sqf⟩
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      dvd_trans (Nat.mem_primeFactors.mp hp).2.1 hed, hd_sqf.ne_zero⟩
  · intro t ht
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_powerset.mp ht hp)).1
    unfold selbergG
    rw [primeFactors_prod_of_primes ht_prime]

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1 in
theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro W z d _hW hd
  have hd_icc : 1 ≤ d ∧ d ≤ z := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hd_pos : 0 < d := hd_icc.1
  have hd_sqf : Squarefree d := (Finset.mem_filter.mp hd).2.1
  have hd_cop : Nat.Coprime d (2 * W) := (Finset.mem_filter.mp hd).2.2
  have hd_cop2 : Nat.Coprime d 2 := hd_cop.coprime_dvd_right (dvd_mul_right 2 W)
  set S : Finset ℕ :=
    (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W))
  set Sd : Finset ℕ :=
    (Finset.Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k (2 * W) ∧ d ∣ k)
  set M : Finset ℕ :=
    (Finset.Icc 1 (z / d)).filter (fun m => Squarefree m ∧ Nat.Coprime m (2 * W) ∧ Nat.Coprime d m)
  change ((d : ℝ) / (2 : ℝ) ^ d.primeFactors.card) * (∑ k ∈ Sd, selbergG k) ≤
    ∑ k ∈ S, selbergG k
  have hSd_eq : ∑ k ∈ Sd, selbergG k = selbergG d * ∑ m ∈ M, selbergG m := by
    rw [Finset.mul_sum]
    symm
    apply Finset.sum_bij (fun m _ => d * m)
    · intro m hm
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      have hm_rest := (Finset.mem_filter.mp hm).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_, dvd_mul_right d m⟩
      · exact Nat.mul_pos hd_icc.1 hm_icc.1
      · exact le_trans (Nat.mul_le_mul_left d hm_icc.2) (Nat.mul_div_le z d)
      · exact squarefree_mul_of_coprime hd_sqf hm_rest.1 hm_rest.2.2
      · exact hd_cop.mul_left hm_rest.2.1
    · intro m₁ _ m₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro k hk
      have hk_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hk_rest := (Finset.mem_filter.mp hk).2
      obtain ⟨m, rfl⟩ := hk_rest.2.2
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      have hm_le : m ≤ z / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hk_icc.2)
      have hm_sqf : Squarefree m := hk_rest.1.squarefree_of_dvd (dvd_mul_left m d)
      have hm_cop : Nat.Coprime m (2 * W) := hk_rest.2.1.coprime_dvd_left (dvd_mul_left m d)
      have hdm : Nat.Coprime d m := by
        have hsq : Nat.gcd d m * Nat.gcd d m ∣ d * m :=
          mul_dvd_mul (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_right d m)
        exact Nat.isUnit_iff.mp (hk_rest.1 _ hsq)
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_sqf, hm_cop, hdm⟩, rfl⟩
    · intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hdm : Nat.Coprime d m := (Finset.mem_filter.mp hm).2.2.2
      exact (selbergG_mul_of_coprime hd_pos.ne' hm_pos.ne' hdm).symm
  have hprod_eq :
      ((d : ℝ) / (2 : ℝ) ^ d.primeFactors.card) * (∑ k ∈ Sd, selbergG k) =
        ∑ p ∈ d.divisors ×ˢ M, selbergG (p.1 * p.2) := by
    rw [hSd_eq, ← mul_assoc, f_mul_selbergG_eq_sum_divisors hd_sqf hd_cop2,
      Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p hp
    have he_div : p.1 ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hp).1).1
    have he_ne : p.1 ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at he_div
      exact hd_pos.ne' he_div
    have hm_mem := (Finset.mem_product.mp hp).2
    have hm_pos : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
    have hdm : Nat.Coprime d p.2 := (Finset.mem_filter.mp hm_mem).2.2.2
    exact (selbergG_mul_of_coprime he_ne hm_pos.ne' (hdm.coprime_dvd_left he_div)).symm
  rw [hprod_eq]
  set I : Finset ℕ := (d.divisors ×ˢ M).image (fun p => p.1 * p.2)
  have hI_sum : ∑ p ∈ d.divisors ×ˢ M, selbergG (p.1 * p.2) = ∑ k ∈ I, selbergG k := by
    symm
    apply Finset.sum_image
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have he₁_div : p₁.1 ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hp₁).1).1
    have he₂_div : p₂.1 ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hp₂).1).1
    have hdm₁ : Nat.Coprime d p₁.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2.2.2
    have hdm₂ : Nat.Coprime d p₂.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2.2.2
    have h1 : p₁.1 = p₂.1 := by
      have hg1 := gcd_mul_eq_left_of_dvd_of_coprime he₁_div hdm₁
      have hg2 := gcd_mul_eq_left_of_dvd_of_coprime he₂_div hdm₂
      rw [← hg1, heq, hg2]
    have he₁_pos : 0 < p₁.1 := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at he₁_div
      exact hd_pos.ne' he₁_div
    have h2 : p₁.2 = p₂.2 := by
      rw [h1] at heq
      exact Nat.eq_of_mul_eq_mul_left (h1 ▸ he₁_pos) heq
    exact Prod.ext h1 h2
  rw [hI_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨⟨e, m⟩, hmem, rfl⟩ := Finset.mem_image.mp hk
    have he_div : e ∣ d := (Nat.mem_divisors.mp (Finset.mem_product.mp hmem).1).1
    have he_pos : 1 ≤ e := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at he_div
      exact hd_pos.ne' he_div
    have he_le : e ≤ d := Nat.le_of_dvd hd_pos he_div
    have hm_mem := (Finset.mem_product.mp hmem).2
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
    have hm_rest := (Finset.mem_filter.mp hm_mem).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact Nat.mul_pos he_pos hm_icc.1
    · exact le_trans (Nat.mul_le_mul he_le hm_icc.2) (Nat.mul_div_le z d)
    · exact squarefree_mul_of_coprime (hd_sqf.squarefree_of_dvd he_div) hm_rest.1
        (hm_rest.2.2.coprime_dvd_left he_div)
    · exact (hd_cop.coprime_dvd_left he_div).mul_left hm_rest.2.1
  · intro k hk _
    have hk_cop2 : Nat.Coprime k 2 :=
      (Finset.mem_filter.mp hk).2.2.coprime_dvd_right (dvd_mul_right 2 W)
    exact selbergG_nonneg_of_coprime_two hk_cop2
