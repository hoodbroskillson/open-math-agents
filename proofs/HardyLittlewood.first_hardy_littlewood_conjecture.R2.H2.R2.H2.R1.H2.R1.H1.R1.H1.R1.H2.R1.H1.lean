import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology

private lemma sum_vonMangoldt_shift_le (N h H : ℕ) (hh : h ≤ H) :
    (∑ n ∈ Finset.Ioc 0 N, vonMangoldt (n + h)) ≤ Chebyshev.psi ((N + H : ℕ) : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  calc
    (∑ n ∈ Finset.Ioc 0 N, vonMangoldt (n + h))
        = ∑ j ∈ (Finset.Ioc 0 N).image (fun n => n + h), vonMangoldt j := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          exact Nat.add_right_cancel hij
    _ ≤ ∑ j ∈ Finset.Ioc 0 (N + H), vonMangoldt j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
            simp only [Finset.mem_Ioc] at hn ⊢
            omega
          · intro j _ _
            exact vonMangoldt_nonneg

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k m _ _ _ _ i₁ i₂ _
  refine Filter.Eventually.of_forall fun s => ?_
  intro W r _
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hWpos
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW0 : 0 ≤ cW := by positivity
  have hcW1 : cW ≤ 1 := by
    dsimp only [cW]
    exact (div_le_one hWposR).mpr (by exact_mod_cast Nat.totient_le W)
  set H : ℕ := max (m i₁) (m i₂) + 1
  have h1H : m i₁ ≤ H := (le_max_left _ _).trans (Nat.le_succ _)
  have h2H : m i₂ ≤ H := (le_max_right _ _).trans (Nat.le_succ _)
  have hH1 : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨1 + (W : ℝ) * (4 * Real.log 4 + 17), by positivity, ?_⟩
  have ht : Tendsto (fun N : ℕ => ((N + H : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat H)
  have hpp_tendsto :
      Tendsto (fun N : ℕ =>
        (W : ℝ) * 8 * ((Real.log ((N + H : ℕ) : ℝ)) ^ 2 / Real.sqrt ((N + H : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    have h := ((OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.log_pow_div_sqrt_tendsto_zero 2).comp ht).const_mul ((W : ℝ) * 8)
    rwa [mul_zero] at h
  have hpp_small : ∀ᶠ N : ℕ in atTop,
      (W : ℝ) * 8 * ((Real.log ((N + H : ℕ) : ℝ)) ^ 2 / Real.sqrt ((N + H : ℕ) : ℝ)) < 1 := by
    have h := Metric.tendsto_nhds.mp hpp_tendsto 1 one_pos
    filter_upwards [h] with N hN
    rw [Real.dist_eq, sub_zero] at hN
    exact (abs_lt.mp hN).2
  filter_upwards [hpp_small, eventually_ge_atTop H] with N hppN hNH
  have hN0 : 0 < N := lt_of_lt_of_le (by omega : 0 < H) hNH
  have hN0R : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  have hWN0 : 0 ≤ (W : ℝ) / (N : ℝ) := by positivity
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set L : ℝ := Real.log ((N + H : ℕ) : ℝ)
  have hNH1 : (1 : ℝ) ≤ ((N + H : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + H)
  have hNHpos : (0 : ℝ) < ((N + H : ℕ) : ℝ) := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hNH1
  have hpp_bound :
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
           else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂)))| ≤ 1 := by
    have hsum_nn : 0 ≤ ∑ n ∈ A,
        (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
         else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))) := by
      apply Finset.sum_nonneg
      intro n _
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg hcW0 vonMangoldt_nonneg) (mul_nonneg hcW0 vonMangoldt_nonneg)
    rw [abs_of_nonneg (mul_nonneg hWN0 hsum_nn)]
    have hterm_le : ∀ n ∈ Finset.Ioc 0 N,
        (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
         else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))) ≤
        ((if (n + m i₁).Prime then (0 : ℝ) else vonMangoldt (n + m i₁)) +
         (if (n + m i₂).Prime then (0 : ℝ) else vonMangoldt (n + m i₂))) * L := by
      intro n hn
      have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
      have hlam_le : ∀ (h : ℕ), h ≤ H → vonMangoldt (n + h) ≤ L := fun h hh =>
        vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n + h))
            (by exact_mod_cast (by omega : n + h ≤ N + H)))
      have hc1 : cW * vonMangoldt (n + m i₁) ≤ vonMangoldt (n + m i₁) := by
        calc cW * vonMangoldt (n + m i₁) ≤ 1 * vonMangoldt (n + m i₁) :=
              mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
          _ = vonMangoldt (n + m i₁) := one_mul _
      have hc2 : cW * vonMangoldt (n + m i₂) ≤ vonMangoldt (n + m i₂) := by
        calc cW * vonMangoldt (n + m i₂) ≤ 1 * vonMangoldt (n + m i₂) :=
              mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
          _ = vonMangoldt (n + m i₂) := one_mul _
      have hprod_le : (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂)) ≤
          vonMangoldt (n + m i₁) * vonMangoldt (n + m i₂) :=
        mul_le_mul hc1 hc2 (mul_nonneg hcW0 vonMangoldt_nonneg) vonMangoldt_nonneg
      by_cases hp1 : (n + m i₁).Prime <;> by_cases hp2 : (n + m i₂).Prime
      · simp [hp1, hp2]
      · simp only [hp1, hp2, and_false, ↓reduceIte, zero_add]
        exact hprod_le.trans (by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hlam_le (m i₁) h1H) vonMangoldt_nonneg)
      · simp only [hp1, hp2, false_and, ↓reduceIte, add_zero]
        exact hprod_le.trans (mul_le_mul_of_nonneg_left (hlam_le (m i₂) h2H) vonMangoldt_nonneg)
      · simp only [hp1, hp2, and_self, ↓reduceIte]
        have h1 : vonMangoldt (n + m i₁) * vonMangoldt (n + m i₂) ≤
            vonMangoldt (n + m i₁) * L :=
          mul_le_mul_of_nonneg_left (hlam_le (m i₂) h2H) vonMangoldt_nonneg
        have h2 : 0 ≤ vonMangoldt (n + m i₂) * L := mul_nonneg vonMangoldt_nonneg hL0
        linarith [add_mul (vonMangoldt (n + m i₁)) (vonMangoldt (n + m i₂)) L]
    have hsum_le :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
           else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))) ≤
        4 * Real.sqrt ((N + H : ℕ) : ℝ) * L ^ 2 := by
      have hsub :
          ∑ n ∈ A,
            (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
             else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))) ≤
          ∑ n ∈ Finset.Ioc 0 N,
            (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
             else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro n _ _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg hcW0 vonMangoldt_nonneg) (mul_nonneg hcW0 vonMangoldt_nonneg)
      have he1 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.sum_excess_shift N (m i₁) H h1H
      have he2 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2.sum_excess_shift N (m i₂) H h2H
      have hcheb := Chebyshev.psi_sub_theta_le (x := ((N + H : ℕ) : ℝ)) hNH1
      calc
        _ ≤ ∑ n ∈ Finset.Ioc 0 N,
              ((if (n + m i₁).Prime then (0 : ℝ) else vonMangoldt (n + m i₁)) +
               (if (n + m i₂).Prime then (0 : ℝ) else vonMangoldt (n + m i₂))) * L :=
          hsub.trans (Finset.sum_le_sum hterm_le)
        _ = ((∑ n ∈ Finset.Ioc 0 N, if (n + m i₁).Prime then (0 : ℝ) else vonMangoldt (n + m i₁)) +
             (∑ n ∈ Finset.Ioc 0 N, if (n + m i₂).Prime then (0 : ℝ) else vonMangoldt (n + m i₂))) * L := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
        _ ≤ ((Chebyshev.psi ((N + H : ℕ) : ℝ) - Chebyshev.theta ((N + H : ℕ) : ℝ)) +
             (Chebyshev.psi ((N + H : ℕ) : ℝ) - Chebyshev.theta ((N + H : ℕ) : ℝ))) * L :=
          mul_le_mul_of_nonneg_right (add_le_add he1 he2) hL0
        _ ≤ (2 * Real.sqrt ((N + H : ℕ) : ℝ) * L + 2 * Real.sqrt ((N + H : ℕ) : ℝ) * L) * L :=
          mul_le_mul_of_nonneg_right (add_le_add hcheb hcheb) hL0
        _ = 4 * Real.sqrt ((N + H : ℕ) : ℝ) * L ^ 2 := by ring
    have hsqrt_div :
        Real.sqrt ((N + H : ℕ) : ℝ) / (N : ℝ) ≤ 2 / Real.sqrt ((N + H : ℕ) : ℝ) := by
      have hsp : 0 < Real.sqrt ((N + H : ℕ) : ℝ) := Real.sqrt_pos.mpr hNHpos
      rw [div_le_div_iff₀ hN0R hsp, Real.mul_self_sqrt hNHpos.le]
      exact_mod_cast (by omega : N + H ≤ 2 * N)
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A,
            (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
             else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂)))
          ≤ (W : ℝ) / (N : ℝ) * (4 * Real.sqrt ((N + H : ℕ) : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hWN0
      _ = (W : ℝ) * 4 * (Real.sqrt ((N + H : ℕ) : ℝ) / (N : ℝ)) * L ^ 2 := by ring
      _ ≤ (W : ℝ) * 4 * (2 / Real.sqrt ((N + H : ℕ) : ℝ)) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
        exact mul_le_mul_of_nonneg_left hsqrt_div (by positivity)
      _ = (W : ℝ) * 8 * (L ^ 2 / Real.sqrt ((N + H : ℕ) : ℝ)) := by ring
      _ ≤ 1 := hppN.le
  have hlin_bound :
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ A,
          (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)| ≤
      (W : ℝ) * (4 * Real.log 4 + 17) := by
    rw [abs_mul, abs_of_nonneg hWN0]
    have hsum_abs :
        |∑ n ∈ A, (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)| ≤
        (4 * Real.log 4 + 17) * (N : ℝ) := by
      have h1 :
          |∑ n ∈ A, (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)| ≤
          ∑ n ∈ A, |-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 :
          ∑ n ∈ A, |-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1| ≤
          ∑ n ∈ A, (vonMangoldt (n + m i₁) + vonMangoldt (n + m i₂) + 1) := by
        apply Finset.sum_le_sum
        intro n _
        have ha0 : 0 ≤ cW * vonMangoldt (n + m i₁) := mul_nonneg hcW0 vonMangoldt_nonneg
        have hb0 : 0 ≤ cW * vonMangoldt (n + m i₂) := mul_nonneg hcW0 vonMangoldt_nonneg
        have ha1 : cW * vonMangoldt (n + m i₁) ≤ vonMangoldt (n + m i₁) := by
          calc cW * vonMangoldt (n + m i₁) ≤ 1 * vonMangoldt (n + m i₁) :=
                mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
            _ = vonMangoldt (n + m i₁) := one_mul _
        have hb1 : cW * vonMangoldt (n + m i₂) ≤ vonMangoldt (n + m i₂) := by
          calc cW * vonMangoldt (n + m i₂) ≤ 1 * vonMangoldt (n + m i₂) :=
                mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
            _ = vonMangoldt (n + m i₂) := one_mul _
        rw [abs_le]
        constructor <;> linarith
      have h3 :
          ∑ n ∈ A, (vonMangoldt (n + m i₁) + vonMangoldt (n + m i₂) + 1) ≤
          ∑ n ∈ Finset.Ioc 0 N, (vonMangoldt (n + m i₁) + vonMangoldt (n + m i₂) + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro n _ _
        linarith [vonMangoldt_nonneg (n := n + m i₁), vonMangoldt_nonneg (n := n + m i₂)]
      have h4 :
          ∑ n ∈ Finset.Ioc 0 N, (vonMangoldt (n + m i₁) + vonMangoldt (n + m i₂) + 1) =
          (∑ n ∈ Finset.Ioc 0 N, vonMangoldt (n + m i₁)) +
          (∑ n ∈ Finset.Ioc 0 N, vonMangoldt (n + m i₂)) + (N : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
          Nat.sub_zero, nsmul_eq_mul, mul_one]
      have hpsi : Chebyshev.psi ((N + H : ℕ) : ℝ) ≤ (Real.log 4 + 4) * (2 * (N : ℝ)) := by
        have hcheb := Chebyshev.psi_le_const_mul_self (x := ((N + H : ℕ) : ℝ)) hNHpos.le
        have hle2N : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + H ≤ 2 * N)
        exact hcheb.trans (mul_le_mul_of_nonneg_left hle2N (by linarith))
      have hs1 := (sum_vonMangoldt_shift_le N (m i₁) H h1H).trans hpsi
      have hs2 := (sum_vonMangoldt_shift_le N (m i₂) H h2H).trans hpsi
      linarith
    calc
      (W : ℝ) / (N : ℝ) *
          |∑ n ∈ A, (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)|
          ≤ (W : ℝ) / (N : ℝ) * ((4 * Real.log 4 + 17) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_abs hWN0
      _ = (W : ℝ) * (4 * Real.log 4 + 17) := by field_simp [hN0R.ne']
  linarith
