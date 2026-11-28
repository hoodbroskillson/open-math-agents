import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Unconditional proof of H2 for Level-9 Type Ia Average Divisor-Interchange

Proves the elementary divisor-log integral/AP remainder `O(1)` bound `H2` by:
1. Bounding `((W.totient : ℝ) / (W : ℝ)) * |∑_{d ≤ U, (d,W)=1} μ(d)/d| ≤ W + 2` via the
   elementary Möbius inversion identity `∑_{n ≤ U, (n,W)=1} ∑_{d ∣ n} μ(d) = 1`.
2. Comparing each divisor sum `∑_{n ∈ S, U < n+c, d ∣ n+c} log((n+c)/d)` with
   `(N / (W * d)) * log((N + 2) / d) - N / (W * d)` via arithmetic progression indexing
   and mean-value-theorem comparison for `∑_{k=1}^K log k`.
-/

namespace OMA.Div1_5_TypeIaRemainder

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma card_Ioc_coprime_block (W k : ℕ) (hW : 0 < W) :
    ((Finset.Ioc (k * W) ((k + 1) * W)).filter (fun q => Nat.Coprime q W)).card = W.totient := by
  have hkW : (k + 1) * W = k * W + W := by ring
  have h1 : ((Finset.Ioc (k * W) ((k + 1) * W)).filter (fun q => Nat.Coprime q W)).card =
      ((Finset.Ioc 0 W).filter (fun q => Nat.Coprime q W)).card := by
    refine Finset.card_bij (fun q _ => q - k * W) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heq : q = (q - k * W) + k * W := by omega
      have hcop := hq.2
      rw [heq, Nat.coprime_add_mul_right_left] at hcop
      exact hcop
    · intro q₁ hq₁ q₂ hq₂ heq
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq₁ hq₂
      omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Ioc] at hr
      refine ⟨r + k * W, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.coprime_add_mul_right_left]
      exact hr.2
  rw [h1, Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun q _ => q % W) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt q hW, ?_⟩
    have hdiv : q = q % W + (q / W) * W := by
      have := Nat.div_add_mod q W
      linarith
    have hcop := hq.2
    rw [hdiv, Nat.coprime_add_mul_right_left] at hcop
    exact hcop.symm
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq₁ hq₂
    by_cases h1W : q₁ = W
    · by_cases h2W : q₂ = W
      · omega
      · rw [h1W, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq
        omega
    · by_cases h2W : q₂ = W
      · rw [h2W, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        exact heq
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · refine ⟨W, ?_, by rw [Nat.mod_self, hr0]⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hW, le_refl W⟩, ?_⟩
      rw [hr0] at hr
      have hW1 : W = 1 := by simpa [Nat.Coprime] using hr.2
      subst hW1
      simp
    · refine ⟨r, ?_, Nat.mod_eq_of_lt hr.1⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hr.2.symm⟩

private lemma card_Icc_coprime_mul (W q : ℕ) (hW : 0 < W) :
    ((Finset.Icc 1 (q * W)).filter (fun n => Nat.Coprime n W)).card = q * W.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hqW : (q + 1) * W = q * W + W := by ring
    have hsplit : Finset.Icc 1 ((q + 1) * W) =
        Finset.Icc 1 (q * W) ∪ Finset.Ioc (q * W) ((q + 1) * W) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (q * W)) (Finset.Ioc (q * W) ((q + 1) * W)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1
      rw [Finset.mem_Ioc] at hx2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_Ioc_coprime_block W q hW]
    ring

private lemma card_Icc_coprime_approx (W M : ℕ) (hW : 0 < W) :
    |(((Finset.Icc 1 M).filter (fun q => Nat.Coprime q W)).card : ℝ) -
      (W.totient : ℝ) / (W : ℝ) * (M : ℝ)| ≤ (W : ℝ) := by
  set q := M / W
  set r := M % W
  have hM : M = q * W + r := by
    have h1 : W * q + r = M := Nat.div_add_mod M W
    linarith
  have hr : r < W := Nat.mod_lt M hW
  have hsplit : Finset.Icc 1 M = Finset.Icc 1 (q * W) ∪ Finset.Ioc (q * W) M := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (q * W)) (Finset.Ioc (q * W) M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1
    rw [Finset.mem_Ioc] at hx2
    omega
  have hcard_eq : ((Finset.Icc 1 M).filter (fun n => Nat.Coprime n W)).card =
      q * W.totient + ((Finset.Ioc (q * W) M).filter (fun n => Nat.Coprime n W)).card := by
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      card_Icc_coprime_mul W q hW]
  have hrem_le : ((Finset.Ioc (q * W) M).filter (fun n => Nat.Coprime n W)).card ≤ W := by
    calc ((Finset.Ioc (q * W) M).filter (fun n => Nat.Coprime n W)).card
        ≤ (Finset.Ioc (q * W) M).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = M - q * W := Nat.card_Ioc _ _
      _ = r := by omega
      _ ≤ W := le_of_lt hr
  have hWpos : (0 : ℝ) < (W : ℝ) := by positivity
  have hWne : (W : ℝ) ≠ 0 := hWpos.ne'
  have hphi_le : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
  have hr_le : (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast le_of_lt hr
  have hterm : (W.totient : ℝ) / (W : ℝ) * (M : ℝ) =
      (q : ℝ) * (W.totient : ℝ) + (W.totient : ℝ) / (W : ℝ) * (r : ℝ) := by
    have hMr : (M : ℝ) = (q : ℝ) * (W : ℝ) + (r : ℝ) := by exact_mod_cast hM
    rw [hMr, mul_add]
    congr 1
    field_simp [hWne]
  have hrem_nonneg : (0 : ℝ) ≤ (((Finset.Ioc (q * W) M).filter (fun n => Nat.Coprime n W)).card : ℝ) :=
    Nat.cast_nonneg _
  have hrem_le_R : (((Finset.Ioc (q * W) M).filter (fun n => Nat.Coprime n W)).card : ℝ) ≤ (W : ℝ) := by
    exact_mod_cast hrem_le
  have hfrac_nonneg : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) * (r : ℝ) := by positivity
  have hfrac_le : (W.totient : ℝ) / (W : ℝ) * (r : ℝ) ≤ (W : ℝ) := by
    have h1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr hphi_le
    nlinarith
  have hcard_R : (((Finset.Icc 1 M).filter (fun n => Nat.Coprime n W)).card : ℝ) =
      (q : ℝ) * (W.totient : ℝ) +
      (((Finset.Ioc (q * W) M).filter (fun n => Nat.Coprime n W)).card : ℝ) := by
    exact_mod_cast hcard_eq
  rw [hcard_R, hterm, abs_le]
  constructor <;> linarith

private lemma moebius_recip_sum_bound (W U : ℕ) (hW : 0 < W) (hU : 1 ≤ U) :
    ((W.totient : ℝ) / (W : ℝ)) *
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W), (μ d : ℝ) / (d : ℝ)| ≤
      (W : ℝ) + 2 := by
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  have h1_mem : 1 ∈ D := by
    simp [D, hU]
  have hS1 : ∑ n ∈ D, ∑ d ∈ n.divisors, (μ d : ℝ) = 1 := by
    have hinner : ∀ n ∈ D, ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        omega
      have hz : (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
        have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
          ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmul
        have hsum_eq : ∑ x ∈ n.divisorsAntidiagonal, μ x.1 * ((zeta : ArithmeticFunction ℕ) x.2 : ℤ) =
            ∑ d ∈ n.divisors, μ d := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun d e => μ d * ((zeta : ArithmeticFunction ℕ) e : ℤ))]
          apply Finset.sum_congr rfl
          intro d hd
          have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hq0 : n / d ≠ 0 := by
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
            have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hdpos
            omega
          simp [ArithmeticFunction.zeta_apply, hq0]
        rw [← hsum_eq]
        exact hmul
      have hcast : (∑ d ∈ n.divisors, (μ d : ℝ)) = ((∑ d ∈ n.divisors, μ d : ℤ) : ℝ) := by
        push_cast
        rfl
      rw [hcast, hz]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' D 1]
    simp [h1_mem]
  have hinter : ∑ n ∈ D, ∑ d ∈ n.divisors, (μ d : ℝ) =
      ∑ d ∈ D, (μ d : ℝ) *
        (((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) := by
    have hrhs : ∑ d ∈ D, (μ d : ℝ) *
        (((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) =
        ∑ d ∈ D, ∑ _q ∈ (Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W), (μ d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma] at hp ⊢
      rcases hp with ⟨hnD, hddiv⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hnD
      rw [Nat.mem_divisors] at hddiv
      rcases hddiv with ⟨hdn, hn0⟩
      have hdpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hdn
      have hcop_mul : Nat.Coprime (p.2 * (p.1 / p.2)) W := by
        rw [hmul]
        exact hnD.2
      rw [Nat.coprime_mul_iff_left] at hcop_mul
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hdpos, le_trans (Nat.le_of_dvd (by omega) hdn) hnD.1.2⟩, hcop_mul.1⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, hcop_mul.2⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hdpos
        · exact Nat.div_le_div_right hnD.1.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma] at hp₁ hp₂
      have hd1 : p₁.2 ∣ p₁.1 := (Nat.mem_divisors.mp hp₁.2).1
      have hd2 : p₂.2 ∣ p₂.1 := (Nat.mem_divisors.mp hp₂.2).1
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by
        simpa using congrArg Sigma.snd heq
      have h1 : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hq, h2]
      cases p₁; cases p₂
      simp only at h1 h2
      subst h1; subst h2; rfl
    · intro p hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨hdD, hqQ⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hdD hqQ
      have hp1pos : 0 < p.1 := Nat.lt_of_lt_of_le Nat.zero_lt_one hdD.1.1
      refine ⟨⟨p.1 * p.2, p.1⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by nlinarith [hdD.1.1, hqQ.1.1], ?_⟩, Nat.coprime_mul_iff_left.mpr ⟨hdD.2, hqQ.2⟩⟩
          exact (Nat.le_div_iff_mul_le hp1pos).mp hqQ.1.2 |> fun h => by
            simpa [mul_comm] using h
        · rw [Nat.mem_divisors]
          exact ⟨dvd_mul_right p.1 p.2, by nlinarith [hdD.1.1, hqQ.1.1]⟩
      · refine Sigma.ext rfl (heq_of_eq ?_)
        exact Nat.mul_div_cancel_left p.2 hp1pos
    · intro p _
      rfl
  have hmain : |1 - ((W.totient : ℝ) / (W : ℝ)) * (U : ℝ) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ)| ≤
      (U : ℝ) * ((W : ℝ) + 1) := by
    have hdiff : 1 - ((W.totient : ℝ) / (W : ℝ)) * (U : ℝ) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ) =
        ∑ d ∈ D, (μ d : ℝ) *
          ((((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
            ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ))) := by
      rw [← hS1, hinter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [hdiff]
    calc |∑ d ∈ D, (μ d : ℝ) *
          ((((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
            ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ D, |(μ d : ℝ) *
          ((((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
            ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ D, ((W : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul]
          have hdpos : (0 : ℝ) < (d : ℝ) := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
            positivity
          have h1 := card_Icc_coprime_approx W (U / d) hW
          have h2 : |((W.totient : ℝ) / (W : ℝ)) * ((U / d : ℕ) : ℝ) -
              ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ))| ≤ 1 := by
            rw [← mul_sub, abs_mul]
            have hWpos : (0 : ℝ) < (W : ℝ) := by positivity
            have hphi_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
              (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
            have hphi_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
            have hdiv_le : ((U / d : ℕ) : ℝ) ≤ (U : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hdpos]
              exact_mod_cast Nat.div_mul_le_self U d
            have hdiv_ge : (U : ℝ) / (d : ℝ) - 1 ≤ ((U / d : ℕ) : ℝ) := by
              rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
              have hlt : U < (U / d + 1) * d := by
                have := Nat.div_add_mod U d
                have hmod := Nat.mod_lt U (by exact_mod_cast hdpos : 0 < d)
                nlinarith
              have hltR : (U : ℝ) < (((U / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
              linarith
            have habs : |((U / d : ℕ) : ℝ) - (U : ℝ) / (d : ℝ)| ≤ 1 := by
              rw [abs_le]
              constructor <;> linarith
            rw [abs_of_nonneg hphi_nonneg]
            nlinarith [abs_nonneg (((U / d : ℕ) : ℝ) - (U : ℝ) / (d : ℝ))]
          have htri : |(((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
              ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ))| ≤ (W : ℝ) + 1 := by
            have := abs_add_le
              ((((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
                ((W.totient : ℝ) / (W : ℝ)) * ((U / d : ℕ) : ℝ))
              (((W.totient : ℝ) / (W : ℝ)) * ((U / d : ℕ) : ℝ) -
                ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ)))
            have hsub : ((((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
                ((W.totient : ℝ) / (W : ℝ)) * ((U / d : ℕ) : ℝ)) +
              (((W.totient : ℝ) / (W : ℝ)) * ((U / d : ℕ) : ℝ) -
                ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ))) =
              (((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
                ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ)) := by ring
            rw [hsub] at this
            linarith
          have hmu := abs_moebius_le_one d
          nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg
            ((((Finset.Icc 1 (U / d)).filter (fun q => Nat.Coprime q W)).card : ℝ) -
              ((W.totient : ℝ) / (W : ℝ)) * ((U : ℝ) / (d : ℝ)))]
      _ = (D.card : ℝ) * ((W : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * ((W : ℝ) + 1) := by
          have hcard : D.card ≤ U := by
            calc D.card ≤ (Finset.Icc 1 U).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = U := by rw [Nat.card_Icc]; omega
          have hcardR : (D.card : ℝ) ≤ (U : ℝ) := by exact_mod_cast hcard
          nlinarith
  have hUpos : (0 : ℝ) < (U : ℝ) := by positivity
  have hUge1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hnonneg : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) * (U : ℝ) := by positivity
  have hprod : ((W.totient : ℝ) / (W : ℝ)) * (U : ℝ) * |∑ d ∈ D, (μ d : ℝ) / (d : ℝ)| ≤
      (U : ℝ) * ((W : ℝ) + 2) := by
    have h1 : |((W.totient : ℝ) / (W : ℝ)) * (U : ℝ) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ)| ≤
        1 + (U : ℝ) * ((W : ℝ) + 1) := by
      have := abs_sub_abs_le_abs_sub
        (((W.totient : ℝ) / (W : ℝ)) * (U : ℝ) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) 1
      rw [abs_sub_comm] at this
      simp only [abs_one] at this
      linarith
    rw [abs_mul, abs_of_nonneg hnonneg] at h1
    linarith
  have hmul_le : (U : ℝ) * (((W.totient : ℝ) / (W : ℝ)) * |∑ d ∈ D, (μ d : ℝ) / (d : ℝ)|) ≤
      (U : ℝ) * ((W : ℝ) + 2) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hUpos

private lemma sum_inv_le_one_add_log_self (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hK0 : K = 0
    · subst hK0
      simp
    · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
      have ihK := ih hK1
      have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : K + 1 ∉ Finset.Icc 1 K := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hle := Real.log_le_sub_one_of_pos (div_pos hKpos hK1pos)
      rw [Real.log_div hKpos.ne' hK1pos.ne'] at hle
      have hfrac : (K : ℝ) / ((K : ℝ) + 1) - 1 = - ((1 : ℝ) / ((K : ℝ) + 1)) := by
        field_simp [hK1pos.ne']
        ring
      rw [hfrac] at hle
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

private lemma sum_inv_le_one_add_log (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log ((K : ℝ) + 1) := by
  by_cases hK : K = 0
  · subst hK; simp
  · have h1 := sum_inv_le_one_add_log_self K (Nat.pos_of_ne_zero hK)
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hlog := Real.log_le_log hKpos (by linarith : (K : ℝ) ≤ (K : ℝ) + 1)
    linarith

private lemma log_mvt_bounds (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) ∧
    ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) - ((k : ℝ) + 1) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) ≤ Real.log ((k : ℝ) + 1) := by
  let f : ℝ → ℝ := fun t => t * Real.log t - t
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (Real.log t) t := by
    intro t ht
    have htpos : 0 < t := lt_trans hkpos ht.1
    have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log htpos.ne')
    have h2 : HasDerivAt (fun x => x * Real.log x - x) (1 * Real.log t + t * t⁻¹ - 1) t :=
      h1.sub (hasDerivAt_id t)
    have hsimp : 1 * Real.log t + t * t⁻¹ - 1 = Real.log t := by
      rw [one_mul, mul_inv_cancel₀ htpos.ne']
      ring
    rwa [hsimp] at h2
  have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hkpos ht.1
    exact ((continuousAt_id.mul (Real.continuousAt_log htpos.ne')).sub continuousAt_id).continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => Real.log t)
    (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont hderiv
  have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
  rw [hsub, div_one] at hslope
  have hξpos : 0 < ξ := lt_trans hkpos hξ.1
  have hlo := Real.log_le_log hkpos (le_of_lt hξ.1)
  have hhi := Real.log_le_log hξpos (le_of_lt hξ.2)
  dsimp only [f] at hslope
  constructor <;> linarith

private lemma sum_log_approx (K : ℕ) :
    |(∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ))| ≤
      1 + Real.log ((K : ℝ) + 1) := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    let f : ℕ → ℝ := fun n => (n : ℝ) * Real.log (n : ℝ) - (n : ℝ)
    have htele : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (f (k + 1) - f k) = f (m + 1) - f 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        ring
    have hf1 : f 1 = -1 := by simp [f]
    have hupper : ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) ≤
        ((K : ℝ) + 1) * Real.log ((K : ℝ) + 1) - (K : ℝ) := by
      have hle : ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 K, (f (k + 1) - f k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h := (log_mvt_bounds k hk1).1
        simpa only [f, Nat.cast_add, Nat.cast_one] using h
      rw [htele K, hf1] at hle
      dsimp only [f] at hle
      push_cast at hle
      linarith
    have hlower : (K : ℝ) * Real.log (K : ℝ) - (K : ℝ) + 1 ≤
        ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) := by
      have hshift : ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) =
          ∑ k ∈ Finset.Icc 1 (K - 1), Real.log ((k + 1 : ℕ) : ℝ) := by
        have h1 : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.log_one, zero_add]
        refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_Icc] at hx₁ hx₂; omega
        · intro y hy; rw [Finset.mem_Icc] at hy; exact ⟨y + 1, by rw [Finset.mem_Icc]; omega, by omega⟩
        · intro x hx; rw [Finset.mem_Icc] at hx; congr 2; omega
      rw [hshift]
      have hge : ∑ k ∈ Finset.Icc 1 (K - 1), (f (k + 1) - f k) ≤
          ∑ k ∈ Finset.Icc 1 (K - 1), Real.log ((k + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h := (log_mvt_bounds k hk1).2
        simpa only [f, Nat.cast_add, Nat.cast_one] using h
      rw [htele (K - 1), hf1, Nat.sub_add_cancel hK1] at hge
      dsimp only [f] at hge
      linarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hdiff_le : ((K : ℝ) + 1) * Real.log ((K : ℝ) + 1) - (K : ℝ) * Real.log (K : ℝ) ≤
        1 + Real.log ((K : ℝ) + 1) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hK1pos hKpos)
      rw [Real.log_div hK1pos.ne' hKpos.ne'] at hlog
      have hmul : (K : ℝ) * (Real.log ((K : ℝ) + 1) - Real.log (K : ℝ)) ≤
          (K : ℝ) * (((K : ℝ) + 1) / (K : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlog hKpos.le
      have hsimp : (K : ℝ) * (((K : ℝ) + 1) / (K : ℝ) - 1) = 1 := by
        field_simp [hKpos.ne']
        ring
      rw [hsimp] at hmul
      linarith
    have hlog_nonneg : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [abs_le]
    constructor <;> linarith

private lemma per_d_IJ_bound (W c N U d : ℕ) (hW : 0 < W) (r : ZMod W)
    (hd1 : 1 ≤ d) (hcop : Nat.Coprime d W) :
    let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    let A := S.filter (fun n => U < n + c ∧ d ∣ n + c)
    let K := N / (W * d)
    |(∑ n ∈ A, Real.log ((n + c) / d : ℕ)) -
      (∑ k ∈ Finset.Icc 1 K, Real.log ((W : ℝ) * (k : ℝ)))| ≤
      ((U : ℝ) + 2 * (c : ℝ) + 4) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 1 := by
  intro S A K
  have : NeZero W := ⟨hW.ne'⟩
  set I_d : ℝ := ∑ n ∈ A, Real.log ((n + c) / d : ℕ)
  set J_d : ℝ := ∑ k ∈ Finset.Icc 1 K, Real.log ((W : ℝ) * (k : ℝ))
  have hlogN_nonneg : 0 ≤ Real.log ((N : ℝ) + (c : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) c])
  have hWpos : (0 : ℝ) < (W : ℝ) := by positivity
  let u : (ZMod W)ˣ := ZMod.unitOfCoprime d hcop
  let a : ℕ := (u⁻¹ * (r + (c : ZMod W))).val
  have ha_lt : a < W := ZMod.val_lt _
  have ha_cast : (a : ZMod W) = (u⁻¹ : (ZMod W)ˣ) * (r + (c : ZMod W)) :=
    ZMod.natCast_zmod_val _
  have hu_cast : ((u : (ZMod W)ˣ) : ZMod W) = (d : ZMod W) := ZMod.coe_unitOfCoprime d hcop
  let φ : ℕ → ℕ := fun n => ((n + c) / d) / W
  have hmod_A : ∀ n ∈ A, ((n + c) / d) % W = a := by
    intro n hn
    have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
    have hnr : (n : ZMod W) = r := (Finset.mem_filter.mp hnS).2
    have hdvd : d ∣ n + c := (Finset.mem_filter.mp hn).2.2
    have hdm : d * ((n + c) / d) = n + c := Nat.mul_div_cancel' hdvd
    have hz1 : ((d : ZMod W) * (((n + c) / d : ℕ) : ZMod W)) = r + (c : ZMod W) := by
      have : ((d * ((n + c) / d) : ℕ) : ZMod W) = ((n + c : ℕ) : ZMod W) := by rw [hdm]
      push_cast at this
      rw [this, hnr]
    have hz2 : (((n + c) / d : ℕ) : ZMod W) = (a : ZMod W) := by
      rw [ha_cast, ← hz1, ← hu_cast, ← mul_assoc]
      simp
    have hmeq := (ZMod.natCast_eq_natCast_iff' ((n + c) / d) a W).mp hz2
    rwa [Nat.mod_eq_of_lt ha_lt] at hmeq
  have hdecomp_A : ∀ n ∈ A, (n + c) / d = a + φ n * W := by
    intro n hn
    have h1 := Nat.div_add_mod ((n + c) / d) W
    rw [hmod_A n hn, mul_comm] at h1
    dsimp only [φ]
    omega
  have hinj : Set.InjOn φ (A : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := hdecomp_A n₁ hn₁
    have h2 := hdecomp_A n₂ hn₂
    have hd1' : d ∣ n₁ + c := (Finset.mem_filter.mp hn₁).2.2
    have hd2' : d ∣ n₂ + c := (Finset.mem_filter.mp hn₂).2.2
    have hm : (n₁ + c) / d = (n₂ + c) / d := by rw [h1, h2, heq]
    have hnc : n₁ + c = n₂ + c := by
      rw [← Nat.mul_div_cancel' hd1', ← Nat.mul_div_cancel' hd2', hm]
    omega
  set E := A.image φ
  have hI_eq : I_d = ∑ k ∈ E, Real.log ((a + k * W : ℕ) : ℝ) := by
    dsimp only [I_d, E]
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hdecomp_A n hn]
  have hI_split : I_d = (∑ k ∈ E ∩ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ)) +
      (∑ k ∈ E \ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ)) := by
    have heq : E = (E ∩ Finset.Icc 1 K) ∪ (E \ Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hI_eq]
    conv_lhs => rw [heq]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter _ _).symm]
  have hJ_split : J_d = (∑ k ∈ E ∩ Finset.Icc 1 K, Real.log ((W : ℝ) * (k : ℝ))) +
      (∑ k ∈ Finset.Icc 1 K \ E, Real.log ((W : ℝ) * (k : ℝ))) := by
    have heq : (Finset.Icc 1 K) = (E ∩ Finset.Icc 1 K) ∪ (Finset.Icc 1 K \ E) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    dsimp only [J_d]
    conv_lhs => rw [heq]
    rw [Finset.sum_union]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
  have hP1 : |∑ k ∈ E ∩ Finset.Icc 1 K,
      (Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ)))| ≤
      1 + Real.log ((N : ℝ) + (c : ℝ) + 2) := by
    have hterm_nonneg : ∀ k ∈ E ∩ Finset.Icc 1 K,
        0 ≤ Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_inter.mp hk).2).1
      have hWk_pos : (0 : ℝ) < (W : ℝ) * (k : ℝ) := by positivity
      have hle : (W : ℝ) * (k : ℝ) ≤ ((a + k * W : ℕ) : ℝ) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      linarith [Real.log_le_log hWk_pos hle]
    have hterm_le : ∀ k ∈ E ∩ Finset.Icc 1 K,
        Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_inter.mp hk).2).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hWk_pos : (0 : ℝ) < (W : ℝ) * (k : ℝ) := by positivity
      have hnum_pos : (0 : ℝ) < ((a + k * W : ℕ) : ℝ) := by positivity
      rw [← Real.log_div hnum_pos.ne' hWk_pos.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hnum_pos hWk_pos)
      have hfrac : ((a + k * W : ℕ) : ℝ) / ((W : ℝ) * (k : ℝ)) - 1 =
          (a : ℝ) / ((W : ℝ) * (k : ℝ)) := by
        push_cast
        field_simp [hWpos.ne', hkpos.ne']
        ring
      rw [hfrac] at hlog
      have ha_le : (a : ℝ) ≤ (W : ℝ) := by exact_mod_cast le_of_lt ha_lt
      have hdiv : (a : ℝ) / ((W : ℝ) * (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ hWk_pos hkpos]
        nlinarith
      linarith
    rw [abs_of_nonneg (Finset.sum_nonneg hterm_nonneg)]
    calc ∑ k ∈ E ∩ Finset.Icc 1 K,
          (Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ)))
        ≤ ∑ k ∈ E ∩ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log ((K : ℝ) + 1) := sum_inv_le_one_add_log K
      _ ≤ 1 + Real.log ((N : ℝ) + (c : ℝ) + 2) := by
          have hK_le : K ≤ N := Nat.div_le_self N (W * d)
          have hK_leR : (K : ℝ) + 1 ≤ (N : ℝ) + (c : ℝ) + 2 := by
            have : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK_le
            linarith [Nat.cast_nonneg (α := ℝ) c]
          linarith [Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ) + 1) hK_leR]
  have hP2 : |∑ k ∈ E \ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ)| ≤
      ((c : ℝ) + 2) * Real.log ((N : ℝ) + (c : ℝ) + 2) := by
    have hnonneg : ∀ k ∈ E \ Finset.Icc 1 K, 0 ≤ Real.log ((a + k * W : ℕ) : ℝ) := by
      intro k hk
      obtain ⟨n, hnA, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hk).1
      rw [← hdecomp_A n hnA]
      have hdvd : d ∣ n + c := (Finset.mem_filter.mp hnA).2.2
      have hpos : 0 < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hnA).1).1).1
      have hq1 : 1 ≤ (n + c) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      exact Real.log_nonneg (by exact_mod_cast hq1)
    have hle_log : ∀ k ∈ E \ Finset.Icc 1 K,
        Real.log ((a + k * W : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + (c : ℝ) + 2) := by
      intro k hk
      obtain ⟨n, hnA, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hk).1
      rw [← hdecomp_A n hnA]
      have hdvd : d ∣ n + c := (Finset.mem_filter.mp hnA).2.2
      have hnIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hnA).1).1
      have hq1 : 1 ≤ (n + c) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hqle : (n + c) / d ≤ N + c := le_trans (Nat.div_le_self _ _) (by omega)
      have hqleR : (((n + c) / d : ℕ) : ℝ) ≤ (N : ℝ) + (c : ℝ) + 2 := by
        have : (((n + c) / d : ℕ) : ℝ) ≤ ((N + c : ℕ) : ℝ) := by exact_mod_cast hqle
        push_cast at this
        linarith
      exact Real.log_le_log (by positivity) hqleR
    have hsub : E \ Finset.Icc 1 K ⊆ insert 0 (Finset.Ioc K (K + c + 1)) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
      obtain ⟨n, hnA, rfl⟩ := Finset.mem_image.mp hk.1
      have hnIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hnA).1).1
      have hmul_le : φ n * (W * d) ≤ N + c := by
        have h1 : φ n * W ≤ (n + c) / d := Nat.div_mul_le_self _ _
        have h2 : ((n + c) / d) * d ≤ n + c := Nat.div_mul_le_self _ _
        calc φ n * (W * d) = (φ n * W) * d := by ring
          _ ≤ ((n + c) / d) * d := Nat.mul_le_mul_right d h1
          _ ≤ n + c := h2
          _ ≤ N + c := by omega
      have hWd_pos : 0 < W * d := Nat.mul_pos hW (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
      have hkle : φ n ≤ K + c + 1 := by
        have h1 : φ n ≤ (N + c) / (W * d) := (Nat.le_div_iff_mul_le hWd_pos).mpr hmul_le
        have h2 : (N + c) / (W * d) ≤ N / (W * d) + c / (W * d) + 1 := by
          have hmodN := Nat.div_add_mod N (W * d)
          have hmodc := Nat.div_add_mod c (W * d)
          have hr1 := Nat.mod_lt N hWd_pos
          have hr2 := Nat.mod_lt c hWd_pos
          have hlt : N + c < (N / (W * d) + c / (W * d) + 2) * (W * d) := by nlinarith
          have hdiv := (Nat.div_lt_iff_lt_mul hWd_pos).mpr hlt
          omega
        have h3 : c / (W * d) ≤ c := Nat.div_le_self _ _
        omega
      rw [Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hcard : (E \ Finset.Icc 1 K).card ≤ c + 2 := by
      calc (E \ Finset.Icc 1 K).card
          ≤ (insert 0 (Finset.Ioc K (K + c + 1))).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ioc K (K + c + 1)).card + 1 := Finset.card_insert_le _ _
        _ = (K + c + 1 - K) + 1 := by rw [Nat.card_Ioc]
        _ = c + 2 := by omega
    rw [abs_of_nonneg (Finset.sum_nonneg hnonneg)]
    calc ∑ k ∈ E \ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ)
        ≤ ∑ _k ∈ E \ Finset.Icc 1 K, Real.log ((N : ℝ) + (c : ℝ) + 2) := Finset.sum_le_sum hle_log
      _ = ((E \ Finset.Icc 1 K).card : ℝ) * Real.log ((N : ℝ) + (c : ℝ) + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c : ℝ) + 2) * Real.log ((N : ℝ) + (c : ℝ) + 2) := by
          have hcR : ((E \ Finset.Icc 1 K).card : ℝ) ≤ (c : ℝ) + 2 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcR hlogN_nonneg
  have hP3 : |∑ k ∈ Finset.Icc 1 K \ E, Real.log ((W : ℝ) * (k : ℝ))| ≤
      ((U : ℝ) + (c : ℝ) + 1) * Real.log ((N : ℝ) + (c : ℝ) + 2) := by
    have hnonneg : ∀ k ∈ Finset.Icc 1 K \ E, 0 ≤ Real.log ((W : ℝ) * (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
      have h1 : (1 : ℝ) ≤ (W : ℝ) * (k : ℝ) := by
        have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      exact Real.log_nonneg h1
    have hle_log : ∀ k ∈ Finset.Icc 1 K \ E,
        Real.log ((W : ℝ) * (k : ℝ)) ≤ Real.log ((N : ℝ) + (c : ℝ) + 2) := by
      intro k hk
      have hkIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1
      have hWk_pos : (0 : ℝ) < (W : ℝ) * (k : ℝ) := by
        have := hkIcc.1; positivity
      have hWk_le : W * k ≤ N := by
        have h1 : K * (W * d) ≤ N := Nat.div_mul_le_self N (W * d)
        calc W * k = k * (W * 1) := by ring
          _ ≤ K * (W * d) := Nat.mul_le_mul hkIcc.2 (Nat.mul_le_mul_left W hd1)
          _ ≤ N := h1
      have hWk_leR : (W : ℝ) * (k : ℝ) ≤ (N : ℝ) + (c : ℝ) + 2 := by
        have : (W : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hWk_le
        linarith [Nat.cast_nonneg (α := ℝ) c]
      exact Real.log_le_log hWk_pos hWk_leR
    have hsub : Finset.Icc 1 K \ E ⊆ insert K (Finset.Icc 1 (U + c)) := by
      intro k hk
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hk
      rw [Finset.mem_insert, Finset.mem_Icc]
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hk_ne_K, hgt⟩
      have hk_gt : U + c < k := hgt hk.1.1
      have hk_lt_K : k < K := by omega
      set m := a + k * W
      have hdm_gt : U + c < d * m := by
        have h1 : k ≤ m := by
          calc k = k * 1 := (mul_one k).symm
            _ ≤ k * W := Nat.mul_le_mul_left k hW
            _ ≤ a + k * W := Nat.le_add_left _ _
        calc U + c < k := hk_gt
          _ = 1 * k := (one_mul k).symm
          _ ≤ d * m := Nat.mul_le_mul hd1 h1
      set n := d * m - c
      have hnc : n + c = d * m := by omega
      have hn_pos : 0 < n := by omega
      have hdm_le : d * m ≤ N := by
        have h1 : (k + 1) * (W * d) ≤ N := by
          have hKmul : K * (W * d) ≤ N := Nat.div_mul_le_self N (W * d)
          exact le_trans (Nat.mul_le_mul_right (W * d) hk_lt_K) hKmul
        have h2 : d * m ≤ (k + 1) * (W * d) := by
          have hmle : m ≤ (k + 1) * W := by
            have : (k + 1) * W = W + k * W := by ring
            omega
          calc d * m ≤ d * ((k + 1) * W) := Nat.mul_le_mul_left d hmle
            _ = (k + 1) * (W * d) := by ring
        exact le_trans h2 h1
      have hn_le : n ≤ N := by omega
      have hnr : (n : ZMod W) = r := by
        have h1 : ((n + c : ℕ) : ZMod W) = ((d * m : ℕ) : ZMod W) := by rw [hnc]
        push_cast at h1
        have hmZ : (m : ZMod W) = (a : ZMod W) := by
          dsimp only [m]
          push_cast
          simp
        rw [hmZ, ha_cast, ← hu_cast, ← mul_assoc] at h1
        simp only [Units.mul_inv, one_mul] at h1
        exact add_right_cancel h1
      have hnA : n ∈ A := by
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨⟨hn_pos, hn_le⟩, hnr⟩, by omega, ?_⟩
        rw [hnc]
        exact dvd_mul_right d m
      have hphi_n : φ n = k := by
        dsimp only [φ]
        rw [hnc, Nat.mul_div_cancel_left m (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)]
        dsimp only [m]
        rw [Nat.add_mul_div_right a k hW, Nat.div_eq_of_lt ha_lt, zero_add]
      exact hk.2 (Finset.mem_image.mpr ⟨n, hnA, hphi_n⟩)
    have hcard : (Finset.Icc 1 K \ E).card ≤ U + c + 1 := by
      calc (Finset.Icc 1 K \ E).card
          ≤ (insert K (Finset.Icc 1 (U + c))).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (U + c)).card + 1 := Finset.card_insert_le _ _
        _ = (U + c) + 1 := by rw [Nat.card_Icc]; omega
    rw [abs_of_nonneg (Finset.sum_nonneg hnonneg)]
    calc ∑ k ∈ Finset.Icc 1 K \ E, Real.log ((W : ℝ) * (k : ℝ))
        ≤ ∑ _k ∈ Finset.Icc 1 K \ E, Real.log ((N : ℝ) + (c : ℝ) + 2) := Finset.sum_le_sum hle_log
      _ = ((Finset.Icc 1 K \ E).card : ℝ) * Real.log ((N : ℝ) + (c : ℝ) + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((U : ℝ) + (c : ℝ) + 1) * Real.log ((N : ℝ) + (c : ℝ) + 2) := by
          have hcR : ((Finset.Icc 1 K \ E).card : ℝ) ≤ (U : ℝ) + (c : ℝ) + 1 := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcR hlogN_nonneg
  have hrew : I_d - J_d =
      (∑ k ∈ E ∩ Finset.Icc 1 K, (Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ)))) +
      (∑ k ∈ E \ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ)) -
      (∑ k ∈ Finset.Icc 1 K \ E, Real.log ((W : ℝ) * (k : ℝ))) := by
    rw [hI_split, hJ_split, Finset.sum_sub_distrib]
    ring
  rw [hrew]
  have htri1 := abs_sub
    ((∑ k ∈ E ∩ Finset.Icc 1 K, (Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ)))) +
      (∑ k ∈ E \ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ)))
    (∑ k ∈ Finset.Icc 1 K \ E, Real.log ((W : ℝ) * (k : ℝ)))
  have htri2 := abs_add_le
    (∑ k ∈ E ∩ Finset.Icc 1 K, (Real.log ((a + k * W : ℕ) : ℝ) - Real.log ((W : ℝ) * (k : ℝ))))
    (∑ k ∈ E \ Finset.Icc 1 K, Real.log ((a + k * W : ℕ) : ℝ))
  linarith

private lemma per_d_JM_bound (W c N d : ℕ) (hW : 0 < W) (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    let K := N / (W * d)
    |(∑ k ∈ Finset.Icc 1 K, Real.log ((W : ℝ) * (k : ℝ))) -
      (((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)) -
        (N : ℝ) / ((W : ℝ) * (d : ℝ)))| ≤
      2 * Real.log ((N : ℝ) + (c : ℝ) + 2) + 5 := by
  intro K
  set X : ℝ := (N : ℝ) / ((W : ℝ) * (d : ℝ))
  set J_d : ℝ := ∑ k ∈ Finset.Icc 1 K, Real.log ((W : ℝ) * (k : ℝ))
  set M_d : ℝ := X * Real.log (((N : ℝ) + 2) / (d : ℝ))
  have hWpos : (0 : ℝ) < (W : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hWdpos : (0 : ℝ) < (W : ℝ) * (d : ℝ) := by positivity
  have hlogNd_nonneg : 0 ≤ Real.log (((N : ℝ) + 2) / (d : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div hdpos]
    have : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    linarith
  have hlogNd_le : Real.log (((N : ℝ) + 2) / (d : ℝ)) ≤ Real.log ((N : ℝ) + (c : ℝ) + 2) := by
    apply Real.log_le_log (by positivity)
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have h1 : ((N : ℝ) + 2) / (d : ℝ) ≤ (N : ℝ) + 2 := div_le_self (by positivity) hd1R
    linarith [Nat.cast_nonneg (α := ℝ) c]
  have hXK_nonneg : 0 ≤ X - (K : ℝ) := by
    dsimp only [X, K]
    have h1 : ((N / (W * d) : ℕ) : ℝ) * ((W : ℝ) * (d : ℝ)) ≤ (N : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self N (W * d)
    rw [sub_nonneg, le_div_iff₀ hWdpos]
    exact h1
  have hXK_le1 : X - (K : ℝ) ≤ 1 := by
    dsimp only [X, K]
    rw [sub_le_iff_le_add, div_le_iff₀ hWdpos]
    have hWd_nat_pos : 0 < W * d := Nat.mul_pos hW (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
    have hlt : N < (N / (W * d) + 1) * (W * d) := by
      have h1 := Nat.div_add_mod N (W * d)
      have hmod := Nat.mod_lt N hWd_nat_pos
      nlinarith
    have hltR : (N : ℝ) < (((N / (W * d) : ℕ) : ℝ) + 1) * ((W : ℝ) * (d : ℝ)) := by
      exact_mod_cast hlt
    linarith
  by_cases hK0 : K = 0
  · have hJ0 : J_d = 0 := by simp [J_d, hK0]
    have hX_nonneg : 0 ≤ X := by positivity
    have hX_le1 : X ≤ 1 := by
      have hK0R : (K : ℝ) = 0 := by exact_mod_cast hK0
      linarith
    rw [hJ0, zero_sub, abs_neg]
    have hM_nonneg : 0 ≤ M_d := mul_nonneg hX_nonneg hlogNd_nonneg
    have hM_le : M_d ≤ Real.log ((N : ℝ) + (c : ℝ) + 2) := by
      dsimp only [M_d]
      nlinarith
    have habs : |M_d - X| ≤ M_d + X := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hJ_rew : J_d = (K : ℝ) * Real.log (W : ℝ) + ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) := by
      dsimp only [J_d]
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          Real.log ((W : ℝ) * (k : ℝ)) = Real.log (W : ℝ) + Real.log (k : ℝ) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact Real.log_mul hWpos.ne' (by positivity)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Nat.card_Icc]
      have hsub : K + 1 - 1 = K := by omega
      rw [hsub]
    have hJ_approx : |J_d - ((K : ℝ) * Real.log ((W : ℝ) * (K : ℝ)) - (K : ℝ))| ≤
        1 + Real.log ((N : ℝ) + (c : ℝ) + 2) := by
      have hrew : J_d - ((K : ℝ) * Real.log ((W : ℝ) * (K : ℝ)) - (K : ℝ)) =
          (∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ)) - ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ)) := by
        rw [hJ_rew, Real.log_mul hWpos.ne' hKpos.ne']
        ring
      rw [hrew]
      have h1 := sum_log_approx K
      have hK_le : K ≤ N := Nat.div_le_self N (W * d)
      have hK_leR : (K : ℝ) + 1 ≤ (N : ℝ) + (c : ℝ) + 2 := by
        have : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK_le
        linarith [Nat.cast_nonneg (α := ℝ) c]
      linarith [Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ) + 1) hK_leR]
    have hWK_pos : (0 : ℝ) < (W : ℝ) * (K : ℝ) := by positivity
    have hWK_le : (W : ℝ) * (K : ℝ) ≤ ((N : ℝ) + 2) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      have h1 : (W : ℝ) * (K : ℝ) * (d : ℝ) ≤ (N : ℝ) := by
        have : K * (W * d) ≤ N := Nat.div_mul_le_self N (W * d)
        have hR : (K : ℝ) * ((W : ℝ) * (d : ℝ)) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have hKlog_diff : |(K : ℝ) * (Real.log ((W : ℝ) * (K : ℝ)) - Real.log (((N : ℝ) + 2) / (d : ℝ)))| ≤ 3 := by
      have hnonneg : 0 ≤ Real.log (((N : ℝ) + 2) / (d : ℝ)) - Real.log ((W : ℝ) * (K : ℝ)) := by
        linarith [Real.log_le_log hWK_pos hWK_le]
      have hlog_le : Real.log (((N : ℝ) + 2) / (d : ℝ)) - Real.log ((W : ℝ) * (K : ℝ)) ≤
          ((W : ℝ) + 2) / ((W : ℝ) * (K : ℝ)) := by
        rw [← Real.log_div (by positivity) hWK_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 2) / (d : ℝ)) hWK_pos)
        have hnum : ((N : ℝ) + 2) / (d : ℝ) - (W : ℝ) * (K : ℝ) ≤ (W : ℝ) + 2 := by
          have hWX : (W : ℝ) * X = (N : ℝ) / (d : ℝ) := by
            dsimp only [X]; field_simp [hWpos.ne', hdpos.ne']
          have h2d : (2 : ℝ) / (d : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hd1)
          have heq : ((N : ℝ) + 2) / (d : ℝ) - (W : ℝ) * (K : ℝ) =
              (W : ℝ) * (X - (K : ℝ)) + 2 / (d : ℝ) := by
            rw [add_div, ← hWX]; ring
          rw [heq]
          nlinarith
        have hfrac : (((N : ℝ) + 2) / (d : ℝ)) / ((W : ℝ) * (K : ℝ)) - 1 =
            (((N : ℝ) + 2) / (d : ℝ) - (W : ℝ) * (K : ℝ)) / ((W : ℝ) * (K : ℝ)) := by
          field_simp [hWK_pos.ne']
        rw [hfrac] at h1
        have hdiv := div_le_div_of_nonneg_right hnum hWK_pos.le
        linarith
      have hprod : (K : ℝ) * (Real.log (((N : ℝ) + 2) / (d : ℝ)) - Real.log ((W : ℝ) * (K : ℝ))) ≤ 3 := by
        have h1 := mul_le_mul_of_nonneg_left hlog_le hKpos.le
        have h2 : (K : ℝ) * (((W : ℝ) + 2) / ((W : ℝ) * (K : ℝ))) = 1 + 2 / (W : ℝ) := by
          field_simp [hWpos.ne', hKpos.ne']
        have h3 : (2 : ℝ) / (W : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hW)
        linarith
      rw [abs_mul, abs_of_pos hKpos, abs_sub_comm, abs_of_nonneg hnonneg]
      exact hprod
    have hKX_log : |((K : ℝ) - X) * Real.log (((N : ℝ) + 2) / (d : ℝ))| ≤
        Real.log ((N : ℝ) + (c : ℝ) + 2) := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hXK_nonneg, abs_of_nonneg hlogNd_nonneg]
      nlinarith
    have hrew : J_d - (M_d - X) =
        (J_d - ((K : ℝ) * Real.log ((W : ℝ) * (K : ℝ)) - (K : ℝ))) +
        (K : ℝ) * (Real.log ((W : ℝ) * (K : ℝ)) - Real.log (((N : ℝ) + 2) / (d : ℝ))) +
        ((K : ℝ) - X) * Real.log (((N : ℝ) + 2) / (d : ℝ)) +
        (X - (K : ℝ)) := by
      dsimp only [M_d]
      ring
    rw [hrew]
    have h1 := abs_add_le
      ((J_d - ((K : ℝ) * Real.log ((W : ℝ) * (K : ℝ)) - (K : ℝ))) +
        (K : ℝ) * (Real.log ((W : ℝ) * (K : ℝ)) - Real.log (((N : ℝ) + 2) / (d : ℝ))) +
        ((K : ℝ) - X) * Real.log (((N : ℝ) + 2) / (d : ℝ)))
      (X - (K : ℝ))
    have h2 := abs_add_le
      ((J_d - ((K : ℝ) * Real.log ((W : ℝ) * (K : ℝ)) - (K : ℝ))) +
        (K : ℝ) * (Real.log ((W : ℝ) * (K : ℝ)) - Real.log (((N : ℝ) + 2) / (d : ℝ))))
      (((K : ℝ) - X) * Real.log (((N : ℝ) + 2) / (d : ℝ)))
    have h3 := abs_add_le
      (J_d - ((K : ℝ) * Real.log ((W : ℝ) * (K : ℝ)) - (K : ℝ)))
      ((K : ℝ) * (Real.log ((W : ℝ) * (K : ℝ)) - Real.log (((N : ℝ) + 2) / (d : ℝ))))
    rw [abs_of_nonneg hXK_nonneg] at h1
    linarith

private lemma per_d_error_bound (W c N U d : ℕ) (hW : 0 < W) (r : ZMod W)
    (hd1 : 1 ≤ d) (hdN : d ≤ N) (hcop : Nat.Coprime d W) :
    let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    let A := S.filter (fun n => U < n + c ∧ d ∣ n + c)
    |(∑ n ∈ A, Real.log ((n + c) / d : ℕ)) -
      (((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)) -
        (N : ℝ) / ((W : ℝ) * (d : ℝ)))| ≤
      ((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6 := by
  intro S A
  set K := N / (W * d)
  set I_d : ℝ := ∑ n ∈ A, Real.log ((n + c) / d : ℕ)
  set J_d : ℝ := ∑ k ∈ Finset.Icc 1 K, Real.log ((W : ℝ) * (k : ℝ))
  set M_d : ℝ := ((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)) -
    (N : ℝ) / ((W : ℝ) * (d : ℝ))
  have h1 := per_d_IJ_bound W c N U d hW r hd1 hcop
  have h2 := per_d_JM_bound W c N d hW hd1 hdN
  have htri := abs_add_le (I_d - J_d) (J_d - M_d)
  have hsub : (I_d - J_d) + (J_d - M_d) = I_d - M_d := by ring
  rw [hsub] at htri
  linarith

end OMA.Div1_5_TypeIaRemainder

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro W c hW r _hunit
  refine ⟨20 * (c : ℝ) + 95, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 16 (c + 2))] with N hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hNc : c + 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  dsimp only
  have hWpos : (0 : ℝ) < (W : ℝ) := by positivity
  have hWne : (W : ℝ) ≠ 0 := hWpos.ne'
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let R_d : ℕ → ℝ := fun d =>
    (∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c), Real.log ((n + c) / d : ℕ)) -
      (((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ)) -
        (N : ℝ) / ((W : ℝ) * (d : ℝ)))
  have hsplit_sum :
      ∑ d ∈ D, (μ d : ℝ) *
        ((∑ n ∈ S.filter (fun n => U < n + c ∧ d ∣ n + c), Real.log ((n + c) / d : ℕ)) -
          ((N : ℝ) / ((W : ℝ) * (d : ℝ))) * Real.log (((N : ℝ) + 2) / (d : ℝ))) =
      (∑ d ∈ D, (μ d : ℝ) * R_d d) -
        ((N : ℝ) / (W : ℝ)) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [R_d]
    ring
  rw [hsplit_sum, mul_sub]
  have hmain_bound :
      |((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        (((N : ℝ) / (W : ℝ)) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ))| ≤ 3 := by
    have hrew :
        ((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
          (((N : ℝ) / (W : ℝ)) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) =
        ((N : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
          (((W.totient : ℝ) / (W : ℝ)) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) := by
      ring
    rw [hrew, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))),
      abs_of_nonneg (by positivity : 0 ≤ (W.totient : ℝ) / (W : ℝ))]
    have hmob := OMA.Div1_5_TypeIaRemainder.moebius_recip_sum_bound W U hW (by omega)
    have hN_le : (N : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ 1 / (W : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hWpos]
      have hle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have h2W : (2 : ℝ) / (W : ℝ) ≤ 2 := div_le_self (by norm_num) (by exact_mod_cast hW)
    have hnonneg_mob : 0 ≤ (W.totient : ℝ) / (W : ℝ) * |∑ d ∈ D, (μ d : ℝ) / (d : ℝ)| := by
      positivity
    calc ((N : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
          (((W.totient : ℝ) / (W : ℝ)) * |∑ d ∈ D, (μ d : ℝ) / (d : ℝ)|)
        ≤ (1 / (W : ℝ)) * ((W : ℝ) + 2) := by
          exact mul_le_mul hN_le hmob hnonneg_mob (by positivity)
      _ = 1 + 2 / (W : ℝ) := by field_simp [hWne]
      _ ≤ 3 := by linarith
  set s := Nat.sqrt (Nat.sqrt N)
  have hs2 : 2 ≤ s := by
    have h1 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hs4 : s ^ 4 ≤ N := by
    have h1 : s ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have h2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h3 : (s ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h1 2
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt N) ^ 2 := h3
      _ ≤ N := h2
  have hU_le_N : U ≤ N := by
    have hsq : s + 1 ≤ s * s := by nlinarith
    have hpow : s * s ≤ s ^ 4 := by
      have : s ^ 4 = (s * s) * (s * s) := by ring
      rw [this]
      exact Nat.le_mul_of_pos_right (s * s) (by nlinarith)
    omega
  set q : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hq_nonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hq4 : q ^ 4 = (N : ℝ) := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hq2]
      _ = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hq_ge1 : 1 ≤ q := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
  have hs_le_q : (s : ℝ) ≤ q := by
    have hs4R : (s : ℝ) ^ 4 ≤ q ^ 4 := by
      rw [hq4]; exact_mod_cast hs4
    by_contra hlt
    push Not at hlt
    have hpow : q ^ 4 < (s : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hq_nonneg (by norm_num)
    linarith
  have hU_le_2q : (U : ℝ) ≤ 2 * q := by
    have hUcast : (U : ℝ) = (s : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hlog_le_5q : Real.log ((N : ℝ) + (c : ℝ) + 2) ≤ 5 * q := by
    have hNc2 : (N : ℝ) + (c : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have : (c : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast hNc
      linarith
    have h1 : Real.log ((N : ℝ) + (c : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) hNc2
    have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hNpos.ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogN : Real.log (N : ℝ) = 4 * Real.log q := by
      rw [← hq4, Real.log_pow]
      ring
    have hlogq : Real.log q ≤ q := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < q)]
    linarith
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + (c : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) c])
  have hrem_bound :
      |((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        ∑ d ∈ D, (μ d : ℝ) * R_d d| ≤ 20 * (c : ℝ) + 92 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ)))]
    have hsum_le : |∑ d ∈ D, (μ d : ℝ) * R_d d| ≤
        (U : ℝ) * (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6) := by
      calc |∑ d ∈ D, (μ d : ℝ) * R_d d|
          ≤ ∑ d ∈ D, |(μ d : ℝ) * R_d d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ D, (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6) := by
            apply Finset.sum_le_sum
            intro d hd
            rw [abs_mul]
            have hdIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
            have hcop := (Finset.mem_filter.mp hd).2
            have hR := OMA.Div1_5_TypeIaRemainder.per_d_error_bound W c N U d hW r
              hdIcc.1 (le_trans hdIcc.2 hU_le_N) hcop
            have hmu := OMA.Div1_5_TypeIaRemainder.abs_moebius_le_one d
            nlinarith [abs_nonneg (μ d : ℝ), abs_nonneg (R_d d)]
        _ = (D.card : ℝ) * (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U : ℝ) * (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6) := by
            have hcard : D.card ≤ U := by
              calc D.card ≤ (Finset.Icc 1 U).card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = U := by rw [Nat.card_Icc]; omega
            have hcardR : (D.card : ℝ) ≤ (U : ℝ) := by exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcardR (by positivity)
    have hpoly : (U : ℝ) * (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6) ≤
        (20 * (c : ℝ) + 92) * (N : ℝ) := by
      have hU_nn : (0 : ℝ) ≤ (U : ℝ) := by positivity
      have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
      have hstep1 : ((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6 ≤
          (10 * (c : ℝ) + 46) * q ^ 2 := by
        have h1 : (U : ℝ) + 2 * (c : ℝ) + 6 ≤ (2 * (c : ℝ) + 8) * q := by nlinarith
        have h2 : ((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) ≤
            ((2 * (c : ℝ) + 8) * q) * (5 * q) := by
          exact mul_le_mul h1 hlog_le_5q hlog_nn (by positivity)
        have h3 : (6 : ℝ) ≤ 6 * q ^ 2 := by nlinarith
        linarith
      have hstep2 : (U : ℝ) * (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6) ≤
          (2 * q) * ((10 * (c : ℝ) + 46) * q ^ 2) := by
        exact mul_le_mul hU_le_2q hstep1 (by positivity) (by positivity)
      have hq3_le_q4 : q ^ 3 ≤ q ^ 4 := by nlinarith
      calc (U : ℝ) * (((U : ℝ) + 2 * (c : ℝ) + 6) * Real.log ((N : ℝ) + (c : ℝ) + 2) + 6)
          ≤ (2 * q) * ((10 * (c : ℝ) + 46) * q ^ 2) := hstep2
        _ = (20 * (c : ℝ) + 92) * q ^ 3 := by ring
        _ ≤ (20 * (c : ℝ) + 92) * q ^ 4 := mul_le_mul_of_nonneg_left hq3_le_q4 (by positivity)
        _ = (20 * (c : ℝ) + 92) * (N : ℝ) := by rw [hq4]
    have hpref : (W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ)) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      have hphi : (W.totient : ℝ) ≤ (W : ℝ) := by exact_mod_cast Nat.totient_le W
      have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    calc ((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) * |∑ d ∈ D, (μ d : ℝ) * R_d d|
        ≤ (1 / (N : ℝ)) * ((20 * (c : ℝ) + 92) * (N : ℝ)) := by
          exact mul_le_mul hpref (le_trans hsum_le hpoly) (abs_nonneg _) (by positivity)
      _ = 20 * (c : ℝ) + 92 := by field_simp [hNpos.ne']
  have htri := abs_sub
    (((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) * ∑ d ∈ D, (μ d : ℝ) * R_d d)
    (((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
      (((N : ℝ) / (W : ℝ)) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ)))
  linarith
