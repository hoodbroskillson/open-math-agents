import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1: Type Ia Pure Möbius-Log Main-Term Split

Using `Real.log (((N : ℝ) + 2) / (d : ℝ)) = Real.log ((N : ℝ) + 2) - Real.log (d : ℝ)` for `1 ≤ d`,
this reduction splits the pure Möbius-log main-term bound `R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`
into two classical PNT/Axer estimates over `d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)`:
- `H1`: Classical Axer/PNT cancellation `|Real.log ((N : ℝ) + 2) * ∑ d, μ(d) / d| ≤ C`.
- `H2`: Classical Möbius-log harmonic sum bound `|∑ d, μ(d) * Real.log d / d| ≤ C`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Classical Axer/PNT cancellation of `Real.log ((N : ℝ) + 2) * ∑ d, (μ d : ℝ) / (d : ℝ)`
over `d ≤ U` coprime to `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |Real.log ((N : ℝ) + 2) *
        ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
          (μ d : ℝ) / (d : ℝ)| ≤ C

/-- Classical Möbius-log harmonic sum `O(1)` bound over `d ≤ U` coprime to `W`. -/
def H2 : Prop :=
  ∀ (W : ℕ), 0 < W →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
        (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)| ≤ C

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2 W hW
  obtain ⟨C₁, hC₁pos, h1ev⟩ := hH1 W hW
  obtain ⟨C₂, hC₂pos, h2ev⟩ := hH2 W hW
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  filter_upwards [h1ev, h2ev] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  dsimp only at h1N h2N ⊢
  have hWpos : (0 : ℝ) < (W : ℝ) := by positivity
  have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN2ne : ((N : ℝ) + 2) ≠ 0 := by positivity
  have hsum :
      ∑ d ∈ D, (μ d : ℝ) * (((N : ℝ) / ((W : ℝ) * (d : ℝ))) *
          Real.log (((N : ℝ) + 2) / (d : ℝ))) =
      ((N : ℝ) / (W : ℝ)) *
        (Real.log ((N : ℝ) + 2) * (∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) -
          ∑ d ∈ D, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdne : (d : ℝ) ≠ 0 := by positivity
    rw [Real.log_div hN2ne hdne]
    ring
  set α : ℝ := ((W.totient : ℝ) / ((W : ℝ) * (W : ℝ))) * ((N : ℝ) / ((N + 1 : ℕ) : ℝ))
  have hrew :
      ((W.totient : ℝ) / ((W : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        ∑ d ∈ D, (μ d : ℝ) * (((N : ℝ) / ((W : ℝ) * (d : ℝ))) *
          Real.log (((N : ℝ) + 2) / (d : ℝ))) =
      α * (Real.log ((N : ℝ) + 2) * (∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) -
        ∑ d ∈ D, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)) := by
    rw [hsum]
    dsimp only [α]
    ring
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_le_one : α ≤ 1 := by
    have hphi_le : (W.totient : ℝ) ≤ (W : ℝ) * (W : ℝ) := by
      have h1 : W.totient ≤ W := Nat.totient_le W
      have h2 : W ≤ W * W := Nat.le_mul_self W
      exact_mod_cast h1.trans h2
    have hphi_div : (W.totient : ℝ) / ((W : ℝ) * (W : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hphi_le
    have hN_div : (N : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hN1pos).mpr (by exact_mod_cast Nat.le_succ N)
    calc
      α = ((W.totient : ℝ) / ((W : ℝ) * (W : ℝ))) * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) := rfl
      _ ≤ 1 * 1 := mul_le_mul hphi_div hN_div (by positivity) zero_le_one
      _ = 1 := one_mul 1
  rw [hrew, abs_mul, abs_of_nonneg hα_nonneg]
  calc
    α * |Real.log ((N : ℝ) + 2) * (∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) -
          ∑ d ∈ D, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)|
        ≤ 1 * |Real.log ((N : ℝ) + 2) * (∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) -
          ∑ d ∈ D, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)| := by gcongr
    _ = |Real.log ((N : ℝ) + 2) * (∑ d ∈ D, (μ d : ℝ) / (d : ℝ)) -
          ∑ d ∈ D, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)| := one_mul _
    _ ≤ |Real.log ((N : ℝ) + 2) * (∑ d ∈ D, (μ d : ℝ) / (d : ℝ))| +
          |∑ d ∈ D, (μ d : ℝ) * Real.log (d : ℝ) / (d : ℝ)| := abs_sub _ _
    _ ≤ C₁ + C₂ := by linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
