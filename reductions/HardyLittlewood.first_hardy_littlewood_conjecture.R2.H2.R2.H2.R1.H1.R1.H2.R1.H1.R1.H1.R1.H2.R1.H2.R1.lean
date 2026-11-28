import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1: Canonical Bombieri-Vinogradov Reduction

Reduces the zero-mean Type Ia discrepancy
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2` via discrete Abel summation
(summation by parts) and the Chinese Remainder Theorem (`Nat.Coprime d W`) to:
- `H1`: The canonical textbook Bombieri-Vinogradov Theorem.
- `H2`: An elementary uniform arithmetic-progression count remainder bound over
  `d ≤ ⌊N^(1/4)⌋ + 1`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

private lemma abel_sum_eq (w a : ℕ → ℝ) : ∀ N : ℕ,
    ∑ n ∈ Finset.Ioc 0 N, w n * a n =
      w N * (∑ n ∈ Finset.Ioc 0 N, a n) -
        ∑ k ∈ Finset.range N, (w (k + 1) - w k) * (∑ n ∈ Finset.Ioc 0 k, a n)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), abel_sum_eq w a N,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Finset.sum_range_succ]
    ring

private lemma abs_sum_mul_le_abel (N : ℕ) (w a : ℕ → ℝ)
    (hw0 : 0 ≤ w 0) (hwmono : ∀ k < N, w k ≤ w (k + 1)) :
    ∃ x ∈ Finset.Icc 0 N,
      |∑ n ∈ Finset.Ioc 0 N, w n * a n| ≤ 2 * w N * |∑ n ∈ Finset.Ioc 0 x, a n| := by
  obtain ⟨x, hxmem, hxmax⟩ :=
    Finset.exists_max_image (Finset.Icc 0 N) (fun k => |∑ n ∈ Finset.Ioc 0 k, a n|)
      ⟨0, by simp⟩
  refine ⟨x, hxmem, ?_⟩
  set M : ℝ := |∑ n ∈ Finset.Ioc 0 x, a n|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hw_sub : ∑ k ∈ Finset.range N, (w (k + 1) - w k) = w N - w 0 :=
    Finset.sum_range_sub w N
  have hw0N : w 0 ≤ w N := by
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range N, (w (k + 1) - w k) :=
      Finset.sum_nonneg fun k hk => sub_nonneg.mpr (hwmono k (Finset.mem_range.mp hk))
    linarith
  have hwN0 : 0 ≤ w N := le_trans hw0 hw0N
  rw [abel_sum_eq w a N]
  have h1 : |w N * (∑ n ∈ Finset.Ioc 0 N, a n)| ≤ w N * M := by
    rw [abs_mul, abs_of_nonneg hwN0]
    exact mul_le_mul_of_nonneg_left (hxmax N (by simp)) hwN0
  have h2 : |∑ k ∈ Finset.range N, (w (k + 1) - w k) * (∑ n ∈ Finset.Ioc 0 k, a n)| ≤
      (w N - w 0) * M := by
    calc
      |∑ k ∈ Finset.range N, (w (k + 1) - w k) * (∑ n ∈ Finset.Ioc 0 k, a n)|
          ≤ ∑ k ∈ Finset.range N, |(w (k + 1) - w k) * (∑ n ∈ Finset.Ioc 0 k, a n)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (w (k + 1) - w k) * M := by
            apply Finset.sum_le_sum
            intro k hk
            have hkN : k < N := Finset.mem_range.mp hk
            have hdw : 0 ≤ w (k + 1) - w k := sub_nonneg.mpr (hwmono k hkN)
            rw [abs_mul, abs_of_nonneg hdw]
            exact mul_le_mul_of_nonneg_left
              (hxmax k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkN.le⟩)) hdw
      _ = (∑ k ∈ Finset.range N, (w (k + 1) - w k)) * M := by rw [Finset.sum_mul]
      _ = (w N - w 0) * M := by rw [hw_sub]
  have htri : |w N * (∑ n ∈ Finset.Ioc 0 N, a n) -
      ∑ k ∈ Finset.range N, (w (k + 1) - w k) * (∑ n ∈ Finset.Ioc 0 k, a n)| ≤
      |w N * (∑ n ∈ Finset.Ioc 0 N, a n)| +
      |∑ k ∈ Finset.range N, (w (k + 1) - w k) * (∑ n ∈ Finset.Ioc 0 k, a n)| :=
    abs_sub _ _
  nlinarith

private lemma crt_coprime_residue {W d c₁ c₂ : ℕ} (hW : 0 < W) (hd : 0 < d)
    (hcop : Nat.Coprime d W) (r : ZMod W) (hr : IsUnit (r + (c₂ : ZMod W)))
    (hΔ : Nat.Coprime (if c₁ ≤ c₂ then c₂ - c₁ else c₁ - c₂) d) :
    ∃ a : ℕ, Nat.Coprime a (W * d) ∧
      ∀ n : ℕ, ((n : ZMod W) = r ∧ d ∣ (n + c₁)) ↔
        ((n + c₂ : ℕ) : ZMod (W * d)) = (a : ZMod (W * d)) := by
  have : NeZero W := ⟨hW.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (W * d) := ⟨(Nat.mul_pos hW hd).ne'⟩
  let e : ZMod (W * d) ≃+* ZMod W × ZMod d := ZMod.chineseRemainder hcop.symm
  let a_z : ZMod (W * d) := e.symm (r + (c₂ : ZMod W), (c₂ : ZMod d) - (c₁ : ZMod d))
  refine ⟨a_z.val, ?_, ?_⟩
  · have hcast : (a_z.val : ZMod (W * d)) = a_z := ZMod.natCast_zmod_val a_z
    rw [← ZMod.isUnit_iff_coprime, hcast]
    have hu2 : IsUnit ((c₂ : ZMod d) - (c₁ : ZMod d)) := by
      by_cases hle : c₁ ≤ c₂
      · rw [if_pos hle] at hΔ
        have h1 : IsUnit (((c₂ - c₁ : ℕ) : ZMod d)) := (ZMod.isUnit_iff_coprime _ _).mpr hΔ
        rwa [Nat.cast_sub hle] at h1
      · rw [if_neg hle] at hΔ
        have hle' : c₂ ≤ c₁ := le_of_not_ge hle
        have h1 : IsUnit (((c₁ - c₂ : ℕ) : ZMod d)) := (ZMod.isUnit_iff_coprime _ _).mpr hΔ
        rw [Nat.cast_sub hle'] at h1
        have h2 : IsUnit (-((c₁ : ZMod d) - (c₂ : ZMod d))) := h1.neg
        simpa [neg_sub] using h2
    have hprod : IsUnit (r + (c₂ : ZMod W), (c₂ : ZMod d) - (c₁ : ZMod d)) :=
      Prod.isUnit_iff.mpr ⟨hr, hu2⟩
    exact hprod.map e.symm.toMonoidHom
  · intro n
    have hcast : (a_z.val : ZMod (W * d)) = a_z := ZMod.natCast_zmod_val a_z
    rw [hcast, ← e.injective.eq_iff]
    have he_nat : e ((n + c₂ : ℕ) : ZMod (W * d)) =
        (((n + c₂ : ℕ) : ZMod W), ((n + c₂ : ℕ) : ZMod d)) := by
      rw [map_natCast]
      rfl
    rw [he_nat, e.apply_symm_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hnW, hnd⟩
      constructor
      · push_cast
        rw [hnW]
      · have h0 : ((n + c₁ : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (n + c₁) d).mpr hnd
        push_cast at h0 ⊢
        linear_combination h0
    · rintro ⟨h1, h2⟩
      constructor
      · push_cast at h1
        exact add_right_cancel h1
      · rw [← ZMod.natCast_eq_zero_iff]
        push_cast at h2 ⊢
        linear_combination h2

private lemma eventually_mul_U_le_Q (W c₂ B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      W * (Nat.sqrt (Nat.sqrt N) + 1) ≤
        Nat.sqrt (N + c₂) / (Nat.floor (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) + 1) ^ B := by
  set K : ℝ := 16 * ((W : ℝ) ^ 4) * ((2 : ℝ) ^ (4 * B)) + 1
  have hKpos : 0 < K := by positivity
  have hlim : Tendsto
      (fun N : ℕ =>
        (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) /
          (1 * (((N + c₂ : ℕ) : ℝ) + 2) + 0))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (4 * B) one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N => Nat.le_add_right N c₂) tendsto_id)).atTop_add
        tendsto_const_nhds)
  have hlt := (tendsto_order.mp hlim).2 (1 / (2 * K)) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop (c₂ + 3)] with N hN hge
  have hN1 : 1 ≤ N := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (((N + c₂ : ℕ) : ℝ) + 2) := by
    have hexp : Real.exp 1 ≤ ((N + c₂ : ℕ) : ℝ) + 2 := by
      have h3 : (3 : ℝ) ≤ ((N + c₂ : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : 3 ≤ N + c₂ + 2)
      linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h
  have hlog0 : 0 ≤ Real.log (((N + c₂ : ℕ) : ℝ) + 2) := by linarith
  set Lf : ℕ := Nat.floor (Real.log (((N + c₂ : ℕ) : ℝ) + 2))
  have hLf : ((Lf + 1 : ℕ) : ℝ) ≤ 2 * Real.log (((N + c₂ : ℕ) : ℝ) + 2) := by
    rw [Nat.cast_add, Nat.cast_one]
    have hfl : (Lf : ℝ) ≤ Real.log (((N + c₂ : ℕ) : ℝ) + 2) := Nat.floor_le hlog0
    linarith
  have hdiv : (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) / (((N + c₂ : ℕ) : ℝ) + 2) <
      1 / (2 * K) := by
    simpa only [one_mul, add_zero] using hN
  have hdenom_pos : 0 < ((N + c₂ : ℕ) : ℝ) + 2 := by positivity
  have hpow_le : (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) ≤
      (((N + c₂ : ℕ) : ℝ) + 2) / (2 * K) := by
    have h1 := (div_lt_iff₀ hdenom_pos).mp hdiv
    rw [one_div_mul_eq_div] at h1
    exact h1.le
  have hN2 : ((N + c₂ : ℕ) : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (by omega : N + c₂ + 2 ≤ 2 * N)
  have hbound : 16 * ((W : ℝ) ^ 4) * (((Lf + 1 : ℕ) : ℝ) ^ (4 * B)) ≤ (N : ℝ) := by
    have h1 : (((Lf + 1 : ℕ) : ℝ) ^ (4 * B)) ≤
        (2 : ℝ) ^ (4 * B) * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) := by
      calc
        (((Lf + 1 : ℕ) : ℝ) ^ (4 * B))
            ≤ (2 * Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) :=
              pow_le_pow_left₀ (by positivity) hLf (4 * B)
        _ = (2 : ℝ) ^ (4 * B) * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) := mul_pow _ _ _
    have h2 : 16 * ((W : ℝ) ^ 4) * (((Lf + 1 : ℕ) : ℝ) ^ (4 * B)) ≤
        K * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) := by
      have hKge : 16 * ((W : ℝ) ^ 4) * (2 : ℝ) ^ (4 * B) ≤ K := by dsimp [K]; linarith
      calc
        16 * ((W : ℝ) ^ 4) * (((Lf + 1 : ℕ) : ℝ) ^ (4 * B))
            ≤ 16 * ((W : ℝ) ^ 4) *
                ((2 : ℝ) ^ (4 * B) * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (16 * ((W : ℝ) ^ 4) * (2 : ℝ) ^ (4 * B)) *
              (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) := by ring
        _ ≤ K * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) :=
              mul_le_mul_of_nonneg_right hKge (by positivity)
    have h3 : K * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * B) ≤
        K * ((((N + c₂ : ℕ) : ℝ) + 2) / (2 * K)) :=
      mul_le_mul_of_nonneg_left hpow_le hKpos.le
    have h4 : K * ((((N + c₂ : ℕ) : ℝ) + 2) / (2 * K)) = (((N + c₂ : ℕ) : ℝ) + 2) / 2 := by
      field_simp [hKpos.ne']
    linarith
  set y : ℕ := Nat.sqrt (Nat.sqrt N)
  have hy1 : 1 ≤ y := by
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hy4 : (y + 1) ^ 4 ≤ 16 * N := by
    have hy2 : y ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have hsq2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h1 : y + 1 ≤ 2 * y := by omega
    have h2 : (y + 1) ^ 4 ≤ (2 * y) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
    have h4 : (y ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hy2 2
    nlinarith
  have hprod4 : ((W * (y + 1) * (Lf + 1) ^ B : ℕ) : ℝ) ^ 4 ≤ ((N + c₂ : ℕ) : ℝ) ^ 2 := by
    have hy4R : (((y + 1 : ℕ) : ℝ) ^ 4) ≤ 16 * (N : ℝ) := by exact_mod_cast hy4
    have hNle : (N : ℝ) ≤ ((N + c₂ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N c₂
    calc
      ((W * (y + 1) * (Lf + 1) ^ B : ℕ) : ℝ) ^ 4
          = ((W : ℝ) ^ 4) * (((y + 1 : ℕ) : ℝ) ^ 4) * (((Lf + 1 : ℕ) : ℝ) ^ (4 * B)) := by
            push_cast
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm B 4]
      _ ≤ ((W : ℝ) ^ 4) * (16 * (N : ℝ)) * (((Lf + 1 : ℕ) : ℝ) ^ (4 * B)) := by
            gcongr
      _ = (16 * ((W : ℝ) ^ 4) * (((Lf + 1 : ℕ) : ℝ) ^ (4 * B))) * (N : ℝ) := by ring
      _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ ≤ ((N + c₂ : ℕ) : ℝ) * ((N + c₂ : ℕ) : ℝ) :=
            mul_le_mul hNle hNle (by positivity) (by positivity)
      _ = ((N + c₂ : ℕ) : ℝ) ^ 2 := by ring
  have hprod4N : ((W * (y + 1) * (Lf + 1) ^ B) ^ 2) ^ 2 ≤ (N + c₂) ^ 2 := by
    have hcast : (((W * (y + 1) * (Lf + 1) ^ B) ^ 2) ^ 2 : ℝ) ≤ ((N + c₂) ^ 2 : ℝ) := by
      have : (((W * (y + 1) * (Lf + 1) ^ B) ^ 2) ^ 2 : ℝ) =
          ((W * (y + 1) * (Lf + 1) ^ B : ℕ) : ℝ) ^ 4 := by
        push_cast; ring
      rw [this]
      simpa using hprod4
    exact_mod_cast hcast
  have hprod2 : (W * (y + 1) * (Lf + 1) ^ B) ^ 2 ≤ N + c₂ :=
    le_of_pow_le_pow_left₀ (by norm_num) (Nat.zero_le _) hprod4N
  have hle_sqrt : W * (y + 1) * (Lf + 1) ^ B ≤ Nat.sqrt (N + c₂) :=
    Nat.le_sqrt.mpr (by simpa [sq] using hprod2)
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr hle_sqrt

private lemma eventually_tail_lt (W c₁ : ℕ) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      2 * (W.totient : ℝ) * K *
        (((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) <
          ε := by
  set M : ℝ := 2 * (W.totient : ℝ) * K + 1
  have hMpos : 0 < M := by positivity
  have hlim : Tendsto
      (fun N : ℕ =>
        (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (1 * (((N + c₁ : ℕ) : ℝ) + 2) + 0))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N => Nat.le_add_right N c₁) tendsto_id)).atTop_add
        tendsto_const_nhds)
  have hlt := (tendsto_order.mp hlim).2 ((ε / M) ^ 4 / 32) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop (c₁ + 3)] with N hN hge
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (((N + c₁ : ℕ) : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c₁ + 2))
  set y : ℕ := Nat.sqrt (Nat.sqrt N)
  have hy1 : 1 ≤ y := by
    have hsq1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have hy4 : (y + 1) ^ 4 ≤ 16 * N := by
    have hy2 : y ^ 2 ≤ Nat.sqrt N := by simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
    have hsq2 : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
    have h1 : y + 1 ≤ 2 * y := by omega
    have h2 : (y + 1) ^ 4 ≤ (2 * y) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (2 * y) ^ 4 = 16 * (y ^ 2) ^ 2 := by ring
    have h4 : (y ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hy2 2
    nlinarith
  have hy4R : (((y + 1 : ℕ) : ℝ) ^ 4) ≤ 16 * (N : ℝ) := by exact_mod_cast hy4
  have hN2 : ((N + c₁ : ℕ) : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (by omega : N + c₁ + 2 ≤ 2 * N)
  have hdiv : (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (((N + c₁ : ℕ) : ℝ) + 2) <
      (ε / M) ^ 4 / 32 := by
    simpa only [one_mul, add_zero] using hN
  have hpow4 : ((((y + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 4) <
      (ε / M) ^ 4 := by
    have hN4pos : (0 : ℝ) < (N : ℝ) ^ 4 := by positivity
    have hstep1 :
        ((((y + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 4) ≤
          16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ)) := by
      rw [div_pow, mul_pow]
      have hnum : (((y + 1 : ℕ) : ℝ) ^ 4) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 ≤
          (16 * (N : ℝ)) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 :=
        mul_le_mul_of_nonneg_right hy4R (by positivity)
      calc
        (((y + 1 : ℕ) : ℝ) ^ 4) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ) ^ 4
            ≤ 16 * (N : ℝ) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right hnum hN4pos.le
        _ = 16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ) ^ 3) := by
              field_simp [hNpos.ne']
        _ ≤ 16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ)) := by
              have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
                have hsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
                nlinarith
              gcongr
    have hstep2 :
        16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ)) ≤
          32 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (((N + c₁ : ℕ) : ℝ) + 2)) := by
      have hle : (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (2 * (N : ℝ)) ≤
          (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (((N + c₁ : ℕ) : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN2
      have : 16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (N : ℝ)) =
          32 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 4 / (2 * (N : ℝ))) := by ring
      rw [this]
      linarith
    linarith
  have hlt1 : ((y + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ) < ε / M :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  have hMge : 2 * (W.totient : ℝ) * K ≤ M := by dsimp [M]; linarith
  have hnonneg : 0 ≤ ((y + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ) := by
    positivity
  calc
    2 * (W.totient : ℝ) * K *
        (((y + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ))
        ≤ M * (((y + 1 : ℕ) : ℝ) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hMge hnonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt1 hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- Canonical textbook Bombieri-Vinogradov Theorem: for every `A`, there exist `B` and `C > 0`
such that the sum over moduli `q ≤ √N / (⌊log(N + 2)⌋ + 1)^B` of the prime-counting discrepancy
`|ψ(x_q; q, a_q) - x_q / φ(q)|` is bounded by `C * N / (log(N + 2))^A`. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (x_of a_of : ℕ → ℕ), (∀ q, x_of q ≤ N) → (∀ q, Nat.Coprime (a_of q) q) →
      ∑ q ∈ Finset.Icc 1 (Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B),
        |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
            Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| ≤
        C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A

/-- Elementary uniform arithmetic-progression count remainder bound: the `O(1)` floor-rounding
error in counting `{n ∈ (0, x_d] : n ≡ r (mod W) ∧ d ∣ (n + c₁)}`, weighted by `d / φ(d)` and
summed over `d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`, vanishes after multiplying by
`(φ(W) / N) * log(N + c₁ + 2)`. -/
def H2 : Prop :=
  ∀ (W c₁ c₂ : ℕ), 0 < W → ∀ (r : ZMod W),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ x_of : ℕ → ℕ, (∀ d, x_of d ≤ N) →
        ((W.totient : ℝ) / (N : ℝ)) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) *
          ∑ d ∈ (Finset.Icc 1 (Nat.sqrt (Nat.sqrt N) + 1)).filter (fun d => Nat.Coprime d W),
            (d : ℝ) / (d.totient : ℝ) *
              |((x_of d + c₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
                (((Finset.Ioc 0 (x_of d)).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + c₁))).card : ℝ)| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  obtain ⟨B, C, hCpos, hBV⟩ := hH1 2
  set Δ : ℕ := if m i₁ ≤ m i₂ then m i₂ - m i₁ else m i₁ - m i₂
  have hΔpos : 0 < Δ := by
    have hneq : m i₁ ≠ m i₂ := fun h => hne (hinj h)
    dsimp [Δ]
    split_ifs <;> omega
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((Finset.Icc 3 Δ).filter Nat.Prime).attach.map
      ⟨fun x : {n : ℕ // n ∈ (Finset.Icc 3 Δ).filter Nat.Prime} =>
          ⟨x.1, (Finset.mem_filter.mp x.2).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp x.2).1).1⟩,
       fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
  filter_upwards [eventually_ge_atTop s₀] with s hs
  intro W r hr
  have hWpos : 0 < W := by
    dsimp [W]
    have hprod : 0 < ∏ q ∈ s, (q : ℕ) :=
      Finset.prod_pos fun q _ => q.2.1.pos
    omega
  have hWtot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hWpos)]
    exact_mod_cast Nat.totient_le W
  have hΔ_cop : ∀ d, Nat.Coprime d W → Nat.Coprime Δ d := by
    intro d hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hpΔ : p ∣ Δ := dvd_trans hpdvd (Nat.gcd_dvd_left Δ d)
    have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_right Δ d)
    have hpW : p ∣ W := by
      by_cases hp2 : p = 2
      · rw [hp2]; exact dvd_mul_right 2 _
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hp_le : p ≤ Δ := Nat.le_of_dvd hΔpos hpΔ
        let pq : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp, hp3⟩
        have hpq_s0 : pq ∈ s₀ := by
          simp only [s₀, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨p, ⟨⟨hp3, hp_le⟩, hp⟩, rfl⟩
        have hpq_s : pq ∈ s := hs hpq_s0
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hpq_s) 2
    exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd hpW hpd)
  have hBV_shift : ∀ᶠ N : ℕ in atTop,
      ∀ (x_of a_of : ℕ → ℕ), (∀ q, x_of q ≤ N + m i₂) → (∀ q, Nat.Coprime (a_of q) q) →
        ∑ q ∈ Finset.Icc 1
            (Nat.sqrt (N + m i₂) / (Nat.floor (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) + 1) ^ B),
          |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
              Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| ≤
          C * ((N + m i₂ : ℕ) : ℝ) / (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2 :=
    (tendsto_atTop_mono (fun N => Nat.le_add_right N (m i₂)) tendsto_id).eventually hBV
  have hAP := hH2 W (m i₁) (m i₂) hWpos r (ε / 6) (by positivity)
  have hUQ := eventually_mul_U_le_Q W (m i₂) B
  set K_tail : ℝ := ∑ k ∈ Finset.Ioc 0 (m i₂), Λ k
  have hK_tail_nonneg : 0 ≤ K_tail := Finset.sum_nonneg fun k _ => vonMangoldt_nonneg
  have htail := eventually_tail_lt W (m i₁) K_tail (ε / 3) hK_tail_nonneg (by positivity)
  have hlog_large : ∀ᶠ N : ℕ in atTop,
      8 * (W.totient : ℝ) * C / Real.log (((N + m i₂ : ℕ) : ℝ) + 2) < ε / 3 := by
    have hlog_inf : Tendsto (fun N : ℕ => Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun N => Nat.le_add_right N (m i₂)) tendsto_id)).atTop_add
          tendsto_const_nhds)
    have hdiv0 : Tendsto
        (fun N : ℕ => 8 * (W.totient : ℝ) * C / Real.log (((N + m i₂ : ℕ) : ℝ) + 2))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_inf
    exact (tendsto_order.mp hdiv0).2 (ε / 3) (by positivity)
  filter_upwards [hBV_shift, hAP, hUQ, htail, hlog_large,
    eventually_ge_atTop (m i₁ + m i₂ + 2)] with N hBVN hAPN hUQN htailN hlogN hNge
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  set L : ℝ := Real.log (((N + m i₁ : ℕ) : ℝ) + 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLnonneg : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + m i₁ + 2))
  have hAbel_each : ∀ d ∈ D, ∃ x ∈ Finset.Icc 0 N,
      |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
          Real.log ((n + m i₁) / d : ℕ) *
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| ≤
        2 * L *
          |∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| := by
    intro d hdD
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1).1
    have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdD).1).2
    let w : ℕ → ℝ := fun n => if U < n + m i₁ then Real.log (((n + m i₁) / d : ℕ) : ℝ) else 0
    let a : ℕ → ℝ := fun n =>
      if (n : ZMod W) = r ∧ d ∣ (n + m i₁) then
        (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ)
      else 0
    have hw_nonneg : ∀ n, 0 ≤ w n := by
      intro n
      dsimp [w]
      split_ifs with h
      · apply Real.log_nonneg
        have hq : 1 ≤ (n + m i₁) / d := Nat.div_pos (by omega) (by omega)
        exact_mod_cast hq
      · exact le_rfl
    have hw_mono : ∀ j < N, w j ≤ w (j + 1) := by
      intro j _
      dsimp [w]
      split_ifs with h1 h2
      · apply Real.log_le_log
        · have hq : 0 < (j + m i₁) / d := Nat.div_pos (by omega) (by omega)
          exact_mod_cast hq
        · exact_mod_cast Nat.div_le_div_right (by omega : j + m i₁ ≤ j + 1 + m i₁)
      · omega
      · exact Real.log_nonneg (by
          have hq : 1 ≤ (j + 1 + m i₁) / d := Nat.div_pos (by omega) (by omega)
          exact_mod_cast hq)
      · exact le_rfl
    have hwN_le : w N ≤ L := by
      dsimp [w, L]
      split_ifs with h
      · apply Real.log_le_log
        · have hq : 0 < (N + m i₁) / d := Nat.div_pos (by omega) (by omega)
          exact_mod_cast hq
        · have hle : (N + m i₁) / d ≤ N + m i₁ := Nat.div_le_self _ _
          have hleR : (((N + m i₁) / d : ℕ) : ℝ) ≤ ((N + m i₁ : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
      · exact hLnonneg
    have hsum_eq :
        ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
            Real.log ((n + m i₁) / d : ℕ) *
              ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ)) =
          ∑ n ∈ Finset.Ioc 0 N, w n * a n := by
      rw [show S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)) =
          (Finset.Ioc 0 N).filter (fun n : ℕ => ((n : ZMod W) = r ∧ d ∣ (n + m i₁)) ∧ U < n + m i₁) by
        ext n; simp only [S, Finset.mem_filter]; tauto]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h1 : (n : ZMod W) = r ∧ d ∣ (n + m i₁) <;>
        by_cases h2 : U < n + m i₁ <;>
        simp [w, a, h1, h2]
    obtain ⟨x, hxmem, hxbound⟩ := abs_sum_mul_le_abel N w a (hw_nonneg 0) hw_mono
    refine ⟨x, hxmem, ?_⟩
    have hsum_a : ∑ n ∈ Finset.Ioc 0 x, a n =
        ∑ n ∈ (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁)),
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ)) := by
      rw [Finset.sum_filter]
    rw [hsum_eq, ← hsum_a]
    calc
      |∑ n ∈ Finset.Ioc 0 N, w n * a n| ≤ 2 * w N * |∑ n ∈ Finset.Ioc 0 x, a n| := hxbound
      _ ≤ 2 * L * |∑ n ∈ Finset.Ioc 0 x, a n| := by gcongr
  -- Build x_d and a_d via Classical.choose for d ∈ D
  let x_d : ℕ → ℕ := fun d =>
    if hd : d ∈ D then (hAbel_each d hd).choose else 0
  have hx_d_le : ∀ d, x_d d ≤ N := by
    intro d
    dsimp [x_d]
    split_ifs with hd
    · exact (Finset.mem_Icc.mp (hAbel_each d hd).choose_spec.1).2
    · exact Nat.zero_le N
  have hx_d_bound : ∀ d ∈ D,
      |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
          Real.log ((n + m i₁) / d : ℕ) *
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| ≤
        2 * L *
          |∑ n ∈ (Finset.Ioc 0 (x_d d)).filter (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| := by
    intro d hd
    simpa [x_d, hd] using (hAbel_each d hd).choose_spec.2
  have hCRT_each : ∀ d ∈ D, ∃ a : ℕ, Nat.Coprime a (W * d) ∧
      ∀ n : ℕ, ((n : ZMod W) = r ∧ d ∣ (n + m i₁)) ↔
        ((n + m i₂ : ℕ) : ZMod (W * d)) = (a : ZMod (W * d)) := by
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcop : Nat.Coprime d W := (Finset.mem_filter.mp hd).2
    exact crt_coprime_residue hWpos hd1 hcop r (hr i₂) (hΔ_cop d hcop)
  let a_d : ℕ → ℕ := fun d =>
    if hd : d ∈ D then (hCRT_each d hd).choose else 1
  have ha_d_cop : ∀ d ∈ D, Nat.Coprime (a_d d) (W * d) := by
    intro d hd
    simpa [a_d, hd] using (hCRT_each d hd).choose_spec.1
  have ha_d_iff : ∀ d ∈ D, ∀ n : ℕ,
      ((n : ZMod W) = r ∧ d ∣ (n + m i₁)) ↔
        ((n + m i₂ : ℕ) : ZMod (W * d)) = (a_d d : ZMod (W * d)) := by
    intro d hd
    simpa [a_d, hd] using (hCRT_each d hd).choose_spec.2
  have hsplit_d : ∀ d ∈ D,
      |∑ n ∈ (Finset.Ioc 0 (x_d d)).filter (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁)),
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| ≤
        (W.totient : ℝ) / (W : ℝ) *
          |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
              (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
            ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
        (W.totient : ℝ) / (W : ℝ) * K_tail +
        (d : ℝ) / (d.totient : ℝ) *
          |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
            (((Finset.Ioc 0 (x_d d)).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)| := by
    intro d hd
    have hd1 : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcop : Nat.Coprime d W := (Finset.mem_filter.mp hd).2
    set F := (Finset.Ioc 0 (x_d d)).filter (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))
    set P : ℕ → Prop := fun k => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))
    have hbij : ∑ n ∈ F, Λ (n + m i₂) =
        ∑ k ∈ (Finset.Ioc (m i₂) (x_d d + m i₂)).filter P, Λ k := by
      refine Finset.sum_bij (fun n _ => n + m i₂) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [F, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
        exact ⟨⟨by omega, by omega⟩, (ha_d_iff d hd n).mp hn.2⟩
      · intro n₁ _ n₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
        refine ⟨k - m i₂, ?_, by omega⟩
        simp only [F, Finset.mem_filter, Finset.mem_Ioc]
        have hadd : k - m i₂ + m i₂ = k := by omega
        exact ⟨⟨by omega, by omega⟩, (ha_d_iff d hd (k - m i₂)).mpr (by rw [hadd]; exact hk.2)⟩
      · intro _ _; rfl
    have hIoc_split :
        (∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) =
          (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) +
          (∑ k ∈ (Finset.Ioc (m i₂) (x_d d + m i₂)).filter P, Λ k) := by
      have hunion : Finset.Ioc 0 (x_d d + m i₂) =
          Finset.Ioc 0 (m i₂) ∪ Finset.Ioc (m i₂) (x_d d + m i₂) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc 0 (m i₂)) (Finset.Ioc (m i₂) (x_d d + m i₂)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Ioc] at hk1 hk2; omega
      rw [hunion, Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have htot_eq :
        (W.totient : ℝ) / (W : ℝ) * (((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)) =
          (d : ℝ) / (d.totient : ℝ) * (((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ)) := by
      rw [Nat.totient_mul hcop.symm]
      have hWt0 : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hWpos).ne'
      have hdt0 : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
      have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast hWpos.ne'
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd1.ne'
      push_cast
      field_simp [hWt0, hdt0, hW0, hd0]
    have hrew :
        ∑ n ∈ F, ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ)) =
          (W.totient : ℝ) / (W : ℝ) *
            ((∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)) -
          (W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) +
          (d : ℝ) / (d.totient : ℝ) *
            (((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) - (F.card : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (F.card : ℝ),
        hbij, hIoc_split]
      linear_combination htot_eq
    rw [hrew]
    have htail_le : ∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k ≤ K_tail :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
    have htail_nonneg : 0 ≤ ∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k :=
      Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hWratio_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
    have hdratio_nonneg : 0 ≤ (d : ℝ) / (d.totient : ℝ) := by positivity
    calc
      |(W.totient : ℝ) / (W : ℝ) *
            ((∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)) -
          (W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) +
          (d : ℝ) / (d.totient : ℝ) *
            (((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) - (F.card : ℝ))|
          ≤ |(W.totient : ℝ) / (W : ℝ) *
              ((∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) -
                ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ))| +
            |(W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k)| +
            |(d : ℝ) / (d.totient : ℝ) *
              (((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) - (F.card : ℝ))| := by
            have h1 := abs_add_le
              ((W.totient : ℝ) / (W : ℝ) *
                ((∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) -
                  ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)) -
                (W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k))
              ((d : ℝ) / (d.totient : ℝ) *
                (((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) - (F.card : ℝ)))
            have h2 := abs_sub
              ((W.totient : ℝ) / (W : ℝ) *
                ((∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) -
                  ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)))
              ((W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k))
            linarith
      _ = (W.totient : ℝ) / (W : ℝ) *
            |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter P, Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
          (W.totient : ℝ) / (W : ℝ) * (∑ k ∈ (Finset.Ioc 0 (m i₂)).filter P, Λ k) +
          (d : ℝ) / (d.totient : ℝ) *
            |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) - (F.card : ℝ)| := by
            rw [abs_mul, abs_of_nonneg hWratio_nonneg,
              abs_mul, abs_of_nonneg hWratio_nonneg, abs_of_nonneg htail_nonneg,
              abs_mul, abs_of_nonneg hdratio_nonneg]
      _ ≤ _ := by gcongr
  -- Now bound the total LHS by T_BV + T_tail + T_AP
  have hmain_le :
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ d ∈ D, (μ d : ℝ) *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
            Real.log ((n + m i₁) / d : ℕ) *
              ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| ≤
        2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
          ∑ d ∈ D,
            |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
        2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
          (D.card : ℝ) * K_tail +
        2 * ((W.totient : ℝ) / (N : ℝ)) * L *
          ∑ d ∈ D, (d : ℝ) / (d.totient : ℝ) *
            |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
              (((Finset.Ioc 0 (x_d d)).filter
                (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)| := by
    have hcoeff_nonneg : 0 ≤ (W.totient : ℝ) / (N : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    have hsum_abs :
        |∑ d ∈ D, (μ d : ℝ) *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
            Real.log ((n + m i₁) / d : ℕ) *
              ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| ≤
        ∑ d ∈ D, 2 * L *
          ((W.totient : ℝ) / (W : ℝ) *
            |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
           (W.totient : ℝ) / (W : ℝ) * K_tail +
           (d : ℝ) / (d.totient : ℝ) *
            |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
              (((Finset.Ioc 0 (x_d d)).filter
                (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)|) := by
      calc
        |∑ d ∈ D, (μ d : ℝ) *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
              Real.log ((n + m i₁) / d : ℕ) *
                ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))|
            ≤ ∑ d ∈ D, |(μ d : ℝ) *
                ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
                  Real.log ((n + m i₁) / d : ℕ) *
                    ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ D, 2 * L *
              ((W.totient : ℝ) / (W : ℝ) *
                |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                    (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
                  ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
               (W.totient : ℝ) / (W : ℝ) * K_tail +
               (d : ℝ) / (d.totient : ℝ) *
                |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
                  (((Finset.Ioc 0 (x_d d)).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)|) := by
              apply Finset.sum_le_sum
              intro d hd
              rw [abs_mul]
              have hμ : |(μ d : ℝ)| ≤ 1 := by
                by_cases hsq : Squarefree d
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
                  push_cast
                  rw [abs_pow, abs_neg, abs_one, one_pow]
                · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
                  norm_num
              calc
                |(μ d : ℝ)| *
                    |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
                      Real.log ((n + m i₁) / d : ℕ) *
                        ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))|
                    ≤ 1 * |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
                        Real.log ((n + m i₁) / d : ℕ) *
                          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| :=
                      mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
                _ = |∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
                      Real.log ((n + m i₁) / d : ℕ) *
                        ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| :=
                      one_mul _
                _ ≤ 2 * L *
                      |∑ n ∈ (Finset.Ioc 0 (x_d d)).filter
                          (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁)),
                        ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))| :=
                      hx_d_bound d hd
                _ ≤ _ := mul_le_mul_of_nonneg_left (hsplit_d d hd) (by positivity)
    have hexpand :
        ((W.totient : ℝ) / (N : ℝ)) *
          ∑ d ∈ D, 2 * L *
            ((W.totient : ℝ) / (W : ℝ) *
              |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
                ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
             (W.totient : ℝ) / (W : ℝ) * K_tail +
             (d : ℝ) / (d.totient : ℝ) *
              |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
                (((Finset.Ioc 0 (x_d d)).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)|) =
          2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
            ∑ d ∈ D,
              |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                  (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
                ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| +
          2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
            (D.card : ℝ) * K_tail +
          2 * ((W.totient : ℝ) / (N : ℝ)) * L *
            ∑ d ∈ D, (d : ℝ) / (d.totient : ℝ) *
              |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
                (((Finset.Ioc 0 (x_d d)).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)| := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    calc
      ((W.totient : ℝ) / (N : ℝ)) *
          |∑ d ∈ D, (μ d : ℝ) *
            ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ d ∣ (n + m i₁)),
              Real.log ((n + m i₁) / d : ℕ) *
                ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - (d : ℝ) / (d.totient : ℝ))|
          ≤ ((W.totient : ℝ) / (N : ℝ)) * _ :=
            mul_le_mul_of_nonneg_left hsum_abs hcoeff_nonneg
      _ = _ := hexpand
  -- Bound Term 1 (Bombieri-Vinogradov) < ε / 3
  have hT1 :
      2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
        ∑ d ∈ D,
          |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
              (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
            ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| < ε / 3 := by
    let Q := Nat.sqrt (N + m i₂) / (Nat.floor (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) + 1) ^ B
    let x_of : ℕ → ℕ := fun q => if W ∣ q ∧ q / W ∈ D then x_d (q / W) + m i₂ else 0
    let a_of : ℕ → ℕ := fun q => if W ∣ q ∧ q / W ∈ D then a_d (q / W) else 1
    have hx_of_le : ∀ q, x_of q ≤ N + m i₂ := by
      intro q
      dsimp [x_of]
      split_ifs
      · exact Nat.add_le_add_right (hx_d_le _) _
      · exact Nat.zero_le _
    have ha_of_cop : ∀ q, Nat.Coprime (a_of q) q := by
      intro q
      dsimp [a_of]
      split_ifs with h
      · have hq : W * (q / W) = q := Nat.mul_div_cancel' h.1
        simpa [hq] using ha_d_cop (q / W) h.2
      · exact Nat.coprime_one_left q
    have hsum_BV :
        ∑ d ∈ D,
          |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
              (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
            ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| ≤
        ∑ q ∈ Finset.Icc 1 Q,
          |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)),
              Λ k) - (x_of q : ℝ) / (q.totient : ℝ)| := by
      have hinjW : Function.Injective (fun d : ℕ => W * d) := mul_right_injective₀ hWpos.ne'
      have hsub : D.image (fun d => W * d) ⊆ Finset.Icc 1 Q := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
        have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
        rw [Finset.mem_Icc]
        exact ⟨Nat.mul_pos hWpos hd1, le_trans (Nat.mul_le_mul_left W hdU) hUQN⟩
      calc
        ∑ d ∈ D,
            |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)|
            = ∑ q ∈ D.image (fun d => W * d),
                |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter
                    (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)), Λ k) -
                  (x_of q : ℝ) / (q.totient : ℝ)| := by
              rw [Finset.sum_image (fun d₁ _ d₂ _ h => hinjW h)]
              apply Finset.sum_congr rfl
              intro d hd
              have hdiv : W * d / W = d := Nat.mul_div_right d hWpos
              have hcond : W ∣ W * d ∧ W * d / W ∈ D := ⟨dvd_mul_right W d, by rwa [hdiv]⟩
              simp only [x_of, a_of, if_pos hcond, hdiv]
        _ ≤ ∑ q ∈ Finset.Icc 1 Q,
              |(∑ k ∈ (Finset.Ioc 0 (x_of q)).filter
                  (fun k : ℕ => (k : ZMod q) = (a_of q : ZMod q)), Λ k) -
                (x_of q : ℝ) / (q.totient : ℝ)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hBV_bound := le_trans hsum_BV (hBVN x_of a_of hx_of_le ha_of_cop)
    have hlog2_pos : 0 < Real.log (((N + m i₂ : ℕ) : ℝ) + 2) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N + m i₂ + 2))
    have hL_le : L ≤ 2 * Real.log (((N + m i₂ : ℕ) : ℝ) + 2) := by
      have hsq : ((N + m i₁ : ℕ) : ℝ) + 2 ≤ (((N + m i₂ : ℕ) : ℝ) + 2) ^ 2 := by
        have h1 : ((N + m i₁ : ℕ) : ℝ) + 2 ≤ 2 * (N : ℝ) + 2 := by
          exact_mod_cast (by omega : N + m i₁ + 2 ≤ 2 * N + 2)
        have h2 : (N : ℝ) + 2 ≤ ((N + m i₂ : ℕ) : ℝ) + 2 := by
          exact_mod_cast (by omega : N + 2 ≤ N + m i₂ + 2)
        have h3 : 2 * (N : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
        have h4 : ((N : ℝ) + 2) ^ 2 ≤ (((N + m i₂ : ℕ) : ℝ) + 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h2 2
        linarith
      calc
        L ≤ Real.log ((((N + m i₂ : ℕ) : ℝ) + 2) ^ 2) :=
          Real.log_le_log (by linarith) hsq
        _ = 2 * Real.log (((N + m i₂ : ℕ) : ℝ) + 2) := by
          rw [Real.log_pow]; norm_num
    have hNratio : ((N + m i₂ : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNpos]
      exact_mod_cast (by omega : N + m i₂ ≤ 2 * N)
    have hWbase : 0 ≤ 2 * ((W.totient : ℝ) / (N : ℝ)) * L :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hNpos.le)) hLnonneg
    calc
      2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
          ∑ d ∈ D,
            |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
              ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)|
          ≤ 2 * ((W.totient : ℝ) / (N : ℝ)) * L * 1 *
              (C * ((N + m i₂ : ℕ) : ℝ) / (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2) := by
            have hsum_nonneg : 0 ≤ ∑ d ∈ D,
                |(∑ k ∈ (Finset.Ioc 0 (x_d d + m i₂)).filter
                    (fun k : ℕ => (k : ZMod (W * d)) = (a_d d : ZMod (W * d))), Λ k) -
                  ((x_d d + m i₂ : ℕ) : ℝ) / (((W * d).totient : ℕ) : ℝ)| :=
              Finset.sum_nonneg fun _ _ => abs_nonneg _
            have h1 : 2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) ≤
                2 * ((W.totient : ℝ) / (N : ℝ)) * L * 1 :=
              mul_le_mul_of_nonneg_left hWtot_le hWbase
            exact mul_le_mul h1 hBV_bound hsum_nonneg (mul_nonneg hWbase zero_le_one)
      _ = 2 * (W.totient : ℝ) * C * (((N + m i₂ : ℕ) : ℝ) / (N : ℝ)) *
            (L / (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2) := by ring
      _ ≤ 2 * (W.totient : ℝ) * C * 2 *
            (2 * Real.log (((N + m i₂ : ℕ) : ℝ) + 2) / (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2) := by
            have hlog2sq : 0 ≤ (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2 := sq_nonneg _
            have hdiv_le : L / (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2 ≤
                2 * Real.log (((N + m i₂ : ℕ) : ℝ) + 2) /
                  (Real.log (((N + m i₂ : ℕ) : ℝ) + 2)) ^ 2 :=
              div_le_div_of_nonneg_right hL_le hlog2sq
            have hWC : 0 ≤ 2 * (W.totient : ℝ) * C :=
              mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hCpos.le
            have hleft : 2 * (W.totient : ℝ) * C * (((N + m i₂ : ℕ) : ℝ) / (N : ℝ)) ≤
                2 * (W.totient : ℝ) * C * 2 :=
              mul_le_mul_of_nonneg_left hNratio hWC
            exact mul_le_mul hleft hdiv_le (div_nonneg hLnonneg hlog2sq)
              (mul_nonneg hWC (by norm_num))
      _ = 8 * (W.totient : ℝ) * C / Real.log (((N + m i₂ : ℕ) : ℝ) + 2) := by
            field_simp [hlog2_pos.ne']
            ring
      _ < ε / 3 := hlogN
  -- Bound Term 2 (small k ≤ m i₂ tail) < ε / 3
  have hT2 :
      2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
        (D.card : ℝ) * K_tail < ε / 3 := by
    have hDcard : (D.card : ℝ) ≤ (U : ℝ) := by
      have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Nat.card_Icc] at h1
      have h2 : D.card ≤ U := by omega
      exact_mod_cast h2
    have hWbase : 0 ≤ 2 * ((W.totient : ℝ) / (N : ℝ)) * L :=
      mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) hNpos.le)) hLnonneg
    calc
      2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) *
          (D.card : ℝ) * K_tail
          ≤ 2 * ((W.totient : ℝ) / (N : ℝ)) * L * 1 * (U : ℝ) * K_tail := by
            have h1 : 2 * ((W.totient : ℝ) / (N : ℝ)) * L * ((W.totient : ℝ) / (W : ℝ)) ≤
                2 * ((W.totient : ℝ) / (N : ℝ)) * L * 1 :=
              mul_le_mul_of_nonneg_left hWtot_le hWbase
            have h2 := mul_le_mul h1 hDcard (Nat.cast_nonneg _) (mul_nonneg hWbase zero_le_one)
            exact mul_le_mul_of_nonneg_right h2 hK_tail_nonneg
      _ = 2 * (W.totient : ℝ) * K_tail * ((U : ℝ) * L / (N : ℝ)) := by ring
      _ < ε / 3 := htailN
  -- Bound Term 3 (elementary AP-count remainder from H2) < ε / 3
  have hT3 :
      2 * ((W.totient : ℝ) / (N : ℝ)) * L *
        ∑ d ∈ D, (d : ℝ) / (d.totient : ℝ) *
          |((x_d d + m i₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
            (((Finset.Ioc 0 (x_d d)).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + m i₁))).card : ℝ)| < ε / 3 := by
    have hAPx := hAPN x_d hx_d_le
    linarith
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
