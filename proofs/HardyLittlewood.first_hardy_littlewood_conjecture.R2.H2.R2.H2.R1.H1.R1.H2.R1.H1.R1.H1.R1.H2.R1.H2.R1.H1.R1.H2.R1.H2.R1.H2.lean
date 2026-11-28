import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib



/-!
# The Classical Additive Large Sieve Inequality (Gallagher's Proof)

This standalone module proves:
1. **Gallagher's 1D Sobolev Lemma** (`gallagher_sobolev_lemma` and `gallagher_sobolev_lemma_deriv`):
   For any `C¹` function `f : ℝ → ℂ` and `δ > 0`,
   `‖f x‖ ^ 2 ≤ (1 / δ) * ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ ^ 2 + ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖f' t‖`.
2. **Classical Additive Large Sieve Inequality** (`large_sieve_additive`):
   For any finite set `X : Finset ℝ` of `δ`-well-spaced points mod `1` (`0 < δ ≤ 1`),
   any `N : ℕ`, and any `a : ℕ → ℂ`,
   `∑ x ∈ X, ‖∑ n ∈ Finset.range (N + 1), a n * Complex.exp (2 * Real.pi * Complex.I * x * (n : ℂ))‖ ^ 2`
   `≤ (Real.pi * (N : ℝ) + 1 / δ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2`.
3. **Farey / Rational Large Sieve Inequality** (`large_sieve_farey`):
   For `Q ≥ 1`,
   `∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),`
   `  ‖∑ n ∈ Finset.range (N + 1), a_coeff n * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) / (q : ℝ)) * (n : ℂ))‖ ^ 2`
   `≤ (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖a_coeff n‖ ^ 2`.
-/

open scoped BigOperators
open MeasureTheory Set Filter

namespace LargeSieve

/-! ### Part 1: Gallagher's 1D Sobolev Lemma -/

private lemma hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s => (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsum : HasDerivAt (fun s => (f s).re ^ 2 + (f s).im ^ 2)
      (2 * (f t).re ^ (2 - 1) * f'.re + 2 * (f t).im ^ (2 - 1) * f'.im) t :=
    (hre.pow 2).add (him.pow 2)
  have hfun : (fun s => (f s).re ^ 2 + (f s).im ^ 2) = (fun s => ‖f s‖ ^ 2) := by
    ext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hfun] at hsum
  convert hsum using 1
  ring

private lemma abs_re_mul_add_im_mul_le (z w : ℂ) :
    |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  have hnn : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  rw [← abs_of_nonneg hnn]
  rw [← sq_le_sq]
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [mul_pow, hz, hw]
  nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]

/-- **Gallagher's 1D Sobolev Lemma** (sharp form with constant `1` on the derivative term).
For any `f, f' : ℝ → ℂ` with `HasDerivAt f (f' t) t` on `[x - δ/2, x + δ/2]` and `f'` continuous
there, and any `δ > 0`:
`‖f x‖ ^ 2 ≤ (1 / δ) * ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ ^ 2 + ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖f' t‖`. -/
theorem gallagher_sobolev_lemma {f f' : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t ∈ uIcc (x - δ / 2) (x + δ / 2), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (uIcc (x - δ / 2) (x + δ / 2))) :
    ‖f x‖ ^ 2 ≤
      (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ ^ 2) +
        ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖f' t‖ := by
  have hle₁ : x - δ / 2 ≤ x := by linarith
  have hle₂ : x ≤ x + δ / 2 := by linarith
  have hle : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hsub₁ : uIcc (x - δ / 2) x ⊆ uIcc (x - δ / 2) (x + δ / 2) := by
    rw [uIcc_of_le hle₁, uIcc_of_le hle]
    exact Icc_subset_Icc_right hle₂
  have hsub₂ : uIcc x (x + δ / 2) ⊆ uIcc (x - δ / 2) (x + δ / 2) := by
    rw [uIcc_of_le hle₂, uIcc_of_le hle]
    exact Icc_subset_Icc_left hle₁
  have hcont_f : ContinuousOn f (uIcc (x - δ / 2) (x + δ / 2)) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  set g : ℝ → ℝ := fun t => ‖f t‖ ^ 2
  set g' : ℝ → ℝ := fun t => 2 * ((f t).re * (f' t).re + (f t).im * (f' t).im)
  have hg_deriv : ∀ t ∈ uIcc (x - δ / 2) (x + δ / 2), HasDerivAt g (g' t) t :=
    fun t ht => hasDerivAt_norm_sq (hf t ht)
  have hg_cont : ContinuousOn g (uIcc (x - δ / 2) (x + δ / 2)) :=
    (hcont_f.norm).pow 2
  have hg'_cont : ContinuousOn g' (uIcc (x - δ / 2) (x + δ / 2)) := by
    have h1 : ContinuousOn (fun t => (f t).re) (uIcc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_re.comp_continuousOn hcont_f
    have h2 : ContinuousOn (fun t => (f' t).re) (uIcc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_re.comp_continuousOn hf'
    have h3 : ContinuousOn (fun t => (f t).im) (uIcc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_im.comp_continuousOn hcont_f
    have h4 : ContinuousOn (fun t => (f' t).im) (uIcc (x - δ / 2) (x + δ / 2)) :=
      Complex.continuous_im.comp_continuousOn hf'
    exact continuousOn_const.mul ((h1.mul h2).add (h3.mul h4))
  have hnorm_prod_cont : ContinuousOn (fun t => ‖f t‖ * ‖f' t‖) (uIcc (x - δ / 2) (x + δ / 2)) :=
    hcont_f.norm.mul hf'.norm
  have hRHS_cont : ContinuousOn (fun t => (1 / δ) * g t + ‖f t‖ * ‖f' t‖)
      (uIcc (x - δ / 2) (x + δ / 2)) :=
    (continuousOn_const.mul hg_cont).add hnorm_prod_cont
  -- Left half: [x - δ/2, x]
  set p₁ : ℝ → ℝ := fun t => (t - (x - δ / 2)) / δ
  have hp₁_deriv : ∀ t, HasDerivAt p₁ (1 / δ) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - (x - δ / 2)) 1 t := (hasDerivAt_id t).sub_const _
    simpa [p₁] using h1.div_const δ
  have hF₁_deriv : ∀ t ∈ uIcc (x - δ / 2) x,
      HasDerivAt (fun s => p₁ s * g s) ((1 / δ) * g t + p₁ t * g' t) t := by
    intro t ht
    exact (hp₁_deriv t).mul (hg_deriv t (hsub₁ ht))
  have hF₁_int : IntervalIntegrable (fun t => (1 / δ) * g t + p₁ t * g' t) volume (x - δ / 2) x := by
    apply ContinuousOn.intervalIntegrable
    have hp₁_cont : ContinuousOn p₁ (uIcc (x - δ / 2) x) :=
      ((continuousOn_id.sub continuousOn_const).div_const δ)
    exact (continuousOn_const.mul (hg_cont.mono hsub₁)).add (hp₁_cont.mul (hg'_cont.mono hsub₁))
  have hFTC₁ : ∫ t in (x - δ / 2)..x, ((1 / δ) * g t + p₁ t * g' t) = (1 / 2) * g x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁_deriv hF₁_int]
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    simp only [p₁]
    field_simp [hδ0]
    ring
  have hleft : (1 / 2) * g x ≤ ∫ t in (x - δ / 2)..x, ((1 / δ) * g t + ‖f t‖ * ‖f' t‖) := by
    rw [← hFTC₁]
    apply intervalIntegral.integral_mono_on hle₁ hF₁_int
      ((hRHS_cont.mono hsub₁).intervalIntegrable)
    intro t ht
    have hp₁_nonneg : 0 ≤ p₁ t := div_nonneg (by linarith [ht.1]) hδ.le
    have hp₁_le : p₁ t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hδ (by norm_num : (0 : ℝ) < 2)]
      linarith [ht.2]
    have hbound : p₁ t * g' t ≤ ‖f t‖ * ‖f' t‖ := by
      calc p₁ t * g' t ≤ |p₁ t * g' t| := le_abs_self _
        _ = |p₁ t| * |g' t| := abs_mul _ _
        _ = p₁ t * (2 * |(f t).re * (f' t).re + (f t).im * (f' t).im|) := by
          rw [abs_of_nonneg hp₁_nonneg, show g' t = 2 * ((f t).re * (f' t).re + (f t).im * (f' t).im) from rfl,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (1 / 2) * (2 * (‖f t‖ * ‖f' t‖)) := by
          gcongr
          exact abs_re_mul_add_im_mul_le (f t) (f' t)
        _ = ‖f t‖ * ‖f' t‖ := by ring
    linarith
  -- Right half: [x, x + δ/2]
  set p₂ : ℝ → ℝ := fun t => (t - (x + δ / 2)) / δ
  have hp₂_deriv : ∀ t, HasDerivAt p₂ (1 / δ) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - (x + δ / 2)) 1 t := (hasDerivAt_id t).sub_const _
    simpa [p₂] using h1.div_const δ
  have hF₂_deriv : ∀ t ∈ uIcc x (x + δ / 2),
      HasDerivAt (fun s => p₂ s * g s) ((1 / δ) * g t + p₂ t * g' t) t := by
    intro t ht
    exact (hp₂_deriv t).mul (hg_deriv t (hsub₂ ht))
  have hF₂_int : IntervalIntegrable (fun t => (1 / δ) * g t + p₂ t * g' t) volume x (x + δ / 2) := by
    apply ContinuousOn.intervalIntegrable
    have hp₂_cont : ContinuousOn p₂ (uIcc x (x + δ / 2)) :=
      ((continuousOn_id.sub continuousOn_const).div_const δ)
    exact (continuousOn_const.mul (hg_cont.mono hsub₂)).add (hp₂_cont.mul (hg'_cont.mono hsub₂))
  have hFTC₂ : ∫ t in x..(x + δ / 2), ((1 / δ) * g t + p₂ t * g' t) = (1 / 2) * g x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_deriv hF₂_int]
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    simp only [p₂]
    field_simp [hδ0]
    ring
  have hright : (1 / 2) * g x ≤ ∫ t in x..(x + δ / 2), ((1 / δ) * g t + ‖f t‖ * ‖f' t‖) := by
    rw [← hFTC₂]
    apply intervalIntegral.integral_mono_on hle₂ hF₂_int
      ((hRHS_cont.mono hsub₂).intervalIntegrable)
    intro t ht
    have hp₂_nonpos : p₂ t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδ.le
    have hp₂_abs : |p₂ t| ≤ 1 / 2 := by
      rw [abs_of_nonpos hp₂_nonpos]
      show -((t - (x + δ / 2)) / δ) ≤ 1 / 2
      rw [← neg_div, div_le_div_iff₀ hδ (by norm_num : (0 : ℝ) < 2)]
      linarith [ht.1]
    have hbound : p₂ t * g' t ≤ ‖f t‖ * ‖f' t‖ := by
      calc p₂ t * g' t ≤ |p₂ t * g' t| := le_abs_self _
        _ = |p₂ t| * |g' t| := abs_mul _ _
        _ = |p₂ t| * (2 * |(f t).re * (f' t).re + (f t).im * (f' t).im|) := by
          rw [show g' t = 2 * ((f t).re * (f' t).re + (f t).im * (f' t).im) from rfl,
            abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (1 / 2) * (2 * (‖f t‖ * ‖f' t‖)) := by
          gcongr
          exact abs_re_mul_add_im_mul_le (f t) (f' t)
        _ = ‖f t‖ * ‖f' t‖ := by ring
    linarith
  -- Combine left and right halves
  have hcomb : g x ≤ ∫ t in (x - δ / 2)..(x + δ / 2), ((1 / δ) * g t + ‖f t‖ * ‖f' t‖) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hRHS_cont.mono hsub₁).intervalIntegrable)
      ((hRHS_cont.mono hsub₂).intervalIntegrable)
    linarith
  have hsplit : ∫ t in (x - δ / 2)..(x + δ / 2), ((1 / δ) * g t + ‖f t‖ * ‖f' t‖) =
      (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) +
        ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖f' t‖ := by
    have h1 : IntervalIntegrable (fun t => (1 / δ) * g t) volume (x - δ / 2) (x + δ / 2) :=
      (continuousOn_const.mul hg_cont).intervalIntegrable
    have h2 : IntervalIntegrable (fun t => ‖f t‖ * ‖f' t‖) volume (x - δ / 2) (x + δ / 2) :=
      hnorm_prod_cont.intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
  rw [← hsplit]
  exact hcomb

/-- Gallagher's 1D Sobolev Lemma stated directly in terms of `deriv f` (with factor `2`). -/
theorem gallagher_sobolev_lemma_deriv {f : ℝ → ℂ} {x δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiff ℝ 1 f) :
    ‖f x‖ ^ 2 ≤
      (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ ^ 2) +
        ∫ t in (x - δ / 2)..(x + δ / 2), 2 * ‖f t‖ * ‖deriv f t‖ := by
  have hdiff : ∀ t, HasDerivAt f (deriv f t) t :=
    fun t => (hf.differentiable (by norm_num) t).hasDerivAt
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h1 := gallagher_sobolev_lemma (x := x) hδ (fun t _ => hdiff t) hcont.continuousOn
  have h2 : ∫ t in (x - δ / 2)..(x + δ / 2), ‖f t‖ * ‖deriv f t‖ ≤
      ∫ t in (x - δ / 2)..(x + δ / 2), 2 * ‖f t‖ * ‖deriv f t‖ := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (hf.continuous.norm.mul hcont.norm).intervalIntegrable _ _
    · exact ((continuous_const.mul hf.continuous.norm).mul hcont.norm).intervalIntegrable _ _
    · intro t _
      have hnn : 0 ≤ ‖f t‖ * ‖deriv f t‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith
  linarith

/-! ### Part 2: Packing Well-Spaced Intervals Modulo 1 -/

/-- If `h : ℝ → ℝ` is continuous, nonnegative, and `1`-periodic, and `X : Finset ℝ` is
`δ`-well-spaced modulo `1` (`0 < δ ≤ 1`), then the sum of integrals of `h` over
`[x - δ/2, x + δ/2]` for `x ∈ X` is bounded by `∫_0^1 h`. -/
lemma sum_intervalIntegral_le_periodic {h : ℝ → ℝ} (hcont : Continuous h)
    (hnn : ∀ t, 0 ≤ h t) (hper : Function.Periodic h 1)
    {X : Finset ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ k : ℤ, δ ≤ |x - y - k|) :
    ∑ x ∈ X, (∫ t in (x - δ / 2)..(x + δ / 2), h t) ≤ ∫ t in (0 : ℝ)..1, h t := by
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    set a : ℝ := x₀ - δ / 2
    -- Map each x ∈ X into [a, a + 1) by subtracting ⌊x - a⌋
    set shift : ℝ → ℝ := fun x => x - (⌊x - a⌋ : ℤ)
    -- Step 1: Each interval integral equals the shifted interval integral by 1-periodicity
    have hshift_int : ∀ x ∈ X,
        ∫ t in (x - δ / 2)..(x + δ / 2), h t =
          ∫ t in (shift x - δ / 2)..(shift x + δ / 2), h t := by
      intro x _
      set k : ℤ := ⌊x - a⌋
      have hcomp := intervalIntegral.integral_comp_add_right h (k : ℝ)
        (a := shift x - δ / 2) (b := shift x + δ / 2)
      have hper_k : ∀ t, h (t + (k : ℝ)) = h t := fun t => by
        simpa [zsmul_eq_mul, mul_one] using hper.zsmul k t
      simp only [hper_k] at hcomp
      have ha_eq : shift x - δ / 2 + (k : ℝ) = x - δ / 2 := by simp only [shift, k]; ring
      have hb_eq : shift x + δ / 2 + (k : ℝ) = x + δ / 2 := by simp only [shift, k]; ring
      rw [ha_eq, hb_eq] at hcomp
      exact hcomp.symm
    -- Step 2: Every shifted interval Ioc (shift x - δ/2) (shift x + δ/2) lies in Ioc a (a + 1)
    have hfl0 : ⌊x₀ - a⌋ = 0 := by
      apply Int.floor_eq_iff.mpr
      constructor <;> simp only [a] <;> linarith
    have hshift_x₀ : shift x₀ = x₀ := by
      simp only [shift, hfl0, Int.cast_zero, sub_zero]
    have hsub : ∀ x ∈ X, Ioc (shift x - δ / 2) (shift x + δ / 2) ⊆ Ioc a (a + 1) := by
      intro x hx
      have hfl_le : (⌊x - a⌋ : ℝ) ≤ x - a := Int.floor_le (x - a)
      have hfl_lt : x - a < (⌊x - a⌋ : ℝ) + 1 := Int.lt_floor_add_one (x - a)
      have hge_a : a ≤ shift x := by simp only [shift]; linarith
      have hlt_a1 : shift x < a + 1 := by simp only [shift]; linarith
      apply Ioc_subset_Ioc
      · by_cases hxx₀ : x = x₀
        · rw [hxx₀, hshift_x₀]
        · have h1 := hsep x hx x₀ hx₀ hxx₀ ⌊x - a⌋
          have hdiff : shift x - x₀ = x - x₀ - (⌊x - a⌋ : ℝ) := by simp only [shift]; ring
          rw [← hdiff] at h1
          have hgt : -(δ / 2) ≤ shift x - x₀ := by simp only [a] at hge_a; linarith
          have hpos : δ ≤ shift x - x₀ := by
            rcases le_or_gt 0 (shift x - x₀) with h0 | h0
            · rwa [abs_of_nonneg h0] at h1
            · rw [abs_of_neg h0] at h1; linarith
          simp only [a]; linarith
      · by_cases hxx₀ : x = x₀
        · rw [hxx₀, hshift_x₀]
          simp only [a]; linarith
        · have h1 := hsep x hx x₀ hx₀ hxx₀ (⌊x - a⌋ + 1)
          have hdiff : shift x - x₀ - 1 = x - x₀ - ((⌊x - a⌋ + 1 : ℤ) : ℝ) := by
            simp only [shift, Int.cast_add, Int.cast_one]; ring
          rw [← hdiff] at h1
          have hneg : shift x - x₀ - 1 < 0 := by simp only [a] at hlt_a1; linarith
          rw [abs_of_neg hneg] at h1
          simp only [a]; linarith
    -- Step 3: Pairwise disjointness of shifted Ioc intervals
    have hdisj : (X : Set ℝ).PairwiseDisjoint
        (fun x => Ioc (shift x - δ / 2) (shift x + δ / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro t htx hty
      have hsep_xy := hsep x hx y hy hxy (⌊x - a⌋ - ⌊y - a⌋)
      have hdiff : shift x - shift y = x - y - ((⌊x - a⌋ - ⌊y - a⌋ : ℤ) : ℝ) := by
        simp only [shift, Int.cast_sub]; ring
      rw [← hdiff] at hsep_xy
      rcases le_or_gt 0 (shift x - shift y) with h0 | h0
      · rw [abs_of_nonneg h0] at hsep_xy
        linarith [htx.1, hty.2]
      · rw [abs_of_neg h0] at hsep_xy
        linarith [htx.2, hty.1]
    -- Step 4: Sum of integrals over disjoint subsets ≤ integral over Ioc a (a + 1) = ∫_0^1 h
    have hle_δ : ∀ x : ℝ, shift x - δ / 2 ≤ shift x + δ / 2 := fun _ => by linarith
    have hint_a : IntegrableOn h (Ioc a (a + 1)) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc ∑ x ∈ X, (∫ t in (x - δ / 2)..(x + δ / 2), h t)
        = ∑ x ∈ X, (∫ t in (shift x - δ / 2)..(shift x + δ / 2), h t) :=
          Finset.sum_congr rfl hshift_int
      _ = ∑ x ∈ X, (∫ t in Ioc (shift x - δ / 2) (shift x + δ / 2), h t) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [intervalIntegral.integral_of_le (hle_δ x)]
      _ = ∫ t in (⋃ x ∈ X, Ioc (shift x - δ / 2) (shift x + δ / 2)), h t := by
          rw [MeasureTheory.integral_biUnion_finset X
            (fun x _ => measurableSet_Ioc) hdisj
            (fun x hx => hint_a.mono_set (hsub x hx))]
      _ ≤ ∫ t in Ioc a (a + 1), h t := by
          apply MeasureTheory.setIntegral_mono_set hint_a
          · exact Filter.Eventually.of_forall hnn
          · exact Filter.Eventually.of_forall (Set.iUnion₂_subset hsub)
      _ = ∫ t in a..(a + 1), h t := by
          rw [intervalIntegral.integral_of_le (by linarith)]
      _ = ∫ t in (0 : ℝ)..1, h t := by
          simpa [zero_add] using hper.intervalIntegral_add_eq a 0
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    simp only [Finset.sum_empty]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun t _ => hnn t)

/-! ### Part 3: Orthogonality and Parseval for Shifted Trigonometric Polynomials -/

private lemma integral_cexp_two_pi_I_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h2.cexp
      have h4 := h3.div_const c
      rw [mul_div_cancel_right₀ _ hc] at h4
      convert h4 using 1
      congr 1
      simp only [c]
      ring
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ))) volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      have harg : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1, one_div]

/-- Parseval identity on `[0, 1]` for a shifted trigonometric polynomial
`P(t) = ∑ n ∈ range (N + 1), c n * exp (2π i t (n + θ))`. -/
lemma parseval_shifted_trig_poly (N : ℕ) (c : ℕ → ℂ) (θ : ℝ) :
    ∫ t in (0 : ℝ)..1,
        ‖∑ n ∈ Finset.range (N + 1),
          c n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)))‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1), ‖c n‖ ^ 2 := by
  set P : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.range (N + 1),
      c n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)))
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpoint : ∀ t : ℝ, ((‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
        (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ)) := by
    intro t
    have hmul : ((‖P t‖ ^ 2 : ℝ) : ℂ) = P t * starRingEnd ℂ (P t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    simp only [P, map_sum, map_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((m : ℂ) + (θ : ℂ)))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * ((m : ℂ) + (θ : ℂ)))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    rw [hconj]
    calc c n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ))) *
          (starRingEnd ℂ (c m) * Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * ((m : ℂ) + (θ : ℂ)))))
        = (c n * starRingEnd ℂ (c m)) *
            (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ))) *
              Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ) * ((m : ℂ) + (θ : ℂ))))) := by ring
      _ = (c n * starRingEnd ℂ (c m)) *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  change ∫ t in (0 : ℝ)..1, ((‖P t‖ ^ 2 : ℝ) : ℂ) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro n hn
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, integral_cexp_two_pi_I_int]
      rw [Finset.sum_eq_single n]
      · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro m _ hmn
        have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hn'; exact absurd hn hn'
    · intro m _
      apply Continuous.intervalIntegrable
      fun_prop
  · intro n _
    apply Continuous.intervalIntegrable
    fun_prop

/-! ### Part 4: Classical Additive Large Sieve Inequality -/

/-- **Classical Additive Large Sieve Inequality** (Gallagher's theorem).
For any finite set `X : Finset ℝ` of `δ`-well-spaced points modulo `1` (`0 < δ ≤ 1`),
any `N : ℕ`, and any coefficients `a : ℕ → ℂ`:
`∑ x ∈ X, ‖∑ n ∈ Finset.range (N + 1), a n * exp (2π i x n)‖ ^ 2 ≤ (π * N + 1 / δ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2`. -/
theorem large_sieve_additive {X : Finset ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ k : ℤ, δ ≤ |x - y - k|)
    (N : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ X, ‖∑ n ∈ Finset.range (N + 1),
        a n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))‖ ^ 2 ≤
      (Real.pi * (N : ℝ) + 1 / δ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
  -- Define the frequency-centered trigonometric polynomial T(t) = e(-N t / 2) S(t)
  set θ : ℝ := -((N : ℝ) / 2)
  set T : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.range (N + 1),
      a n * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)))
  set T' : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.range (N + 1),
      (a n * (2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ)))) *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)))
  -- Step 1: ‖T(x)‖ = ‖S(x)‖ for all x
  have hnorm_eq : ∀ x : ℝ,
      ‖∑ n ∈ Finset.range (N + 1),
        a n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))‖ = ‖T x‖ := by
    intro x
    have hfac : T x = Complex.exp ((2 * Real.pi * x * θ : ℝ) * Complex.I) *
        ∑ n ∈ Finset.range (N + 1),
          a n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      calc a n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * ((n : ℂ) + (θ : ℂ)))
          = a n * (Complex.exp ((2 * Real.pi * x * θ : ℝ) * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
        _ = Complex.exp ((2 * Real.pi * x * θ : ℝ) * Complex.I) *
              (a n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))) := by ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- Step 2: HasDerivAt T (T' t) t
  have hT_deriv : ∀ t : ℝ, HasDerivAt T (T' t) t := by
    intro t
    have hterm : ∀ n ∈ Finset.range (N + 1),
        HasDerivAt
          (fun s : ℝ => a n * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((n : ℂ) + (θ : ℂ))))
          ((a n * (2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ)))) *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)))) t := by
      intro n _
      set c : ℂ := 2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ))
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by simpa using h1.const_mul c
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h2.cexp
      have h4 := h3.const_mul (a n)
      have hfun : (fun s : ℝ => a n * Complex.exp (c * (s : ℂ))) =
          (fun s : ℝ => a n * Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * ((n : ℂ) + (θ : ℂ)))) := by
        ext s; simp only [c]; congr 2; ring
      rw [hfun] at h4
      have harg : c * (t : ℂ) = 2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)) := by
        simp only [c]; ring
      rw [harg] at h4
      exact h4.congr_deriv (by simp only [c]; ring)
    simpa [T, T'] using HasDerivAt.fun_sum hterm
  have hT_cont : Continuous T := by unfold T; fun_prop
  have hT'_cont : Continuous T' := by unfold T'; fun_prop
  -- Step 3: 1-periodicity of ‖T(t)‖ and ‖T'(t)‖
  have hexp_shift : ∀ (t : ℝ) (n : ℕ),
      Complex.exp (2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ) * ((n : ℂ) + (θ : ℂ))) =
        Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ))) := by
    intro t n
    have h2pi : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_nat_mul_two_pi_mul_I n
    calc Complex.exp (2 * Real.pi * Complex.I * ((t + 1 : ℝ) : ℂ) * ((n : ℂ) + (θ : ℂ)))
        = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ)) +
            (n : ℂ) * (2 * Real.pi * Complex.I) + (2 * Real.pi * θ : ℝ) * Complex.I) := by
          congr 1; push_cast; ring
      _ = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ))) *
            Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) *
            Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := by
          rw [Complex.exp_add, Complex.exp_add]
      _ = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * ((n : ℂ) + (θ : ℂ))) := by
          rw [h2pi, mul_one, mul_comm]
  have hT_per : ∀ t : ℝ, ‖T (t + 1)‖ = ‖T t‖ := by
    intro t
    have h : T (t + 1) = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) * T t := by
      simp only [T, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [hexp_shift]; ring
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hT'_per : ∀ t : ℝ, ‖T' (t + 1)‖ = ‖T' t‖ := by
    intro t
    have h : T' (t + 1) = Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) * T' t := by
      simp only [T', Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n _
      rw [hexp_shift]; ring
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- Step 4: Apply Gallagher's Sobolev lemma at each x ∈ X and pack intervals into [0, 1]
  set h : ℝ → ℝ := fun t => (1 / δ) * ‖T t‖ ^ 2 + ‖T t‖ * ‖T' t‖
  have hh_cont : Continuous h := by
    unfold h
    exact (continuous_const.mul (hT_cont.norm.pow 2)).add (hT_cont.norm.mul hT'_cont.norm)
  have hh_nn : ∀ t, 0 ≤ h t := fun t => by
    unfold h
    positivity
  have hh_per : Function.Periodic h 1 := fun t => by
    simp only [h, hT_per, hT'_per]
  have hstep1 : ∑ x ∈ X, ‖T x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, h t := by
    calc ∑ x ∈ X, ‖T x‖ ^ 2
        ≤ ∑ x ∈ X, (∫ t in (x - δ / 2)..(x + δ / 2), h t) := by
          apply Finset.sum_le_sum; intro x _
          have hgal := gallagher_sobolev_lemma (x := x) hδ0 (fun t _ => hT_deriv t) hT'_cont.continuousOn
          have hsplit : ∫ t in (x - δ / 2)..(x + δ / 2), h t =
              (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ ^ 2) +
                ∫ t in (x - δ / 2)..(x + δ / 2), ‖T t‖ * ‖T' t‖ := by
            simp only [h]
            have hi1 : IntervalIntegrable (fun t => (1 / δ) * ‖T t‖ ^ 2) volume (x - δ / 2) (x + δ / 2) :=
              (continuous_const.mul (hT_cont.norm.pow 2)).intervalIntegrable _ _
            have hi2 : IntervalIntegrable (fun t => ‖T t‖ * ‖T' t‖) volume (x - δ / 2) (x + δ / 2) :=
              (hT_cont.norm.mul hT'_cont.norm).intervalIntegrable _ _
            rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
          linarith
      _ ≤ ∫ t in (0 : ℝ)..1, h t :=
          sum_intervalIntegral_le_periodic hh_cont hh_nn hh_per hδ0 hδ1 hsep
  -- Step 5: Parseval for T and T'
  have hparseval_T : ∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 :=
    parseval_shifted_trig_poly N a θ
  have hparseval_T' : ∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2 ≤
      (Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
    rw [parseval_shifted_trig_poly N (fun n => a n * (2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ)))) θ]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro n hn
    have hn_le : (n : ℝ) ≤ (N : ℝ) := by
      have := Finset.mem_range.mp hn
      exact_mod_cast Nat.le_of_lt_succ this
    have hcoeff : ‖a n * (2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ)))‖ ^ 2 =
        (2 * Real.pi * ((n : ℝ) + θ)) ^ 2 * ‖a n‖ ^ 2 := by
      have hcast : 2 * Real.pi * Complex.I * ((n : ℂ) + (θ : ℂ)) =
          ((2 * Real.pi * ((n : ℝ) + θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    rw [hcoeff]
    have habs : |2 * Real.pi * ((n : ℝ) + θ)| ≤ Real.pi * (N : ℝ) := by
      rw [abs_le]
      have hpi : 0 < Real.pi := Real.pi_pos
      constructor <;> simp only [θ] <;> nlinarith
    have hsq : (2 * Real.pi * ((n : ℝ) + θ)) ^ 2 ≤ (Real.pi * (N : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.pi * (N : ℝ) := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N)
      rw [← sq_abs (2 * Real.pi * ((n : ℝ) + θ)), ← sq_abs (Real.pi * (N : ℝ)),
        abs_of_nonneg hnn]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  -- Step 6: Bound ∫_0^1 ‖T(t)‖ * ‖T'(t)‖ dt ≤ π * N * ∑ ‖a_n‖^2 via elementary AM-GM
  have hcross : ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ ≤
      Real.pi * (N : ℝ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
    by_cases hN : N = 0
    · subst hN
      have hT'_zero : ∀ t, T' t = 0 := fun t => by
        simp [T', θ]
      simp [hT'_zero]
    · have hN_pos : (0 : ℝ) < Real.pi * (N : ℝ) :=
        mul_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
      have hpt : ∀ t : ℝ, ‖T t‖ * ‖T' t‖ ≤
          (Real.pi * (N : ℝ) / 2) * ‖T t‖ ^ 2 + (1 / (2 * (Real.pi * (N : ℝ)))) * ‖T' t‖ ^ 2 := by
        intro t
        have hsq : 0 ≤ (Real.pi * (N : ℝ) * ‖T t‖ - ‖T' t‖) ^ 2 := sq_nonneg _
        have h2 : 0 < 2 * (Real.pi * (N : ℝ)) := by linarith
        have hdiv : 0 ≤ (Real.pi * (N : ℝ) * ‖T t‖ - ‖T' t‖) ^ 2 / (2 * (Real.pi * (N : ℝ))) :=
          div_nonneg hsq h2.le
        have hne : Real.pi * (N : ℝ) ≠ 0 := ne_of_gt hN_pos
        have hid : (Real.pi * (N : ℝ) / 2) * ‖T t‖ ^ 2 + (1 / (2 * (Real.pi * (N : ℝ)))) * ‖T' t‖ ^ 2 -
            ‖T t‖ * ‖T' t‖ = (Real.pi * (N : ℝ) * ‖T t‖ - ‖T' t‖) ^ 2 / (2 * (Real.pi * (N : ℝ))) := by
          field_simp [hne]; ring
        linarith
      calc ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖
          ≤ ∫ t in (0 : ℝ)..1,
              ((Real.pi * (N : ℝ) / 2) * ‖T t‖ ^ 2 + (1 / (2 * (Real.pi * (N : ℝ)))) * ‖T' t‖ ^ 2) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
              ((hT_cont.norm.mul hT'_cont.norm).intervalIntegrable _ _)
              (((continuous_const.mul (hT_cont.norm.pow 2)).add
                (continuous_const.mul (hT'_cont.norm.pow 2))).intervalIntegrable _ _)
            exact fun t _ => hpt t
        _ = (Real.pi * (N : ℝ) / 2) * (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) +
              (1 / (2 * (Real.pi * (N : ℝ)))) * (∫ t in (0 : ℝ)..1, ‖T' t‖ ^ 2) := by
            have hi1 : IntervalIntegrable (fun t => (Real.pi * (N : ℝ) / 2) * ‖T t‖ ^ 2) volume 0 1 :=
              (continuous_const.mul (hT_cont.norm.pow 2)).intervalIntegrable _ _
            have hi2 : IntervalIntegrable (fun t => (1 / (2 * (Real.pi * (N : ℝ)))) * ‖T' t‖ ^ 2) volume 0 1 :=
              (continuous_const.mul (hT'_cont.norm.pow 2)).intervalIntegrable _ _
            rw [intervalIntegral.integral_add hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ (Real.pi * (N : ℝ) / 2) * (∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2) +
              (1 / (2 * (Real.pi * (N : ℝ)))) * ((Real.pi * (N : ℝ)) ^ 2 * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2) := by
            rw [hparseval_T]
            gcongr
        _ = Real.pi * (N : ℝ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
            have hne : Real.pi * (N : ℝ) ≠ 0 := ne_of_gt hN_pos
            field_simp [hne]; ring
  -- Step 7: Combine everything
  have hsplit_h : ∫ t in (0 : ℝ)..1, h t =
      (1 / δ) * (∫ t in (0 : ℝ)..1, ‖T t‖ ^ 2) + ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ := by
    simp only [h]
    have hi1 : IntervalIntegrable (fun t => (1 / δ) * ‖T t‖ ^ 2) volume 0 1 :=
      (continuous_const.mul (hT_cont.norm.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => ‖T t‖ * ‖T' t‖) volume 0 1 :=
      (hT_cont.norm.mul hT'_cont.norm).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  calc ∑ x ∈ X, ‖∑ n ∈ Finset.range (N + 1),
          a n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))‖ ^ 2
      = ∑ x ∈ X, ‖T x‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro x _; rw [hnorm_eq]
    _ ≤ ∫ t in (0 : ℝ)..1, h t := hstep1
    _ = (1 / δ) * (∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2) +
          ∫ t in (0 : ℝ)..1, ‖T t‖ * ‖T' t‖ := by rw [hsplit_h, hparseval_T]
    _ ≤ (1 / δ) * (∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2) +
          Real.pi * (N : ℝ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by linarith
    _ = (Real.pi * (N : ℝ) + 1 / δ) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by ring

/-! ### Part 5: Farey / Rational Large Sieve Inequality -/

/-- **Farey / Rational Large Sieve Inequality**.
For `Q ≥ 1`, the reduced fractions `a / q` (`1 ≤ q ≤ Q`, `0 ≤ a < q`, `Nat.Coprime a q`) are
`(1 / Q ^ 2)`-well-spaced modulo `1`, yielding:
`∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (Nat.Coprime · q), ‖S(a/q)‖^2 ≤ (π * N + Q^2) * ∑ ‖a_n‖^2`. -/
theorem large_sieve_farey {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a_coeff : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∑ n ∈ Finset.range (N + 1),
          a_coeff n * Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ)) : ℂ) * (n : ℂ))‖ ^ 2 ≤
      (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖a_coeff n‖ ^ 2 := by
  classical
  set F : Finset (Σ _q : ℕ, ℕ) :=
    (Finset.Icc 1 Q).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))
  set φ : (Σ _q : ℕ, ℕ) → ℝ := fun p => (p.2 : ℝ) / (p.1 : ℝ)
  -- Injectivity of φ on F
  have hinj : Set.InjOn φ F := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [F, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range] at hp₁ hp₂
    obtain ⟨⟨hq₁_ge, _⟩, _, hcop₁⟩ := hp₁
    obtain ⟨⟨hq₂_ge, _⟩, _, hcop₂⟩ := hp₂
    have hq₁_pos : (0 : ℝ) < (p₁.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq₂_pos : (0 : ℝ) < (p₂.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcross_real : (p₁.2 : ℝ) * (p₂.1 : ℝ) = (p₂.2 : ℝ) * (p₁.1 : ℝ) := by
      simp only [φ] at heq
      rwa [div_eq_div_iff (ne_of_gt hq₁_pos) (ne_of_gt hq₂_pos)] at heq
    have hcross : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast hcross_real
    have hdvd₁ : p₁.1 ∣ p₂.1 := hcop₁.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
    have hdvd₂ : p₂.1 ∣ p₁.1 := hcop₂.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
    have hq_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm hdvd₁ hdvd₂
    have ha_eq : p₁.2 = p₂.2 := by
      rw [hq_eq] at hcross
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p₂.1) hcross
    cases p₁; cases p₂; simp only at hq_eq ha_eq; subst hq_eq; subst ha_eq; rfl
  -- (1 / Q^2)-well-spacing of X = F.image φ modulo 1
  set δ : ℝ := 1 / (Q : ℝ) ^ 2
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    simp only [δ]
    rw [div_le_one (by positivity)]
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    nlinarith
  have hsep : ∀ x ∈ F.image φ, ∀ y ∈ F.image φ, x ≠ y → ∀ k : ℤ, δ ≤ |x - y - k| := by
    intro x hx y hy hxy k
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hy
    simp only [F, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
    obtain ⟨⟨hq₁_ge, hq₁_le⟩, ha₁_lt, _⟩ := hp₁
    obtain ⟨⟨hq₂_ge, hq₂_le⟩, ha₂_lt, _⟩ := hp₂
    have hq₁_pos : (0 : ℝ) < (p₁.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq₂_pos : (0 : ℝ) < (p₂.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    set m : ℤ := (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) - k * ((p₁.1 : ℤ) * (p₂.1 : ℤ))
    have hfrac : φ p₁ - φ p₂ - (k : ℝ) = (m : ℝ) / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
      simp only [φ, m]
      push_cast
      field_simp [ne_of_gt hq₁_pos, ne_of_gt hq₂_pos]
    have hm_ne : m ≠ 0 := by
      intro hm0
      have hzero : φ p₁ - φ p₂ - (k : ℝ) = 0 := by rw [hfrac, hm0]; simp
      have hk_eq : (k : ℝ) = φ p₁ - φ p₂ := by linarith
      have h1_nn : 0 ≤ φ p₁ := div_nonneg (Nat.cast_nonneg _) hq₁_pos.le
      have h1_lt : φ p₁ < 1 := (div_lt_one hq₁_pos).mpr (by exact_mod_cast ha₁_lt)
      have h2_nn : 0 ≤ φ p₂ := div_nonneg (Nat.cast_nonneg _) hq₂_pos.le
      have h2_lt : φ p₂ < 1 := (div_lt_one hq₂_pos).mpr (by exact_mod_cast ha₂_lt)
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : (k : ℝ) < 1 := by linarith
      have hk_zero : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
        have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
        omega
      subst hk_zero
      simp only [Int.cast_zero] at hk_eq
      exact hxy (by linarith)
    have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
      exact_mod_cast this
    have hdenom_le : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (p₁.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁_le
      have h2 : (p₂.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂_le
      nlinarith
    rw [hfrac, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    calc δ = 1 / (Q : ℝ) ^ 2 := rfl
      _ ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hdenom_le
      _ ≤ |(m : ℝ)| / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
          div_le_div_of_nonneg_right hm_abs (mul_pos hq₁_pos hq₂_pos).le
  -- Apply large_sieve_additive to X = F.image φ
  have hls := large_sieve_additive hδ0 hδ1 hsep N a_coeff
  have hsum_eq :
      ∑ x ∈ F.image φ, ‖∑ n ∈ Finset.range (N + 1),
          a_coeff n * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ))‖ ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∑ n ∈ Finset.range (N + 1),
            a_coeff n * Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ)) : ℂ) * (n : ℂ))‖ ^ 2 := by
    rw [Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq => hinj hp₁ hp₂ heq)]
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro a _
    simp [φ]
  rw [hsum_eq] at hls
  have hinv : 1 / δ = (Q : ℝ) ^ 2 := by
    simp only [δ, one_div_one_div]
  rwa [hinv] at hls

end LargeSieve


/-!
# The Classical Multiplicative Large Sieve Inequality & Bilinear Character Sum Bound

Building on `LargeSieve.large_sieve_farey`, this section proves:
1. **Gauss-sum identity** (`MultLargeSieve.gaussSum_mul_conj_eq`) and **Gauss-sum norm**
   (`MultLargeSieve.norm_gaussSum_sq`): for any primitive Dirichlet character `χ mod q` (`q ≥ 1`),
   `gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (χ n) = ∑_{(a,q)=1} χ a * exp (2π i a n / q)`
   and `‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q`.
2. **Orthogonality over `χ mod q`** (`MultLargeSieve.sum_primitiveChars_le_sum_coprime`):
   `(q / φ(q)) * ∑_{χ primitive mod q} ‖S(χ)‖^2 ≤ ∑_{(b,q)=1} ‖S(b/q)‖^2`.
3. **Multiplicative Large Sieve Inequality** (`MultLargeSieve.mult_large_sieve`):
   `∑_{1 ≤ q ≤ Q} (q / φ(q)) * ∑_{χ primitive mod q} ‖∑_{n ≤ N} a_n χ(n)‖^2 ≤ (π N + Q^2) ∑_{n ≤ N} ‖a_n‖^2`.
4. **Bilinear Character Sum Large Sieve** (`MultLargeSieve.bilinear_large_sieve`):
   Cauchy–Schwarz + `mult_large_sieve` for bilinear sums `S(α, χ) * S(β, χ)`.
-/

namespace MultLargeSieve

/-- The finite set of primitive Dirichlet characters modulo `q`. -/
noncomputable def primitiveChars (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

/-! ### Part 1: Gauss Sums for Primitive Dirichlet Characters -/

private lemma factorsThrough_inv_iff {q d : ℕ} (χ : DirichletCharacter ℂ q) :
    χ⁻¹.FactorsThrough d ↔ χ.FactorsThrough d := by
  have hdir : ∀ ψ : DirichletCharacter ℂ q, ψ.FactorsThrough d → ψ⁻¹.FactorsThrough d := by
    intro ψ hψ
    refine ⟨hψ.dvd, hψ.χ₀⁻¹, ?_⟩
    rw [map_inv, ← hψ.eq_changeLevel]
  exact ⟨fun h => by simpa using hdir χ⁻¹ h, hdir χ⟩

lemma isPrimitive_inv_iff {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ⁻¹.IsPrimitive ↔ χ.IsPrimitive := by
  have hset : χ⁻¹.conductorSet = χ.conductorSet :=
    Set.ext fun d => factorsThrough_inv_iff χ
  simp only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor, hset]

/-- **Gauss-sum identity for primitive Dirichlet characters**.
For any primitive `χ : DirichletCharacter ℂ q` (`q ≥ 1`) and `n : ℕ`:
`τ(χ) * conj(χ n) = ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), χ a * exp (2π i a n / q)`. -/
theorem gaussSum_mul_conj_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (n : ℕ) :
    gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (χ n) =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        χ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
  have hshift := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ (n : ZMod q)
  have hconj : starRingEnd ℂ (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) := by
    simpa [Complex.star_def] using MulChar.star_apply' χ (n : ZMod q)
  rw [hconj, mul_comm, ← hshift, gaussSum]
  have hbij :
      ∑ x : ZMod q, χ x * (ZMod.stdAddChar.mulShift (n : ZMod q)) x =
        ∑ a ∈ Finset.range q, χ (a : ZMod q) * (ZMod.stdAddChar.mulShift (n : ZMod q)) (a : ZMod q) := by
    symm
    refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : (a₁ : ZMod q).val = a₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₁)
      have h2 : (a₂ : ZMod q).val = a₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp ha₂)
      rw [← h1, ← h2, heq]
    · intro x _
      exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
    · intro a _; rfl
  rw [hbij]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hcop : Nat.Coprime a q
  · rw [if_pos hcop]
    congr 1
    rw [AddChar.mulShift_apply]
    have hcast : (n : ZMod q) * (a : ZMod q) = (((a * n : ℕ) : ℤ) : ZMod q) := by
      push_cast; ring
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  · rw [if_neg hcop]
    have hnu : ¬ IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).not.mpr hcop
    rw [MulChar.map_nonunit χ hnu, zero_mul]

/-- **Norm squared of the Gauss sum of a primitive Dirichlet character**.
For `q ≥ 1` and `χ : DirichletCharacter ℂ q` primitive, `‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = q`. -/
theorem norm_gaussSum_sq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  have hχ_inv : χ⁻¹.IsPrimitive := (isPrimitive_inv_iff χ).mpr hχ
  set τ : ℂ := gaussSum χ ZMod.stdAddChar
  set τ' : ℂ := gaussSum χ⁻¹ ZMod.stdAddChar
  have hneg1 : χ (-1 : ZMod q) = χ⁻¹ (-1 : ZMod q) := by
    have h1 : χ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
      rw [← map_mul]; simp
    have h2 : χ (-1 : ZMod q) * χ⁻¹ (-1 : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_one.neg]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  -- Step 1: Double Fourier transform of χ at -1 gives χ⁻¹(-1) * τ * τ' = q
  have hdft1 : ZMod.dft (χ : ZMod q → ℂ) = fun k => (χ⁻¹ (-1 : ZMod q) * τ) * χ⁻¹ k := by
    ext k
    rw [hχ.fourierTransform_eq_inv_mul_gaussSum, ← neg_one_mul k, map_mul]
    ring
  have hprod : χ⁻¹ (-1 : ZMod q) * τ * τ' = (q : ℂ) := by
    have h1 : ZMod.dft (ZMod.dft (χ : ZMod q → ℂ)) (-1 : ZMod q) = (q : ℂ) := by
      rw [ZMod.dft_dft]
      simp
    rw [hdft1, ZMod.dft_const_mul] at h1
    dsimp only at h1
    rw [hχ_inv.fourierTransform_eq_inv_mul_gaussSum] at h1
    simp only [inv_inv, neg_neg, map_one, one_mul] at h1
    simpa [mul_assoc] using h1
  -- Step 2: star τ = χ⁻¹(-1) * τ'
  have hstar : star τ = χ⁻¹ (-1 : ZMod q) * τ' := by
    calc star τ = gaussSum χ⁻¹ (ZMod.stdAddChar (N := q))⁻¹ := star_gaussSum_eq χ ZMod.stdAddChar
      _ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-1 : ZMod q)) := by rw [AddChar.inv_mulShift]
      _ = (χ⁻¹)⁻¹ (-1 : ZMod q) * τ' :=
            gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ_inv (-1 : ZMod q)
      _ = χ⁻¹ (-1 : ZMod q) * τ' := by rw [inv_inv, hneg1]
  -- Step 3: ‖τ‖^2 = τ * star τ = q
  apply Complex.ofReal_injective
  have hnorm_sq : ((‖τ‖ ^ 2 : ℝ) : ℂ) = τ * star τ := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
  rw [hnorm_sq, hstar]
  calc τ * (χ⁻¹ (-1 : ZMod q) * τ') = χ⁻¹ (-1 : ZMod q) * τ * τ' := by ring
    _ = (q : ℂ) := hprod
    _ = ((q : ℝ) : ℂ) := by simp

/-! ### Part 2: Character Orthogonality Bound (Modulus `q`) -/

/-- **Orthogonality over `χ mod q`**:
Relates the primitive character sum `∑_{χ primitive mod q} ‖S(χ)‖^2` to the reduced-fraction
additive exponential sum `∑_{(b,q)=1} ‖S(b/q)‖^2`. -/
theorem sum_primitiveChars_le_sum_coprime {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (a : ℕ → ℂ) :
    ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), a n * χ n‖ ^ 2 ≤
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ‖∑ n ∈ Finset.range (N + 1),
          a n * Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) / (q : ℝ)) * (n : ℂ))‖ ^ 2 := by
  classical
  have : NeZero q := ⟨by omega⟩
  set S_add : ℕ → ℂ := fun b =>
    ∑ n ∈ Finset.range (N + 1),
      a n * Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) / (q : ℝ)) * (n : ℂ))
  set B : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b q)
  -- Step 1: For every primitive χ, q * ‖S(χ⁻¹)‖^2 = ‖∑_{b ∈ B} χ(b) * S_add(b)‖^2
  have hchar_eq : ∀ χ ∈ primitiveChars q,
      (q : ℝ) * ‖∑ n ∈ Finset.range (N + 1), a n * χ⁻¹ n‖ ^ 2 =
        ‖∑ b ∈ B, χ b * S_add b‖ ^ 2 := by
    intro χ hχ_mem
    have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
    have hsum_id :
        gaussSum χ ZMod.stdAddChar * (∑ n ∈ Finset.range (N + 1), a n * χ⁻¹ n) =
          ∑ b ∈ B, χ b * S_add b := by
      rw [Finset.mul_sum]
      calc ∑ n ∈ Finset.range (N + 1), gaussSum χ ZMod.stdAddChar * (a n * χ⁻¹ n)
          = ∑ n ∈ Finset.range (N + 1),
              a n * (gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (χ n)) := by
            apply Finset.sum_congr rfl; intro n _
            have hconj : starRingEnd ℂ (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) := by
              simpa [Complex.star_def] using MulChar.star_apply' χ (n : ZMod q)
            rw [hconj]; ring
        _ = ∑ n ∈ Finset.range (N + 1),
              a n * ∑ b ∈ B,
                χ b * Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) * (n : ℝ) / (q : ℝ))) := by
            apply Finset.sum_congr rfl; intro n _
            rw [gaussSum_mul_conj_eq hχ n]
        _ = ∑ n ∈ Finset.range (N + 1), ∑ b ∈ B,
              χ b * (a n * Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) / (q : ℝ)) * (n : ℂ))) := by
            apply Finset.sum_congr rfl; intro n _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            have hexp :
                Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) * (n : ℝ) / (q : ℝ))) =
                  Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) / (q : ℝ)) * (n : ℂ)) := by
              congr 1; push_cast; ring
            rw [hexp]; ring
        _ = ∑ b ∈ B, ∑ n ∈ Finset.range (N + 1),
              χ b * (a n * Complex.exp (2 * Real.pi * Complex.I * ((b : ℝ) / (q : ℝ)) * (n : ℂ))) :=
            Finset.sum_comm
        _ = ∑ b ∈ B, χ b * S_add b := by
            apply Finset.sum_congr rfl; intro b _
            rw [← Finset.mul_sum]
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) hsum_id
    simp only [norm_mul, mul_pow, norm_gaussSum_sq hχ] at hnorm
    exact hnorm
  -- Step 2: Reindex χ ↦ χ⁻¹ on primitiveChars q
  have hinv_sum :
      ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), a n * χ n‖ ^ 2 =
        ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), a n * χ⁻¹ n‖ ^ 2 := by
    refine Finset.sum_bij (fun χ _ => χ⁻¹) ?_ ?_ ?_ ?_
    · intro χ hχ
      simp only [primitiveChars, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      exact (isPrimitive_inv_iff χ).mpr hχ
    · intro χ₁ _ χ₂ _ heq
      exact inv_injective heq
    · intro χ hχ
      refine ⟨χ⁻¹, ?_, inv_inv χ⟩
      simp only [primitiveChars, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      exact (isPrimitive_inv_iff χ).mpr hχ
    · intro χ _; simp
  -- Step 3: Parseval / Orthogonality over ALL Dirichlet characters mod q
  have hortho :
      ∑ χ : DirichletCharacter ℂ q, ‖∑ b ∈ B, χ b * S_add b‖ ^ 2 =
        (q.totient : ℝ) * ∑ b ∈ B, ‖S_add b‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
    have hexpand : ∀ χ : DirichletCharacter ℂ q,
        ((‖∑ b ∈ B, χ b * S_add b‖ ^ 2 : ℝ) : ℂ) =
          ∑ b ∈ B, ∑ c ∈ B, (S_add b * starRingEnd ℂ (S_add c)) * (χ (c : ZMod q)⁻¹ * χ (b : ZMod q)) := by
      intro χ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [map_sum, map_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c hc
      have hc_cop : Nat.Coprime c q := (Finset.mem_filter.mp hc).2
      have hc_unit : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).mpr hc_cop
      have hconj_c : starRingEnd ℂ (χ (c : ZMod q)) = χ (c : ZMod q)⁻¹ := by
        have hstar_c : starRingEnd ℂ (χ (c : ZMod q)) = χ⁻¹ (c : ZMod q) := by
          simpa [Complex.star_def] using MulChar.star_apply' χ (c : ZMod q)
        rw [hstar_c]
        have h1 : χ (c : ZMod q)⁻¹ * χ (c : ZMod q) = 1 := by
          rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit hc_unit (c : ZMod q)).mpr rfl, map_one]
        have h2 : χ⁻¹ (c : ZMod q) * χ (c : ZMod q) = 1 := by
          rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hc_unit]
        exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)
      rw [hconj_c]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    calc ∑ b ∈ B, ∑ χ : DirichletCharacter ℂ q, ∑ c ∈ B,
            (S_add b * starRingEnd ℂ (S_add c)) * (χ (c : ZMod q)⁻¹ * χ (b : ZMod q))
        = ∑ b ∈ B, ∑ c ∈ B,
            (S_add b * starRingEnd ℂ (S_add c)) *
              (∑ χ : DirichletCharacter ℂ q, χ (c : ZMod q)⁻¹ * χ (b : ZMod q)) := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]
      _ = ∑ b ∈ B, ∑ c ∈ B,
            (S_add b * starRingEnd ℂ (S_add c)) *
              (if (c : ZMod q) = (b : ZMod q) then (q.totient : ℂ) else 0) := by
          apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c hc
          have hc_unit : IsUnit (c : ZMod q) :=
            (ZMod.isUnit_iff_coprime c q).mpr (Finset.mem_filter.mp hc).2
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc_unit (b : ZMod q)]
      _ = ∑ b ∈ B, (S_add b * starRingEnd ℂ (S_add b)) * (q.totient : ℂ) := by
          apply Finset.sum_congr rfl; intro b hb
          rw [Finset.sum_eq_single b]
          · simp
          · intro c hc hcb
            have hne : (c : ZMod q) ≠ (b : ZMod q) := by
              intro heq
              have hc_lt : c < q := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
              have hb_lt : b < q := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
              have : c = b := by
                rw [← ZMod.val_natCast_of_lt hc_lt, ← ZMod.val_natCast_of_lt hb_lt, heq]
              exact hcb this
            simp [hne]
          · intro hb'; exact absurd hb hb'
      _ = (q.totient : ℂ) * ∑ b ∈ B, ((‖S_add b‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          ring
  -- Step 4: Combine and divide by φ(q) > 0
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hmain :
      (q : ℝ) * ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), a n * χ n‖ ^ 2 ≤
        (q.totient : ℝ) * ∑ b ∈ B, ‖S_add b‖ ^ 2 := by
    rw [hinv_sum, Finset.mul_sum]
    calc ∑ χ ∈ primitiveChars q, (q : ℝ) * ‖∑ n ∈ Finset.range (N + 1), a n * χ⁻¹ n‖ ^ 2
        = ∑ χ ∈ primitiveChars q, ‖∑ b ∈ B, χ b * S_add b‖ ^ 2 :=
          Finset.sum_congr rfl hchar_eq
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖∑ b ∈ B, χ b * S_add b‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = (q.totient : ℝ) * ∑ b ∈ B, ‖S_add b‖ ^ 2 := hortho
  rw [div_mul_eq_mul_div, div_le_iff₀ htot_pos]
  linarith

/-! ### Part 3: Classical Multiplicative Large Sieve Inequality -/

/-- **Classical Multiplicative Large Sieve Inequality**.
For `Q ≥ 1`, `N : ℕ`, and `a : ℕ → ℂ`:
`∑ q ∈ Icc 1 Q, (q / φ(q)) * ∑ χ ∈ primitiveChars q, ‖∑ n ≤ N, a n * χ n‖^2 ≤ (π N + Q^2) ∑ n ≤ N, ‖a n‖^2`. -/
theorem mult_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), a n * χ n‖ ^ 2 ≤
      (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 := by
  calc ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), a n * χ n‖ ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
          ‖∑ n ∈ Finset.range (N + 1),
            a n * Complex.exp (2 * Real.pi * Complex.I * (((b : ℝ) / (q : ℝ)) : ℂ) * (n : ℂ))‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro q hq
        exact sum_primitiveChars_le_sum_coprime (Finset.mem_Icc.mp hq).1 N a
    _ ≤ (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖a n‖ ^ 2 :=
        LargeSieve.large_sieve_farey hQ N a

/-! ### Part 4: Bilinear Character Sum Large Sieve -/

/-- **Bilinear Character Sum Large Sieve Inequality** (the heart of Vaughan's proof of
Bombieri–Vinogradov).
For `Q ≥ 1`, `M, N : ℕ`, and `α, β : ℕ → ℂ`:
`∑ q ∈ Icc 1 Q, (q / φ(q)) * ∑ χ ∈ primitiveChars q, ‖S(α, χ) * S(β, χ)‖`
`≤ √((π M + Q^2) ∑ ‖α_m‖^2) * √((π N + Q^2) ∑ ‖β_n‖^2)`. -/
theorem bilinear_large_sieve {Q : ℕ} (hQ : 1 ≤ Q) (M N : ℕ) (α β : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ primitiveChars q,
          ‖(∑ m ∈ Finset.range (M + 1), α m * χ m) *
            (∑ n ∈ Finset.range (N + 1), β n * χ n)‖ ≤
      Real.sqrt ((Real.pi * (M : ℝ) + (Q : ℝ) ^ 2) * (∑ m ∈ Finset.range (M + 1), ‖α m‖ ^ 2)) *
        Real.sqrt ((Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ Finset.range (N + 1), ‖β n‖ ^ 2)) := by
  classical
  set S : Finset (Σ q : ℕ, DirichletCharacter ℂ q) :=
    (Finset.Icc 1 Q).sigma (fun q => primitiveChars q)
  set w : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ)
  set f : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p => Real.sqrt (w p.1) * ‖∑ m ∈ Finset.range (M + 1), α m * p.2 m‖
  set g : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ :=
    fun p => Real.sqrt (w p.1) * ‖∑ n ∈ Finset.range (N + 1), β n * p.2 n‖
  have hw_nn : ∀ q : ℕ, 0 ≤ w q := fun q =>
    div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg q.totient)
  -- Rewrite LHS as ∑ p ∈ S, f p * g p
  have hlhs :
      ∑ q ∈ Finset.Icc 1 Q, w q *
          ∑ χ ∈ primitiveChars q,
            ‖(∑ m ∈ Finset.range (M + 1), α m * χ m) *
              (∑ n ∈ Finset.range (N + 1), β n * χ n)‖ =
        ∑ p ∈ S, f p * g p := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro χ _
    simp only [f, g, norm_mul]
    calc w q * (‖∑ m ∈ Finset.range (M + 1), α m * χ m‖ * ‖∑ n ∈ Finset.range (N + 1), β n * χ n‖)
        = (Real.sqrt (w q) * Real.sqrt (w q)) *
            (‖∑ m ∈ Finset.range (M + 1), α m * χ m‖ * ‖∑ n ∈ Finset.range (N + 1), β n * χ n‖) := by
          rw [Real.mul_self_sqrt (hw_nn q)]
      _ = Real.sqrt (w q) * ‖∑ m ∈ Finset.range (M + 1), α m * χ m‖ *
            (Real.sqrt (w q) * ‖∑ n ∈ Finset.range (N + 1), β n * χ n‖) := by ring
  -- Rewrite ∑ f^2 and ∑ g^2 as double sums
  have hf_sq :
      ∑ p ∈ S, f p ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, w q *
          ∑ χ ∈ primitiveChars q, ‖∑ m ∈ Finset.range (M + 1), α m * χ m‖ ^ 2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro χ _
    simp only [f, mul_pow, Real.sq_sqrt (hw_nn q)]
  have hg_sq :
      ∑ p ∈ S, g p ^ 2 =
        ∑ q ∈ Finset.Icc 1 Q, w q *
          ∑ χ ∈ primitiveChars q, ‖∑ n ∈ Finset.range (N + 1), β n * χ n‖ ^ 2 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro χ _
    simp only [g, mul_pow, Real.sq_sqrt (hw_nn q)]
  -- Apply Cauchy–Schwarz and mult_large_sieve
  have hcs : (∑ p ∈ S, f p * g p) ^ 2 ≤ (∑ p ∈ S, f p ^ 2) * (∑ p ∈ S, g p ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S f g
  have hf_le :
      ∑ p ∈ S, f p ^ 2 ≤
        (Real.pi * (M : ℝ) + (Q : ℝ) ^ 2) * (∑ m ∈ Finset.range (M + 1), ‖α m‖ ^ 2) := by
    rw [hf_sq]; exact mult_large_sieve hQ M α
  have hg_le :
      ∑ p ∈ S, g p ^ 2 ≤
        (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ Finset.range (N + 1), ‖β n‖ ^ 2) := by
    rw [hg_sq]; exact mult_large_sieve hQ N β
  have hf_nn : 0 ≤ ∑ p ∈ S, f p ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hg_nn : 0 ≤ ∑ p ∈ S, g p ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hlhs]
  calc ∑ p ∈ S, f p * g p
      ≤ Real.sqrt ((∑ p ∈ S, f p ^ 2) * (∑ p ∈ S, g p ^ 2)) :=
        Real.le_sqrt_of_sq_le hcs
    _ = Real.sqrt (∑ p ∈ S, f p ^ 2) * Real.sqrt (∑ p ∈ S, g p ^ 2) :=
        Real.sqrt_mul hf_nn _
    _ ≤ Real.sqrt ((Real.pi * (M : ℝ) + (Q : ℝ) ^ 2) * (∑ m ∈ Finset.range (M + 1), ‖α m‖ ^ 2)) *
          Real.sqrt ((Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * (∑ n ∈ Finset.range (N + 1), ‖β n‖ ^ 2)) :=
        mul_le_mul (Real.sqrt_le_sqrt hf_le) (Real.sqrt_le_sqrt hg_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end MultLargeSieve

namespace Vaughan

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Möbius function truncated to `n ≤ U`, valued in `ℝ`. -/
def muLe (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

/-- Möbius function truncated to `U < n`, valued in `ℝ`. -/
def muGt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if U < n then (μ n : ℝ) else 0, by simp⟩

/-- von Mangoldt function truncated to `n ≤ V`. -/
noncomputable def vonMangoldtLe (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ V then Λ n else 0, by simp⟩

/-- von Mangoldt function truncated to `V < n`. -/
noncomputable def vonMangoldtGt (V : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if V < n then Λ n else 0, by simp⟩

@[simp]
theorem muLe_apply (U n : ℕ) : muLe U n = if n ≤ U then (μ n : ℝ) else 0 := rfl

@[simp]
theorem muGt_apply (U n : ℕ) : muGt U n = if U < n then (μ n : ℝ) else 0 := rfl

@[simp]
theorem vonMangoldtLe_apply (V n : ℕ) : vonMangoldtLe V n = if n ≤ V then Λ n else 0 := rfl

@[simp]
theorem vonMangoldtGt_apply (V n : ℕ) : vonMangoldtGt V n = if V < n then Λ n else 0 := rfl

theorem muLe_add_muGt (U : ℕ) : muLe U + muGt U = (μ : ArithmeticFunction ℝ) := by
  ext n
  simp only [ArithmeticFunction.add_apply, muLe_apply, muGt_apply, intCoe_apply]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

theorem muGt_eq_moebius_sub_muLe (U : ℕ) :
    muGt U = (μ : ArithmeticFunction ℝ) - muLe U := by
  rw [← muLe_add_muGt U]
  ring

theorem vonMangoldtLe_add_vonMangoldtGt (V : ℕ) :
    vonMangoldtLe V + vonMangoldtGt V = Λ := by
  ext n
  simp only [ArithmeticFunction.add_apply, vonMangoldtLe_apply, vonMangoldtGt_apply]
  split_ifs with h1 h2
  · omega
  · ring
  · ring
  · omega

theorem vonMangoldtGt_eq_vonMangoldt_sub_vonMangoldtLe (V : ℕ) :
    vonMangoldtGt V = Λ - vonMangoldtLe V := by
  rw [← vonMangoldtLe_add_vonMangoldtGt V]
  ring

/-- **Vaughan's identity in Dirichlet convolution form.**
For all cutoffs `U V : ℕ`,
`Λ = Λ_{≤ V} + μ_{≤ U} * log - μ_{≤ U} * Λ_{≤ V} * ζ + μ_{> U} * Λ_{> V} * ζ`. -/
theorem vaughan_identity_convolution (U V : ℕ) :
    Λ = vonMangoldtLe V
      + muLe U * ArithmeticFunction.log
      - muLe U * vonMangoldtLe V * ζ
      + muGt U * vonMangoldtGt V * ζ := by
  rw [muGt_eq_moebius_sub_muLe U, vonMangoldtGt_eq_vonMangoldt_sub_vonMangoldtLe V]
  have h1 : (μ : ArithmeticFunction ℝ) * Λ * ζ = Λ := by
    rw [mul_assoc, vonMangoldt_mul_zeta, moebius_mul_log_eq_vonMangoldt]
  have h2 : (μ : ArithmeticFunction ℝ) * vonMangoldtLe V * ζ = vonMangoldtLe V := by
    rw [mul_right_comm, coe_moebius_mul_coe_zeta, one_mul]
  have h3 : muLe U * Λ * ζ = muLe U * ArithmeticFunction.log := by
    rw [mul_assoc, vonMangoldt_mul_zeta]
  calc
    Λ = vonMangoldtLe V + muLe U * ArithmeticFunction.log - muLe U * vonMangoldtLe V * ζ
          + ((μ : ArithmeticFunction ℝ) * Λ * ζ - (μ : ArithmeticFunction ℝ) * vonMangoldtLe V * ζ
             - muLe U * Λ * ζ + muLe U * vonMangoldtLe V * ζ) := by
          rw [h1, h2, h3]
          ring
    _ = vonMangoldtLe V + muLe U * ArithmeticFunction.log - muLe U * vonMangoldtLe V * ζ
          + ((μ : ArithmeticFunction ℝ) - muLe U) * (Λ - vonMangoldtLe V) * ζ := by
          ring

/-- Pointwise convolution form of Vaughan's identity for `n > V`. -/
theorem vaughan_identity_convolution_apply {U V n : ℕ} (hn : V < n) :
    Λ n = (muLe U * ArithmeticFunction.log) n
      - (muLe U * vonMangoldtLe V * ζ) n
      + (muGt U * vonMangoldtGt V * ζ) n := by
  have h := congr_fun (congr_arg DFunLike.coe (vaughan_identity_convolution U V)) n
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    vonMangoldtLe_apply, if_neg (not_le.mpr hn), zero_add] at h
  simpa only [sub_eq_add_neg] using h

/-! ### Expansion of convolution terms into explicit `Finset.divisors` sums -/

theorem muLe_mul_log_apply (U n : ℕ) :
    (muLe U * ArithmeticFunction.log) n =
      ∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => muLe U d * ArithmeticFunction.log m)]
  simp only [muLe_apply, log_apply, ite_mul, zero_mul, sum_ite, sum_const_zero, add_zero]

theorem muLe_mul_zeta_apply (U a : ℕ) :
    (muLe U * ζ) a = ∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ) := by
  rw [coe_mul_zeta_apply]
  simp only [muLe_apply, sum_ite, sum_const_zero, add_zero]

theorem muGt_mul_zeta_apply (U a : ℕ) :
    (muGt U * ζ) a = ∑ d ∈ a.divisors.filter (U < ·), (μ d : ℝ) := by
  rw [coe_mul_zeta_apply]
  simp only [muGt_apply, sum_ite, sum_const_zero, add_zero]

theorem muGt_mul_zeta_eq_zero_of_le {U a : ℕ} (ha : a ≤ U) :
    (muGt U * ζ) a = 0 := by
  rw [muGt_mul_zeta_apply]
  apply sum_eq_zero
  intro d hd
  simp only [mem_filter, mem_divisors] at hd
  have hda : d ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
  omega

theorem muGt_mul_zeta_eq_neg_muLe_mul_zeta {U a : ℕ} (hU : 1 ≤ U) (ha : U < a) :
    (muGt U * ζ) a = -(∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) := by
  have hconv : muGt U * ζ = 1 - muLe U * ζ := by
    rw [muGt_eq_moebius_sub_muLe, sub_mul, coe_moebius_mul_coe_zeta]
  have ha1 : a ≠ 1 := by omega
  have h := congr_fun (congr_arg DFunLike.coe hconv) a
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    ArithmeticFunction.one_apply, if_neg ha1, zero_add, muLe_mul_zeta_apply] at h
  exact h

theorem muLe_mul_vonMangoldtLe_mul_zeta_apply (U V n : ℕ) :
    (muLe U * vonMangoldtLe V * ζ) n =
      ∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a) := by
  rw [mul_right_comm, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a c => (muLe U * ζ) a * vonMangoldtLe V c)]
  simp only [muLe_mul_zeta_apply, vonMangoldtLe_apply, mul_ite, mul_zero,
    sum_ite, sum_const_zero, add_zero]

theorem muLe_mul_vonMangoldtLe_mul_zeta_apply_typeI (U V n : ℕ) :
    (muLe U * vonMangoldtLe V * ζ) n =
      ∑ b ∈ n.divisors.filter (· ≤ U * V),
        ∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ b / d ≤ V), (μ d : ℝ) * Λ (b / d) := by
  rw [coe_mul_zeta_apply]
  have hinner : ∀ b : ℕ, (muLe U * vonMangoldtLe V) b =
      ∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ b / d ≤ V), (μ d : ℝ) * Λ (b / d) := by
    intro b
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d c => muLe U d * vonMangoldtLe V c)]
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    simp only [muLe_apply, vonMangoldtLe_apply]
    split_ifs <;> simp_all
  simp_rw [hinner]
  rw [sum_filter]
  apply sum_congr rfl
  intro b hb
  split_ifs with hle
  · rfl
  · apply sum_eq_zero
    intro d hd
    simp only [mem_filter, mem_divisors] at hd
    have hmul : d * (b / d) = b := Nat.mul_div_cancel' hd.1.1
    have : b ≤ U * V := hmul ▸ Nat.mul_le_mul hd.2.1 hd.2.2
    omega

theorem muGt_mul_vonMangoldtGt_mul_zeta_apply (U V n : ℕ) :
    (muGt U * vonMangoldtGt V * ζ) n =
      ∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
        (∑ d ∈ a.divisors.filter (U < ·), (μ d : ℝ)) * Λ (n / a) := by
  rw [mul_right_comm, mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a c => (muGt U * ζ) a * vonMangoldtGt V c)]
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  simp only [vonMangoldtGt_apply]
  by_cases hU : U < a
  · by_cases hV : V < n / a
    · rw [muGt_mul_zeta_apply]
      simp [hU, hV]
    · simp [hU, hV]
  · simp [hU, muGt_mul_zeta_eq_zero_of_le (not_lt.mp hU)]

theorem muGt_mul_vonMangoldtGt_mul_zeta_apply_neg {U V n : ℕ} (hU : 1 ≤ U) :
    (muGt U * vonMangoldtGt V * ζ) n =
      -(∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  rw [muGt_mul_vonMangoldtGt_mul_zeta_apply, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  simp only [mem_filter] at ha
  rw [← muGt_mul_zeta_apply, muGt_mul_zeta_eq_neg_muLe_mul_zeta hU ha.2.1, neg_mul]

/-- **Vaughan's identity (divisor-sum form with `μ_{> U}`).**
Valid for all `U V n : ℕ` with `V < n` (including `U = 0`). -/
theorem vaughan_identity_divisors_gt {U V n : ℕ} (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ))
      - (∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a))
      + (∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
          (∑ d ∈ a.divisors.filter (U < ·), (μ d : ℝ)) * Λ (n / a)) := by
  rw [vaughan_identity_convolution_apply hn,
    muLe_mul_log_apply,
    muLe_mul_vonMangoldtLe_mul_zeta_apply,
    muGt_mul_vonMangoldtGt_mul_zeta_apply]

/-- **Vaughan's identity (textbook divisor-sum form).**
For `1 ≤ U` and `V < n`:
`Λ n = ∑_{d ∣ n, d ≤ U} μ(d) log(n/d)`
`      - ∑_{a ∣ n, n/a ≤ V} (∑_{d ∣ a, d ≤ U} μ(d)) Λ(n/a)`
`      - ∑_{a ∣ n, a > U, n/a > V} (∑_{d ∣ a, d ≤ U} μ(d)) Λ(n/a)`. -/
theorem vaughan_identity {U V n : ℕ} (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ))
      - (∑ a ∈ n.divisors.filter (fun a => n / a ≤ V),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a))
      - (∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  rw [vaughan_identity_convolution_apply hn,
    muLe_mul_log_apply,
    muLe_mul_vonMangoldtLe_mul_zeta_apply,
    muGt_mul_vonMangoldtGt_mul_zeta_apply_neg hU,
    ← sub_eq_add_neg]

/-- **Vaughan's identity (Type I / Type II form).**
For `1 ≤ U` and `V < n`:
`Λ n = ∑_{d ∣ n, d ≤ U} μ(d) log(n/d)`
`      - ∑_{b ∣ n, b ≤ U * V} (∑_{d ∣ b, d ≤ U, b/d ≤ V} μ(d) Λ(b/d))`
`      - ∑_{a ∣ n, a > U, n/a > V} (∑_{d ∣ a, d ≤ U} μ(d)) Λ(n/a)`. -/
theorem vaughan_identity_typeI_typeII {U V n : ℕ} (hU : 1 ≤ U) (hn : V < n) :
    Λ n =
      (∑ d ∈ n.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (n / d : ℕ))
      - (∑ b ∈ n.divisors.filter (· ≤ U * V),
          ∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ b / d ≤ V), (μ d : ℝ) * Λ (b / d))
      - (∑ a ∈ n.divisors.filter (fun a => U < a ∧ V < n / a),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (n / a)) := by
  rw [vaughan_identity_convolution_apply hn,
    muLe_mul_log_apply,
    muLe_mul_vonMangoldtLe_mul_zeta_apply_typeI,
    muGt_mul_vonMangoldtGt_mul_zeta_apply_neg hU,
    ← sub_eq_add_neg]

end Vaughan

namespace PolyaVinogradov

/-! ### Part 1: Geometric-Series Bound on `ℝ/ℤ` -/

/-- Exact norm of `1 - exp (2π i θ)`: `‖1 - e(θ)‖ = 2 * |sin (π θ)|`. -/
lemma norm_one_sub_exp_two_pi_I (θ : ℝ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have harg : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  have hsq : ‖1 - Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have h2 : 2 * Real.pi * θ = 2 * (Real.pi * θ) := by ring
    rw [h2]
    have htrig : Real.cos (2 * (Real.pi * θ)) ^ 2 + Real.sin (2 * (Real.pi * θ)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hcos2 : Real.cos (2 * (Real.pi * θ)) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * θ)
      have := Real.sin_sq_add_cos_sq (Real.pi * θ)
      linarith
    have habs : |Real.sin (Real.pi * θ)| ^ 2 = Real.sin (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [htrig, hcos2, habs]
  have h1 : 0 ≤ ‖1 - Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * θ)| := by positivity
  nlinarith

/-- Jordan's inequality on `[0, 1/2]`: `2 * x ≤ sin (π * x)`. -/
lemma two_mul_le_sin_pi_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ Real.sin (Real.pi * x) := by
  have hdsin : deriv Real.sin = Real.cos := funext fun t => (Real.hasDerivAt_sin t).deriv
  have hdcos : deriv Real.cos = fun t => -Real.sin t := funext fun t => (Real.hasDerivAt_cos t).deriv
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) Real.pi) Real.sin := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 Real.pi)
    · exact Real.continuous_sin.continuousOn
    · exact Real.differentiable_sin.differentiableOn
    · rw [hdsin]; exact Real.differentiable_cos.differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [Function.iterate_succ_apply', Function.iterate_one, hdsin, hdcos]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ha : 0 ≤ 1 - 2 * x := by linarith
  have hb : 0 ≤ 2 * x := by linarith
  have hab : (1 - 2 * x) + 2 * x = 1 := by ring
  have h := hconc.2 h0 hpi2 ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_two, mul_one] at h
  have harg : 2 * x * (Real.pi / 2) = Real.pi * x := by ring
  rwa [harg] at h

/-- Geometric-series identity for `∑ n ∈ Ioc 0 M, z ^ n`. -/
private lemma sum_Ioc_pow_mul_one_sub (z : ℂ) (M : ℕ) :
    (∑ n ∈ Finset.Ioc 0 M, z ^ n) * (1 - z) = z * (1 - z ^ M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIoc : Finset.Ioc 0 (M + 1) = insert (M + 1) (Finset.Ioc 0 M) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : M + 1 ∉ Finset.Ioc 0 M := by simp
    rw [hIoc, Finset.sum_insert hnotmem, add_mul, ih]
    ring

/-- **Geometric-series bound on `ℝ/ℤ`**.
For any `q ≥ 2`, `1 ≤ a < q`, and `M : ℕ`:
`‖∑ n ∈ Finset.Ioc 0 M, exp (2π i a n / q)‖ ≤ 1 / sin (π * min a (q - a) / q) ≤ q / (2 * min a (q - a))`. -/
theorem norm_sum_exp_Ioc_le {q a : ℕ} (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) (M : ℕ) :
    ‖∑ n ∈ Finset.Ioc 0 M,
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ ≤
      1 / Real.sin (Real.pi * (min a (q - a) : ℝ) / (q : ℝ)) ∧
    1 / Real.sin (Real.pi * (min a (q - a) : ℝ) / (q : ℝ)) ≤
      (q : ℝ) / (2 * (min a (q - a) : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℕ := min a (q - a)
  have hm_ge : 1 ≤ m := le_min ha1 (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_le : 2 * m ≤ q := by omega
  have hm_cast : (min a (q - a) : ℝ) = (m : ℝ) := by
    simp only [m, Nat.cast_min]
    have haq_le : a ≤ q := le_of_lt haq
    rw [Nat.cast_sub haq_le]
  rw [hm_cast]
  -- Symmetry sin (π a / q) = sin (π m / q) > 0
  have hsin_eq : Real.sin (Real.pi * (a : ℝ) / (q : ℝ)) = Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
    by_cases hle : a ≤ q - a
    · have hm : m = a := min_eq_left hle
      rw [hm]
    · have hm : m = q - a := min_eq_right (by omega)
      rw [hm]
      have haq_le : a ≤ q := le_of_lt haq
      rw [Nat.cast_sub haq_le]
      have harg : Real.pi * ((q : ℝ) - (a : ℝ)) / (q : ℝ) = Real.pi - Real.pi * (a : ℝ) / (q : ℝ) := by
        field_simp [ne_of_gt hq_pos]
      rw [harg, Real.sin_pi_sub]
  have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have hlt : (m : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : m < q)
      rw [div_lt_iff₀ hq_pos]
      nlinarith [Real.pi_pos]
  constructor
  · -- First inequality: ≤ 1 / sin (π m / q)
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ)) : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ)) : ℂ) =
          ((2 * Real.pi * ((a : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show z = Complex.exp (2 * Real.pi * Complex.I * (((a : ℝ) / (q : ℝ)) : ℂ)) from rfl,
        harg, Complex.norm_exp_ofReal_mul_I]
    have hsum_eq :
        ∑ n ∈ Finset.Ioc 0 M,
            Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ))) =
          ∑ n ∈ Finset.Ioc 0 M, z ^ n := by
      apply Finset.sum_congr rfl; intro n _
      simp only [z, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum_eq]
    have hgeom := congrArg norm (sum_Ioc_pow_mul_one_sub z M)
    simp only [norm_mul, hz_norm, one_mul] at hgeom
    have h1sub : ‖1 - z‖ = 2 * Real.sin (Real.pi * (m : ℝ) / (q : ℝ)) := by
      have h := norm_one_sub_exp_two_pi_I ((a : ℝ) / (q : ℝ))
      have hmul : Real.pi * ((a : ℝ) / (q : ℝ)) = Real.pi * (a : ℝ) / (q : ℝ) := by ring
      rw [hmul, hsin_eq, abs_of_pos hsin_pos] at h
      simpa [z] using h
    have hrhs : ‖1 - z ^ M‖ ≤ 2 := by
      calc ‖1 - z ^ M‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ M‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ ^ M := by rw [norm_one, norm_pow]
        _ = 2 := by rw [hz_norm, one_pow]; norm_num
    rw [h1sub] at hgeom
    have hmul_le : ‖∑ n ∈ Finset.Ioc 0 M, z ^ n‖ * (2 * Real.sin (Real.pi * (m : ℝ) / (q : ℝ))) ≤ 2 := by
      linarith
    rw [le_div_iff₀ hsin_pos]
    linarith
  · -- Second inequality: 1 / sin (π m / q) ≤ q / (2 m)
    have hx0 : 0 ≤ (m : ℝ) / (q : ℝ) := div_nonneg hm_pos.le hq_pos.le
    have hx1 : (m : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2m_le
      linarith
    have hjordan := two_mul_le_sin_pi_mul hx0 hx1
    have harg : Real.pi * ((m : ℝ) / (q : ℝ)) = Real.pi * (m : ℝ) / (q : ℝ) := by ring
    rw [harg] at hjordan
    have h2mq_pos : 0 < 2 * ((m : ℝ) / (q : ℝ)) := by positivity
    calc 1 / Real.sin (Real.pi * (m : ℝ) / (q : ℝ))
        ≤ 1 / (2 * ((m : ℝ) / (q : ℝ))) := one_div_le_one_div_of_le h2mq_pos hjordan
      _ = (q : ℝ) / (2 * (m : ℝ)) := by field_simp [ne_of_gt hq_pos, ne_of_gt hm_pos]

/-! ### Part 2: Harmonic Sum Bound & Classical Pólya–Vinogradov Inequality -/

/-- Elementary harmonic sum bound: for `m ≥ 1`, `∑ k ∈ Icc 1 m, 1 / k ≤ log m + 1`. -/
lemma harmonic_sum_le_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hdiv_pos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hm1_pos)] at h1
      have hsub : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [ne_of_gt hm1_pos]
        ring
      linarith
    linarith

/-- Sum of `1 / (2 * min a (q - a))` over `a ∈ Ico 1 q` is at most `log q + 1`. -/
lemma sum_inv_two_min_le_log_add_one {q : ℕ} (hq : 2 ≤ q) :
    ∑ a ∈ Finset.Ico 1 q, (1 : ℝ) / (2 * (min a (q - a) : ℝ)) ≤ Real.log (q : ℝ) + 1 := by
  set h : ℕ := q / 2
  have hh_ge : 1 ≤ h := by omega
  have hsplit : Finset.Ico 1 q = Finset.Icc 1 h ∪ Finset.Ico (h + 1) q := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Ico (h + 1) q) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at ha1 ha2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  -- Left half: a ∈ [1, q/2] has min a (q - a) = a
  have hleft :
      ∑ a ∈ Finset.Icc 1 h, (1 : ℝ) / (2 * (min a (q - a) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / (2 * (k : ℝ)) := by
    apply Finset.sum_congr rfl; intro a ha
    have ha_le : a ≤ h := (Finset.mem_Icc.mp ha).2
    have hmin : min (a : ℝ) ((q - a : ℕ) : ℝ) = (a : ℝ) := by
      have h1 : a ≤ q - a := by omega
      have h2 : (a : ℝ) ≤ ((q - a : ℕ) : ℝ) := by exact_mod_cast h1
      exact min_eq_left h2
    have hcast : (min a (q - a) : ℝ) = (a : ℝ) := by
      rw [Nat.cast_sub (by omega : a ≤ q)] at hmin
      exact hmin
    rw [hcast]
  -- Right half: a ∈ [q/2 + 1, q - 1] maps via a ↦ q - a into [1, q/2]
  have hright :
      ∑ a ∈ Finset.Ico (h + 1) q, (1 : ℝ) / (2 * (min a (q - a) : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / (2 * (k : ℝ)) := by
    have hrew :
        ∑ a ∈ Finset.Ico (h + 1) q, (1 : ℝ) / (2 * (min a (q - a) : ℝ)) =
          ∑ k ∈ (Finset.Ico (h + 1) q).image (fun a => q - a), (1 : ℝ) / (2 * (k : ℝ)) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_Ico] at ha
        have h1 : q - a ≤ a := by omega
        have h2 : ((q - a : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
        have hcast : (min a (q - a) : ℝ) = ((q - a : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : a ≤ q)] at h2
          rw [min_eq_right h2, Nat.cast_sub (by omega : a ≤ q)]
        rw [hcast]
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at ha₁ ha₂
        dsimp only at heq
        omega
    rw [hrew]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
      simp only [Finset.mem_Ico] at ha
      simp only [Finset.mem_Icc]
      omega
    · intro k _ _; positivity
  have hcomb :
      ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / (2 * (k : ℝ)) +
        ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / (2 * (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 h, (1 : ℝ) / (k : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    ring
  have hlog_le : Real.log (h : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : h ≤ q))
  have hharm := harmonic_sum_le_log_add_one hh_ge
  linarith

/-- Norm of a Dirichlet character value is always at most `1`. -/
lemma norm_dirichletCharacter_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases hu : IsUnit (n : ZMod q)
  · have hmul : χ (n : ZMod q) * starRingEnd ℂ (χ (n : ZMod q)) = 1 := by
      have hconj : starRingEnd ℂ (χ (n : ZMod q)) = χ⁻¹ (n : ZMod q) := by
        simpa [Complex.star_def] using MulChar.star_apply' χ (n : ZMod q)
      rw [hconj, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
    have hsq : ‖χ (n : ZMod q)‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hmul]
      simp
    have hnn : 0 ≤ ‖χ (n : ZMod q)‖ := norm_nonneg _
    nlinarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

/-- **Classical Pólya–Vinogradov Inequality**.
For any `q ≥ 2`, primitive `χ : DirichletCharacter ℂ q`, and any `M : ℕ`:
`‖∑ n ∈ Finset.Ioc 0 M, χ n‖ ≤ Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1)`. -/
theorem norm_sum_primitive_le {q : ℕ} (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (M : ℕ) :
    ‖∑ n ∈ Finset.Ioc 0 M, χ n‖ ≤ Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  have : NeZero q := ⟨by omega⟩
  have hχ_inv : χ⁻¹.IsPrimitive := (MultLargeSieve.isPrimitive_inv_iff χ).mpr hχ
  set B : Finset ℕ := (Finset.range q).filter (fun a => Nat.Coprime a q)
  -- Step 1: Gauss-sum expansion of τ(χ⁻¹) * ∑_{n ∈ Ioc 0 M} χ(n)
  have hexpand :
      gaussSum χ⁻¹ ZMod.stdAddChar * (∑ n ∈ Finset.Ioc 0 M, χ n) =
        ∑ a ∈ B, χ⁻¹ a * ∑ n ∈ Finset.Ioc 0 M,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.Ioc 0 M, gaussSum χ⁻¹ ZMod.stdAddChar * χ n
        = ∑ n ∈ Finset.Ioc 0 M, gaussSum χ⁻¹ ZMod.stdAddChar * starRingEnd ℂ (χ⁻¹ n) := by
          apply Finset.sum_congr rfl; intro n _
          have hconj : starRingEnd ℂ (χ⁻¹ (n : ZMod q)) = χ (n : ZMod q) := by
            have := MulChar.star_apply' χ⁻¹ (n : ZMod q)
            simpa [Complex.star_def] using this
          rw [hconj]
      _ = ∑ n ∈ Finset.Ioc 0 M, ∑ a ∈ B,
            χ⁻¹ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
          apply Finset.sum_congr rfl; intro n _
          exact MultLargeSieve.gaussSum_mul_conj_eq hχ_inv n
      _ = ∑ a ∈ B, ∑ n ∈ Finset.Ioc 0 M,
            χ⁻¹ a * Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ))) :=
          Finset.sum_comm
      _ = ∑ a ∈ B, χ⁻¹ a * ∑ n ∈ Finset.Ioc 0 M,
            Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
          apply Finset.sum_congr rfl; intro a _
          rw [← Finset.mul_sum]
  -- Step 2: Norm of τ(χ⁻¹) equals √q
  have hnorm_tau : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt (q : ℝ) := by
    have hsq := MultLargeSieve.norm_gaussSum_sq hχ_inv
    rw [← Real.sqrt_sq (norm_nonneg (gaussSum χ⁻¹ ZMod.stdAddChar)), hsq]
  -- Step 3: Triangle inequality + geometric-series bound + harmonic sum bound
  have hB_sub : B ⊆ Finset.Ico 1 q := by
    intro a ha
    simp only [B, Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_Ico]
    have ha_ne : a ≠ 0 := by
      intro h0
      subst h0
      have : q = 1 := by simpa using ha.2
      omega
    omega
  have hbound :
      Real.sqrt (q : ℝ) * ‖∑ n ∈ Finset.Ioc 0 M, χ n‖ ≤
        (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    calc Real.sqrt (q : ℝ) * ‖∑ n ∈ Finset.Ioc 0 M, χ n‖
        = ‖gaussSum χ⁻¹ ZMod.stdAddChar * ∑ n ∈ Finset.Ioc 0 M, χ n‖ := by
          rw [norm_mul, hnorm_tau]
      _ = ‖∑ a ∈ B, χ⁻¹ a * ∑ n ∈ Finset.Ioc 0 M,
            Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ := by
          rw [hexpand]
      _ ≤ ∑ a ∈ B, ‖χ⁻¹ a * ∑ n ∈ Finset.Ioc 0 M,
            Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a ∈ B, (q : ℝ) / (2 * (min a (q - a) : ℝ)) := by
          apply Finset.sum_le_sum; intro a ha
          have ha_ico := hB_sub ha
          simp only [Finset.mem_Ico] at ha_ico
          rw [norm_mul]
          have h1 := norm_dirichletCharacter_le_one χ⁻¹ a
          have h2 := norm_sum_exp_Ioc_le hq ha_ico.1 ha_ico.2 M
          calc ‖χ⁻¹ a‖ * ‖∑ n ∈ Finset.Ioc 0 M,
                Complex.exp (2 * Real.pi * Complex.I * ((a : ℝ) * (n : ℝ) / (q : ℝ)))‖
              ≤ 1 * ((q : ℝ) / (2 * (min a (q - a) : ℝ))) := by
                apply mul_le_mul h1 (h2.1.trans h2.2) (norm_nonneg _) zero_le_one
            _ = (q : ℝ) / (2 * (min a (q - a) : ℝ)) := one_mul _
      _ ≤ ∑ a ∈ Finset.Ico 1 q, (q : ℝ) / (2 * (min a (q - a) : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hB_sub
          intro a ha _
          simp only [Finset.mem_Ico] at ha
          have hmin_nn : 0 ≤ (min a (q - a) : ℝ) := by
            have h1 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
            have h2 : (0 : ℝ) ≤ (q : ℝ) - (a : ℝ) := by
              have : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt ha.2
              linarith
            exact le_min h1 h2
          exact div_nonneg (Nat.cast_nonneg q) (by linarith)
      _ = (q : ℝ) * ∑ a ∈ Finset.Ico 1 q, (1 : ℝ) / (2 * (min a (q - a) : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          ring
      _ ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left (sum_inv_two_min_le_log_add_one hq) (Nat.cast_nonneg q)
  -- Step 4: Divide by √q > 0
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hbound' :
      Real.sqrt (q : ℝ) * ‖∑ n ∈ Finset.Ioc 0 M, χ n‖ ≤
        Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
    calc Real.sqrt (q : ℝ) * ‖∑ n ∈ Finset.Ioc 0 M, χ n‖
        ≤ (q : ℝ) * (Real.log (q : ℝ) + 1) := hbound
      _ = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg q)]
      _ = Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1)) := by ring
  exact le_of_mul_le_mul_left hbound' hsqrt_pos

/-! ### Part 3: Type I Bombieri–Vinogradov Large-Moduli Bound -/

/-- The number of primitive Dirichlet characters modulo `q` (`q ≥ 1`) is at most `φ(q)`. -/
lemma card_primitiveChars_le_totient {q : ℕ} (hq : 1 ≤ q) :
    (MultLargeSieve.primitiveChars q).card ≤ q.totient := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hcard_all : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    have hinv1 : (1 : ZMod q)⁻¹ = 1 := by
      have h := (ZMod.inv_mul_eq_one_of_isUnit (isUnit_one : IsUnit (1 : ZMod q)) 1).mpr rfl
      simp only [mul_one] at h
      exact h
    have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod q)) 1
    simp only [hinv1, map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ↓reduceIte] at hsum
    exact_mod_cast hsum
  calc (MultLargeSieve.primitiveChars q).card
      ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card := by
        unfold MultLargeSieve.primitiveChars
        exact Finset.card_filter_le _ _
    _ = Fintype.card (DirichletCharacter ℂ q) := Finset.card_univ
    _ = q.totient := hcard_all

open Classical in
/-- **Type I Bombieri–Vinogradov Large-Moduli Bound** (sqrt form).
For any `1 ≤ Q₀ ≤ Q`, `U x : ℕ`, and `c : ℕ → ℂ` with `∀ d, ‖c d‖ ≤ C₀` (`0 ≤ C₀`):
`∑ q ∈ Icc Q₀ Q, (1 / φ(q)) * ∑ χ ∈ primitiveChars q, (if χ = 1 then 0 else ‖Type I sum‖)`
`≤ C₀ * U * Q * √Q * (log (Q + 2) + 1)`. -/
theorem typeI_bv_bound {Q₀ Q U x : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q)
    (c : ℕ → ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc : ∀ d, ‖c d‖ ≤ C₀) :
    ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) *
      ∑ χ ∈ MultLargeSieve.primitiveChars q,
        (if χ = 1 then (0 : ℝ) else
          ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖) ≤
      C₀ * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
  have hlog_pos : 0 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
    have h1 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) Q]
    have h2 : 0 ≤ Real.log ((Q : ℝ) + 2) := Real.log_nonneg h1
    linarith
  -- Step 1: Uniform bound for each modulus q ∈ [Q₀, Q]
  have hmod : ∀ q ∈ Finset.Icc Q₀ Q,
      (1 / (q.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars q,
          (if χ = 1 then (0 : ℝ) else
            ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖) ≤
        C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
    intro q hq_mem
    have hq_ge1 : 1 ≤ q := le_trans hQ₀ (Finset.mem_Icc.mp hq_mem).1
    have hq_leQ : q ≤ Q := (Finset.mem_Icc.mp hq_mem).2
    by_cases hq1 : q = 1
    · subst hq1
      have hall1 : ∀ χ : DirichletCharacter ℂ 1, χ = 1 := by
        intro χ
        ext a
        have ha : a = 1 := Subsingleton.elim a 1
        rw [ha]
        simp
      simp only [hall1, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      positivity
    · have hq2 : 2 ≤ q := by omega
      have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have hchar : ∀ χ ∈ MultLargeSieve.primitiveChars q,
          (if χ = 1 then (0 : ℝ) else
            ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖) ≤
            C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
        intro χ hχ_mem
        split_ifs with h1
        · positivity
        · have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
          have hsqrt_le : Real.sqrt (q : ℝ) ≤ Real.sqrt (Q : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hq_leQ)
          have hlog_le : Real.log (q : ℝ) + 1 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
            have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
            have hq_lt : (q : ℝ) ≤ (Q : ℝ) + 2 := by
              have : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq_leQ
              linarith
            linarith [Real.log_le_log hq_pos hq_lt]
          have hq_log_nn : 0 ≤ Real.log (q : ℝ) + 1 := by
            have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
            linarith [Real.log_nonneg h1]
          have hPV_uniform : ∀ M : ℕ,
              ‖∑ m ∈ Finset.Ioc 0 M, χ m‖ ≤ Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
            intro M
            calc ‖∑ m ∈ Finset.Ioc 0 M, χ m‖
                ≤ Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := norm_sum_primitive_le hq2 hχ M
              _ ≤ Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) :=
                  mul_le_mul hsqrt_le hlog_le hq_log_nn (Real.sqrt_nonneg _)
          calc ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖
              ≤ ∑ d ∈ Finset.Icc 1 U, ‖c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖ :=
                norm_sum_le _ _
            _ ≤ ∑ d ∈ Finset.Icc 1 U,
                  (C₀ * (Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1))) := by
                apply Finset.sum_le_sum; intro d _
                rw [norm_mul, norm_mul]
                have hcd : ‖c d‖ * ‖χ d‖ ≤ C₀ := by
                  calc ‖c d‖ * ‖χ d‖ ≤ C₀ * 1 :=
                        mul_le_mul (hc d) (norm_dirichletCharacter_le_one χ d) (norm_nonneg _) hC₀
                    _ = C₀ := mul_one _
                exact mul_le_mul hcd (hPV_uniform (x / d)) (norm_nonneg _) hC₀
            _ = ((Finset.Icc 1 U).card : ℝ) *
                  (C₀ * (Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
                rw [Nat.card_Icc]
                have hcard : U + 1 - 1 = U := by omega
                rw [hcard]; ring
      have hcard_le : ((MultLargeSieve.primitiveChars q).card : ℝ) ≤ (q.totient : ℝ) := by
        exact_mod_cast card_primitiveChars_le_totient hq_ge1
      have hratio_le : (1 / (q.totient : ℝ)) * ((MultLargeSieve.primitiveChars q).card : ℝ) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one htot_pos]
        exact hcard_le
      calc (1 / (q.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars q,
              (if χ = 1 then (0 : ℝ) else
                ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖)
          ≤ (1 / (q.totient : ℝ)) *
              ∑ _χ ∈ MultLargeSieve.primitiveChars q,
                (C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
            apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchar) (by positivity)
        _ = ((1 / (q.totient : ℝ)) * ((MultLargeSieve.primitiveChars q).card : ℝ)) *
              (C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
            apply mul_le_mul_of_nonneg_right hratio_le (by positivity)
        _ = C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := one_mul _
  -- Step 2: Sum over q ∈ [Q₀, Q]
  have hcard_Q : ((Finset.Icc Q₀ Q).card : ℝ) ≤ (Q : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : Q + 1 - Q₀ ≤ Q)
  calc ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            (if χ = 1 then (0 : ℝ) else
              ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖)
      ≤ ∑ _q ∈ Finset.Icc Q₀ Q,
          (C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        Finset.sum_le_sum hmod
    _ = ((Finset.Icc Q₀ Q).card : ℝ) *
          (C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        mul_le_mul_of_nonneg_right hcard_Q (by positivity)
    _ = C₀ * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring

open Classical in
/-- **Type I Bombieri–Vinogradov Large-Moduli Bound** (`Q^(3/2)` form). -/
theorem typeI_bv_bound_rpow {Q₀ Q U x : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q)
    (c : ℕ → ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc : ∀ d, ‖c d‖ ≤ C₀) :
    ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) *
      ∑ χ ∈ MultLargeSieve.primitiveChars q,
        (if χ = 1 then (0 : ℝ) else
          ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖) ≤
      C₀ * (U : ℝ) * (Q : ℝ) ^ (3 / 2 : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow : (Q : ℝ) * Real.sqrt (Q : ℝ) = (Q : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (Q : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ)
        = (Q : ℝ) ^ (1 : ℝ) * (Q : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
      _ = (Q : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hQ_pos 1 (1 / 2)).symm
      _ = (Q : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  calc ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            (if χ = 1 then (0 : ℝ) else
              ‖∑ d ∈ Finset.Icc 1 U, c d * χ d * ∑ m ∈ Finset.Ioc 0 (x / d), χ m‖)
      ≤ C₀ * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) :=
        typeI_bv_bound hQ₀ hQ c hC₀ hc
    _ = C₀ * (U : ℝ) * ((Q : ℝ) * Real.sqrt (Q : ℝ)) * (Real.log ((Q : ℝ) + 2) + 1) := by ring
    _ = C₀ * (U : ℝ) * (Q : ℝ) ^ (3 / 2 : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by rw [hrpow]

end PolyaVinogradov

-- ============================================================================
/-!
# Fixed-`x` Large-Conductor Primitive-Character Vaughan Bombieri–Vinogradov Theorem

Unites:
- `Vaughan.vaughan_identity_typeI_typeII` (Vaughan's identity)
- `PolyaVinogradov.norm_sum_primitive_le` & `PolyaVinogradov.typeI_bv_bound` (Type I)
- `MultLargeSieve.bilinear_large_sieve` + exact finite DFT separation of `m * n ≤ N` (Type II)

to prove unconditionally (`VaughanBVLargeConductors.vaughan_bv_large_conductors`):
For every `A : ℕ`, there exist `B : ℕ` and `C : ℝ` with `0 < C` and `N₀ : ℕ` such that for all
`N ≥ N₀`:
`∑ r ∈ Finset.Ioc ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 10))`
`                 (Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B),`
`  (1 / (r.totient : ℝ)) * ∑ χ ∈ MultLargeSieve.primitiveChars r,`
`    ‖∑ k ∈ Finset.Ioc 0 N, (Λ k : ℂ) * χ k‖ ≤ C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A`.
-/

namespace VaughanBVLargeConductors

open scoped BigOperators ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Classical

/-! ### Part 1: `L²`-Norm Dyadic Bilinear Bombieri–Vinogradov Bound -/

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  apply Real.sqrt_le_sqrt
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    have ha2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    nlinarith
  rw [hsq]
  have hnn : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion :
        ∑ x ∈ t i ∪ s.biUnion t, f x ≤ (∑ x ∈ t i, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith
    linarith

private lemma geom_sum_half_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_sum_two_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) ^ j = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- `L²`-norm version of `VaughanBV.dyadic_bilinear_ls_bound`. -/
theorem dyadic_bilinear_ls_bound_l2 {Q₀ Q M x : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q)
    (hM : 1 ≤ M) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {α β : ℕ → ℂ}
    (hα : ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 ≤ (M : ℝ) * A ^ 2)
    (hβ : ∑ n ∈ Finset.Ioc 0 (x / M), ‖β n‖ ^ 2 ≤ ((x / M : ℕ) : ℝ) * B ^ 2) :
    ∑ q ∈ Finset.Icc Q₀ Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars q,
          ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
            (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ ≤
      A * B *
        Real.sqrt ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ)) *
        Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ)) := by
  set α' : ℕ → ℂ := fun m => if m ∈ Finset.Ioc M (2 * M) then α m else 0
  set β' : ℕ → ℂ := fun n => if n ∈ Finset.Ioc 0 (x / M) then β n else 0
  have hsub_M : Finset.Ioc M (2 * M) ⊆ Finset.range (2 * M + 1) := by
    intro m hm; rw [Finset.mem_Ioc] at hm; rw [Finset.mem_range]; omega
  have hsub_N : Finset.Ioc 0 (x / M) ⊆ Finset.range (x / M + 1) := by
    intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
  have hsub_Q : Finset.Icc Q₀ Q ⊆ Finset.Icc 1 Q := by
    intro q hq; rw [Finset.mem_Icc] at hq ⊢; omega
  have hsum_α : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∑ m ∈ Finset.Ioc M (2 * M), α m * χ m = ∑ m ∈ Finset.range (2 * M + 1), α' m * χ m := by
    intro q χ
    calc ∑ m ∈ Finset.Ioc M (2 * M), α m * χ m
        = ∑ m ∈ Finset.Ioc M (2 * M), α' m * χ m :=
          Finset.sum_congr rfl fun m hm => by simp only [α', if_pos hm]
      _ = ∑ m ∈ Finset.range (2 * M + 1), α' m * χ m :=
          Finset.sum_subset hsub_M fun m _ hm => by simp only [α', if_neg hm, zero_mul]
  have hsum_β : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n = ∑ n ∈ Finset.range (x / M + 1), β' n * χ n := by
    intro q χ
    calc ∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n
        = ∑ n ∈ Finset.Ioc 0 (x / M), β' n * χ n :=
          Finset.sum_congr rfl fun n hn => by simp only [β', if_pos hn]
      _ = ∑ n ∈ Finset.range (x / M + 1), β' n * χ n :=
          Finset.sum_subset hsub_N fun n _ hn => by simp only [β', if_neg hn, zero_mul]
  have hα'_l2 : ∑ m ∈ Finset.range (2 * M + 1), ‖α' m‖ ^ 2 ≤ (M : ℝ) * A ^ 2 := by
    have heq : ∑ m ∈ Finset.range (2 * M + 1), ‖α' m‖ ^ 2 =
        ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 := by
      symm
      calc ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2
          = ∑ m ∈ Finset.Ioc M (2 * M), ‖α' m‖ ^ 2 :=
            Finset.sum_congr rfl fun m hm => by simp only [α', if_pos hm]
        _ = ∑ m ∈ Finset.range (2 * M + 1), ‖α' m‖ ^ 2 :=
            Finset.sum_subset hsub_M fun m _ hm => by simp only [α', if_neg hm, norm_zero, sq, mul_zero]
    rw [heq]; exact hα
  have hβ'_l2 : ∑ n ∈ Finset.range (x / M + 1), ‖β' n‖ ^ 2 ≤ ((x / M : ℕ) : ℝ) * B ^ 2 := by
    have heq : ∑ n ∈ Finset.range (x / M + 1), ‖β' n‖ ^ 2 =
        ∑ n ∈ Finset.Ioc 0 (x / M), ‖β n‖ ^ 2 := by
      symm
      calc ∑ n ∈ Finset.Ioc 0 (x / M), ‖β n‖ ^ 2
          = ∑ n ∈ Finset.Ioc 0 (x / M), ‖β' n‖ ^ 2 :=
            Finset.sum_congr rfl fun n hn => by simp only [β', if_pos hn]
        _ = ∑ n ∈ Finset.range (x / M + 1), ‖β' n‖ ^ 2 :=
            Finset.sum_subset hsub_N fun n _ hn => by simp only [β', if_neg hn, norm_zero, sq, mul_zero]
    rw [heq]; exact hβ
  have hQ1 : 1 ≤ Q := le_trans hQ₀ hQ
  have hls := MultLargeSieve.bilinear_large_sieve hQ1 (2 * M) (x / M) α' β'
  have hsqrt_M :
      Real.sqrt ((Real.pi * ((2 * M : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ m ∈ Finset.range (2 * M + 1), ‖α' m‖ ^ 2) ≤
        A * Real.sqrt ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ)) := by
    calc Real.sqrt ((Real.pi * ((2 * M : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.range (2 * M + 1), ‖α' m‖ ^ 2)
        ≤ Real.sqrt ((Real.pi * ((2 * M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((M : ℝ) * A ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hα'_l2 (by positivity))
      _ = Real.sqrt (A ^ 2 * ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ))) := by
          congr 1; push_cast; ring
      _ = Real.sqrt (A ^ 2) * Real.sqrt ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ)) :=
          Real.sqrt_mul (sq_nonneg A) _
      _ = A * Real.sqrt ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ)) := by
          rw [Real.sqrt_sq hA]
  have hsqrt_N :
      Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ n ∈ Finset.range (x / M + 1), ‖β' n‖ ^ 2) ≤
        B * Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ)) := by
    calc Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.range (x / M + 1), ‖β' n‖ ^ 2)
        ≤ Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * (((x / M : ℕ) : ℝ) * B ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hβ'_l2 (by positivity))
      _ = Real.sqrt (B ^ 2 * ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ))) := by
          congr 1; ring
      _ = Real.sqrt (B ^ 2) * Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ)) :=
          Real.sqrt_mul (sq_nonneg B) _
      _ = B * Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ)) := by
          rw [Real.sqrt_sq hB]
  calc ∑ q ∈ Finset.Icc Q₀ Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
              (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖
      = ∑ q ∈ Finset.Icc Q₀ Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            ‖(∑ m ∈ Finset.range (2 * M + 1), α' m * χ m) *
              (∑ n ∈ Finset.range (x / M + 1), β' n * χ n)‖ := by
        apply Finset.sum_congr rfl; intro q _
        congr 1; apply Finset.sum_congr rfl; intro χ _
        rw [hsum_α q χ, hsum_β q χ]
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            ‖(∑ m ∈ Finset.range (2 * M + 1), α' m * χ m) *
              (∑ n ∈ Finset.range (x / M + 1), β' n * χ n)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun q _ _ =>
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ ≤ Real.sqrt ((Real.pi * ((2 * M : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
            ∑ m ∈ Finset.range (2 * M + 1), ‖α' m‖ ^ 2) *
          Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
            ∑ n ∈ Finset.range (x / M + 1), ‖β' n‖ ^ 2) := hls
    _ ≤ (A * Real.sqrt ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ))) *
          (B * Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ))) :=
        mul_le_mul hsqrt_M hsqrt_N (Real.sqrt_nonneg _) (by positivity)
    _ = A * B *
          Real.sqrt ((Real.pi * (2 * M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ)) *
          Real.sqrt ((Real.pi * ((x / M : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((x / M : ℕ) : ℝ)) := by ring

/-- `L²`-norm version of `VaughanBVComplete.dyadic_bilinear_bv_bound_Ico`. -/
theorem dyadic_bilinear_bv_bound_Ico_l2 {R M x : ℕ} (hR : 1 ≤ R) (hM : 1 ≤ M)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {α β : ℕ → ℂ}
    (hα : ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 ≤ (M : ℝ) * A ^ 2)
    (hβ : ∑ n ∈ Finset.Ioc 0 (x / M), ‖β n‖ ^ 2 ≤ ((x / M : ℕ) : ℝ) * B ^ 2) :
    ∑ q ∈ Finset.Ico R (2 * R), (1 / (q.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars q,
          ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
            (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ ≤
      6 * A * B *
        ((x : ℝ) / (R : ℝ) + Real.sqrt (x : ℝ) * (R : ℝ) +
          (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set N : ℕ := x / M
  have hMN_le : (M : ℝ) * (N : ℝ) ≤ (x : ℝ) := by
    have hnat : N * M ≤ x := Nat.div_mul_le_self x M
    have hreal : ((N * M : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hnat
    push_cast at hreal; linarith
  have hsub : Finset.Ico R (2 * R) ⊆ Finset.Icc R (2 * R) := by
    intro q hq; simp only [Finset.mem_Ico, Finset.mem_Icc] at hq ⊢; omega
  have hstep1 :
      ∑ q ∈ Finset.Ico R (2 * R), (1 / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
              (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ ≤
        (1 / (R : ℝ)) *
          ∑ q ∈ Finset.Icc R (2 * R), ((q : ℝ) / (q.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars q,
              ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ := by
    calc ∑ q ∈ Finset.Ico R (2 * R), (1 / (q.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars q,
              ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖
        ≤ ∑ q ∈ Finset.Icc R (2 * R), (1 / (q.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars q,
              ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ (1 / (R : ℝ)) *
            ∑ q ∈ Finset.Icc R (2 * R), ((q : ℝ) / (q.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars q,
                ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                  (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro q hq
          rw [Finset.mem_Icc] at hq
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
          have hRq : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
          have hinv : (1 / (q : ℝ)) ≤ (1 / (R : ℝ)) := one_div_le_one_div_of_le hR_pos hRq
          have hwt : (1 / (q.totient : ℝ)) ≤ (1 / (R : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
            have hid : (1 / (q.totient : ℝ)) = (1 / (q : ℝ)) * ((q : ℝ) / (q.totient : ℝ)) := by
              field_simp [ne_of_gt hq_pos]
            rw [hid]
            exact mul_le_mul_of_nonneg_right hinv (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          calc (1 / (q.totient : ℝ)) *
                  ∑ χ ∈ MultLargeSieve.primitiveChars q,
                    ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                      (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖
              ≤ ((1 / (R : ℝ)) * ((q : ℝ) / (q.totient : ℝ))) *
                  ∑ χ ∈ MultLargeSieve.primitiveChars q,
                    ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                      (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ :=
                mul_le_mul_of_nonneg_right hwt (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            _ = (1 / (R : ℝ)) * (((q : ℝ) / (q.totient : ℝ)) *
                  ∑ χ ∈ MultLargeSieve.primitiveChars q,
                    ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
                      (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖) := by ring
  have hls := dyadic_bilinear_ls_bound_l2 hR (by omega : R ≤ 2 * R) hM hA hB hα hβ
  have hsq1 :
      Real.sqrt ((Real.pi * (2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M : ℝ)) ≤
        Real.sqrt (2 * Real.pi) * (M : ℝ) + 2 * (R : ℝ) * Real.sqrt (M : ℝ) := by
    have hrew : (Real.pi * (2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M : ℝ) =
        2 * Real.pi * (M : ℝ) ^ 2 + (2 * (R : ℝ)) ^ 2 * (M : ℝ) := by push_cast; ring
    rw [hrew]
    calc Real.sqrt (2 * Real.pi * (M : ℝ) ^ 2 + (2 * (R : ℝ)) ^ 2 * (M : ℝ))
        ≤ Real.sqrt (2 * Real.pi * (M : ℝ) ^ 2) + Real.sqrt ((2 * (R : ℝ)) ^ 2 * (M : ℝ)) :=
          sqrt_add_le (by positivity) (by positivity)
      _ = Real.sqrt (2 * Real.pi) * Real.sqrt ((M : ℝ) ^ 2) +
            Real.sqrt ((2 * (R : ℝ)) ^ 2) * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
            Real.sqrt_mul (sq_nonneg (2 * (R : ℝ)))]
      _ = Real.sqrt (2 * Real.pi) * (M : ℝ) + 2 * (R : ℝ) * Real.sqrt (M : ℝ) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg M), Real.sqrt_sq (by positivity)]
  have hsq2 :
      Real.sqrt ((Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ)) ≤
        Real.sqrt Real.pi * (N : ℝ) + 2 * (R : ℝ) * Real.sqrt (N : ℝ) := by
    have hrew : (Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ) =
        Real.pi * (N : ℝ) ^ 2 + (2 * (R : ℝ)) ^ 2 * (N : ℝ) := by push_cast; ring
    rw [hrew]
    calc Real.sqrt (Real.pi * (N : ℝ) ^ 2 + (2 * (R : ℝ)) ^ 2 * (N : ℝ))
        ≤ Real.sqrt (Real.pi * (N : ℝ) ^ 2) + Real.sqrt ((2 * (R : ℝ)) ^ 2 * (N : ℝ)) :=
          sqrt_add_le (by positivity) (by positivity)
      _ = Real.sqrt Real.pi * Real.sqrt ((N : ℝ) ^ 2) +
            Real.sqrt ((2 * (R : ℝ)) ^ 2) * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      _ = Real.sqrt Real.pi * (N : ℝ) + 2 * (R : ℝ) * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg N), Real.sqrt_sq (by positivity)]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hc1 : Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi ≤ 6 := by
    rw [← Real.sqrt_mul (by positivity), show (6 : ℝ) = Real.sqrt 36 by norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hc2 : 2 * Real.sqrt (2 * Real.pi) ≤ 6 := by
    have h3 : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hc3 : 2 * Real.sqrt Real.pi ≤ 6 := by
    have h3 : Real.sqrt Real.pi ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have ht1 : ((M : ℝ) * (N : ℝ)) / (R : ℝ) ≤ (x : ℝ) / (R : ℝ) :=
    div_le_div_of_nonneg_right hMN_le hR_pos.le
  have ht2 : (M : ℝ) * Real.sqrt (N : ℝ) ≤ Real.sqrt ((x : ℝ) * (M : ℝ)) := by
    calc (M : ℝ) * Real.sqrt (N : ℝ)
        = Real.sqrt ((M : ℝ) ^ 2) * Real.sqrt (N : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg M)]
      _ = Real.sqrt ((M : ℝ) ^ 2 * (N : ℝ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt ((x : ℝ) * (M : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
  have ht3 : Real.sqrt (M : ℝ) * (N : ℝ) ≤ (x : ℝ) / Real.sqrt (M : ℝ) := by
    have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    rw [le_div_iff₀ hsM_pos]
    calc Real.sqrt (M : ℝ) * (N : ℝ) * Real.sqrt (M : ℝ)
        = (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) * (N : ℝ) := by ring
      _ = (M : ℝ) * (N : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg M)]
      _ ≤ (x : ℝ) := hMN_le
  have ht4 : Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * (R : ℝ) ≤ Real.sqrt (x : ℝ) * (R : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hMN_le) hR_pos.le
  have hprod :
      (1 / (R : ℝ)) *
          (Real.sqrt ((Real.pi * (2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M : ℝ)) *
            Real.sqrt ((Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ))) ≤
        6 * ((x : ℝ) / (R : ℝ) + Real.sqrt (x : ℝ) * (R : ℝ) +
          (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by
    calc (1 / (R : ℝ)) *
            (Real.sqrt ((Real.pi * (2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M : ℝ)) *
              Real.sqrt ((Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ)))
        ≤ (1 / (R : ℝ)) *
            ((Real.sqrt (2 * Real.pi) * (M : ℝ) + 2 * (R : ℝ) * Real.sqrt (M : ℝ)) *
              (Real.sqrt Real.pi * (N : ℝ) + 2 * (R : ℝ) * Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity))
            (by positivity)
      _ = (Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi) * (((M : ℝ) * (N : ℝ)) / (R : ℝ)) +
            (2 * Real.sqrt (2 * Real.pi)) * ((M : ℝ) * Real.sqrt (N : ℝ)) +
            (2 * Real.sqrt Real.pi) * (Real.sqrt (M : ℝ) * (N : ℝ)) +
            4 * (Real.sqrt (M : ℝ) * Real.sqrt (N : ℝ) * (R : ℝ)) := by
          field_simp [ne_of_gt hR_pos]; ring
      _ ≤ 6 * ((x : ℝ) / (R : ℝ)) + 6 * Real.sqrt ((x : ℝ) * (M : ℝ)) +
            6 * ((x : ℝ) / Real.sqrt (M : ℝ)) + 6 * (Real.sqrt (x : ℝ) * (R : ℝ)) := by
          have h1 := mul_le_mul hc1 ht1 (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
          have h2 := mul_le_mul hc2 ht2 (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
          have h3 := mul_le_mul hc3 ht3 (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
          have h4 := mul_le_mul (by norm_num : (4 : ℝ) ≤ 6) ht4 (by positivity) (by norm_num : (0 : ℝ) ≤ 6)
          linarith
      _ = 6 * ((x : ℝ) / (R : ℝ) + Real.sqrt (x : ℝ) * (R : ℝ) +
            (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by ring
  calc ∑ q ∈ Finset.Ico R (2 * R), (1 / (q.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars q,
            ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
              (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖
      ≤ (1 / (R : ℝ)) *
          (A * B *
            Real.sqrt ((Real.pi * (2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M : ℝ)) *
            Real.sqrt ((Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ))) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hls (by positivity))
    _ = A * B * ((1 / (R : ℝ)) *
          (Real.sqrt ((Real.pi * (2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M : ℝ)) *
            Real.sqrt ((Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ)))) := by ring
    _ ≤ A * B * (6 * ((x : ℝ) / (R : ℝ) + Real.sqrt (x : ℝ) * (R : ℝ) +
          (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hA hB)
    _ = 6 * A * B *
          ((x : ℝ) / (R : ℝ) + Real.sqrt (x : ℝ) * (R : ℝ) +
            (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by ring

/-- `L²`-norm version of `VaughanBVComplete.sum_dyadic_R_bv_bound`. -/
theorem sum_dyadic_R_bv_bound_l2 {Q₀ Q M x : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q) (hM : 1 ≤ M)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {α β : ℕ → ℂ}
    (hα : ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 ≤ (M : ℝ) * A ^ 2)
    (hβ : ∑ n ∈ Finset.Ioc 0 (x / M), ‖β n‖ ^ 2 ≤ ((x / M : ℕ) : ℝ) * B ^ 2) :
    ∑ q ∈ Finset.Icc Q₀ Q, (1 / (q.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars q,
          ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
            (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖ ≤
      12 * A * B *
        ((x : ℝ) / (Q₀ : ℝ) + Real.sqrt (x : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ)))) := by
  set K : ℕ := Nat.log 2 (Q / Q₀)
  set f : ℕ → ℝ := fun q => (1 / (q.totient : ℝ)) *
    ∑ χ ∈ MultLargeSieve.primitiveChars q,
      ‖(∑ m ∈ Finset.Ioc M (2 * M), α m * χ m) *
        (∑ n ∈ Finset.Ioc 0 (x / M), β n * χ n)‖
  have hf_nn : ∀ q, 0 ≤ f q := fun q =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcover : Finset.Icc Q₀ Q ⊆
      (Finset.range (K + 1)).biUnion (fun j => Finset.Ico (Q₀ * 2 ^ j) (2 * (Q₀ * 2 ^ j))) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    set j : ℕ := Nat.log 2 (q / Q₀)
    have hq_div_pos : 0 < q / Q₀ := Nat.div_pos hq.1 (by omega)
    have hj_le_K : j ≤ K := Nat.log_mono_right (Nat.div_le_div_right hq.2)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · calc Q₀ * 2 ^ j ≤ Q₀ * (q / Q₀) := Nat.mul_le_mul_left Q₀ (Nat.pow_log_le_self 2 hq_div_pos.ne')
        _ ≤ q := Nat.mul_div_le q Q₀
    · have hlt : q / Q₀ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (q / Q₀)
      have hq_lt : q < Q₀ * (q / Q₀ + 1) := Nat.lt_mul_div_succ q (by omega)
      have hmul : Q₀ * (q / Q₀ + 1) ≤ Q₀ * 2 ^ (j + 1) := Nat.mul_le_mul_left Q₀ (by omega)
      have h2 : Q₀ * 2 ^ (j + 1) = 2 * (Q₀ * 2 ^ j) := by rw [pow_succ]; ring
      omega
  have hdyad :
      ∑ q ∈ Finset.Icc Q₀ Q, f q ≤
        ∑ j ∈ Finset.range (K + 1),
          6 * A * B *
            ((x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) + Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) +
              (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by
    calc ∑ q ∈ Finset.Icc Q₀ Q, f q
        ≤ ∑ q ∈ (Finset.range (K + 1)).biUnion
              (fun j => Finset.Ico (Q₀ * 2 ^ j) (2 * (Q₀ * 2 ^ j))), f q :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun q _ _ => hf_nn q)
      _ ≤ ∑ j ∈ Finset.range (K + 1), ∑ q ∈ Finset.Ico (Q₀ * 2 ^ j) (2 * (Q₀ * 2 ^ j)), f q :=
          sum_biUnion_le_of_nonneg _ _ f hf_nn
      _ ≤ ∑ j ∈ Finset.range (K + 1),
            6 * A * B *
              ((x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) + Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) +
                (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by
          apply Finset.sum_le_sum; intro j _
          have hRj : 1 ≤ Q₀ * 2 ^ j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (by positivity))
          exact dyadic_bilinear_bv_bound_Ico_l2 hRj hM hA hB hα hβ
  have hsum1 :
      ∑ j ∈ Finset.range (K + 1), (x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) ≤ 2 * ((x : ℝ) / (Q₀ : ℝ)) := by
    have hrew :
        ∑ j ∈ Finset.range (K + 1), (x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) =
          ((x : ℝ) / (Q₀ : ℝ)) * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      push_cast; rw [one_div_pow]; ring
    rw [hrew, geom_sum_half_eq]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
    have hxQ : 0 ≤ (x : ℝ) / (Q₀ : ℝ) := by positivity
    nlinarith
  have hsum2 :
      ∑ j ∈ Finset.range (K + 1), Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) ≤
        2 * (Real.sqrt (x : ℝ) * (Q : ℝ)) := by
    have hrew :
        ∑ j ∈ Finset.range (K + 1), Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) =
          Real.sqrt (x : ℝ) * (Q₀ : ℝ) * ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; push_cast; ring
    rw [hrew, geom_sum_two_eq]
    have hQdiv_pos : 0 < Q / Q₀ := Nat.div_pos hQ (by omega)
    have hpow_nat : Q₀ * 2 ^ K ≤ Q :=
      le_trans (Nat.mul_le_mul_left Q₀ (Nat.pow_log_le_self 2 hQdiv_pos.ne')) (Nat.mul_div_le Q Q₀)
    have hpow_real : (Q₀ : ℝ) * (2 : ℝ) ^ K ≤ (Q : ℝ) := by
      have h : ((Q₀ * 2 ^ K : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hpow_nat
      push_cast at h; exact h
    have hstep : (Q₀ : ℝ) * ((2 : ℝ) ^ (K + 1) - 1) ≤ 2 * (Q : ℝ) := by
      rw [pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) Q₀]
    calc Real.sqrt (x : ℝ) * (Q₀ : ℝ) * ((2 : ℝ) ^ (K + 1) - 1)
        = Real.sqrt (x : ℝ) * ((Q₀ : ℝ) * ((2 : ℝ) ^ (K + 1) - 1)) := by ring
      _ ≤ Real.sqrt (x : ℝ) * (2 * (Q : ℝ)) := mul_le_mul_of_nonneg_left hstep (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (x : ℝ) * (Q : ℝ)) := by ring
  have hsum3 :
      ∑ _j ∈ Finset.range (K + 1),
          ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) ≤
        ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
          ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_le : K ≤ Nat.log 2 Q := Nat.log_mono_right (Nat.div_le_self Q Q₀)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K + 1 ≤ Nat.log 2 Q + 1))
      (by positivity)
  have hinner :
      ∑ j ∈ Finset.range (K + 1),
          ((x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) + Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) +
            (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) ≤
        2 * ((x : ℝ) / (Q₀ : ℝ) + Real.sqrt (x : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ)))) := by
    have hsplit :
        ∑ j ∈ Finset.range (K + 1),
            ((x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) + Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) +
              (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) =
          (∑ j ∈ Finset.range (K + 1), (x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ)) +
          (∑ j ∈ Finset.range (K + 1), Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ)) +
          (∑ _j ∈ Finset.range (K + 1),
            ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ)))) := by
      simp_rw [add_assoc]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit]
    have hnn3 : 0 ≤ ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
        ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by positivity
    linarith
  calc ∑ q ∈ Finset.Icc Q₀ Q, f q
      ≤ (6 * A * B) * ∑ j ∈ Finset.range (K + 1),
          ((x : ℝ) / ((Q₀ * 2 ^ j : ℕ) : ℝ) + Real.sqrt (x : ℝ) * ((Q₀ * 2 ^ j : ℕ) : ℝ) +
            (x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))) := by
        rw [Finset.mul_sum]; exact hdyad
    _ ≤ (6 * A * B) * (2 * ((x : ℝ) / (Q₀ : ℝ) + Real.sqrt (x : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ))))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 12 * A * B *
          ((x : ℝ) / (Q₀ : ℝ) + Real.sqrt (x : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((x : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((x : ℝ) * (M : ℝ)))) := by ring

/-! ### Part 2: Exact Finite DFT Separation of `m * n ≤ N` & Coupled Bilinear BV Bound -/

/-- Discretized logarithm map `n ↦ ⌊4(N+1) log n⌋`. -/
noncomputable def logDisc (N n : ℕ) : ℕ :=
  Nat.floor ((4 * (N + 1) : ℝ) * Real.log (n : ℝ))

/-- Exact equivalence `m * n ≤ N ↔ logDisc N m + logDisc N n ≤ logDisc N N` for `1 ≤ m, n ≤ N`. -/
lemma logDisc_add_le_iff {N m n : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) :
    m * n ≤ N ↔ logDisc N m + logDisc N n ≤ logDisc N N := by
  have hL_pos : (0 : ℝ) < (4 * (N + 1) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_nn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (m : ℝ) :=
    mul_nonneg hL_pos.le (Real.log_nonneg (by exact_mod_cast hm1))
  have hlogn_nn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg hL_pos.le (Real.log_nonneg (by exact_mod_cast hn1))
  have hlogN_nn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (N : ℝ) :=
    mul_nonneg hL_pos.le (Real.log_nonneg (by exact_mod_cast hN))
  constructor
  · intro hmn
    have hlog_mul : Real.log ((m * n : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hm_pos) (ne_of_gt hn_pos)] at hlog_mul
    have hfl_m : (logDisc N m : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (m : ℝ) :=
      Nat.floor_le hlogm_nn
    have hfl_n : (logDisc N n : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (n : ℝ) :=
      Nat.floor_le hlogn_nn
    have hsum_le : ((logDisc N m + logDisc N n : ℕ) : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (N : ℝ) := by
      push_cast; nlinarith
    exact Nat.le_floor hsum_le
  · intro hle
    by_contra hgt
    have hmn_ge : N + 1 ≤ m * n := by omega
    have hlog_ge : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((m * n : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn_ge)
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hm_pos) (ne_of_gt hn_pos)] at hlog_ge
    -- log (N + 1) - log N ≥ 1 / (N + 1) via log(N / (N + 1)) ≤ N / (N + 1) - 1
    have hgap : (1 : ℝ) / ((N : ℝ) + 1) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN_pos hN1_pos)
      rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt hN1_pos)] at h1
      have hsub : (N : ℝ) / ((N : ℝ) + 1) - 1 = -(1 / ((N : ℝ) + 1)) := by
        field_simp [ne_of_gt hN1_pos]; ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hfl_m : (4 * (N + 1) : ℝ) * Real.log (m : ℝ) - 1 < (logDisc N m : ℝ) := by
      simp only [logDisc]; linarith [Nat.lt_floor_add_one ((4 * (N + 1) : ℝ) * Real.log (m : ℝ))]
    have hfl_n : (4 * (N + 1) : ℝ) * Real.log (n : ℝ) - 1 < (logDisc N n : ℝ) := by
      simp only [logDisc]; linarith [Nat.lt_floor_add_one ((4 * (N + 1) : ℝ) * Real.log (n : ℝ))]
    have hfl_N : (logDisc N N : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (N : ℝ) :=
      Nat.floor_le hlogN_nn
    have hle_real : (logDisc N m : ℝ) + (logDisc N n : ℝ) ≤ (logDisc N N : ℝ) := by
      exact_mod_cast hle
    have hmul_gap : (4 : ℝ) ≤ (4 * (N + 1) : ℝ) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) := by
      have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      calc (4 : ℝ) = (4 * ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) := by field_simp [hN1_ne]
        _ ≤ (4 * ((N : ℝ) + 1)) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = (4 * (N + 1) : ℝ) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) := by push_cast; ring
    nlinarith

/-- Discrete Fourier coefficient of the indicator `1_{[0, T]}` on `ℤ / P ℤ`. -/
noncomputable def dftCoeff (P T k : ℕ) : ℂ :=
  (1 / (P : ℂ)) * ∑ j ∈ Finset.range (T + 1),
    Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ))))

/-- Exact finite DFT inversion of `1_{[0, T]}` on `{0, ..., P - 1}`. -/
lemma dft_indicator_eq {P T x : ℕ} (hP : 2 ≤ P) (hTP : T < P) (hxP : x < P) :
    (if x ≤ T then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.range P,
        dftCoeff P T k * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (x : ℝ) / (P : ℝ))) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hswap :
      ∑ k ∈ Finset.range P,
          dftCoeff P T k * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (x : ℝ) / (P : ℝ))) =
        (1 / (P : ℂ)) * ∑ j ∈ Finset.range (T + 1),
          ∑ k ∈ Finset.range P,
            Complex.exp (2 * Real.pi * Complex.I * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))) ^ k := by
    calc ∑ k ∈ Finset.range P,
            dftCoeff P T k * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (x : ℝ) / (P : ℝ)))
        = ∑ k ∈ Finset.range P, (1 / (P : ℂ)) *
            ((∑ j ∈ Finset.range (T + 1),
              Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ))))) *
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (x : ℝ) / (P : ℝ)))) := by
          apply Finset.sum_congr rfl; intro k _; simp only [dftCoeff]; ring
      _ = (1 / (P : ℂ)) * ∑ k ∈ Finset.range P,
            ((∑ j ∈ Finset.range (T + 1),
              Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ))))) *
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (x : ℝ) / (P : ℝ)))) :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / (P : ℂ)) * ∑ k ∈ Finset.range P, ∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))) ^ k := by
          congr 1; apply Finset.sum_congr rfl; intro k _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [← Complex.exp_add, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
      _ = (1 / (P : ℂ)) * ∑ j ∈ Finset.range (T + 1), ∑ k ∈ Finset.range P,
            Complex.exp (2 * Real.pi * Complex.I * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))) ^ k := by
          congr 1; exact Finset.sum_comm
  rw [hswap]
  have horth : ∀ j ∈ Finset.range (T + 1),
      ∑ k ∈ Finset.range P,
        Complex.exp (2 * Real.pi * Complex.I * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))) ^ k =
      if x = j then (P : ℂ) else 0 := by
    intro j hj
    have hjP : j < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hTP
    split_ifs with hxj
    · subst hxj
      simp
    · set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ)))
      have hzP : z ^ P = 1 := by
        simp only [z, ← Complex.exp_nat_mul]
        have harg : (P : ℂ) * (2 * Real.pi * Complex.I * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))) =
            (((x : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hP_ne]
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((x : ℤ) - (j : ℤ))
      have hz1 : z ≠ 1 := by
        intro heq
        have h1sub : ‖1 - z‖ = 0 := by rw [heq, sub_self, norm_zero]
        have hsin := PolyaVinogradov.norm_one_sub_exp_two_pi_I (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))
        rw [Complex.ofReal_div] at hsin
        have hsin0 : Real.sin (Real.pi * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ))) = 0 := by
          have : 2 * |Real.sin (Real.pi * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ)))| = 0 := by
            linarith [h1sub, hsin]
          exact abs_eq_zero.mp (by linarith)
        rcases lt_or_gt_of_ne hxj with hlt | hgt
        · have hpos : 0 < ((j : ℝ) - (x : ℝ)) / (P : ℝ) := by
            apply div_pos _ hP_pos
            have : (x : ℝ) < (j : ℝ) := by exact_mod_cast hlt
            linarith
          have hlt1 : ((j : ℝ) - (x : ℝ)) / (P : ℝ) < 1 := (div_lt_one hP_pos).mpr (by
            have : (j : ℝ) < (P : ℝ) := by exact_mod_cast hjP
            linarith [Nat.cast_nonneg (α := ℝ) x])
          have hsin_pos : 0 < Real.sin (Real.pi * (((j : ℝ) - (x : ℝ)) / (P : ℝ))) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
          have hneg : Real.pi * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ)) =
              -(Real.pi * (((j : ℝ) - (x : ℝ)) / (P : ℝ))) := by push_cast; ring
          rw [hneg, Real.sin_neg] at hsin0
          linarith
        · have hpos : 0 < ((x : ℝ) - (j : ℝ)) / (P : ℝ) := by
            apply div_pos _ hP_pos
            have : (j : ℝ) < (x : ℝ) := by exact_mod_cast hgt
            linarith
          have hlt1 : ((x : ℝ) - (j : ℝ)) / (P : ℝ) < 1 := (div_lt_one hP_pos).mpr (by
            have : (x : ℝ) < (P : ℝ) := by exact_mod_cast hxP
            linarith [Nat.cast_nonneg (α := ℝ) j])
          have hsin_pos : 0 < Real.sin (Real.pi * (((x : ℝ) - (j : ℝ)) / (P : ℝ))) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
          have heq' : Real.pi * (((x : ℤ) - (j : ℤ) : ℝ) / (P : ℝ)) =
              Real.pi * (((x : ℝ) - (j : ℝ)) / (P : ℝ)) := by push_cast; ring
          rw [heq'] at hsin0
          linarith
      have hgeom : (∑ k ∈ Finset.range P, z ^ k) * (z - 1) = z ^ P - 1 := geom_sum_mul z P
      rw [hzP, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz1)
  rw [Finset.sum_congr rfl horth]
  by_cases hxT : x ≤ T
  · rw [if_pos hxT, Finset.sum_ite_eq (Finset.range (T + 1)) x (fun _ => (P : ℂ)),
      if_pos (Finset.mem_range.mpr (by omega))]
    field_simp [hP_ne]
  · rw [if_neg hxT, Finset.sum_ite_eq (Finset.range (T + 1)) x (fun _ => (P : ℂ)),
      if_neg (by simp; omega), mul_zero]

/-- `ℓ¹` bound on the DFT coefficients: `∑_{k < P} ‖dftCoeff P T k‖ ≤ log P + 3`. -/
lemma sum_norm_dftCoeff_le {P T : ℕ} (hP : 2 ≤ P) (hTP : T < P) :
    ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ ≤ Real.log (P : ℝ) + 3 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.range P = insert 0 (Finset.Ico 1 P) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  -- k = 0 term
  have hk0 : ‖dftCoeff P T 0‖ ≤ 1 := by
    have hsum0 : ∑ j ∈ Finset.range (T + 1),
        Complex.exp (-(2 * Real.pi * Complex.I * (((0 : ℕ) : ℝ) * (j : ℝ) / (P : ℝ)))) =
        ((T + 1 : ℕ) : ℂ) := by simp
    rw [dftCoeff, hsum0, norm_mul, one_div, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      inv_mul_eq_div, div_le_one hP_pos]
    exact_mod_cast (by omega : T + 1 ≤ P)
  -- 1 ≤ k < P terms
  have hk_pos : ∀ k ∈ Finset.Ico 1 P,
      ‖dftCoeff P T k‖ ≤ 1 / (P : ℝ) + 1 / (2 * (min k (P - k) : ℝ)) := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have hconj :
        ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ))))‖ =
          ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ := by
      rw [← Complex.norm_conj, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀]
      ring
    have hrange_split : Finset.range (T + 1) = insert 0 (Finset.Ioc 0 T) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hsum_le :
        ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ ≤
          1 + (P : ℝ) / (2 * (min k (P - k) : ℝ)) := by
      rw [hrange_split, Finset.sum_insert (by simp)]
      have h0 : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ))) = 1 := by simp
      rw [h0]
      have hgeom := PolyaVinogradov.norm_sum_exp_Ioc_le hP hk_mem.1 hk_mem.2 T
      calc ‖(1 : ℂ) + ∑ j ∈ Finset.Ioc 0 T,
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ j ∈ Finset.Ioc 0 T,
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ :=
            norm_add_le _ _
        _ ≤ 1 + (P : ℝ) / (2 * (min k (P - k) : ℝ)) := by
            rw [norm_one]; linarith [hgeom.1.trans hgeom.2]
    rw [dftCoeff, norm_mul, one_div (P : ℂ), norm_inv, Complex.norm_natCast, hconj, inv_mul_eq_div]
    calc ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ / (P : ℝ)
        ≤ (1 + (P : ℝ) / (2 * (min k (P - k) : ℝ))) / (P : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hP_pos.le
      _ = 1 / (P : ℝ) + 1 / (2 * (min k (P - k) : ℝ)) := by
          have hP_ne : (P : ℝ) ≠ 0 := ne_of_gt hP_pos
          field_simp [hP_ne]
  have hsum_Ico :
      ∑ k ∈ Finset.Ico 1 P, ‖dftCoeff P T k‖ ≤ 1 + (Real.log (P : ℝ) + 1) := by
    calc ∑ k ∈ Finset.Ico 1 P, ‖dftCoeff P T k‖
        ≤ ∑ k ∈ Finset.Ico 1 P, (1 / (P : ℝ) + 1 / (2 * (min k (P - k) : ℝ))) :=
          Finset.sum_le_sum hk_pos
      _ = (∑ _k ∈ Finset.Ico 1 P, (1 / (P : ℝ))) +
            ∑ k ∈ Finset.Ico 1 P, (1 / (2 * (min k (P - k) : ℝ))) := Finset.sum_add_distrib
      _ ≤ 1 + (Real.log (P : ℝ) + 1) := by
          have h1 : ∑ _k ∈ Finset.Ico 1 P, (1 / (P : ℝ)) ≤ 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, div_le_one hP_pos]
            exact_mod_cast (by omega : P - 1 ≤ P)
          have h2 := PolyaVinogradov.sum_inv_two_min_le_log_add_one hP
          linarith
  linarith

/-- **Coupled Bilinear Bombieri–Vinogradov Bound (with `m * n ≤ N` separated via exact finite DFT)**.
Covers `a ∈ Ioc U M_max` by dyadic blocks `M = U * 2^j`, separates `a * m ≤ N` via `dft_indicator_eq`,
and applies `sum_dyadic_R_bv_bound_l2` with only a single `O(log N)` DFT factor. -/
theorem coupled_bilinear_bv_bound
    {Q₀ Q U M_max N : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q)
    (hU : 1 ≤ U) (hUM : U ≤ M_max) (hMN : M_max ≤ N) (hN : 2 ≤ N)
    {α β : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ M, U ≤ M → M ≤ M_max →
      ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 ≤ (M : ℝ) * A ^ 2)
    (hβ : ∀ n, ‖β n‖ ≤ B) :
    ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a), α a * β m * χ a * χ m‖ ≤
      12 * A * B * ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * (2 * Real.log ((N : ℝ) + 2) + 6) *
        ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by
  set T : ℕ := logDisc N N
  set P : ℕ := 2 * T + 2
  have hP : 2 ≤ P := by omega
  have hTP : T < P := by omega
  -- Bound log P + 3 ≤ 2 * log(N + 2) + 6
  have hlogP_le : Real.log (P : ℝ) + 3 ≤ 2 * Real.log ((N : ℝ) + 2) + 6 := by
    have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega : 0 < N))
      linarith
    have hT_le : (T : ℝ) ≤ 4 * ((N : ℝ) + 1) * (N : ℝ) := by
      have hnn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
      have hfl := Nat.floor_le hnn
      have hcast : (4 * (N + 1) : ℝ) * Real.log (N : ℝ) ≤ 4 * ((N : ℝ) + 1) * (N : ℝ) := by
        push_cast; nlinarith
      exact le_trans hfl hcast
    have hP_le : (P : ℝ) ≤ 10 * ((N : ℝ) + 2) ^ 2 := by
      simp only [P]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hlog10 : Real.log 10 ≤ 3 := by
      have h10 : (10 : ℝ) ≤ Real.exp 3 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hpow : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        rw [h3]; linarith [show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
      have := Real.log_le_log (by norm_num) h10
      rwa [Real.log_exp] at this
    have hlogP : Real.log (P : ℝ) ≤ Real.log (10 * ((N : ℝ) + 2) ^ 2) :=
      Real.log_le_log (by positivity) hP_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlogP
    push_cast at hlogP
    linarith
  -- Step 1: Single dyadic block (M, 2M] bound via DFT separation
  have hblock : ∀ M : ℕ, U ≤ M → M ≤ M_max →
      ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a),
                (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ ≤
        12 * A * B * (Real.log (P : ℝ) + 3) *
          ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by
    intro M hUM_le hMM_le
    have hM1 : 1 ≤ M := le_trans hU hUM_le
    set α_cut : ℕ → ℂ := fun a => if a ≤ M_max then α a else 0
    -- Rewrite coupled sum via exact DFT indicator
    have hdft_eq : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
        ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m =
          ∑ k ∈ Finset.range P, dftCoeff P T k *
            ((∑ a ∈ Finset.Ioc M (2 * M),
                (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
             (∑ m ∈ Finset.Ioc 0 (N / M),
                (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)) := by
      intro r χ
      -- First extend inner sum from Ioc 0 (N / a) to Ioc 0 (N / M) with indicator 1_{a * m ≤ N}
      have hext :
          ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m =
            ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              (if a * m ≤ N then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) := by
        apply Finset.sum_congr rfl; intro a ha
        have haM : M < a := (Finset.mem_Ioc.mp ha).1
        have hsub : Finset.Ioc 0 (N / a) ⊆ Finset.Ioc 0 (N / M) := by
          intro m hm; simp only [Finset.mem_Ioc] at hm ⊢
          exact ⟨hm.1, le_trans hm.2 (Nat.div_le_div_left (le_of_lt haM) (by omega))⟩
        calc ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m
            = ∑ m ∈ Finset.Ioc 0 (N / a),
                (if a * m ≤ N then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) := by
              apply Finset.sum_congr rfl; intro m hm
              have hm_le : m ≤ N / a := (Finset.mem_Ioc.mp hm).2
              have ham : a * m ≤ N := le_trans (Nat.mul_le_mul_left a hm_le) (Nat.mul_div_le N a)
              rw [if_pos ham, one_mul]
          _ = ∑ m ∈ Finset.Ioc 0 (N / M),
                (if a * m ≤ N then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) := by
              apply Finset.sum_subset hsub
              intro m hm hnot
              simp only [Finset.mem_Ioc] at hm hnot
              have hgt : ¬ a * m ≤ N := by
                intro hle
                have : m ≤ N / a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rwa [mul_comm])
                exact hnot ⟨hm.1, this⟩
              rw [if_neg hgt, zero_mul]
      rw [hext]
      -- Replace 1_{a * m ≤ N} by DFT sum for terms with a ≤ M_max (terms with a > M_max have α_cut a = 0)
      have hterm_dft : ∀ a ∈ Finset.Ioc M (2 * M), ∀ m ∈ Finset.Ioc 0 (N / M),
          (if a * m ≤ N then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) =
            ∑ k ∈ Finset.range P, dftCoeff P T k *
              ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
               (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) := by
        intro a ha m hm
        by_cases ha_le : a ≤ M_max
        · have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have haN : a ≤ N := le_trans ha_le hMN
          have hmN : m ≤ N := le_trans (Finset.mem_Ioc.mp hm).2 (Nat.div_le_self N M)
          have hda : logDisc N a ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by exact_mod_cast haN)) (by positivity))
          have hdm : logDisc N m ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by exact_mod_cast hmN)) (by positivity))
          have hxP : logDisc N a + logDisc N m < P := by omega
          have hiff := logDisc_add_le_iff (by omega : 1 ≤ N) ha1 hm1
          have hind : (if a * m ≤ N then (1 : ℂ) else 0) =
              if logDisc N a + logDisc N m ≤ T then (1 : ℂ) else 0 := by
            simp only [hiff, T]
          rw [hind, dft_indicator_eq hP hTP hxP, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          have hexp :
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((logDisc N a + logDisc N m : ℕ) : ℝ) / (P : ℝ))) =
                Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) *
                Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
        · simp only [α_cut, if_neg ha_le, zero_mul, mul_zero, Finset.sum_const_zero]
      calc ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              (if a * m ≤ N then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m)
          = ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              ∑ k ∈ Finset.range P, dftCoeff P T k *
                ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
                 (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) := by
            apply Finset.sum_congr rfl; intro a ha
            exact Finset.sum_congr rfl fun m hm => hterm_dft a ha m hm
        _ = ∑ a ∈ Finset.Ioc M (2 * M), ∑ k ∈ Finset.range P, ∑ m ∈ Finset.Ioc 0 (N / M),
              dftCoeff P T k *
                ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
                 (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range P, ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              dftCoeff P T k *
                ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
                 (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range P, dftCoeff P T k *
              ((∑ a ∈ Finset.Ioc M (2 * M),
                  (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
               (∑ m ∈ Finset.Ioc 0 (N / M),
                  (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum, Finset.mul_sum]
    -- Apply triangle inequality and sum_dyadic_R_bv_bound_l2 for each k ∈ range P
    have htri :
        ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m‖ ≤
          ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ *
            ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖(∑ a ∈ Finset.Ioc M (2 * M),
                    (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                 (∑ m ∈ Finset.Ioc 0 (N / M),
                    (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ := by
      have hpt : ∀ r ∈ Finset.Icc Q₀ Q,
          (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m‖ ≤
          ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ *
            ((1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖(∑ a ∈ Finset.Ioc M (2 * M),
                    (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                 (∑ m ∈ Finset.Ioc 0 (N / M),
                    (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖) := by
        intro r _
        calc (1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r,
                  ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m‖
            ≤ (1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r, ∑ k ∈ Finset.range P,
                  ‖dftCoeff P T k‖ *
                    ‖(∑ a ∈ Finset.Ioc M (2 * M),
                        (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                     (∑ m ∈ Finset.Ioc 0 (N / M),
                        (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum; intro χ _
              rw [hdft_eq r χ]
              exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_mul])
          _ = ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ *
                ((1 / (r.totient : ℝ)) *
                  ∑ χ ∈ MultLargeSieve.primitiveChars r,
                    ‖(∑ a ∈ Finset.Ioc M (2 * M),
                        (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                     (∑ m ∈ Finset.Ioc 0 (N / M),
                        (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              rw [← Finset.mul_sum]; ring
      calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m‖
          ≤ ∑ r ∈ Finset.Icc Q₀ Q, ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ *
              ((1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r,
                  ‖(∑ a ∈ Finset.Ioc M (2 * M),
                      (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                   (∑ m ∈ Finset.Ioc 0 (N / M),
                      (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖) :=
            Finset.sum_le_sum hpt
        _ = ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ *
              ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r,
                  ‖(∑ a ∈ Finset.Ioc M (2 * M),
                      (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                   (∑ m ∈ Finset.Ioc 0 (N / M),
                      (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.mul_sum]
    have hnorm_exp : ∀ (k d : ℕ),
        ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (d : ℝ) / (P : ℝ)))‖ = 1 := by
      intro k d
      have harg : 2 * Real.pi * Complex.I * ((k : ℝ) * (d : ℝ) / (P : ℝ)) =
          ((2 * Real.pi * ((k : ℝ) * (d : ℝ) / (P : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hper_k : ∀ k ∈ Finset.range P,
        ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖(∑ a ∈ Finset.Ioc M (2 * M),
                  (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
               (∑ m ∈ Finset.Ioc 0 (N / M),
                  (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ ≤
          12 * A * B *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by
      intro k _
      have hαk : ∑ a ∈ Finset.Ioc M (2 * M),
          ‖α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))‖ ^ 2 ≤
          (M : ℝ) * A ^ 2 := by
        calc ∑ a ∈ Finset.Ioc M (2 * M),
                ‖α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))‖ ^ 2
            ≤ ∑ a ∈ Finset.Ioc M (2 * M), ‖α a‖ ^ 2 := by
              apply Finset.sum_le_sum; intro a _
              rw [norm_mul, hnorm_exp, mul_one]
              simp only [α_cut]
              split_ifs
              · exact le_rfl
              · rw [norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
          _ ≤ (M : ℝ) * A ^ 2 := hα M hUM_le hMM_le
      have hβk : ∑ m ∈ Finset.Ioc 0 (N / M),
          ‖β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))‖ ^ 2 ≤
          ((N / M : ℕ) : ℝ) * B ^ 2 := by
        calc ∑ m ∈ Finset.Ioc 0 (N / M),
                ‖β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))‖ ^ 2
            ≤ ∑ _m ∈ Finset.Ioc 0 (N / M), B ^ 2 := by
              apply Finset.sum_le_sum; intro m _
              rw [norm_mul, hnorm_exp, mul_one]
              exact pow_le_pow_left₀ (norm_nonneg _) (hβ m) 2
          _ = ((N / M : ℕ) : ℝ) * B ^ 2 := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
      have hbv := sum_dyadic_R_bv_bound_l2 hQ₀ hQ hM1 hA hB hαk hβk
      have hUM_sqrt : (N : ℝ) / Real.sqrt (M : ℝ) ≤ (N : ℝ) / Real.sqrt (U : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (Real.sqrt_le_sqrt (by exact_mod_cast hUM_le))
      have hMM_sqrt : Real.sqrt ((N : ℝ) * (M : ℝ)) ≤ Real.sqrt ((N : ℝ) * (M_max : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hMM_le) (Nat.cast_nonneg N))
      have hmono :
          (N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((N : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((N : ℝ) * (M : ℝ))) ≤
            (N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))) := by
        gcongr
      exact le_trans hbv (mul_le_mul_of_nonneg_left hmono (by positivity))
    calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / a), α_cut a * β m * χ a * χ m‖
        ≤ ∑ k ∈ Finset.range P, ‖dftCoeff P T k‖ *
            (12 * A * B *
              ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
                ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                  ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) :=
          le_trans htri (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hper_k k hk) (norm_nonneg _))
      _ = (∑ k ∈ Finset.range P, ‖dftCoeff P T k‖) *
            (12 * A * B *
              ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
                ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                  ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.log (P : ℝ) + 3) *
            (12 * A * B *
              ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
                ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                  ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) :=
          mul_le_mul_of_nonneg_right (sum_norm_dftCoeff_le hP hTP) (by positivity)
      _ = 12 * A * B * (Real.log (P : ℝ) + 3) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by ring
  -- Step 2: Partition Ioc U M_max into dyadic blocks Ioc (U * 2^j) (2 * (U * 2^j))
  set J : ℕ := Nat.log 2 (M_max / U)
  have hpart : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
      ∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a), α a * β m * χ a * χ m =
        ∑ j ∈ Finset.range (J + 1),
          ∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
            ∑ m ∈ Finset.Ioc 0 (N / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m := by
    intro r χ
    have hdisj : (Finset.range (J + 1) : Set ℕ).PairwiseDisjoint
        (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_Ioc] at ha₁ ha₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
          calc 2 * 2 ^ j₁ = 2 ^ (j₁ + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 * (U * 2 ^ j₁) ≤ U * 2 ^ j₂ := by
          calc 2 * (U * 2 ^ j₁) = U * (2 * 2 ^ j₁) := by ring
            _ ≤ U * 2 ^ j₂ := Nat.mul_le_mul_left U hpow
        omega
      · have hpow : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
          calc 2 * 2 ^ j₂ = 2 ^ (j₂ + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 * (U * 2 ^ j₂) ≤ U * 2 ^ j₁ := by
          calc 2 * (U * 2 ^ j₂) = U * (2 * 2 ^ j₂) := by ring
            _ ≤ U * 2 ^ j₁ := Nat.mul_le_mul_left U hpow
        omega
    have hsub : Finset.Ioc U M_max ⊆
        (Finset.range (J + 1)).biUnion (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
      intro a ha
      rw [Finset.mem_Ioc] at ha
      set j : ℕ := Nat.log 2 ((a - 1) / U)
      have ha1_ge : U ≤ a - 1 := by omega
      have hdiv_pos : 0 < (a - 1) / U := Nat.div_pos ha1_ge (by omega)
      have hj_le : j ≤ J := Nat.log_mono_right (Nat.div_le_div_right (by omega : a - 1 ≤ M_max))
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have h1 : U * 2 ^ j ≤ U * ((a - 1) / U) :=
          Nat.mul_le_mul_left U (Nat.pow_log_le_self 2 hdiv_pos.ne')
        have h2 : U * ((a - 1) / U) ≤ a - 1 := Nat.mul_div_le (a - 1) U
        omega
      · have hlt : (a - 1) / U < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
        have h1 : a - 1 < U * ((a - 1) / U + 1) := Nat.lt_mul_div_succ (a - 1) (by omega)
        have h2 : U * ((a - 1) / U + 1) ≤ U * 2 ^ (j + 1) := Nat.mul_le_mul_left U (by omega)
        have h3 : U * 2 ^ (j + 1) = 2 * (U * 2 ^ j) := by rw [pow_succ]; ring
        omega
    rw [← Finset.sum_biUnion hdisj]
    calc ∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a), α a * β m * χ a * χ m
        = ∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a),
            (if a ≤ M_max then α a else 0) * β m * χ a * χ m := by
          apply Finset.sum_congr rfl; intro a ha
          have ha_le : a ≤ M_max := (Finset.mem_Ioc.mp ha).2
          simp only [if_pos ha_le]
      _ = ∑ a ∈ (Finset.range (J + 1)).biUnion (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))),
            ∑ m ∈ Finset.Ioc 0 (N / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m := by
          apply Finset.sum_subset hsub
          intro a ha hnot
          obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp ha
          have haU : U < a := lt_of_le_of_lt (Nat.le_mul_of_pos_right U (by positivity))
            (Finset.mem_Ioc.mp haj).1
          have hgt : ¬ a ≤ M_max := fun hle => hnot (Finset.mem_Ioc.mpr ⟨haU, hle⟩)
          simp only [if_neg hgt, zero_mul, Finset.sum_const_zero]
  -- Sum the dyadic blocks
  have htri_J :
      ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a), α a * β m * χ a * χ m‖ ≤
        ∑ j ∈ Finset.range (J + 1),
          ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
                  ∑ m ∈ Finset.Ioc 0 (N / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ := by
    calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a), α a * β m * χ a * χ m‖
        ≤ ∑ r ∈ Finset.Icc Q₀ Q, ∑ j ∈ Finset.range (J + 1),
            (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
                    ∑ m ∈ Finset.Ioc 0 (N / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ := by
          apply Finset.sum_le_sum; intro r _
          rw [← Finset.mul_sum, ← Finset.sum_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro χ _
          rw [hpart r χ]
          exact norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (J + 1),
            ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
                    ∑ m ∈ Finset.Ioc 0 (N / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ :=
          Finset.sum_comm
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 M_max + 1 : ℕ) : ℝ) := by
    have : J ≤ Nat.log 2 M_max := Nat.log_mono_right (Nat.div_le_self M_max U)
    exact_mod_cast (by omega : J + 1 ≤ Nat.log 2 M_max + 1)
  calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (N / a), α a * β m * χ a * χ m‖
      ≤ ∑ _j ∈ Finset.range (J + 1),
          (12 * A * B * (Real.log (P : ℝ) + 3) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) := by
        refine le_trans htri_J (Finset.sum_le_sum fun j hj => ?_)
        have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hMj_ge : U ≤ U * 2 ^ j := Nat.le_mul_of_pos_right U (Nat.two_pow_pos j)
        have hdiv_pos : 0 < M_max / U := Nat.div_pos hUM (by omega)
        have hMj_le : U * 2 ^ j ≤ M_max := by
          calc U * 2 ^ j ≤ U * 2 ^ J := Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) hj_le)
            _ ≤ U * (M_max / U) := Nat.mul_le_mul_left U (Nat.pow_log_le_self 2 hdiv_pos.ne')
            _ ≤ M_max := Nat.mul_div_le M_max U
        exact hblock (U * 2 ^ j) hMj_ge hMj_le
    _ = ((J + 1 : ℕ) : ℝ) *
          (12 * A * B * (Real.log (P : ℝ) + 3) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 M_max + 1 : ℕ) : ℝ) *
          (12 * A * B * (2 * Real.log ((N : ℝ) + 2) + 6) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) := by
        have hlogP_nn : 0 ≤ Real.log (P : ℝ) + 3 := by
          have : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))
          linarith
        have h4nn : 0 ≤ (N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))) := by positivity
        gcongr
    _ = 12 * A * B * ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * (2 * Real.log ((N : ℝ) + 2) + 6) *
          ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by ring

/-! ### Part 3: Divisor-Squared Sum Bound `∑_{m ≤ X} d(m)^2 ≤ X * (log X + 1)^3` -/

lemma divisors_card_mul_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (d * k).divisors.card ≤ d.divisors.card * k.divisors.card := by
  have hsub : (d * k).divisors ⊆ (d.divisors ×ˢ k.divisors).image (fun p => p.1 * p.2) := by
    intro e he
    rw [Nat.mem_divisors] at he
    set e₁ : ℕ := Nat.gcd e d
    set e₂ : ℕ := e / e₁
    have he₁_dvd_e : e₁ ∣ e := Nat.gcd_dvd_left e d
    have he₁_dvd_d : e₁ ∣ d := Nat.gcd_dvd_right e d
    have he₁_pos : 0 < e₁ := Nat.gcd_pos_of_pos_right e (by omega)
    have he_eq : e₁ * e₂ = e := Nat.mul_div_cancel' he₁_dvd_e
    have hcop : Nat.Coprime e₂ (d / e₁) := by
      have hg := Nat.gcd_div he₁_dvd_e he₁_dvd_d
      rw [Nat.div_self he₁_pos] at hg
      exact hg
    have he₂_dvd_k : e₂ ∣ k := by
      have hdvd : e₁ * e₂ ∣ e₁ * ((d / e₁) * k) := by
        rw [he_eq, ← mul_assoc, Nat.mul_div_cancel' he₁_dvd_d]
        exact he.1
      have hdvd' : e₂ ∣ (d / e₁) * k := (Nat.mul_dvd_mul_iff_left he₁_pos).mp hdvd
      exact hcop.dvd_of_dvd_mul_left hdvd'
    refine Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨he₁_dvd_d, by omega⟩, Nat.mem_divisors.mpr ⟨he₂_dvd_k, by omega⟩⟩, he_eq⟩
  calc (d * k).divisors.card
      ≤ ((d.divisors ×ˢ k.divisors).image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
    _ ≤ (d.divisors ×ˢ k.divisors).card := Finset.card_image_le
    _ = d.divisors.card * k.divisors.card := Finset.card_product _ _

lemma sum_divisors_card_le {Y : ℕ} (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) := by
  have hswap :
      ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) =
        ∑ a ∈ Finset.Icc 1 Y, ((Y / a : ℕ) : ℝ) := by
    have hlhs : ∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) =
        ∑ p ∈ (Finset.Icc 1 Y).sigma (fun k => k.divisors), (1 : ℝ) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro k _
      simp
    have hrhs : ∑ a ∈ Finset.Icc 1 Y, ((Y / a : ℕ) : ℝ) =
        ∑ p ∈ (Finset.Icc 1 Y).sigma (fun a => Finset.Icc 1 (Y / a)), (1 : ℝ) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro a _
      simp [Nat.card_Icc]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have ha_le : a ≤ k := Nat.le_of_dvd (by omega) hp.2.1
      exact ⟨⟨ha_pos, le_trans ha_le hp.1.2⟩, ⟨Nat.div_pos ha_le ha_pos, Nat.div_le_div_right hp.1.2⟩⟩
    · rintro ⟨k₁, a₁⟩ hp₁ ⟨k₂, a₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have ha : a₁ = a₂ := congrArg Sigma.fst heq
      have hq : k₁ / a₁ = k₂ / a₂ := by simpa [ha] using congrArg Sigma.snd heq
      have hk : k₁ = k₂ := by rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, ha]
      subst hk; subst ha; rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨a * b, a⟩, ?_, ?_⟩
      · have hab_le : a * b ≤ Y := le_trans (Nat.mul_le_mul_left a hp.2.2) (Nat.mul_div_le Y a)
        have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
        exact ⟨⟨hab1, hab_le⟩, ⟨dvd_mul_right a b, Nat.ne_of_gt hab1⟩⟩
      · simp only [Nat.mul_div_cancel_left b (by omega : 0 < a)]
    · intro _ _; rfl
  rw [hswap]
  calc ∑ a ∈ Finset.Icc 1 Y, ((Y / a : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 Y, (Y : ℝ) * (1 / (a : ℝ)) := by
        apply Finset.sum_le_sum; intro a ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp ha).1; omega)
        rw [mul_one_div, le_div_iff₀ ha_pos]
        exact_mod_cast Nat.div_mul_le_self Y a
    _ = (Y : ℝ) * ∑ a ∈ Finset.Icc 1 Y, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Y : ℝ) * (Real.log (Y : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (PolyaVinogradov.harmonic_sum_le_log_add_one hY) (Nat.cast_nonneg Y)

lemma sum_divisors_card_div_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 2 := by
  have hswap :
      ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) =
        ∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (X / a), (1 / (b : ℝ)) := by
    have hlhs : ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) =
        ∑ p ∈ (Finset.Icc 1 X).sigma (fun d => d.divisors), (1 / (p.1 : ℝ)) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro d _
      dsimp only; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hrhs : ∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (X / a), (1 / (b : ℝ)) =
        ∑ p ∈ (Finset.Icc 1 X).sigma (fun a => Finset.Icc 1 (X / a)), (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have ha_le : a ≤ d := Nat.le_of_dvd (by omega) hp.2.1
      exact ⟨⟨ha_pos, le_trans ha_le hp.1.2⟩, ⟨Nat.div_pos ha_le ha_pos, Nat.div_le_div_right hp.1.2⟩⟩
    · rintro ⟨d₁, a₁⟩ hp₁ ⟨d₂, a₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have ha : a₁ = a₂ := congrArg Sigma.fst heq
      have hq : d₁ / a₁ = d₂ / a₂ := by simpa [ha] using congrArg Sigma.snd heq
      have hd : d₁ = d₂ := by rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, ha]
      subst hd; subst ha; rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨a * b, a⟩, ?_, ?_⟩
      · have hab_le : a * b ≤ X := le_trans (Nat.mul_le_mul_left a hp.2.2) (Nat.mul_div_le X a)
        have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) (by omega)
        exact ⟨⟨hab1, hab_le⟩, ⟨dvd_mul_right a b, Nat.ne_of_gt hab1⟩⟩
      · simp only [Nat.mul_div_cancel_left b (by omega : 0 < a)]
    · rintro ⟨d, a⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hda : (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by
        have hnat : a * (d / a) = d := Nat.mul_div_cancel' hp.2.1
        have hreal : ((a * (d / a) : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hnat
        push_cast at hreal; exact hreal.symm
      rw [hda]; ring
  rw [hswap]
  have hharm := PolyaVinogradov.harmonic_sum_le_log_add_one hX
  have hlog_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  calc ∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (X / a), (1 / (b : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ)) * (Real.log (X : ℝ) + 1) := by
        apply Finset.sum_le_sum; intro a _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : Finset.Icc 1 (X / a) ⊆ Finset.Icc 1 X := by
          intro b hb; simp only [Finset.mem_Icc] at hb ⊢
          exact ⟨hb.1, le_trans hb.2 (Nat.div_le_self X a)⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) hharm
    _ = (∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ))) * (Real.log (X : ℝ) + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) := mul_le_mul_of_nonneg_right hharm hlog_nn
    _ = (Real.log (X : ℝ) + 1) ^ 2 := by ring

lemma sum_divisors_card_sq_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ m ∈ Finset.Icc 1 X, ((m.divisors.card : ℝ)) ^ 2 ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by
  have hswap :
      ∑ m ∈ Finset.Icc 1 X, ((m.divisors.card : ℝ)) ^ 2 =
        ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), ((d * k).divisors.card : ℝ) := by
    have hlhs : ∑ m ∈ Finset.Icc 1 X, ((m.divisors.card : ℝ)) ^ 2 =
        ∑ p ∈ (Finset.Icc 1 X).sigma (fun m => m.divisors), (p.1.divisors.card : ℝ) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro m _
      dsimp only; rw [Finset.sum_const, nsmul_eq_mul, sq]
    have hrhs : ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), ((d * k).divisors.card : ℝ) =
        ∑ p ∈ (Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (X / d)), ((p.1 * p.2).divisors.card : ℝ) :=
      (Finset.sum_sigma (Finset.Icc 1 X) (fun d => Finset.Icc 1 (X / d))
        (fun p => ((p.1 * p.2).divisors.card : ℝ))).symm
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨m, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hp.2.1
      exact ⟨⟨hd_pos, le_trans hd_le hp.1.2⟩, ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hp.1.2⟩⟩
    · rintro ⟨m₁, d₁⟩ hp₁ ⟨m₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have hd : d₁ = d₂ := congrArg Sigma.fst heq
      have hq : m₁ / d₁ = m₂ / d₂ := by simpa [hd] using congrArg Sigma.snd heq
      have hm : m₁ = m₂ := by rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, hd]
      subst hm; subst hd; rfl
    · rintro ⟨d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨d * k, d⟩, ?_, ?_⟩
      · have hdk_le : d * k ≤ X := le_trans (Nat.mul_le_mul_left d hp.2.2) (Nat.mul_div_le X d)
        have hdk1 : 1 ≤ d * k := Nat.mul_pos (by omega) (by omega)
        exact ⟨⟨hdk1, hdk_le⟩, ⟨dvd_mul_right d k, Nat.ne_of_gt hdk1⟩⟩
      · simp only [Nat.mul_div_cancel_left k (by omega : 0 < d)]
    · rintro ⟨m, d⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [hswap]
  have hlog_nn : 0 ≤ Real.log (X : ℝ) + 1 := by
    have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    linarith
  calc ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ Finset.Icc 1 (X / d), ((d * k).divisors.card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) * ∑ k ∈ Finset.Icc 1 (X / d), (k.divisors.card : ℝ) := by
        apply Finset.sum_le_sum; intro d hd
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k hk
        exact_mod_cast divisors_card_mul_le (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hk).1
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) * (((X : ℝ) / (d : ℝ)) * (Real.log (X : ℝ) + 1)) := by
        apply Finset.sum_le_sum; intro d hd
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hd_le : d ≤ X := (Finset.mem_Icc.mp hd).2
        have hXd1 : 1 ≤ X / d := Nat.div_pos hd_le hd_pos
        have hXd_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]
          exact_mod_cast Nat.div_mul_le_self X d
        have hlog_le : Real.log ((X / d : ℕ) : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
          linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
            (by exact_mod_cast Nat.div_le_self X d : ((X / d : ℕ) : ℝ) ≤ (X : ℝ))]
        calc ∑ k ∈ Finset.Icc 1 (X / d), (k.divisors.card : ℝ)
            ≤ ((X / d : ℕ) : ℝ) * (Real.log ((X / d : ℕ) : ℝ) + 1) := sum_divisors_card_le hXd1
          _ ≤ ((X : ℝ) / (d : ℝ)) * (Real.log (X : ℝ) + 1) :=
              mul_le_mul hXd_le hlog_le (by
                have : 0 ≤ Real.log ((X / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hXd1)
                linarith) (by positivity)
    _ = (X : ℝ) * (Real.log (X : ℝ) + 1) * ∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ (X : ℝ) * (Real.log (X : ℝ) + 1) * (Real.log (X : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divisors_card_div_le hX) (by positivity)
    _ = (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 3 := by ring

/-! ### Part 4: Type Ia (Abel Summation + Pólya–Vinogradov) & Type Ib-small Bounds -/

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast; simp
  · simp [ArithmeticFunction.moebius, h]

/-- Abel summation identity for `∑_{m=1}^M f(m) * g(m)` with `f(0) = 0`. -/
private lemma abel_sum_Ioc (f g : ℕ → ℂ) (M : ℕ) :
    ∑ m ∈ Finset.Ioc 0 M, f m * g m =
      f M * (∑ j ∈ Finset.Ioc 0 M, g j) -
        ∑ m ∈ Finset.Ioc 0 (M - 1), (f (m + 1) - f m) * (∑ j ∈ Finset.Ioc 0 m, g j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM : M = 0
    · subst hM; simp
    · have hIoc1 : Finset.Ioc 0 (M + 1) = insert (M + 1) (Finset.Ioc 0 M) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIoc2 : Finset.Ioc 0 M = insert M (Finset.Ioc 0 (M - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hsub : M + 1 - 1 = M := by omega
      have hsum_ins :
          ∑ m ∈ Finset.Ioc 0 M, (f (m + 1) - f m) * (∑ j ∈ Finset.Ioc 0 m, g j) =
            (f (M + 1) - f M) * (∑ j ∈ Finset.Ioc 0 M, g j) +
              ∑ m ∈ Finset.Ioc 0 (M - 1), (f (m + 1) - f m) * (∑ j ∈ Finset.Ioc 0 m, g j) := by
        conv_lhs => rw [hIoc2]
        rw [Finset.sum_insert (by simp)]
      rw [hIoc1, Finset.sum_insert (by simp), ih, Finset.sum_insert (by simp), hsub, hsum_ins]
      ring

/-- Abel summation + Pólya–Vinogradov for `∑_{m=1}^M (log m) χ(m)`. -/
lemma norm_sum_log_mul_char_le {q : ℕ} (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (M : ℕ) :
    ‖∑ m ∈ Finset.Ioc 0 M, (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
      2 * Real.log ((M : ℝ) + 2) * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  set B : ℝ := Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1)
  have hB_nn : 0 ≤ B := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    positivity
  have hlog_nn : 0 ≤ Real.log ((M : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
  by_cases hM0 : M = 0
  · subst hM0; simp; positivity
  · rw [abel_sum_Ioc (fun m => (Real.log (m : ℝ) : ℂ)) (fun m => χ m) M]
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hlogM_le : Real.log (M : ℝ) ≤ Real.log ((M : ℝ) + 2) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith)
    have hterm1 : ‖(Real.log (M : ℝ) : ℂ) * ∑ j ∈ Finset.Ioc 0 M, χ j‖ ≤ Real.log (M : ℝ) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogM_nn]
      exact mul_le_mul_of_nonneg_left (PolyaVinogradov.norm_sum_primitive_le hq hχ M) hlogM_nn
    have hterm2 :
        ‖∑ m ∈ Finset.Ioc 0 (M - 1),
            ((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ)) *
              (∑ j ∈ Finset.Ioc 0 m, χ j)‖ ≤ Real.log (M : ℝ) * B := by
      calc ‖∑ m ∈ Finset.Ioc 0 (M - 1),
              ((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ)) *
                (∑ j ∈ Finset.Ioc 0 m, χ j)‖
          ≤ ∑ m ∈ Finset.Ioc 0 (M - 1),
              ‖((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ)) *
                (∑ j ∈ Finset.Ioc 0 m, χ j)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Ioc 0 (M - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * B := by
            apply Finset.sum_le_sum; intro m hm
            have hm1 : 1 ≤ m := (Finset.mem_Ioc.mp hm).1
            have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
              have := Real.log_le_log (Nat.cast_pos.mpr (by omega))
                (by exact_mod_cast (by omega : m ≤ m + 1) : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
              linarith
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (PolyaVinogradov.norm_sum_primitive_le hq hχ m) hdiff_nn
        _ = (∑ m ∈ Finset.Ioc 0 (M - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) * B :=
            (Finset.sum_mul _ _ _).symm
        _ = Real.log (M : ℝ) * B := by
            congr 1
            have htel : ∀ k : ℕ, 1 ≤ k →
                ∑ m ∈ Finset.Ioc 0 (k - 1), (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
                  Real.log (k : ℝ) := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => simp
              | succ k hk ih =>
                have hsub : k + 1 - 1 = k := by omega
                have hIoc : Finset.Ioc 0 k = insert k (Finset.Ioc 0 (k - 1)) := by
                  ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
                rw [hsub, hIoc, Finset.sum_insert (by simp), ih]; ring
            exact htel M (by omega)
    calc ‖(Real.log (M : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc 0 M, χ j) -
            ∑ m ∈ Finset.Ioc 0 (M - 1),
              ((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ)) *
                (∑ j ∈ Finset.Ioc 0 m, χ j)‖
        ≤ ‖(Real.log (M : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc 0 M, χ j)‖ +
          ‖∑ m ∈ Finset.Ioc 0 (M - 1),
            ((Real.log ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.log (m : ℝ) : ℂ)) *
              (∑ j ∈ Finset.Ioc 0 m, χ j)‖ := norm_sub_le _ _
      _ ≤ Real.log (M : ℝ) * B + Real.log (M : ℝ) * B := add_le_add hterm1 hterm2
      _ = 2 * Real.log (M : ℝ) * B := by ring
      _ ≤ 2 * Real.log ((M : ℝ) + 2) * B := by nlinarith
      _ = 2 * Real.log ((M : ℝ) + 2) * Real.sqrt (q : ℝ) * (Real.log (q : ℝ) + 1) := by ring

/-- Type Ia Bombieri–Vinogradov bound (combining Abel summation + Pólya–Vinogradov). -/
theorem typeIa_bv_bound {Q₀ Q U N : ℕ} (hQ₀ : 2 ≤ Q₀) (hQ : Q₀ ≤ Q) (hUN : U ≤ N) :
    ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
      4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) *
        (Real.log ((Q : ℝ) + 2) + 1) := by
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlogQ_nn : 0 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
    have : 0 ≤ Real.log ((Q : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q])
    linarith
  have hmod : ∀ r ∈ Finset.Icc Q₀ Q,
      (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
        4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
    intro r hr
    have hr2 : 2 ≤ r := le_trans hQ₀ (Finset.mem_Icc.mp hr).1
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
    have htot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hchar : ∀ χ ∈ MultLargeSieve.primitiveChars r,
        ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
          ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
          4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
      intro χ hχ_mem
      have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
      have hsqrt_le : Real.sqrt (r : ℝ) ≤ Real.sqrt (Q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrQ)
      have hlogr_le : Real.log (r : ℝ) + 1 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
        linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by linarith [show (r : ℝ) ≤ (Q : ℝ) by exact_mod_cast hrQ] : (r : ℝ) ≤ (Q : ℝ) + 2)]
      have hlogr_nn : 0 ≤ Real.log (r : ℝ) + 1 := by
        have : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
        linarith
      calc ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖
          ≤ ∑ d ∈ Finset.Icc 1 U, ‖(μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 U,
              (4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
            apply Finset.sum_le_sum; intro d _
            rw [norm_mul, norm_mul]
            have hmu : ‖(μ d : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]; exact abs_moebius_le_one d
            have hχd : ‖χ d‖ ≤ 1 := PolyaVinogradov.norm_dirichletCharacter_le_one χ d
            have hsplit_m :
                ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m =
                  (∑ m ∈ Finset.Ioc 0 (N / d), (Real.log (m : ℝ) : ℂ) * χ m) -
                  (∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m) := by
              have hle : U / d ≤ N / d := Nat.div_le_div_right hUN
              have hu : Finset.Ioc 0 (N / d) = Finset.Ioc 0 (U / d) ∪ Finset.Ioc (U / d) (N / d) := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_union]
                have := Nat.zero_le (U / d); omega
              have hdisj : Disjoint (Finset.Ioc 0 (U / d)) (Finset.Ioc (U / d) (N / d)) := by
                rw [Finset.disjoint_left]; intro m h1 h2
                simp only [Finset.mem_Ioc] at h1 h2; omega
              rw [hu, Finset.sum_union hdisj]; ring
            have hinner :
                ‖∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
                  4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
              rw [hsplit_m]
              have h1 := norm_sum_log_mul_char_le hr2 hχ (N / d)
              have h2 := norm_sum_log_mul_char_le hr2 hχ (U / d)
              have hlog1 : Real.log (((N / d : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
                Real.log_le_log (by positivity) (by
                  have : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N d
                  linarith)
              have hlog2 : Real.log (((U / d : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
                Real.log_le_log (by positivity) (by
                  have : ((U / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (Nat.div_le_self U d) hUN
                  linarith)
              have hrQ_prod : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1) ≤
                  Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) :=
                mul_le_mul hsqrt_le hlogr_le hlogr_nn (Real.sqrt_nonneg _)
              have h1' : ‖∑ m ∈ Finset.Ioc 0 (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
                  2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
                have hnn : 0 ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1) := mul_nonneg (Real.sqrt_nonneg _) hlogr_nn
                calc ‖∑ m ∈ Finset.Ioc 0 (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖
                    ≤ 2 * Real.log (((N / d : ℕ) : ℝ) + 2) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1)) := by linarith
                  _ ≤ 2 * Real.log ((N : ℝ) + 2) * (Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
                      gcongr
                  _ = 2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring
              have h2' : ‖∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
                  2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
                calc ‖∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m‖
                    ≤ 2 * Real.log (((U / d : ℕ) : ℝ) + 2) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1)) := by linarith
                  _ ≤ 2 * Real.log ((N : ℝ) + 2) * (Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
                      gcongr
                  _ = 2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring
              linarith [norm_sub_le (∑ m ∈ Finset.Ioc 0 (N / d), (Real.log (m : ℝ) : ℂ) * χ m)
                (∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m)]
            have h12 : ‖(μ d : ℂ)‖ * ‖χ d‖ ≤ 1 := by
              calc ‖(μ d : ℂ)‖ * ‖χ d‖ ≤ 1 * 1 := mul_le_mul hmu hχd (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc ‖(μ d : ℂ)‖ * ‖χ d‖ *
                  ‖∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖
                ≤ 1 * (4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
                  mul_le_mul h12 hinner (norm_nonneg _) zero_le_one
              _ = 4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := one_mul _
        _ = 4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : U + 1 - 1 = U := by omega
            rw [this]; ring
    have hcard_le : ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ (r.totient : ℝ) := by
      exact_mod_cast PolyaVinogradov.card_primitiveChars_le_totient (by omega : 1 ≤ r)
    have hratio : (1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one htot_pos]; exact hcard_le
    calc (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖
        ≤ (1 / (r.totient : ℝ)) *
            ∑ _χ ∈ MultLargeSieve.primitiveChars r,
              (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchar) (by positivity)
      _ = ((1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ)) *
            (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := one_mul _
  have hcard_Q : ((Finset.Icc Q₀ Q).card : ℝ) ≤ (Q : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - Q₀ ≤ Q)
  calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m‖
      ≤ ∑ _r ∈ Finset.Icc Q₀ Q,
          (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        Finset.sum_le_sum hmod
    _ = ((Finset.Icc Q₀ Q).card : ℝ) *
          (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        mul_le_mul_of_nonneg_right hcard_Q (by positivity)
    _ = 4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring

/-- Type Ib-small Bombieri–Vinogradov bound via `PolyaVinogradov.typeI_bv_bound`. -/
theorem typeIb_small_bv_bound {Q₀ Q U N : ℕ} (hQ₀ : 2 ≤ Q₀) (hQ : Q₀ ≤ Q) (hUN : U ≤ N)
    (c : ℕ → ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc : ∀ d, ‖c d‖ ≤ C₀) :
    ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m‖ ≤
      2 * C₀ * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
  have hsplit : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
      ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m‖ ≤
        ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc 0 (N / b), χ m‖ +
        ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc 0 (U / b), χ m‖ := by
    intro r χ
    have heq :
        ∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m =
          (∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc 0 (N / b), χ m) -
          (∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc 0 (U / b), χ m) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [← mul_sub]
      congr 1
      have hle : U / b ≤ N / b := Nat.div_le_div_right hUN
      have hu : Finset.Ioc 0 (N / b) = Finset.Ioc 0 (U / b) ∪ Finset.Ioc (U / b) (N / b) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_union]
        have := Nat.zero_le (U / b); omega
      have hdisj : Disjoint (Finset.Ioc 0 (U / b)) (Finset.Ioc (U / b) (N / b)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hdisj]; ring
    rw [heq]; exact norm_sub_le _ _
  have hne1 : ∀ r ∈ Finset.Icc Q₀ Q, ∀ χ ∈ MultLargeSieve.primitiveChars r, χ ≠ 1 := by
    intro r hr χ hχ h1
    have hr2 : 2 ≤ r := le_trans hQ₀ (Finset.mem_Icc.mp hr).1
    have : NeZero r := ⟨by omega⟩
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    have hcond1 : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
    have hcondr : χ.conductor = r := hprim
    omega
  have h1 := PolyaVinogradov.typeI_bv_bound (by omega : 1 ≤ Q₀) hQ (U := U) (x := N) c hC₀ hc
  have h2 := PolyaVinogradov.typeI_bv_bound (by omega : 1 ≤ Q₀) hQ (U := U) (x := U) c hC₀ hc
  have hsum_le :
      ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m‖ ≤
        (∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            if χ = 1 then (0 : ℝ) else ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc 0 (N / b), χ m‖) +
        (∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            if χ = 1 then (0 : ℝ) else ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc 0 (U / b), χ m‖) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro r hr
    rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro χ hχ
    rw [if_neg (hne1 r hr χ hχ), if_neg (hne1 r hr χ hχ)]
    exact hsplit r χ
  linarith

/-! ### Part 5: Exact Vaughan Decomposition of `ψ(N, χ)` -/

/-- Type Ib Vaughan coefficient `c_Ib U b = ∑_{d ∣ b, d ≤ U, b / d ≤ U} μ(d) Λ(b / d)`. -/
noncomputable def cIb (U b : ℕ) : ℝ :=
  ∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ b / d ≤ U), (μ d : ℝ) * Λ (b / d)

/-- Type II Vaughan coefficient `α_II U a = ∑_{d ∣ a, d ≤ U} μ(d)`. -/
def αII (U a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)

lemma abs_cIb_le_log {U b : ℕ} (_hb : 1 ≤ b) : |cIb U b| ≤ Real.log (b : ℝ) := by
  calc |cIb U b|
      ≤ ∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ b / d ≤ U), |(μ d : ℝ) * Λ (b / d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ b.divisors.filter (fun d => d ≤ U ∧ b / d ≤ U), Λ (b / d) := by
        apply Finset.sum_le_sum; intro d _
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hmu : |(μ d : ℝ)| ≤ 1 := abs_moebius_le_one d
        calc |(μ d : ℝ)| * Λ (b / d) ≤ 1 * Λ (b / d) :=
              mul_le_mul_of_nonneg_right hmu ArithmeticFunction.vonMangoldt_nonneg
          _ = Λ (b / d) := one_mul _
    _ ≤ ∑ d ∈ b.divisors, Λ (b / d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          ArithmeticFunction.vonMangoldt_nonneg
    _ = ∑ d ∈ b.divisors, Λ d := Nat.sum_div_divisors b (fun d => Λ d)
    _ = Real.log (b : ℝ) := ArithmeticFunction.vonMangoldt_sum

lemma abs_αII_le_divisors (U a : ℕ) : |αII U a| ≤ (a.divisors.card : ℝ) := by
  calc |αII U a|
      ≤ ∑ d ∈ a.divisors.filter (· ≤ U), |(μ d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ a.divisors.filter (· ≤ U), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => abs_moebius_le_one d
    _ = ((a.divisors.filter (· ≤ U)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (a.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

/-- Exact Vaughan decomposition of `∑_{k ∈ Ioc 0 N} Λ(k) χ(k)` into 5 terms:
small `k ≤ U`, Type Ia, Type Ib-small (`b ≤ U`), Type Ib-large (`U < b ≤ U^2`), and Type II. -/
theorem psi_char_vaughan_decomp {r U N : ℕ} (χ : DirichletCharacter ℂ r)
    (hU : 1 ≤ U) (hU2N : U * U ≤ N) :
    ∑ k ∈ Finset.Ioc 0 N, (Λ k : ℂ) * χ k =
      (∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k)
      + (∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
          ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m)
      - (∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
          ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m)
      - (∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (N / b), (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m)
      - (∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (N / a),
          (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m) := by
  have hUN : U ≤ N := le_trans (Nat.le_mul_self U) hU2N
  have hsplit_N : Finset.Ioc 0 N = Finset.Ioc 0 U ∪ Finset.Ioc U N := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_N : Disjoint (Finset.Ioc 0 U) (Finset.Ioc U N) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit_N, Finset.sum_union hdisj_N]
  -- Apply Vaughan.vaughan_identity_typeI_typeII to each k ∈ Ioc U N
  have hvaugh :
      ∑ k ∈ Finset.Ioc U N, (Λ k : ℂ) * χ k =
        (∑ k ∈ Finset.Ioc U N,
          (∑ d ∈ k.divisors.filter (· ≤ U), ((μ d : ℝ) * Real.log ((k / d : ℕ) : ℝ) : ℂ)) * χ k)
        - (∑ k ∈ Finset.Ioc U N,
          (∑ b ∈ k.divisors.filter (· ≤ U * U), (cIb U b : ℂ)) * χ k)
        - (∑ k ∈ Finset.Ioc U N,
          (∑ a ∈ k.divisors.filter (fun a => U < a ∧ U < k / a), ((αII U a * Λ (k / a) : ℝ) : ℂ)) * χ k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hkU : U < k := (Finset.mem_Ioc.mp hk).1
    have hid := Vaughan.vaughan_identity_typeI_typeII (U := U) (V := U) hU hkU
    have hidC : (Λ k : ℂ) =
        (∑ d ∈ k.divisors.filter (· ≤ U), ((μ d : ℝ) * Real.log ((k / d : ℕ) : ℝ) : ℂ))
        - (∑ b ∈ k.divisors.filter (· ≤ U * U), (cIb U b : ℂ))
        - (∑ a ∈ k.divisors.filter (fun a => U < a ∧ U < k / a), ((αII U a * Λ (k / a) : ℝ) : ℂ)) := by
      rw [hid]; simp only [cIb, αII]; push_cast; rfl
    rw [hidC]; ring
  -- Swap sums for Type Ia
  have hIa :
      ∑ k ∈ Finset.Ioc U N,
          (∑ d ∈ k.divisors.filter (· ≤ U), ((μ d : ℝ) * Real.log ((k / d : ℕ) : ℝ) : ℂ)) * χ k =
        ∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
          ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m := by
    have hlhs :
        ∑ k ∈ Finset.Ioc U N,
            (∑ d ∈ k.divisors.filter (· ≤ U), ((μ d : ℝ) * Real.log ((k / d : ℕ) : ℝ) : ℂ)) * χ k =
          ∑ p ∈ (Finset.Ioc U N).sigma (fun k => k.divisors.filter (· ≤ U)),
            ((μ p.2 : ℝ) * Real.log ((p.1 / p.2 : ℕ) : ℝ) : ℂ) * χ p.1 := by
      rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
    have hrhs :
        ∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (N / d), (Real.log (m : ℝ) : ℂ) * χ m =
          ∑ p ∈ (Finset.Icc 1 U).sigma (fun d => Finset.Ioc (U / d) (N / d)),
            (μ p.1 : ℂ) * χ p.1 * ((Real.log (p.2 : ℝ) : ℂ) * χ p.2) := by
      rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro d _; rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1.1 (by omega)
      have hdm : d * (k / d) = k := Nat.mul_div_cancel' hp.2.1.1
      refine ⟨⟨hd_pos, hp.2.2⟩, ?_, Nat.div_le_div_right hp.1.2⟩
      exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hdm]; exact hp.1.1)
    · rintro ⟨k₁, d₁⟩ hp₁ ⟨k₂, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      have hd : d₁ = d₂ := congrArg Sigma.fst heq
      have hq : k₁ / d₁ = k₂ / d₂ := by simpa [hd] using congrArg Sigma.snd heq
      have hk : k₁ = k₂ := by rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, hq, hd]
      subst hk; subst hd; rfl
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨d * m, d⟩, ?_, ?_⟩
      · have hdm_gt : U < d * m := by
          have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hp.2.1
          rwa [mul_comm] at this
        have hdm_le : d * m ≤ N := le_trans (Nat.mul_le_mul_left d hp.2.2) (Nat.mul_div_le N d)
        exact ⟨⟨hdm_gt, hdm_le⟩, ⟨dvd_mul_right d m, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le U) hdm_gt)⟩, hp.1.2⟩
      · simp only [Nat.mul_div_cancel_left m (by omega : 0 < d)]
    · rintro ⟨k, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      have hχ_mul : χ (k : ZMod r) = χ (d : ZMod r) * χ ((k / d : ℕ) : ZMod r) := by
        have hmul : k = d * (k / d) := (Nat.mul_div_cancel' hp.2.1.1).symm
        conv_lhs => rw [hmul]
        rw [Nat.cast_mul, map_mul]
      rw [hχ_mul]; push_cast; ring
  -- Swap sums for Type Ib
  have hIb :
      ∑ k ∈ Finset.Ioc U N, (∑ b ∈ k.divisors.filter (· ≤ U * U), (cIb U b : ℂ)) * χ k =
        (∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m) +
        (∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (N / b), (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m) := by
    have hswap :
        ∑ k ∈ Finset.Ioc U N, (∑ b ∈ k.divisors.filter (· ≤ U * U), (cIb U b : ℂ)) * χ k =
          ∑ b ∈ Finset.Icc 1 (U * U), (cIb U b : ℂ) * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m := by
      have hlhs :
          ∑ k ∈ Finset.Ioc U N, (∑ b ∈ k.divisors.filter (· ≤ U * U), (cIb U b : ℂ)) * χ k =
            ∑ p ∈ (Finset.Ioc U N).sigma (fun k => k.divisors.filter (· ≤ U * U)), (cIb U p.2 : ℂ) * χ p.1 := by
        rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
      have hrhs :
          ∑ b ∈ Finset.Icc 1 (U * U), (cIb U b : ℂ) * χ b * ∑ m ∈ Finset.Ioc (U / b) (N / b), χ m =
            ∑ p ∈ (Finset.Icc 1 (U * U)).sigma (fun b => Finset.Ioc (U / b) (N / b)),
              (cIb U p.1 : ℂ) * χ p.1 * χ p.2 := by
        rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro b _; rw [Finset.mul_sum]
      rw [hlhs, hrhs]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨k, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hp.2.1.1 (by omega)
        have hbm : b * (k / b) = k := Nat.mul_div_cancel' hp.2.1.1
        refine ⟨⟨hb_pos, hp.2.2⟩, ?_, Nat.div_le_div_right hp.1.2⟩
        exact (Nat.div_lt_iff_lt_mul hb_pos).mpr (by rw [mul_comm, hbm]; exact hp.1.1)
      · rintro ⟨k₁, b₁⟩ hp₁ ⟨k₂, b₂⟩ hp₂ heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
        have hb : b₁ = b₂ := congrArg Sigma.fst heq
        have hq : k₁ / b₁ = k₂ / b₂ := by simpa [hb] using congrArg Sigma.snd heq
        have hk : k₁ = k₂ := by rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, hq, hb]
        subst hk; subst hb; rfl
      · rintro ⟨b, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        refine ⟨⟨b * m, b⟩, ?_, ?_⟩
        · have hbm_gt : U < b * m := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp hp.2.1
            rwa [mul_comm] at this
          have hbm_le : b * m ≤ N := le_trans (Nat.mul_le_mul_left b hp.2.2) (Nat.mul_div_le N b)
          exact ⟨⟨hbm_gt, hbm_le⟩, ⟨dvd_mul_right b m, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le U) hbm_gt)⟩, hp.1.2⟩
        · simp only [Nat.mul_div_cancel_left m (by omega : 0 < b)]
      · rintro ⟨k, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
        have hχ_mul : χ (k : ZMod r) = χ (b : ZMod r) * χ ((k / b : ℕ) : ZMod r) := by
          have hmul : k = b * (k / b) := (Nat.mul_div_cancel' hp.2.1.1).symm
          conv_lhs => rw [hmul]
          rw [Nat.cast_mul, map_mul]
        rw [hχ_mul]; ring
    rw [hswap]
    have hsplit_b : Finset.Icc 1 (U * U) = Finset.Icc 1 U ∪ Finset.Ioc U (U * U) := by
      have hUU : U ≤ U * U := Nat.le_mul_self U
      ext b; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj_b : Disjoint (Finset.Icc 1 U) (Finset.Ioc U (U * U)) := by
      rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit_b, Finset.sum_union hdisj_b]
    congr 1
    apply Finset.sum_congr rfl; intro b hb
    have hbU : U < b := (Finset.mem_Ioc.mp hb).1
    have hUb0 : U / b = 0 := Nat.div_eq_of_lt hbU
    rw [hUb0, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; ring
  -- Swap sums for Type II
  have hII :
      ∑ k ∈ Finset.Ioc U N,
          (∑ a ∈ k.divisors.filter (fun a => U < a ∧ U < k / a), ((αII U a * Λ (k / a) : ℝ) : ℂ)) * χ k =
        ∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (N / a),
          (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m := by
    have hlhs :
        ∑ k ∈ Finset.Ioc U N,
            (∑ a ∈ k.divisors.filter (fun a => U < a ∧ U < k / a), ((αII U a * Λ (k / a) : ℝ) : ℂ)) * χ k =
          ∑ p ∈ (Finset.Ioc U N).sigma (fun k => k.divisors.filter (fun a => U < a ∧ U < k / a)),
            ((αII U p.2 * Λ (p.1 / p.2) : ℝ) : ℂ) * χ p.1 := by
      rw [Finset.sum_sigma]; apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_mul]
    have hrhs :
        ∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (N / a),
            (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m =
          ∑ p ∈ (Finset.Ioc U (N / U)).sigma (fun a => Finset.Ioc U (N / a)),
            (αII U p.1 : ℂ) * (Λ p.2 : ℂ) * χ p.1 * χ p.2 := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl; intro a _
      by_cases hUle : U ≤ N / a
      · have hu : Finset.Ioc 0 (N / a) = Finset.Ioc 0 U ∪ Finset.Ioc U (N / a) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ioc 0 U) (Finset.Ioc U (N / a)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Ioc] at h1 h2; omega
        rw [hu, Finset.sum_union hdisj]
        have hzero : ∑ m ∈ Finset.Ioc 0 U,
            (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have : ¬ U < m := by have := (Finset.mem_Ioc.mp hm).2; omega
            simp [this]
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl; intro m hm
        rw [if_pos (Finset.mem_Ioc.mp hm).1]
      · have hempty : Finset.Ioc U (N / a) = ∅ := Finset.Ioc_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        exact Finset.sum_eq_zero fun m hm => by
          have : ¬ U < m := by have := (Finset.mem_Ioc.mp hm).2; omega
          simp [this]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨k, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      have haU : U < a := hp.2.2.1
      have hmU : U < k / a := hp.2.2.2
      have hmul : a * (k / a) = k := Nat.mul_div_cancel' hp.2.1.1
      have ha_le : a ≤ N / U := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < U)]
        have h1 : a * U ≤ a * (k / a) := Nat.mul_le_mul_left a (le_of_lt hmU)
        omega
      exact ⟨⟨haU, ha_le⟩, ⟨hmU, Nat.div_le_div_right hp.1.2⟩⟩
    · rintro ⟨k₁, a₁⟩ hp₁ ⟨k₂, a₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp₁ hp₂
      have ha : a₁ = a₂ := congrArg Sigma.fst heq
      have hq : k₁ / a₁ = k₂ / a₂ := by simpa [ha] using congrArg Sigma.snd heq
      have hk : k₁ = k₂ := by rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, hq, ha]
      subst hk; subst ha; rfl
    · rintro ⟨a, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      refine ⟨⟨a * m, a⟩, ?_, ?_⟩
      · have ham_gt : U < a * m := lt_of_lt_of_le hp.1.1 (Nat.le_mul_of_pos_right a (by omega))
        have ham_le : a * m ≤ N := le_trans (Nat.mul_le_mul_left a hp.2.2) (Nat.mul_div_le N a)
        refine ⟨⟨ham_gt, ham_le⟩, ⟨dvd_mul_right a m, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le U) ham_gt)⟩, hp.1.1, ?_⟩
        rw [Nat.mul_div_cancel_left m (by omega : 0 < a)]
        exact hp.2.1
      · simp only [Nat.mul_div_cancel_left m (by omega : 0 < a)]
    · rintro ⟨k, a⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      have hχ_mul : χ (k : ZMod r) = χ (a : ZMod r) * χ ((k / a : ℕ) : ZMod r) := by
        have hmul : k = a * (k / a) := (Nat.mul_div_cancel' hp.2.1.1).symm
        conv_lhs => rw [hmul]
        rw [Nat.cast_mul, map_mul]
      rw [hχ_mul]; push_cast; ring
  rw [hvaugh, hIa, hIb, hII]
  ring

/-! ### Part 6: Elementary Asymptotics & Main Large-Conductor Vaughan BV Theorem -/

/-- For every `k : ℕ`, `(log (N + 2) + 1) ^ k ≤ √(Nat.sqrt (Nat.sqrt N))` for all large `N`. -/
lemma log_add_one_pow_le_sqrt_fourth_root (k : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      (Real.log ((N : ℝ) + 2) + 1) ^ k ≤ Real.sqrt (Nat.sqrt (Nat.sqrt N) : ℝ) := by
  -- Use log y ≤ m * y^(1/m) with m = 16 * (k + 1)
  set m : ℕ := 16 * (k + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set C₀ : ℝ := (2 * (m : ℝ)) ^ k
  have hC₀_pos : 0 < C₀ := by positivity
  -- Choose N₁ large enough so that (4 * C₀)^16 ≤ N₁ and N₁ ≥ 16
  use max 16 (Nat.ceil ((4 * C₀) ^ (16 : ℕ)) + 2)
  intro N hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : (4 * C₀) ^ (16 : ℕ) ≤ (N : ℝ) := by
    have h1 : Nat.ceil ((4 * C₀) ^ (16 : ℕ)) ≤ N := by omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  set y : ℝ := (N : ℝ) + 2
  have hy1 : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hy_pos : 0 < y := by linarith
  -- Bound log y + 1 ≤ 2 * m * y^(1/m)
  have hlog_le : Real.log y + 1 ≤ 2 * (m : ℝ) * y ^ ((1 : ℝ) / (m : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ((1 : ℝ) / (m : ℝ)))
    rw [Real.log_rpow hy_pos] at h1
    have h2 : Real.log y ≤ (m : ℝ) * y ^ ((1 : ℝ) / (m : ℝ)) := by
      have : (1 : ℝ) / (m : ℝ) * Real.log y ≤ y ^ ((1 : ℝ) / (m : ℝ)) := by linarith
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      calc Real.log y = (m : ℝ) * ((1 : ℝ) / (m : ℝ) * Real.log y) := by field_simp [hm_ne]
        _ ≤ (m : ℝ) * y ^ ((1 : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left this hm_pos.le
    have hy_rpow_ge1 : (1 : ℝ) ≤ y ^ ((1 : ℝ) / (m : ℝ)) := Real.one_le_rpow hy1 (by positivity)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  -- Raise to k-th power: (log y + 1)^k ≤ C₀ * y^(1/16)
  have hpow_le : (Real.log y + 1) ^ k ≤ C₀ * y ^ ((1 : ℝ) / 16) := by
    have hlog_nn : 0 ≤ Real.log y + 1 := by linarith [Real.log_nonneg hy1]
    calc (Real.log y + 1) ^ k
        ≤ (2 * (m : ℝ) * y ^ ((1 : ℝ) / (m : ℝ))) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
      _ = C₀ * (y ^ ((1 : ℝ) / (m : ℝ))) ^ k := by rw [mul_pow]
      _ = C₀ * y ^ ((k : ℝ) / (m : ℝ)) := by
          congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; congr 1; ring
      _ ≤ C₀ * y ^ ((1 : ℝ) / 16) := by
          apply mul_le_mul_of_nonneg_left _ hC₀_pos.le
          apply Real.rpow_le_rpow_of_exponent_le hy1
          rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 16)]
          have : (m : ℝ) = 16 * ((k : ℝ) + 1) := by simp only [m]; push_cast; ring
          linarith
  -- Compare y^(1/16) ≤ 2 * N^(1/16) and C₀ * y^(1/16) ≤ N^(1/8) / 2 ≤ √(Nat.sqrt (Nat.sqrt N))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_le_2N : y ≤ 2 * (N : ℝ) := by
    have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    simp only [y]; linarith
  have hU_ge : (N : ℝ) ^ ((1 : ℝ) / 4) / 2 ≤ (Nat.sqrt (Nat.sqrt N) : ℝ) := by
    set u : ℕ := Nat.sqrt (Nat.sqrt N)
    have hu1 : 1 ≤ u := by
      have h1 : 4 ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
      exact (Nat.le_sqrt).mpr (by omega)
    have hu_lt : N < ((u + 1) ^ 2) ^ 2 := by
      have h1 : Nat.sqrt N < (u + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt (Nat.sqrt N); nlinarith
      have h2 : N < (Nat.sqrt N + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt N; nlinarith
      have h3 : Nat.sqrt N + 1 ≤ (u + 1) ^ 2 := by omega
      calc N < (Nat.sqrt N + 1) ^ 2 := h2
        _ ≤ ((u + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
    have h4 : (N : ℝ) ≤ (2 * (u : ℝ)) ^ (4 : ℕ) := by
      have hnat : N ≤ (2 * u) ^ 4 := by
        have : u + 1 ≤ 2 * u := by omega
        calc N ≤ ((u + 1) ^ 2) ^ 2 := le_of_lt hu_lt
          _ = (u + 1) ^ 4 := by ring
          _ ≤ (2 * u) ^ 4 := Nat.pow_le_pow_left this 4
      exact_mod_cast hnat
    have hrpow : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 * (u : ℝ) := by
      have h := Real.rpow_le_rpow hN_pos.le h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (2 * (u : ℝ)) 4, ← Real.rpow_mul (by positivity)] at h
      norm_num at h
      exact h
    linarith
  have hsqrt_U_ge : (N : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ Real.sqrt (Nat.sqrt (Nat.sqrt N) : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hU_ge
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le] at h1
    norm_num at h1
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : (N : ℝ) ^ ((1 : ℝ) / 8) / 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) / Real.sqrt 2 :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2
    exact le_trans hdiv h1
  -- Finally, C₀ * y^(1/16) ≤ (N : ℝ)^(1/8) / 2
  have hC₀_bound : C₀ * y ^ ((1 : ℝ) / 16) ≤ (N : ℝ) ^ ((1 : ℝ) / 8) / 2 := by
    have h2_16 : (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ 2 := by
      calc (2 : ℝ) ^ ((1 : ℝ) / 16) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hy16 : y ^ ((1 : ℝ) / 16) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
      calc y ^ ((1 : ℝ) / 16) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 16) :=
            Real.rpow_le_rpow hy_pos.le hy_le_2N (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) :=
            Real.mul_rpow (by norm_num) hN_pos.le
        _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right h2_16 (by positivity)
    have h4C : 4 * C₀ ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
      have h := Real.rpow_le_rpow (by positivity) hN_big (by norm_num : (0 : ℝ) ≤ 1 / 16)
      rw [← Real.rpow_natCast (4 * C₀) 16, ← Real.rpow_mul (by positivity)] at h
      norm_num at h; exact h
    have hsq : (N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 16) = (N : ℝ) ^ ((1 : ℝ) / 8) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    nlinarith [hy16, h4C, hsq, Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 16)]
  exact le_trans hpow_le (le_trans hC₀_bound hsqrt_U_ge)


/-! ### Part 7: Uniform-in-`x` (`sup_{x ≤ N}`) Large-Conductor Vaughan Bombieri-Vinogradov Theorem -/

/-- Exact equivalence `m * n ≤ X ↔ logDisc N m + logDisc N n ≤ logDisc N X` for `1 ≤ X ≤ N` and `1 ≤ m, n`. -/
lemma logDisc_add_le_iff_of_le {N X m n : ℕ} (hX1 : 1 ≤ X) (hXN : X ≤ N) (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) :
    m * n ≤ X ↔ logDisc N m + logDisc N n ≤ logDisc N X := by
  have hL_pos : (0 : ℝ) < (4 * (N + 1) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_nn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (m : ℝ) :=
    mul_nonneg hL_pos.le (Real.log_nonneg (by exact_mod_cast hm1))
  have hlogn_nn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg hL_pos.le (Real.log_nonneg (by exact_mod_cast hn1))
  have hlogX_nn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (X : ℝ) :=
    mul_nonneg hL_pos.le (Real.log_nonneg (by exact_mod_cast hX1))
  constructor
  · intro hmn
    have hlog_mul : Real.log ((m * n : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hm_pos) (ne_of_gt hn_pos)] at hlog_mul
    have hfl_m : (logDisc N m : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (m : ℝ) := Nat.floor_le hlogm_nn
    have hfl_n : (logDisc N n : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (n : ℝ) := Nat.floor_le hlogn_nn
    have hsum_le : ((logDisc N m + logDisc N n : ℕ) : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (X : ℝ) := by
      push_cast; nlinarith
    exact Nat.le_floor hsum_le
  · intro hle
    by_contra hgt
    have hmn_ge : X + 1 ≤ m * n := by omega
    have hlog_ge : Real.log ((X + 1 : ℕ) : ℝ) ≤ Real.log ((m * n : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn_ge)
    rw [Nat.cast_mul, Real.log_mul (ne_of_gt hm_pos) (ne_of_gt hn_pos)] at hlog_ge
    have hgapX : (1 : ℝ) / ((X : ℝ) + 1) ≤ Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ) := by
      have hX1_pos : (0 : ℝ) < (X : ℝ) + 1 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (div_pos hX_pos hX1_pos)
      rw [Real.log_div (ne_of_gt hX_pos) (ne_of_gt hX1_pos)] at h1
      have hsub : (X : ℝ) / ((X : ℝ) + 1) - 1 = -(1 / ((X : ℝ) + 1)) := by
        field_simp [ne_of_gt hX1_pos]; ring
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hgap : (1 : ℝ) / ((N : ℝ) + 1) ≤ Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ) := by
      have hle_div : (1 : ℝ) / ((N : ℝ) + 1) ≤ (1 : ℝ) / ((X : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [show (X : ℝ) ≤ (N : ℝ) by exact_mod_cast hXN])
      exact le_trans hle_div hgapX
    have hfl_m : (4 * (N + 1) : ℝ) * Real.log (m : ℝ) - 1 < (logDisc N m : ℝ) := by
      simp only [logDisc]; linarith [Nat.lt_floor_add_one ((4 * (N + 1) : ℝ) * Real.log (m : ℝ))]
    have hfl_n : (4 * (N + 1) : ℝ) * Real.log (n : ℝ) - 1 < (logDisc N n : ℝ) := by
      simp only [logDisc]; linarith [Nat.lt_floor_add_one ((4 * (N + 1) : ℝ) * Real.log (n : ℝ))]
    have hfl_X : (logDisc N X : ℝ) ≤ (4 * (N + 1) : ℝ) * Real.log (X : ℝ) := Nat.floor_le hlogX_nn
    have hle_real : (logDisc N m : ℝ) + (logDisc N n : ℝ) ≤ (logDisc N X : ℝ) := by
      exact_mod_cast hle
    have hmul_gap : (4 : ℝ) ≤ (4 * (N + 1) : ℝ) * (Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ)) := by
      have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
      calc (4 : ℝ) = (4 * ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) := by field_simp [hN1_ne]
        _ ≤ (4 * ((N : ℝ) + 1)) * (Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ = (4 * (N + 1) : ℝ) * (Real.log ((X + 1 : ℕ) : ℝ) - Real.log (X : ℝ)) := by push_cast; ring
    nlinarith

/-- Uniform (cutoff-independent) upper bound on `‖dftCoeff P T k‖`. -/
noncomputable def dftBound (P k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 / (P : ℝ) + 1 / (2 * (min k (P - k) : ℝ))

lemma dftBound_nonneg {P k : ℕ} (hk : k ≤ P) : 0 ≤ dftBound P k := by
  unfold dftBound
  split_ifs
  · norm_num
  · have hle : (k : ℝ) ≤ (P : ℝ) := by exact_mod_cast hk
    have hmin : 0 ≤ min (k : ℝ) ((P : ℝ) - (k : ℝ)) := le_min (Nat.cast_nonneg k) (by linarith)
    exact add_nonneg (by positivity) (div_nonneg zero_le_one (mul_nonneg (by norm_num) hmin))

lemma norm_dftCoeff_le_dftBound {P T k : ℕ} (hP : 2 ≤ P) (hTP : T < P) (hkP : k < P) :
    ‖dftCoeff P T k‖ ≤ dftBound P k := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold dftBound
  split_ifs with hk0
  · subst hk0
    have hsum0 : ∑ j ∈ Finset.range (T + 1),
        Complex.exp (-(2 * Real.pi * Complex.I * (((0 : ℕ) : ℝ) * (j : ℝ) / (P : ℝ)))) =
        ((T + 1 : ℕ) : ℂ) := by simp
    rw [dftCoeff, hsum0, norm_mul, one_div, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      inv_mul_eq_div, div_le_one hP_pos]
    exact_mod_cast (by omega : T + 1 ≤ P)
  · have hk1 : 1 ≤ k := by omega
    have hconj :
        ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ))))‖ =
          ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ := by
      rw [← Complex.norm_conj, map_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀]
      ring
    have hrange_split : Finset.range (T + 1) = insert 0 (Finset.Ioc 0 T) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
    have hsum_le :
        ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ ≤
          1 + (P : ℝ) / (2 * (min k (P - k) : ℝ)) := by
      rw [hrange_split, Finset.sum_insert (by simp)]
      have h0 : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ))) = 1 := by simp
      rw [h0]
      have hgeom := PolyaVinogradov.norm_sum_exp_Ioc_le hP hk1 hkP T
      calc ‖(1 : ℂ) + ∑ j ∈ Finset.Ioc 0 T,
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖
          ≤ ‖(1 : ℂ)‖ + ‖∑ j ∈ Finset.Ioc 0 T,
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ :=
            norm_add_le _ _
        _ ≤ 1 + (P : ℝ) / (2 * (min k (P - k) : ℝ)) := by
            rw [norm_one]; linarith [hgeom.1.trans hgeom.2]
    rw [dftCoeff, norm_mul, one_div (P : ℂ), norm_inv, Complex.norm_natCast, hconj, inv_mul_eq_div]
    calc ‖∑ j ∈ Finset.range (T + 1),
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (j : ℝ) / (P : ℝ)))‖ / (P : ℝ)
        ≤ (1 + (P : ℝ) / (2 * (min k (P - k) : ℝ))) / (P : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hP_pos.le
      _ = 1 / (P : ℝ) + 1 / (2 * (min k (P - k) : ℝ)) := by
          have hP_ne : (P : ℝ) ≠ 0 := ne_of_gt hP_pos
          field_simp [hP_ne]

lemma sum_dftBound_le {P : ℕ} (hP : 2 ≤ P) :
    ∑ k ∈ Finset.range P, dftBound P k ≤ Real.log (P : ℝ) + 3 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.range P = insert 0 (Finset.Ico 1 P) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : dftBound P 0 = 1 := by simp [dftBound]
  rw [h0]
  have hIco : ∑ k ∈ Finset.Ico 1 P, dftBound P k =
      (∑ _k ∈ Finset.Ico 1 P, (1 / (P : ℝ))) +
        ∑ k ∈ Finset.Ico 1 P, (1 / (2 * (min k (P - k) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [dftBound, hk0]
  rw [hIco]
  have h1 : ∑ _k ∈ Finset.Ico 1 P, (1 / (P : ℝ)) ≤ 1 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, div_le_one hP_pos]
    exact_mod_cast (by omega : P - 1 ≤ P)
  have h2 := PolyaVinogradov.sum_inv_two_min_le_log_add_one hP
  linarith

/-- **Character-Dependent Cutoff Coupled Bilinear BV Bound**.
Identical bound to `coupled_bilinear_bv_bound`, but with an arbitrary character-dependent cutoff
`1 ≤ X r χ ≤ N`, using the cutoff-independent DFT envelope `dftBound P k`. -/
theorem coupled_bilinear_bv_bound_var
    {Q₀ Q U M_max N : ℕ} (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q)
    (hU : 1 ≤ U) (hUM : U ≤ M_max) (hMN : M_max ≤ N) (hN : 2 ≤ N)
    (X : (r : ℕ) → DirichletCharacter ℂ r → ℕ)
    (hX1 : ∀ r χ, 1 ≤ X r χ) (hXN : ∀ r χ, X r χ ≤ N)
    {α β : ℕ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hα : ∀ M, U ≤ M → M ≤ M_max →
      ∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2 ≤ (M : ℝ) * A ^ 2)
    (hβ : ∀ n, ‖β n‖ ≤ B) :
    ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a), α a * β m * χ a * χ m‖ ≤
      12 * A * B * ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * (2 * Real.log ((N : ℝ) + 2) + 6) *
        ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by
  set T : ℕ := logDisc N N
  set P : ℕ := 2 * T + 2
  have hP : 2 ≤ P := by omega
  have hlogP_le : Real.log (P : ℝ) + 3 ≤ 2 * Real.log ((N : ℝ) + 2) + 6 := by
    have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega : 0 < N))
      linarith
    have hT_le : (T : ℝ) ≤ 4 * ((N : ℝ) + 1) * (N : ℝ) := by
      have hnn : 0 ≤ (4 * (N + 1) : ℝ) * Real.log (N : ℝ) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
      have hfl := Nat.floor_le hnn
      have hcast : (4 * (N + 1) : ℝ) * Real.log (N : ℝ) ≤ 4 * ((N : ℝ) + 1) * (N : ℝ) := by
        push_cast; nlinarith
      exact le_trans hfl hcast
    have hP_le : (P : ℝ) ≤ 10 * ((N : ℝ) + 2) ^ 2 := by
      simp only [P]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hlog10 : Real.log 10 ≤ 3 := by
      have h10 : (10 : ℝ) ≤ Real.exp 3 := by
        have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hpow : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        rw [h3]; linarith [show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
      have := Real.log_le_log (by norm_num) h10
      rwa [Real.log_exp] at this
    have hlogP : Real.log (P : ℝ) ≤ Real.log (10 * ((N : ℝ) + 2) ^ 2) :=
      Real.log_le_log (by positivity) hP_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlogP
    push_cast at hlogP
    linarith
  -- Step 1: Single dyadic block (M, 2M] bound via cutoff-independent DFT envelope
  have hblock : ∀ M : ℕ, U ≤ M → M ≤ M_max →
      ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ ≤
        12 * A * B * (Real.log (P : ℝ) + 3) *
          ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by
    intro M hUM_le hMM_le
    have hM1 : 1 ≤ M := le_trans hU hUM_le
    set α_cut : ℕ → ℂ := fun a => if a ≤ M_max then α a else 0
    have hdft_eq : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
        ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m =
          ∑ k ∈ Finset.range P, dftCoeff P (logDisc N (X r χ)) k *
            ((∑ a ∈ Finset.Ioc M (2 * M),
                (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
             (∑ m ∈ Finset.Ioc 0 (N / M),
                (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)) := by
      intro r χ
      have hTχ_le : logDisc N (X r χ) ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr (hX1 r χ)) (by exact_mod_cast hXN r χ)) (by positivity))
      have hTχP : logDisc N (X r χ) < P := by omega
      have hext :
          ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m =
            ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              (if a * m ≤ X r χ then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) := by
        apply Finset.sum_congr rfl; intro a ha
        have haM : M < a := (Finset.mem_Ioc.mp ha).1
        have hsub : Finset.Ioc 0 (X r χ / a) ⊆ Finset.Ioc 0 (N / M) := by
          intro m hm; simp only [Finset.mem_Ioc] at hm ⊢
          exact ⟨hm.1, le_trans hm.2 (le_trans (Nat.div_le_div_right (hXN r χ))
            (Nat.div_le_div_left (le_of_lt haM) (by omega)))⟩
        calc ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m
            = ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                (if a * m ≤ X r χ then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) := by
              apply Finset.sum_congr rfl; intro m hm
              have hm_le : m ≤ X r χ / a := (Finset.mem_Ioc.mp hm).2
              have ham : a * m ≤ X r χ := le_trans (Nat.mul_le_mul_left a hm_le) (Nat.mul_div_le (X r χ) a)
              rw [if_pos ham, one_mul]
          _ = ∑ m ∈ Finset.Ioc 0 (N / M),
                (if a * m ≤ X r χ then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) := by
              apply Finset.sum_subset hsub
              intro m hm hnot
              simp only [Finset.mem_Ioc] at hm hnot
              have hgt : ¬ a * m ≤ X r χ := by
                intro hle
                have : m ≤ X r χ / a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rwa [mul_comm])
                exact hnot ⟨hm.1, this⟩
              rw [if_neg hgt, zero_mul]
      rw [hext]
      have hterm_dft : ∀ a ∈ Finset.Ioc M (2 * M), ∀ m ∈ Finset.Ioc 0 (N / M),
          (if a * m ≤ X r χ then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m) =
            ∑ k ∈ Finset.range P, dftCoeff P (logDisc N (X r χ)) k *
              ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
               (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) := by
        intro a ha m hm
        by_cases ha_le : a ≤ M_max
        · have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
          have haN : a ≤ N := le_trans ha_le hMN
          have hmN : m ≤ N := le_trans (Finset.mem_Ioc.mp hm).2 (Nat.div_le_self N M)
          have hda : logDisc N a ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by exact_mod_cast haN)) (by positivity))
          have hdm : logDisc N m ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (by exact_mod_cast hmN)) (by positivity))
          have hxP : logDisc N a + logDisc N m < P := by omega
          have hiff := logDisc_add_le_iff_of_le (hX1 r χ) (hXN r χ) ha1 hm1
          have hind : (if a * m ≤ X r χ then (1 : ℂ) else 0) =
              if logDisc N a + logDisc N m ≤ logDisc N (X r χ) then (1 : ℂ) else 0 := by
            simp only [hiff]
          rw [hind, dft_indicator_eq hP hTχP hxP, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          have hexp :
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((logDisc N a + logDisc N m : ℕ) : ℝ) / (P : ℝ))) =
                Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) *
                Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
        · simp only [α_cut, if_neg ha_le, zero_mul, mul_zero, Finset.sum_const_zero]
      calc ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              (if a * m ≤ X r χ then (1 : ℂ) else 0) * (α_cut a * β m * χ a * χ m)
          = ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              ∑ k ∈ Finset.range P, dftCoeff P (logDisc N (X r χ)) k *
                ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
                 (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) := by
            apply Finset.sum_congr rfl; intro a ha
            exact Finset.sum_congr rfl fun m hm => hterm_dft a ha m hm
        _ = ∑ a ∈ Finset.Ioc M (2 * M), ∑ k ∈ Finset.range P, ∑ m ∈ Finset.Ioc 0 (N / M),
              dftCoeff P (logDisc N (X r χ)) k *
                ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
                 (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) := by
            apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range P, ∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (N / M),
              dftCoeff P (logDisc N (X r χ)) k *
                ((α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ))) * χ a) *
                 (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ))) * χ m)) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range P, dftCoeff P (logDisc N (X r χ)) k *
              ((∑ a ∈ Finset.Ioc M (2 * M),
                  (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
               (∑ m ∈ Finset.Ioc 0 (N / M),
                  (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)) := by
            apply Finset.sum_congr rfl; intro k _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum, Finset.mul_sum]
    -- Apply triangle inequality with cutoff-independent dftBound P k
    have htri :
        ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m‖ ≤
          ∑ k ∈ Finset.range P, dftBound P k *
            ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖(∑ a ∈ Finset.Ioc M (2 * M),
                    (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                 (∑ m ∈ Finset.Ioc 0 (N / M),
                    (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ := by
      have hpt : ∀ r ∈ Finset.Icc Q₀ Q,
          (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m‖ ≤
          ∑ k ∈ Finset.range P, dftBound P k *
            ((1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖(∑ a ∈ Finset.Ioc M (2 * M),
                    (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                 (∑ m ∈ Finset.Ioc 0 (N / M),
                    (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖) := by
        intro r _
        calc (1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r,
                  ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m‖
            ≤ (1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r, ∑ k ∈ Finset.range P,
                  dftBound P k *
                    ‖(∑ a ∈ Finset.Ioc M (2 * M),
                        (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                     (∑ m ∈ Finset.Ioc 0 (N / M),
                        (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum; intro χ _
              rw [hdft_eq r χ]
              have hTχ_le : logDisc N (X r χ) ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left
                (Real.log_le_log (Nat.cast_pos.mpr (hX1 r χ)) (by exact_mod_cast hXN r χ)) (by positivity))
              have hTχP : logDisc N (X r χ) < P := by omega
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right
                (norm_dftCoeff_le_dftBound hP hTχP (Finset.mem_range.mp hk)) (norm_nonneg _)
          _ = ∑ k ∈ Finset.range P, dftBound P k *
                ((1 / (r.totient : ℝ)) *
                  ∑ χ ∈ MultLargeSieve.primitiveChars r,
                    ‖(∑ a ∈ Finset.Ioc M (2 * M),
                        (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                     (∑ m ∈ Finset.Ioc 0 (N / M),
                        (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖) := by
              rw [Finset.sum_comm, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro k _
              rw [← Finset.mul_sum]; ring
      calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m‖
          ≤ ∑ r ∈ Finset.Icc Q₀ Q, ∑ k ∈ Finset.range P, dftBound P k *
              ((1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r,
                  ‖(∑ a ∈ Finset.Ioc M (2 * M),
                      (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                   (∑ m ∈ Finset.Ioc 0 (N / M),
                      (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖) :=
            Finset.sum_le_sum hpt
        _ = ∑ k ∈ Finset.range P, dftBound P k *
              ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
                ∑ χ ∈ MultLargeSieve.primitiveChars r,
                  ‖(∑ a ∈ Finset.Ioc M (2 * M),
                      (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
                   (∑ m ∈ Finset.Ioc 0 (N / M),
                      (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.mul_sum]
    have hnorm_exp : ∀ (k d : ℕ),
        ‖Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (d : ℝ) / (P : ℝ)))‖ = 1 := by
      intro k d
      have harg : 2 * Real.pi * Complex.I * ((k : ℝ) * (d : ℝ) / (P : ℝ)) =
          ((2 * Real.pi * ((k : ℝ) * (d : ℝ) / (P : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hper_k : ∀ k ∈ Finset.range P,
        ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖(∑ a ∈ Finset.Ioc M (2 * M),
                  (α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))) * χ a) *
               (∑ m ∈ Finset.Ioc 0 (N / M),
                  (β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))) * χ m)‖ ≤
          12 * A * B *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by
      intro k _
      have hαk : ∑ a ∈ Finset.Ioc M (2 * M),
          ‖α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))‖ ^ 2 ≤
          (M : ℝ) * A ^ 2 := by
        calc ∑ a ∈ Finset.Ioc M (2 * M),
                ‖α_cut a * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N a : ℝ) / (P : ℝ)))‖ ^ 2
            ≤ ∑ a ∈ Finset.Ioc M (2 * M), ‖α a‖ ^ 2 := by
              apply Finset.sum_le_sum; intro a _
              rw [norm_mul, hnorm_exp, mul_one]
              simp only [α_cut]
              split_ifs
              · exact le_rfl
              · rw [norm_zero, zero_pow (by norm_num)]; exact sq_nonneg _
          _ ≤ (M : ℝ) * A ^ 2 := hα M hUM_le hMM_le
      have hβk : ∑ m ∈ Finset.Ioc 0 (N / M),
          ‖β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))‖ ^ 2 ≤
          ((N / M : ℕ) : ℝ) * B ^ 2 := by
        calc ∑ m ∈ Finset.Ioc 0 (N / M),
                ‖β m * Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * (logDisc N m : ℝ) / (P : ℝ)))‖ ^ 2
            ≤ ∑ _m ∈ Finset.Ioc 0 (N / M), B ^ 2 := by
              apply Finset.sum_le_sum; intro m _
              rw [norm_mul, hnorm_exp, mul_one]
              exact pow_le_pow_left₀ (norm_nonneg _) (hβ m) 2
          _ = ((N / M : ℕ) : ℝ) * B ^ 2 := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
      have hbv := sum_dyadic_R_bv_bound_l2 hQ₀ hQ hM1 hA hB hαk hβk
      have hUM_sqrt : (N : ℝ) / Real.sqrt (M : ℝ) ≤ (N : ℝ) / Real.sqrt (U : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (Real.sqrt_le_sqrt (by exact_mod_cast hUM_le))
      have hMM_sqrt : Real.sqrt ((N : ℝ) * (M : ℝ)) ≤ Real.sqrt ((N : ℝ) * (M_max : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hMM_le) (Nat.cast_nonneg N))
      have hmono :
          (N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((N : ℝ) / Real.sqrt (M : ℝ) + Real.sqrt ((N : ℝ) * (M : ℝ))) ≤
            (N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))) := by
        gcongr
      exact le_trans hbv (mul_le_mul_of_nonneg_left hmono (by positivity))
    calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc M (2 * M), ∑ m ∈ Finset.Ioc 0 (X r χ / a), α_cut a * β m * χ a * χ m‖
        ≤ ∑ k ∈ Finset.range P, dftBound P k *
            (12 * A * B *
              ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
                ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                  ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) :=
          le_trans htri (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hper_k k hk) (dftBound_nonneg (le_of_lt (Finset.mem_range.mp hk))))
      _ = (∑ k ∈ Finset.range P, dftBound P k) *
            (12 * A * B *
              ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
                ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                  ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.log (P : ℝ) + 3) *
            (12 * A * B *
              ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
                ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                  ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) :=
          mul_le_mul_of_nonneg_right (sum_dftBound_le hP) (by positivity)
      _ = 12 * A * B * (Real.log (P : ℝ) + 3) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by ring
  -- Step 2: Partition Ioc U M_max into dyadic blocks Ioc (U * 2^j) (2 * (U * 2^j))
  set J : ℕ := Nat.log 2 (M_max / U)
  have hpart : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
      ∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a), α a * β m * χ a * χ m =
        ∑ j ∈ Finset.range (J + 1),
          ∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
            ∑ m ∈ Finset.Ioc 0 (X r χ / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m := by
    intro r χ
    have hdisj : (Finset.range (J + 1) : Set ℕ).PairwiseDisjoint
        (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_Ioc] at ha₁ ha₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 * 2 ^ j₁ ≤ 2 ^ j₂ := by
          calc 2 * 2 ^ j₁ = 2 ^ (j₁ + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 * (U * 2 ^ j₁) ≤ U * 2 ^ j₂ := by
          calc 2 * (U * 2 ^ j₁) = U * (2 * 2 ^ j₁) := by ring
            _ ≤ U * 2 ^ j₂ := Nat.mul_le_mul_left U hpow
        omega
      · have hpow : 2 * 2 ^ j₂ ≤ 2 ^ j₁ := by
          calc 2 * 2 ^ j₂ = 2 ^ (j₂ + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 * (U * 2 ^ j₂) ≤ U * 2 ^ j₁ := by
          calc 2 * (U * 2 ^ j₂) = U * (2 * 2 ^ j₂) := by ring
            _ ≤ U * 2 ^ j₁ := Nat.mul_le_mul_left U hpow
        omega
    have hsub : Finset.Ioc U M_max ⊆
        (Finset.range (J + 1)).biUnion (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))) := by
      intro a ha
      rw [Finset.mem_Ioc] at ha
      set j : ℕ := Nat.log 2 ((a - 1) / U)
      have ha1_ge : U ≤ a - 1 := by omega
      have hdiv_pos : 0 < (a - 1) / U := Nat.div_pos ha1_ge (by omega)
      have hj_le : j ≤ J := Nat.log_mono_right (Nat.div_le_div_right (by omega : a - 1 ≤ M_max))
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have h1 : U * 2 ^ j ≤ U * ((a - 1) / U) :=
          Nat.mul_le_mul_left U (Nat.pow_log_le_self 2 hdiv_pos.ne')
        have h2 : U * ((a - 1) / U) ≤ a - 1 := Nat.mul_div_le (a - 1) U
        omega
      · have hlt : (a - 1) / U < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
        have h1 : a - 1 < U * ((a - 1) / U + 1) := Nat.lt_mul_div_succ (a - 1) (by omega)
        have h2 : U * ((a - 1) / U + 1) ≤ U * 2 ^ (j + 1) := Nat.mul_le_mul_left U (by omega)
        have h3 : U * 2 ^ (j + 1) = 2 * (U * 2 ^ j) := by rw [pow_succ]; ring
        omega
    rw [← Finset.sum_biUnion hdisj]
    calc ∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a), α a * β m * χ a * χ m
        = ∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a),
            (if a ≤ M_max then α a else 0) * β m * χ a * χ m := by
          apply Finset.sum_congr rfl; intro a ha
          simp only [if_pos (Finset.mem_Ioc.mp ha).2]
      _ = ∑ a ∈ (Finset.range (J + 1)).biUnion (fun j => Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j))),
            ∑ m ∈ Finset.Ioc 0 (X r χ / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m := by
          apply Finset.sum_subset hsub
          intro a ha hnot
          obtain ⟨j, _, haj⟩ := Finset.mem_biUnion.mp ha
          have haU : U < a := lt_of_le_of_lt (Nat.le_mul_of_pos_right U (by positivity))
            (Finset.mem_Ioc.mp haj).1
          have hgt : ¬ a ≤ M_max := fun hle => hnot (Finset.mem_Ioc.mpr ⟨haU, hle⟩)
          simp only [if_neg hgt, zero_mul, Finset.sum_const_zero]
  have htri_J :
      ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a), α a * β m * χ a * χ m‖ ≤
        ∑ j ∈ Finset.range (J + 1),
          ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
                  ∑ m ∈ Finset.Ioc 0 (X r χ / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ := by
    calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a), α a * β m * χ a * χ m‖
        ≤ ∑ r ∈ Finset.Icc Q₀ Q, ∑ j ∈ Finset.range (J + 1),
            (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
                    ∑ m ∈ Finset.Ioc 0 (X r χ / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ := by
          apply Finset.sum_le_sum; intro r _
          rw [← Finset.mul_sum, ← Finset.sum_comm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro χ _
          rw [hpart r χ]
          exact norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (J + 1),
            ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc (U * 2 ^ j) (2 * (U * 2 ^ j)),
                    ∑ m ∈ Finset.Ioc 0 (X r χ / a), (if a ≤ M_max then α a else 0) * β m * χ a * χ m‖ :=
          Finset.sum_comm
  have hJ_le : ((J + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 M_max + 1 : ℕ) : ℝ) := by
    have : J ≤ Nat.log 2 M_max := Nat.log_mono_right (Nat.div_le_self M_max U)
    exact_mod_cast (by omega : J + 1 ≤ Nat.log 2 M_max + 1)
  calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ a ∈ Finset.Ioc U M_max, ∑ m ∈ Finset.Ioc 0 (X r χ / a), α a * β m * χ a * χ m‖
      ≤ ∑ _j ∈ Finset.range (J + 1),
          (12 * A * B * (Real.log (P : ℝ) + 3) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) := by
        refine le_trans htri_J (Finset.sum_le_sum fun j hj => ?_)
        have hj_le : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hMj_ge : U ≤ U * 2 ^ j := Nat.le_mul_of_pos_right U (Nat.two_pow_pos j)
        have hdiv_pos : 0 < M_max / U := Nat.div_pos hUM (by omega)
        have hMj_le : U * 2 ^ j ≤ M_max := by
          calc U * 2 ^ j ≤ U * 2 ^ J := Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by norm_num) hj_le)
            _ ≤ U * (M_max / U) := Nat.mul_le_mul_left U (Nat.pow_log_le_self 2 hdiv_pos.ne')
            _ ≤ M_max := Nat.mul_div_le M_max U
        exact hblock (U * 2 ^ j) hMj_ge hMj_le
    _ = ((J + 1 : ℕ) : ℝ) *
          (12 * A * B * (Real.log (P : ℝ) + 3) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 M_max + 1 : ℕ) : ℝ) *
          (12 * A * B * (2 * Real.log ((N : ℝ) + 2) + 6) *
            ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
              ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
                ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))))) := by
        have hlogP_nn : 0 ≤ Real.log (P : ℝ) + 3 := by
          have : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))
          linarith
        have h4nn : 0 ≤ (N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))) := by positivity
        gcongr
    _ = 12 * A * B * ((Nat.log 2 M_max + 1 : ℕ) : ℝ) * (2 * Real.log ((N : ℝ) + 2) + 6) *
          ((N : ℝ) / (Q₀ : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
            ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))) := by ring

/-- Character-dependent cutoff Type Ia BV bound (Abel summation + Pólya-Vinogradov). -/
theorem typeIa_bv_bound_var {Q₀ Q U N : ℕ} (hQ₀ : 2 ≤ Q₀) (hQ : Q₀ ≤ Q) (hUN : U ≤ N)
    (X : (r : ℕ) → DirichletCharacter ℂ r → ℕ)
    (hUX : ∀ r χ, U ≤ X r χ) (hXN : ∀ r χ, X r χ ≤ N) :
    ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
      4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) *
        (Real.log ((Q : ℝ) + 2) + 1) := by
  have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hlogQ_nn : 0 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
    have : 0 ≤ Real.log ((Q : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q])
    linarith
  have hmod : ∀ r ∈ Finset.Icc Q₀ Q,
      (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
        4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
    intro r hr
    have hr2 : 2 ≤ r := le_trans hQ₀ (Finset.mem_Icc.mp hr).1
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
    have htot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hchar : ∀ χ ∈ MultLargeSieve.primitiveChars r,
        ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
          ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
          4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
      intro χ hχ_mem
      have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
      have hsqrt_le : Real.sqrt (r : ℝ) ≤ Real.sqrt (Q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrQ)
      have hlogr_le : Real.log (r : ℝ) + 1 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
        linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by linarith [show (r : ℝ) ≤ (Q : ℝ) by exact_mod_cast hrQ] : (r : ℝ) ≤ (Q : ℝ) + 2)]
      have hlogr_nn : 0 ≤ Real.log (r : ℝ) + 1 := by
        have : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
        linarith
      calc ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖
          ≤ ∑ d ∈ Finset.Icc 1 U, ‖(μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ := norm_sum_le _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 U,
              (4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
            apply Finset.sum_le_sum; intro d _
            rw [norm_mul, norm_mul]
            have hmu : ‖(μ d : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]; exact abs_moebius_le_one d
            have hχd : ‖χ d‖ ≤ 1 := PolyaVinogradov.norm_dirichletCharacter_le_one χ d
            have hsplit_m :
                ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m =
                  (∑ m ∈ Finset.Ioc 0 (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m) -
                  (∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m) := by
              have hle : U / d ≤ X r χ / d := Nat.div_le_div_right (hUX r χ)
              have hu : Finset.Ioc 0 (X r χ / d) = Finset.Ioc 0 (U / d) ∪ Finset.Ioc (U / d) (X r χ / d) := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_union]
                have := Nat.zero_le (U / d); omega
              have hdisj : Disjoint (Finset.Ioc 0 (U / d)) (Finset.Ioc (U / d) (X r χ / d)) := by
                rw [Finset.disjoint_left]; intro m h1 h2
                simp only [Finset.mem_Ioc] at h1 h2; omega
              rw [hu, Finset.sum_union hdisj]; ring
            have hinner :
                ‖∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
                  4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
              rw [hsplit_m]
              have h1 := norm_sum_log_mul_char_le hr2 hχ (X r χ / d)
              have h2 := norm_sum_log_mul_char_le hr2 hχ (U / d)
              have hlog1 : Real.log (((X r χ / d : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
                Real.log_le_log (by positivity) (by
                  have : ((X r χ / d : ℕ) : ℝ) ≤ (N : ℝ) := by
                    exact_mod_cast le_trans (Nat.div_le_self (X r χ) d) (hXN r χ)
                  linarith)
              have hlog2 : Real.log (((U / d : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
                Real.log_le_log (by positivity) (by
                  have : ((U / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (Nat.div_le_self U d) hUN
                  linarith)
              have hrQ_prod : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1) ≤
                  Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) :=
                mul_le_mul hsqrt_le hlogr_le hlogr_nn (Real.sqrt_nonneg _)
              have h1' : ‖∑ m ∈ Finset.Ioc 0 (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
                  2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
                have hnn : 0 ≤ Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1) := mul_nonneg (Real.sqrt_nonneg _) hlogr_nn
                calc ‖∑ m ∈ Finset.Ioc 0 (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖
                    ≤ 2 * Real.log (((X r χ / d : ℕ) : ℝ) + 2) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1)) := by linarith
                  _ ≤ 2 * Real.log ((N : ℝ) + 2) * (Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by gcongr
                  _ = 2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring
              have h2' : ‖∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
                  2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
                calc ‖∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m‖
                    ≤ 2 * Real.log (((U / d : ℕ) : ℝ) + 2) * (Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1)) := by linarith
                  _ ≤ 2 * Real.log ((N : ℝ) + 2) * (Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by gcongr
                  _ = 2 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring
              linarith [norm_sub_le (∑ m ∈ Finset.Ioc 0 (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m)
                (∑ m ∈ Finset.Ioc 0 (U / d), (Real.log (m : ℝ) : ℂ) * χ m)]
            have h12 : ‖(μ d : ℂ)‖ * ‖χ d‖ ≤ 1 := by
              calc ‖(μ d : ℂ)‖ * ‖χ d‖ ≤ 1 * 1 := mul_le_mul hmu hχd (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            calc ‖(μ d : ℂ)‖ * ‖χ d‖ *
                  ‖∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖
                ≤ 1 * (4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
                  mul_le_mul h12 hinner (norm_nonneg _) zero_le_one
              _ = 4 * Real.log ((N : ℝ) + 2) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := one_mul _
        _ = 4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : U + 1 - 1 = U := by omega
            rw [this]; ring
    have hcard_le : ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ (r.totient : ℝ) := by
      exact_mod_cast PolyaVinogradov.card_primitiveChars_le_totient (by omega : 1 ≤ r)
    have hratio : (1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one htot_pos]; exact hcard_le
    calc (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖
        ≤ (1 / (r.totient : ℝ)) *
            ∑ _χ ∈ MultLargeSieve.primitiveChars r,
              (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchar) (by positivity)
      _ = ((1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ)) *
            (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := one_mul _
  have hcard_Q : ((Finset.Icc Q₀ Q).card : ℝ) ≤ (Q : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - Q₀ ≤ Q)
  calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
              ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖
      ≤ ∑ _r ∈ Finset.Icc Q₀ Q,
          (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        Finset.sum_le_sum hmod
    _ = ((Finset.Icc Q₀ Q).card : ℝ) *
          (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        mul_le_mul_of_nonneg_right hcard_Q (by positivity)
    _ = 4 * Real.log ((N : ℝ) + 2) * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring

/-- Character-dependent cutoff Type Ib-small BV bound via Pólya-Vinogradov. -/
theorem typeIb_small_bv_bound_var {Q₀ Q U : ℕ} (hQ₀ : 2 ≤ Q₀) (hQ : Q₀ ≤ Q)
    (X : (r : ℕ) → DirichletCharacter ℂ r → ℕ) (hUX : ∀ r χ, U ≤ X r χ)
    (c : ℕ → ℂ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc : ∀ d, ‖c d‖ ≤ C₀) :
    ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ ≤
      2 * C₀ * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
  have hlogQ_nn : 0 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
    have : 0 ≤ Real.log ((Q : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Q])
    linarith
  have hmod : ∀ r ∈ Finset.Icc Q₀ Q,
      (1 / (r.totient : ℝ)) *
        ∑ χ ∈ MultLargeSieve.primitiveChars r,
          ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ ≤
        2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
    intro r hr
    have hr2 : 2 ≤ r := le_trans hQ₀ (Finset.mem_Icc.mp hr).1
    have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
    have htot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
    have hchar : ∀ χ ∈ MultLargeSieve.primitiveChars r,
        ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ ≤
          2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
      intro χ hχ_mem
      have hχ : χ.IsPrimitive := (Finset.mem_filter.mp hχ_mem).2
      have hsqrt_le : Real.sqrt (r : ℝ) ≤ Real.sqrt (Q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hrQ)
      have hlogr_le : Real.log (r : ℝ) + 1 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
        linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega))
          (by linarith [show (r : ℝ) ≤ (Q : ℝ) by exact_mod_cast hrQ] : (r : ℝ) ≤ (Q : ℝ) + 2)]
      have hlogr_nn : 0 ≤ Real.log (r : ℝ) + 1 := by
        have : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
        linarith
      have hrQ_prod : Real.sqrt (r : ℝ) * (Real.log (r : ℝ) + 1) ≤
          Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) :=
        mul_le_mul hsqrt_le hlogr_le hlogr_nn (Real.sqrt_nonneg _)
      calc ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖
          ≤ ∑ b ∈ Finset.Icc 1 U, ‖c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ := norm_sum_le _ _
        _ ≤ ∑ _b ∈ Finset.Icc 1 U,
              (2 * C₀ * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
            apply Finset.sum_le_sum; intro b _
            rw [norm_mul, norm_mul]
            have hχb : ‖χ b‖ ≤ 1 := PolyaVinogradov.norm_dirichletCharacter_le_one χ b
            have hcb : ‖c b‖ * ‖χ b‖ ≤ C₀ := by
              calc ‖c b‖ * ‖χ b‖ ≤ C₀ * 1 := mul_le_mul (hc b) hχb (norm_nonneg _) hC₀
                _ = C₀ := mul_one _
            have hsplit_m :
                ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m =
                  (∑ m ∈ Finset.Ioc 0 (X r χ / b), χ m) - (∑ m ∈ Finset.Ioc 0 (U / b), χ m) := by
              have hle : U / b ≤ X r χ / b := Nat.div_le_div_right (hUX r χ)
              have hu : Finset.Ioc 0 (X r χ / b) = Finset.Ioc 0 (U / b) ∪ Finset.Ioc (U / b) (X r χ / b) := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_union]
                have := Nat.zero_le (U / b); omega
              have hdisj : Disjoint (Finset.Ioc 0 (U / b)) (Finset.Ioc (U / b) (X r χ / b)) := by
                rw [Finset.disjoint_left]; intro m h1 h2
                simp only [Finset.mem_Ioc] at h1 h2; omega
              rw [hu, Finset.sum_union hdisj]; ring
            have hinner : ‖∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ ≤
                2 * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
              rw [hsplit_m]
              have h1 := le_trans (PolyaVinogradov.norm_sum_primitive_le hr2 hχ (X r χ / b)) hrQ_prod
              have h2 := le_trans (PolyaVinogradov.norm_sum_primitive_le hr2 hχ (U / b)) hrQ_prod
              linarith [norm_sub_le (∑ m ∈ Finset.Ioc 0 (X r χ / b), χ m) (∑ m ∈ Finset.Ioc 0 (U / b), χ m)]
            calc ‖c b‖ * ‖χ b‖ * ‖∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖
                ≤ C₀ * (2 * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
                  mul_le_mul hcb hinner (norm_nonneg _) hC₀
              _ = 2 * C₀ * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring
        _ = 2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : U + 1 - 1 = U := by omega
            rw [this]; ring
    have hcard_le : ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ (r.totient : ℝ) := by
      exact_mod_cast PolyaVinogradov.card_primitiveChars_le_totient (by omega : 1 ≤ r)
    have hratio : (1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one htot_pos]; exact hcard_le
    calc (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖
        ≤ (1 / (r.totient : ℝ)) *
            ∑ _χ ∈ MultLargeSieve.primitiveChars r,
              (2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchar) (by positivity)
      _ = ((1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ)) *
            (2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := one_mul _
  have hcard_Q : ((Finset.Icc Q₀ Q).card : ℝ) ≤ (Q : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - Q₀ ≤ Q)
  calc ∑ r ∈ Finset.Icc Q₀ Q, (1 / (r.totient : ℝ)) *
          ∑ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ b ∈ Finset.Icc 1 U, c b * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖
      ≤ ∑ _r ∈ Finset.Icc Q₀ Q,
          (2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        Finset.sum_le_sum hmod
    _ = ((Finset.Icc Q₀ Q).card : ℝ) *
          (2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) * (2 * C₀ * (U : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1)) :=
        mul_le_mul_of_nonneg_right hcard_Q (by positivity)
    _ = 2 * C₀ * (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) * (Real.log ((Q : ℝ) + 2) + 1) := by ring

set_option maxHeartbeats 4000000 in
/-- **Main Theorem: Uniform-in-`x` (`sup_{x ≤ N}`) Large-Conductor Primitive-Character Vaughan Bombieri-Vinogradov Theorem**.
Unconditionally, for every `A : ℕ`, there exist `B : ℕ`, `C > 0`, and `N₀ : ℕ` such that for all `N ≥ N₀`:
`∑ r ∈ Ioc ((⌊log(N+2)⌋ + 1)^(A+12)) (⌊√N⌋ / (⌊log(N+2)⌋ + 1)^B),`
`  (1 / φ(r)) * ∑ χ ∈ primitiveChars r, sup_{x ≤ N} ‖∑ k ∈ Ioc 0 x, Λ(k) χ(k)‖ ≤ C * N / (log(N+2))^A`. -/
theorem vaughan_bv_large_conductors_sup (A : ℕ) :
    ∃ (B : ℕ) (C : ℝ), 0 < C ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∑ r ∈ Finset.Ioc ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ (A + 12))
                         (Nat.sqrt N / (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ B),
          (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun x => ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖) ≤
          C * (N : ℝ) / (Real.log ((N : ℝ) + 2)) ^ A := by
  refine ⟨A + 10, 300010, by norm_num, ?_⟩
  obtain ⟨N₁, hN₁⟩ := log_add_one_pow_le_sqrt_fourth_root (A + 25)
  use max 100 N₁
  intro N hN
  have hN100 : 100 ≤ N := le_trans (le_max_left _ _) hN
  have hN_N1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  set L : ℝ := Real.log ((N : ℝ) + 2)
  set Lnat : ℕ := Nat.floor L + 1
  set Q₀ : ℕ := Lnat ^ (A + 12)
  set Q : ℕ := Nat.sqrt N / Lnat ^ (A + 10)
  set U : ℕ := Nat.sqrt (Nat.sqrt N)
  have hL_ge1 : 1 ≤ L := by
    have h1 : Real.exp 1 ≤ (N : ℝ) + 2 := by
      have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hL_le_Lnat : L ≤ (Lnat : ℝ) := by
    simp only [Lnat]; push_cast; exact le_of_lt (Nat.lt_floor_add_one L)
  have hLnat_le : (Lnat : ℝ) ≤ L + 1 := by
    simp only [Lnat]; push_cast; linarith [Nat.floor_le hL_pos.le]
  have hLnat_ge2 : 2 ≤ Lnat := by
    have : 1 ≤ Nat.floor L := Nat.le_floor (by simpa using hL_ge1)
    omega
  have hQ₀_ge2 : 2 ≤ Q₀ := by
    have : 2 ^ 1 ≤ Lnat ^ (A + 12) := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_left hLnat_ge2 (A + 12))
    simpa [Q₀] using this
  have hU_ge2 : 2 ≤ U := by
    have h1 : 4 ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by omega)
    exact (Nat.le_sqrt).mpr (by omega)
  have hU2_le_sqrtN : U * U ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
  have hU2_le_N : U * U ≤ N := le_trans hU2_le_sqrtN (Nat.sqrt_le_self N)
  have hU4_le_N : (U * U) * (U * U) ≤ N :=
    le_trans (Nat.mul_le_mul hU2_le_sqrtN hU2_le_sqrtN) (Nat.sqrt_le N)
  have hU_le_N : U ≤ N := le_trans (Nat.le_mul_self U) hU2_le_N
  have hU_le_NdivU : U ≤ N / U := (Nat.le_div_iff_mul_le (by omega : 0 < U)).mpr hU2_le_N
  have hU2_le_NdivU : U * U ≤ N / U := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < U)]
    calc (U * U) * U ≤ (U * U) * (U * U) := Nat.mul_le_mul_left (U * U) (Nat.le_mul_self U)
      _ ≤ N := hU4_le_N
  by_cases hQ_le : Q ≤ Q₀
  · have hempty : Finset.Ioc Q₀ Q = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hQ₀1_le_Q : Q₀ + 1 ≤ Q := by omega
    have hQ_pos : 1 ≤ Q := by omega
    have hIoc_eq : Finset.Ioc Q₀ Q = Finset.Icc (Q₀ + 1) Q := by
      ext r; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc_eq]
    have hL_vs_U : (L + 1) ^ (A + 25) ≤ Real.sqrt (U : ℝ) := hN₁ N hN_N1
    have hL1_ge1 : 1 ≤ L + 1 := by linarith
    have hL1_le_2L : L + 1 ≤ 2 * L := by linarith
    have hQ_real_le : (Q : ℝ) ≤ Real.sqrt (N : ℝ) / L ^ (A + 10) := by
      have hQ_div : (Q : ℝ) ≤ (Nat.sqrt N : ℝ) / ((Lnat : ℝ) ^ (A + 10)) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : Q * Lnat ^ (A + 10) ≤ Nat.sqrt N := Nat.div_mul_le_self (Nat.sqrt N) (Lnat ^ (A + 10))
        exact_mod_cast hnat
      have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        have : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
        rw [sq]; exact_mod_cast this
      have hpow_le : L ^ (A + 10) ≤ (Lnat : ℝ) ^ (A + 10) :=
        pow_le_pow_left₀ hL_pos.le hL_le_Lnat (A + 10)
      calc (Q : ℝ) ≤ (Nat.sqrt N : ℝ) / ((Lnat : ℝ) ^ (A + 10)) := hQ_div
        _ ≤ Real.sqrt (N : ℝ) / ((Lnat : ℝ) ^ (A + 10)) := div_le_div_of_nonneg_right hsqrt_le (by positivity)
        _ ≤ Real.sqrt (N : ℝ) / L ^ (A + 10) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hpow_le
    have hQ_le_N : Q ≤ N := le_trans (Nat.div_le_self _ _) (Nat.sqrt_le_self N)
    have hlogQ_le : Real.log ((Q : ℝ) + 2) + 1 ≤ L + 1 := by
      linarith [Real.log_le_log (by positivity)
        (by linarith [show (Q : ℝ) ≤ (N : ℝ) by exact_mod_cast hQ_le_N] : (Q : ℝ) + 2 ≤ (N : ℝ) + 2)]
    have hlog2N_le : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * (L + 1) := by
      have h2pow : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hlog := Real.log_le_log (by positivity) (by linarith : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) + 2)
      rw [Real.log_pow] at hlog
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have := Real.log_le_log (Real.exp_pos _) h1
        rwa [Real.log_exp] at this
      push_cast; nlinarith
    have hlog2Q_le : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 2 * (L + 1) := by
      have : Nat.log 2 Q ≤ Nat.log 2 N := Nat.log_mono_right hQ_le_N
      have hcast : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.log 2 Q + 1 ≤ Nat.log 2 N + 1)
      linarith
    have hUQQ_le : (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) ≤ (N : ℝ) / L ^ (A + 10) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hU_sq : (U : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Real.sqrt_nonneg _),
            Real.le_sqrt (sq_nonneg _) (Nat.cast_nonneg _)]
        have : U ^ 4 ≤ N := by calc U ^ 4 = (U * U) * (U * U) := by ring
                               _ ≤ N := hU4_le_N
        have hcast : (U : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast this
        linarith [show ((U : ℝ) ^ 2) ^ 2 = (U : ℝ) ^ 4 by ring]
      have hsqrtQ : Real.sqrt (Q : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) := by
        apply Real.sqrt_le_sqrt
        calc (Q : ℝ) ≤ Real.sqrt (N : ℝ) / L ^ (A + 10) := hQ_real_le
          _ ≤ Real.sqrt (N : ℝ) / 1 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one (one_le_pow₀ hL_ge1)
          _ = Real.sqrt (N : ℝ) := div_one _
      have hU_sqrtQ : (U : ℝ) * Real.sqrt (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
        calc (U : ℝ) * Real.sqrt (Q : ℝ)
            ≤ Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt (Real.sqrt (N : ℝ)) :=
              mul_le_mul hU_sq hsqrtQ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = Real.sqrt (N : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      calc (U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ)
          = ((U : ℝ) * Real.sqrt (Q : ℝ)) * (Q : ℝ) := by ring
        _ ≤ Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / L ^ (A + 10)) :=
            mul_le_mul hU_sqrtQ hQ_real_le (Nat.cast_nonneg Q) (Real.sqrt_nonneg _)
        _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / L ^ (A + 10) := by ring
        _ = (N : ℝ) / L ^ (A + 10) := by rw [Real.mul_self_sqrt hN_pos.le]
    -- Choose x_of r χ ∈ Icc 0 N attaining the sup' for each (r, χ), and clamp below at U * U
    have hex : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
        ∃ x ∈ Finset.Icc 0 N,
          (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun y => ‖∑ k ∈ Finset.Ioc 0 y, (Λ k : ℂ) * χ k‖) =
            ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖ :=
      fun r χ => Finset.exists_mem_eq_sup' ⟨0, by simp⟩ (fun y => ‖∑ k ∈ Finset.Ioc 0 y, (Λ k : ℂ) * χ k‖)
    let x_of : (r : ℕ) → DirichletCharacter ℂ r → ℕ := fun r χ => Classical.choose (hex r χ)
    have hx_mem : ∀ r χ, x_of r χ ∈ Finset.Icc 0 N := fun r χ => (Classical.choose_spec (hex r χ)).1
    have hx_eq : ∀ r χ,
        (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun y => ‖∑ k ∈ Finset.Ioc 0 y, (Λ k : ℂ) * χ k‖) =
          ‖∑ k ∈ Finset.Ioc 0 (x_of r χ), (Λ k : ℂ) * χ k‖ :=
      fun r χ => (Classical.choose_spec (hex r χ)).2
    let X : (r : ℕ) → DirichletCharacter ℂ r → ℕ := fun r χ => max (U * U) (x_of r χ)
    have hX_ge_U2 : ∀ r χ, U * U ≤ X r χ := fun r χ => le_max_left _ _
    have hX_ge_U : ∀ r χ, U ≤ X r χ := fun r χ => le_trans (Nat.le_mul_self U) (hX_ge_U2 r χ)
    have hX_ge_1 : ∀ r χ, 1 ≤ X r χ := fun r χ => le_trans (by omega : 1 ≤ U) (hX_ge_U r χ)
    have hX_le_N : ∀ r χ, X r χ ≤ N := fun r χ => max_le hU2_le_N (Finset.mem_Icc.mp (hx_mem r χ)).2
    -- Trivial bound for small x ≤ U * U
    have hsmall_x : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r) (x : ℕ), x ≤ U * U →
        ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖ ≤ ((U * U : ℕ) : ℝ) * L := by
      intro r χ x hx
      calc ‖∑ k ∈ Finset.Ioc 0 x, (Λ k : ℂ) * χ k‖
          ≤ ∑ k ∈ Finset.Ioc 0 x, ‖(Λ k : ℂ) * χ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Ioc 0 x, L := by
            apply Finset.sum_le_sum; intro k hk
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            have hΛk : Λ k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hk).1
            have hk_le : (k : ℝ) ≤ (N : ℝ) + 2 := by
              have : k ≤ N := le_trans (Finset.mem_Ioc.mp hk).2 (le_trans hx hU2_le_N)
              linarith [show (k : ℝ) ≤ (N : ℝ) by exact_mod_cast this]
            have hΛL : Λ k ≤ L := le_trans hΛk (Real.log_le_log hk_pos hk_le)
            have hχ1 := PolyaVinogradov.norm_dirichletCharacter_le_one χ k
            calc Λ k * ‖χ k‖ ≤ L * 1 := mul_le_mul hΛL hχ1 (norm_nonneg _) hL_pos.le
              _ = L := mul_one _
        _ = (x : ℝ) * L := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
        _ ≤ ((U * U : ℕ) : ℝ) * L := mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hL_pos.le
    -- Extend Type II outer range from X r χ / U to N / U
    have htypeII_ext : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
        ∑ a ∈ Finset.Ioc U (X r χ / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
            (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m =
          ∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
            (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m := by
      intro r χ
      have hsub : Finset.Ioc U (X r χ / U) ⊆ Finset.Ioc U (N / U) := by
        intro a ha; simp only [Finset.mem_Ioc] at ha ⊢
        exact ⟨ha.1, le_trans ha.2 (Nat.div_le_div_right (hX_le_N r χ))⟩
      apply Finset.sum_subset hsub
      intro a ha hnot
      simp only [Finset.mem_Ioc] at ha hnot
      have ha_gt : X r χ / U < a := by omega
      apply Finset.sum_eq_zero; intro m hm
      have hm_le : m ≤ X r χ / a := (Finset.mem_Ioc.mp hm).2
      have ham : a * m ≤ X r χ := le_trans (Nat.mul_le_mul_left a hm_le) (Nat.mul_div_le (X r χ) a)
      have hX_lt : X r χ < a * U := by
        have h1 : X r χ < (X r χ / U + 1) * U := by
          have := Nat.lt_mul_div_succ (X r χ) (by omega : 0 < U)
          linarith [show U * (X r χ / U + 1) = (X r χ / U + 1) * U by ring]
        have h2 : (X r χ / U + 1) * U ≤ a * U := Nat.mul_le_mul_right U ha_gt
        omega
      have hm_lt : ¬ U < m := by
        intro hUm
        have : a * U ≤ a * m := Nat.mul_le_mul_left a (le_of_lt hUm)
        omega
      simp [hm_lt]
    -- Split the sup' sum into Term 0 (small x < U^2) + 5 Vaughan terms at X r χ
    have htri :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              (Finset.Icc 0 N).sup' ⟨0, by simp⟩ (fun y => ‖∑ k ∈ Finset.Ioc 0 y, (Λ k : ℂ) * χ k‖) ≤
          (∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ _χ ∈ MultLargeSieve.primitiveChars r, (((U * U : ℕ) : ℝ) * L)) +
          (∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r, ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖) +
          (∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
                ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖) +
          (∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
                ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖) +
          (∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b),
                (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m‖) +
          (∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m‖) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro r _
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro χ _
      rw [hx_eq r χ]
      by_cases hx_small : x_of r χ ≤ U * U
      · have hs := hsmall_x r χ (x_of r χ) hx_small
        have hnn1 : 0 ≤ ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ := norm_nonneg _
        have hnn3 : 0 ≤ ‖∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
            ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ := norm_nonneg _
        have hnn4 : 0 ≤ ‖∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b),
            (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m‖ := norm_nonneg _
        have hnn5 : 0 ≤ ‖∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
            (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m‖ := norm_nonneg _
        linarith
      · have hX_eq : X r χ = x_of r χ := max_eq_right (by omega)
        rw [← hX_eq, psi_char_vaughan_decomp χ (by omega : 1 ≤ U) (hX_ge_U2 r χ), htypeII_ext r χ]
        have h5 := norm_sub_le
          ((∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k)
            + (∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
                ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m)
            - (∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
                ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m)
            - (∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b), (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m))
          (∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
            (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m)
        have h4 := norm_sub_le
          ((∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k)
            + (∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
                ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m)
            - (∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
                ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m))
          (∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b), (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m)
        have h3 := norm_sub_le
          ((∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k)
            + (∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
                ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m))
          (∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
            ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m)
        have h2 := norm_add_le
          (∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k)
          (∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
            ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m)
        have h0nn : 0 ≤ ((U * U : ℕ) : ℝ) * L := by positivity
        linarith
    -- Bound Term 0: small x ≤ U * U
    have hT0 :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ _χ ∈ MultLargeSieve.primitiveChars r, (((U * U : ℕ) : ℝ) * L) ≤
          2 * (N : ℝ) / L ^ A := by
      have hper : ∀ r ∈ Finset.Icc (Q₀ + 1) Q,
          (1 / (r.totient : ℝ)) *
            ∑ _χ ∈ MultLargeSieve.primitiveChars r, (((U * U : ℕ) : ℝ) * L) ≤
            ((U * U : ℕ) : ℝ) * L := by
        intro r hr
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have htot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        have hcard_le : ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ (r.totient : ℝ) := by
          exact_mod_cast PolyaVinogradov.card_primitiveChars_le_totient hr1
        have hratio : (1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one htot_pos]; exact hcard_le
        calc (1 / (r.totient : ℝ)) *
              ∑ _χ ∈ MultLargeSieve.primitiveChars r, (((U * U : ℕ) : ℝ) * L)
            = ((1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ)) * (((U * U : ℕ) : ℝ) * L) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * (((U * U : ℕ) : ℝ) * L) := mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = ((U * U : ℕ) : ℝ) * L := one_mul _
      have hcard_Q : ((Finset.Icc (Q₀ + 1) Q).card : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - (Q₀ + 1) ≤ Q)
      have hU2_sqrt : ((U * U : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        have : (U * U) * (U * U) ≤ N := hU4_le_N
        rw [sq]; exact_mod_cast this
      have hQU2 : (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ (N : ℝ) / L ^ (A + 10) := by
        calc (Q : ℝ) * ((U * U : ℕ) : ℝ)
            ≤ (Real.sqrt (N : ℝ) / L ^ (A + 10)) * Real.sqrt (N : ℝ) :=
              mul_le_mul hQ_real_le hU2_sqrt (Nat.cast_nonneg _) (by positivity)
          _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / L ^ (A + 10) := by ring
          _ = (N : ℝ) / L ^ (A + 10) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have hpow_drop : L / L ^ (A + 10) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L ^ (A + 1) ≤ L ^ (A + 10) := pow_le_pow_right₀ hL_ge1 (by omega)
        calc L * L ^ A = L ^ (A + 1) := by rw [pow_succ]; ring
          _ ≤ L ^ (A + 10) := h1
          _ = 1 * L ^ (A + 10) := (one_mul _).symm
      calc ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ _χ ∈ MultLargeSieve.primitiveChars r, (((U * U : ℕ) : ℝ) * L)
          ≤ ∑ _r ∈ Finset.Icc (Q₀ + 1) Q, (((U * U : ℕ) : ℝ) * L) := Finset.sum_le_sum hper
        _ = ((Finset.Icc (Q₀ + 1) Q).card : ℝ) * (((U * U : ℕ) : ℝ) * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * (((U * U : ℕ) : ℝ) * L) := mul_le_mul_of_nonneg_right hcard_Q (by positivity)
        _ = ((Q : ℝ) * ((U * U : ℕ) : ℝ)) * L := by ring
        _ ≤ ((N : ℝ) / L ^ (A + 10)) * L := mul_le_mul_of_nonneg_right hQU2 hL_pos.le
        _ = (N : ℝ) * (L / L ^ (A + 10)) := by ring
        _ ≤ (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow_drop (Nat.cast_nonneg N)
        _ ≤ 2 * (N : ℝ) / L ^ A := by
            have hnn : 0 ≤ (N : ℝ) / L ^ A := by positivity
            linarith [show (N : ℝ) * (1 / L ^ A) = (N : ℝ) / L ^ A by ring,
              show 2 * (N : ℝ) / L ^ A = 2 * ((N : ℝ) / L ^ A) by ring]
    -- Bound Term 1: small k ≤ U
    have hT1 :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r, ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖ ≤
          2 * (N : ℝ) / L ^ A := by
      have hper : ∀ r ∈ Finset.Icc (Q₀ + 1) Q,
          (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r, ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖ ≤
            (U : ℝ) * L := by
        intro r hr
        have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
        have htot_pos : (0 : ℝ) < (r.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
        have hcard_le : ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ (r.totient : ℝ) := by
          exact_mod_cast PolyaVinogradov.card_primitiveChars_le_totient hr1
        have hratio : (1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one htot_pos]; exact hcard_le
        have hchi : ∀ χ ∈ MultLargeSieve.primitiveChars r,
            ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖ ≤ (U : ℝ) * L := by
          intro χ _
          calc ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖
              ≤ ∑ k ∈ Finset.Ioc 0 U, ‖(Λ k : ℂ) * χ k‖ := norm_sum_le _ _
            _ ≤ ∑ _k ∈ Finset.Ioc 0 U, L := by
                apply Finset.sum_le_sum; intro k hk
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                have hΛk : Λ k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
                have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hk).1
                have hk_le : (k : ℝ) ≤ (N : ℝ) + 2 := by
                  have : k ≤ N := le_trans (Finset.mem_Ioc.mp hk).2 hU_le_N
                  linarith [show (k : ℝ) ≤ (N : ℝ) by exact_mod_cast this]
                have hΛL : Λ k ≤ L := le_trans hΛk (Real.log_le_log hk_pos hk_le)
                have hχ1 := PolyaVinogradov.norm_dirichletCharacter_le_one χ k
                calc Λ k * ‖χ k‖ ≤ L * 1 := mul_le_mul hΛL hχ1 (norm_nonneg _) hL_pos.le
                  _ = L := mul_one _
            _ = (U : ℝ) * L := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
        calc (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r, ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖
            ≤ (1 / (r.totient : ℝ)) * ∑ _χ ∈ MultLargeSieve.primitiveChars r, ((U : ℝ) * L) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hchi) (by positivity)
          _ = ((1 / (r.totient : ℝ)) * ((MultLargeSieve.primitiveChars r).card : ℝ)) * ((U : ℝ) * L) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * ((U : ℝ) * L) := mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = (U : ℝ) * L := one_mul _
      have hcard_Q : ((Finset.Icc (Q₀ + 1) Q).card : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : Q + 1 - (Q₀ + 1) ≤ Q)
      have hQ1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg Q)]; exact_mod_cast hQ_pos
      have hpow_drop : L / L ^ (A + 10) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L ^ (A + 1) ≤ L ^ (A + 10) := pow_le_pow_right₀ hL_ge1 (by omega)
        calc L * L ^ A = L ^ (A + 1) := by rw [pow_succ]; ring
          _ ≤ L ^ (A + 10) := h1
          _ = 1 * L ^ (A + 10) := (one_mul _).symm
      calc ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r, ‖∑ k ∈ Finset.Ioc 0 U, (Λ k : ℂ) * χ k‖
          ≤ ∑ _r ∈ Finset.Icc (Q₀ + 1) Q, ((U : ℝ) * L) := Finset.sum_le_sum hper
        _ = ((Finset.Icc (Q₀ + 1) Q).card : ℝ) * ((U : ℝ) * L) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Q : ℝ) * ((U : ℝ) * L) := mul_le_mul_of_nonneg_right hcard_Q (by positivity)
        _ ≤ ((U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ)) * L := by
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U) (mul_nonneg (Nat.cast_nonneg (α := ℝ) Q) hL_pos.le)]
        _ ≤ ((N : ℝ) / L ^ (A + 10)) * L := mul_le_mul_of_nonneg_right hUQQ_le hL_pos.le
        _ = (N : ℝ) * (L / L ^ (A + 10)) := by ring
        _ ≤ (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow_drop (Nat.cast_nonneg N)
        _ ≤ 2 * (N : ℝ) / L ^ A := by
            have hnn : 0 ≤ (N : ℝ) / L ^ A := by positivity
            linarith [show (N : ℝ) * (1 / L ^ A) = (N : ℝ) / L ^ A by ring,
              show 2 * (N : ℝ) / L ^ A = 2 * ((N : ℝ) / L ^ A) by ring]
    -- Bound Term 2: Type Ia
    have hT2 :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
                ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖ ≤
          8 * (N : ℝ) / L ^ A := by
      have hbase := typeIa_bv_bound_var (by omega : 2 ≤ Q₀ + 1) hQ₀1_le_Q hU_le_N X hX_ge_U hX_le_N
      have hpow_drop : L ^ 2 / L ^ (A + 10) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L ^ (A + 2) ≤ L ^ (A + 10) := pow_le_pow_right₀ hL_ge1 (by omega)
        calc L ^ 2 * L ^ A = L ^ (A + 2) := by rw [← pow_add]; congr 1; omega
          _ ≤ L ^ (A + 10) := h1
          _ = 1 * L ^ (A + 10) := (one_mul _).symm
      have hlogQ_2L : Real.log ((Q : ℝ) + 2) + 1 ≤ 2 * L := by linarith only [hlogQ_le, hL1_le_2L]
      have hlogQ_nn : 0 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
        have h1 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) Q]
        linarith only [Real.log_nonneg h1]
      calc ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * χ d *
                  ∑ m ∈ Finset.Ioc (U / d) (X r χ / d), (Real.log (m : ℝ) : ℂ) * χ m‖
          ≤ (4 * L * ((U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ))) * (Real.log ((Q : ℝ) + 2) + 1) :=
            le_trans hbase (le_of_eq (by ring))
        _ ≤ (4 * L * ((N : ℝ) / L ^ (A + 10))) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hUQQ_le (by positivity)) hlogQ_2L hlogQ_nn (by positivity)
        _ = 8 * (N : ℝ) * (L ^ 2 / L ^ (A + 10)) := by ring
        _ ≤ 8 * (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow_drop (by positivity)
        _ = 8 * (N : ℝ) / L ^ A := by ring
    -- Bound Term 3: Type Ib-small
    have hcIb_bound : ∀ b : ℕ, ‖(if b ≤ U * U then (cIb U b : ℂ) else 0)‖ ≤ L := by
      intro b
      split_ifs with hb
      · rw [Complex.norm_real, Real.norm_eq_abs]
        by_cases hb0 : b = 0
        · subst hb0; simp [cIb]; exact hL_pos.le
        · calc |cIb U b| ≤ Real.log (b : ℝ) := abs_cIb_le_log (by omega)
            _ ≤ Real.log ((N : ℝ) + 2) := Real.log_le_log (Nat.cast_pos.mpr (by omega))
                (by have : b ≤ N := le_trans hb hU2_le_N; linarith [show (b : ℝ) ≤ (N : ℝ) by exact_mod_cast this])
      · rw [norm_zero]; exact hL_pos.le
    have hT3 :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
                ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ ≤
          4 * (N : ℝ) / L ^ A := by
      have hrew : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
          ∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b * ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m =
            ∑ b ∈ Finset.Icc 1 U, (if b ≤ U * U then (cIb U b : ℂ) else 0) * χ b *
              ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m := by
        intro r χ; apply Finset.sum_congr rfl; intro b hb
        have hbU2 : b ≤ U * U := le_trans (Finset.mem_Icc.mp hb).2 (Nat.le_mul_self U)
        rw [if_pos hbU2]
      have hbase := typeIb_small_bv_bound_var (by omega : 2 ≤ Q₀ + 1) hQ₀1_le_Q X hX_ge_U
        (fun b => if b ≤ U * U then (cIb U b : ℂ) else 0) hL_pos.le hcIb_bound
      have hpow_drop : L ^ 2 / L ^ (A + 10) ≤ 1 / L ^ A := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : L ^ (A + 2) ≤ L ^ (A + 10) := pow_le_pow_right₀ hL_ge1 (by omega)
        calc L ^ 2 * L ^ A = L ^ (A + 2) := by rw [← pow_add]; congr 1; omega
          _ ≤ L ^ (A + 10) := h1
          _ = 1 * L ^ (A + 10) := (one_mul _).symm
      have hlogQ_2L : Real.log ((Q : ℝ) + 2) + 1 ≤ 2 * L := by linarith only [hlogQ_le, hL1_le_2L]
      have hlogQ_nn : 0 ≤ Real.log ((Q : ℝ) + 2) + 1 := by
        have h1 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) Q]
        linarith only [Real.log_nonneg h1]
      have heq_sum :
          ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ b ∈ Finset.Icc 1 U, (cIb U b : ℂ) * χ b *
                  ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ =
            ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ b ∈ Finset.Icc 1 U, (if b ≤ U * U then (cIb U b : ℂ) else 0) * χ b *
                  ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖ := by
        apply Finset.sum_congr rfl; intro r _; congr 1
        apply Finset.sum_congr rfl; intro χ _; rw [hrew r χ]
      rw [heq_sum]
      calc ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ b ∈ Finset.Icc 1 U, (if b ≤ U * U then (cIb U b : ℂ) else 0) * χ b *
                  ∑ m ∈ Finset.Ioc (U / b) (X r χ / b), χ m‖
          ≤ (2 * L * ((U : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ))) * (Real.log ((Q : ℝ) + 2) + 1) :=
            le_trans hbase (le_of_eq (by ring))
        _ ≤ (2 * L * ((N : ℝ) / L ^ (A + 10))) * (2 * L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hUQQ_le (by positivity)) hlogQ_2L hlogQ_nn (by positivity)
        _ = 4 * (N : ℝ) * (L ^ 2 / L ^ (A + 10)) := by ring
        _ ≤ 4 * (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hpow_drop (by positivity)
        _ = 4 * (N : ℝ) / L ^ A := by ring
    -- Common 4-term bound for both Term 4 (M_max = U*U) and Term 5 (M_max = N/U)
    have h4term : ∀ M_max : ℕ, M_max ≤ N / U →
        (N : ℝ) / ((Q₀ + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))) ≤
          2 * (N : ℝ) / L ^ (A + 10) + 4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ)) := by
      intro M_max hM_le
      have h1 : (N : ℝ) / ((Q₀ + 1 : ℕ) : ℝ) ≤ (N : ℝ) / L ^ (A + 10) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
        have hQ₀_le : L ^ (A + 10) ≤ (Q₀ : ℝ) := by
          calc L ^ (A + 10) ≤ L ^ (A + 12) := pow_le_pow_right₀ hL_ge1 (by omega)
            _ ≤ (Lnat : ℝ) ^ (A + 12) := pow_le_pow_left₀ hL_pos.le hL_le_Lnat (A + 12)
            _ = (Q₀ : ℝ) := by simp only [Q₀]; push_cast; rfl
        push_cast; linarith
      have h2 : Real.sqrt (N : ℝ) * (Q : ℝ) ≤ (N : ℝ) / L ^ (A + 10) := by
        calc Real.sqrt (N : ℝ) * (Q : ℝ)
            ≤ Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / L ^ (A + 10)) :=
              mul_le_mul_of_nonneg_left hQ_real_le (Real.sqrt_nonneg _)
          _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / L ^ (A + 10) := by ring
          _ = (N : ℝ) / L ^ (A + 10) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)]
      have h3 : Real.sqrt ((N : ℝ) * (M_max : ℝ)) ≤ (N : ℝ) / Real.sqrt (U : ℝ) := by
        have hsU_pos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        rw [le_div_iff₀ hsU_pos, ← Real.sqrt_mul (by positivity)]
        have hNMU : (N : ℝ) * (M_max : ℝ) * (U : ℝ) ≤ (N : ℝ) ^ 2 := by
          have hMU : M_max * U ≤ N := le_trans (Nat.mul_le_mul_right U hM_le) (Nat.div_mul_le_self N U)
          have hMU_r : (M_max : ℝ) * (U : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMU
          nlinarith [Nat.cast_nonneg (α := ℝ) N]
        calc Real.sqrt ((N : ℝ) * (M_max : ℝ) * (U : ℝ))
            ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hNMU
          _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
      have h4 : ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
          ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ))) ≤
          4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ)) := by
        calc ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
              ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * (M_max : ℝ)))
            ≤ (2 * (L + 1)) * (2 * ((N : ℝ) / Real.sqrt (U : ℝ))) :=
              mul_le_mul hlog2Q_le (by linarith only [h3]) (by positivity) (by positivity)
          _ = 4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ)) := by ring
      linarith only [h1, h2, h4, show 2 * (N : ℝ) / L ^ (A + 10) = 2 * ((N : ℝ) / L ^ (A + 10)) by ring]
    have hkill : ∀ k : ℕ, k ≤ 8 →
        (L + 1) ^ k * (2 * (N : ℝ) / L ^ (A + 10) + 4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ))) ≤
          600 * (N : ℝ) / L ^ A := by
      intro k hk
      have hterm_a : (L + 1) ^ k * (2 * (N : ℝ) / L ^ (A + 10)) ≤ 512 * (N : ℝ) / L ^ A := by
        have hLk : (L + 1) ^ k ≤ 2 ^ 8 * L ^ k := by
          calc (L + 1) ^ k ≤ (2 * L) ^ k := pow_le_pow_left₀ (by positivity) hL1_le_2L k
            _ = 2 ^ k * L ^ k := mul_pow 2 L k
            _ ≤ 2 ^ 8 * L ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
        have hdrop : L ^ k / L ^ (A + 10) ≤ 1 / L ^ A := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : L ^ (A + k) ≤ L ^ (A + 10) := pow_le_pow_right₀ hL_ge1 (by omega)
          calc L ^ k * L ^ A = L ^ (A + k) := by rw [← pow_add]; congr 1; omega
            _ ≤ L ^ (A + 10) := h1
            _ = 1 * L ^ (A + 10) := (one_mul _).symm
        calc (L + 1) ^ k * (2 * (N : ℝ) / L ^ (A + 10))
            ≤ (2 ^ 8 * L ^ k) * (2 * (N : ℝ) / L ^ (A + 10)) :=
              mul_le_mul_of_nonneg_right hLk (by positivity)
          _ = 512 * (N : ℝ) * (L ^ k / L ^ (A + 10)) := by ring
          _ ≤ 512 * (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hdrop (by positivity)
          _ = 512 * (N : ℝ) / L ^ A := by ring
      have hterm_b : (L + 1) ^ k * (4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ))) ≤ 4 * (N : ℝ) / L ^ A := by
        have hsU_pos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        have hpow_le : (L + 1) ^ (k + 1) * L ^ A ≤ Real.sqrt (U : ℝ) := by
          calc (L + 1) ^ (k + 1) * L ^ A
              ≤ (L + 1) ^ (k + 1) * (L + 1) ^ A :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le (by linarith) A) (by positivity)
            _ = (L + 1) ^ (k + 1 + A) := (pow_add _ _ _).symm
            _ ≤ (L + 1) ^ (A + 25) := pow_le_pow_right₀ hL1_ge1 (by omega)
            _ ≤ Real.sqrt (U : ℝ) := hL_vs_U
        have hdiv : (L + 1) ^ (k + 1) / Real.sqrt (U : ℝ) ≤ 1 / L ^ A := by
          rw [div_le_div_iff₀ hsU_pos (by positivity), one_mul]
          exact hpow_le
        calc (L + 1) ^ k * (4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ)))
            = 4 * (N : ℝ) * ((L + 1) ^ (k + 1) / Real.sqrt (U : ℝ)) := by rw [pow_succ]; ring
          _ ≤ 4 * (N : ℝ) * (1 / L ^ A) := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = 4 * (N : ℝ) / L ^ A := by ring
      have hnn : 0 ≤ (N : ℝ) / L ^ A := by positivity
      rw [mul_add]
      linarith only [hterm_a, hterm_b, hnn,
        show 512 * (N : ℝ) / L ^ A = 512 * ((N : ℝ) / L ^ A) by ring,
        show 4 * (N : ℝ) / L ^ A = 4 * ((N : ℝ) / L ^ A) by ring,
        show 600 * (N : ℝ) / L ^ A = 600 * ((N : ℝ) / L ^ A) by ring]
    -- Bound Term 4: Type Ib-large
    have hT4 :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b),
                (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m‖ ≤
          100000 * (N : ℝ) / L ^ A := by
      have hrew : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
          ∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b), (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m =
            ∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b),
              (if b ≤ U * U then (cIb U b : ℂ) else 0) * (1 : ℂ) * χ b * χ m := by
        intro r χ; apply Finset.sum_congr rfl; intro b hb
        rw [if_pos (Finset.mem_Ioc.mp hb).2]
      have hα4 : ∀ M, U ≤ M → M ≤ U * U →
          ∑ m ∈ Finset.Ioc M (2 * M), ‖(if m ≤ U * U then (cIb U m : ℂ) else 0)‖ ^ 2 ≤ (M : ℝ) * L ^ 2 := by
        intro M _ _
        calc ∑ m ∈ Finset.Ioc M (2 * M), ‖(if m ≤ U * U then (cIb U m : ℂ) else 0)‖ ^ 2
            ≤ ∑ _m ∈ Finset.Ioc M (2 * M), L ^ 2 :=
              Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (hcIb_bound m) 2
          _ = (M : ℝ) * L ^ 2 := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
              have : 2 * M - M = M := by omega
              rw [this]
      have hcb := coupled_bilinear_bv_bound_var (by omega : 1 ≤ Q₀ + 1) hQ₀1_le_Q (by omega : 1 ≤ U)
        (Nat.le_mul_self U) hU2_le_N (by omega : 2 ≤ N) X hX_ge_1 hX_le_N
        hL_pos.le zero_le_one hα4 (fun _ => by rw [norm_one])
      have heq_sum :
          ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b), (cIb U b : ℂ) * (1 : ℂ) * χ b * χ m‖ =
            ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b),
                  (if b ≤ U * U then (cIb U b : ℂ) else 0) * (1 : ℂ) * χ b * χ m‖ := by
        apply Finset.sum_congr rfl; intro r _; congr 1
        apply Finset.sum_congr rfl; intro χ _; rw [hrew r χ]
      rw [heq_sum]
      have hlogM4 : ((Nat.log 2 (U * U) + 1 : ℕ) : ℝ) ≤ 2 * (L + 1) := by
        have : Nat.log 2 (U * U) ≤ Nat.log 2 N := Nat.log_mono_right hU2_le_N
        have hcast : ((Nat.log 2 (U * U) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.log 2 (U * U) + 1 ≤ Nat.log 2 N + 1)
        linarith
      have h2L6 : 2 * L + 6 ≤ 6 * (L + 1) := by linarith
      have hpref : 12 * L * 1 * ((Nat.log 2 (U * U) + 1 : ℕ) : ℝ) * (2 * L + 6) ≤ 144 * (L + 1) ^ 3 := by
        have hL_le : L ≤ L + 1 := by linarith
        have h1 : 12 * L * 1 * ((Nat.log 2 (U * U) + 1 : ℕ) : ℝ) * (2 * L + 6) ≤
            12 * (L + 1) * 1 * (2 * (L + 1)) * (6 * (L + 1)) := by gcongr
        linarith [show 12 * (L + 1) * 1 * (2 * (L + 1)) * (6 * (L + 1)) = 144 * (L + 1) ^ 3 by ring]
      have h4t := h4term (U * U) hU2_le_NdivU
      have hk3 := hkill 3 (by omega)
      calc ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ b ∈ Finset.Ioc U (U * U), ∑ m ∈ Finset.Ioc 0 (X r χ / b),
                  (if b ≤ U * U then (cIb U b : ℂ) else 0) * (1 : ℂ) * χ b * χ m‖
          ≤ (144 * (L + 1) ^ 3) * (2 * (N : ℝ) / L ^ (A + 10) + 4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ))) :=
            le_trans hcb (mul_le_mul hpref h4t (by positivity) (by positivity))
        _ ≤ 144 * (600 * (N : ℝ) / L ^ A) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk3 (by norm_num)
        _ ≤ 100000 * (N : ℝ) / L ^ A := by
            have hnn : 0 ≤ (N : ℝ) / L ^ A := by positivity
            linarith [show 144 * (600 * (N : ℝ) / L ^ A) = 86400 * ((N : ℝ) / L ^ A) by ring,
              show 100000 * (N : ℝ) / L ^ A = 100000 * ((N : ℝ) / L ^ A) by ring]
    -- Bound Term 5: Type II
    have hT5 :
        ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
            ∑ χ ∈ MultLargeSieve.primitiveChars r,
              ‖∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m‖ ≤
          180000 * (N : ℝ) / L ^ A := by
      have hα5 : ∀ M, U ≤ M → M ≤ N / U →
          ∑ m ∈ Finset.Ioc M (2 * M), ‖(αII U m : ℂ)‖ ^ 2 ≤ (M : ℝ) * (2 * (L + 1) ^ 2) ^ 2 := by
        intro M hUM hMNU
        have h2M_le_N : 2 * M ≤ N := by
          have : M * 2 ≤ M * U := Nat.mul_le_mul_left M hU_ge2
          have : M * U ≤ N := le_trans (Nat.mul_le_mul_right U hMNU) (Nat.div_mul_le_self N U)
          omega
        have hsub : Finset.Ioc M (2 * M) ⊆ Finset.Icc 1 (2 * M) := by
          intro m hm; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega
        have hlog2M : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ L + 1 := by
          have h2M_r : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2M_le_N
          have hlt := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < 2 * M))
            (by linarith only [h2M_r] : ((2 * M : ℕ) : ℝ) ≤ (N : ℝ) + 2)
          linarith only [hlt]
        calc ∑ m ∈ Finset.Ioc M (2 * M), ‖(αII U m : ℂ)‖ ^ 2
            ≤ ∑ m ∈ Finset.Ioc M (2 * M), ((m.divisors.card : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum; intro m _
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_αII_le_divisors U m) 2
          _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M), ((m.divisors.card : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          _ ≤ ((2 * M : ℕ) : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 3 :=
              sum_divisors_card_sq_le (by omega : 1 ≤ 2 * M)
          _ ≤ (2 * (M : ℝ)) * (L + 1) ^ 3 := by
              have hnn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 := by
                have h1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
                linarith only [Real.log_nonneg h1]
              have hpow3 : (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 3 ≤ (L + 1) ^ 3 :=
                pow_le_pow_left₀ hnn hlog2M 3
              calc ((2 * M : ℕ) : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) ^ 3
                  ≤ ((2 * M : ℕ) : ℝ) * (L + 1) ^ 3 := mul_le_mul_of_nonneg_left hpow3 (Nat.cast_nonneg _)
                _ = (2 * (M : ℝ)) * (L + 1) ^ 3 := by push_cast; ring
          _ ≤ (M : ℝ) * (2 * (L + 1) ^ 2) ^ 2 := by
              have hpow : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := pow_le_pow_right₀ hL1_ge1 (by omega)
              have h4 : (2 * (L + 1) ^ 2) ^ 2 = 4 * (L + 1) ^ 4 := by ring
              rw [h4]
              have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
              have hL3_nn : (0 : ℝ) ≤ (L + 1) ^ 3 := by positivity
              nlinarith only [hpow, hM_nn, hL3_nn]
      have hβ5 : ∀ m, ‖(if U < m then (if m ≤ N then (Λ m : ℂ) else 0) else 0)‖ ≤ L := by
        intro m
        split_ifs with h1 h2
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          exact le_trans ArithmeticFunction.vonMangoldt_le_log
            (Real.log_le_log hm_pos (by linarith [show (m : ℝ) ≤ (N : ℝ) by exact_mod_cast h2]))
        · rw [norm_zero]; exact hL_pos.le
        · rw [norm_zero]; exact hL_pos.le
      have hrew5 : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
          ∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
              (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m =
            ∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
              (αII U a : ℂ) * (if U < m then (if m ≤ N then (Λ m : ℂ) else 0) else 0) * χ a * χ m := by
        intro r χ; apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro m hm
        have hmN : m ≤ N := le_trans (Finset.mem_Ioc.mp hm).2 (le_trans (Nat.div_le_self (X r χ) a) (hX_le_N r χ))
        simp only [if_pos hmN]
      have hcb := coupled_bilinear_bv_bound_var (by omega : 1 ≤ Q₀ + 1) hQ₀1_le_Q (by omega : 1 ≤ U)
        hU_le_NdivU (Nat.div_le_self N U) (by omega : 2 ≤ N) X hX_ge_1 hX_le_N
        (by positivity : 0 ≤ 2 * (L + 1) ^ 2) hL_pos.le hα5 hβ5
      have heq_sum :
          ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                  (αII U a : ℂ) * (if U < m then (Λ m : ℂ) else 0) * χ a * χ m‖ =
            ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                  (αII U a : ℂ) * (if U < m then (if m ≤ N then (Λ m : ℂ) else 0) else 0) * χ a * χ m‖ := by
        apply Finset.sum_congr rfl; intro r _; congr 1
        apply Finset.sum_congr rfl; intro χ _; rw [hrew5 r χ]
      rw [heq_sum]
      have hlogM5 : ((Nat.log 2 (N / U) + 1 : ℕ) : ℝ) ≤ 2 * (L + 1) := by
        have : Nat.log 2 (N / U) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self N U)
        have hcast : ((Nat.log 2 (N / U) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Nat.log 2 (N / U) + 1 ≤ Nat.log 2 N + 1)
        linarith only [hcast, hlog2N_le]
      have h2L6 : 2 * L + 6 ≤ 6 * (L + 1) := by linarith only [hL_pos]
      have hpref : 12 * (2 * (L + 1) ^ 2) * L * ((Nat.log 2 (N / U) + 1 : ℕ) : ℝ) * (2 * L + 6) ≤
          288 * (L + 1) ^ 5 := by
        have hL_le : L ≤ L + 1 := by linarith only []
        have hstep1 : 12 * (2 * (L + 1) ^ 2) * L ≤ 12 * (2 * (L + 1) ^ 2) * (L + 1) :=
          mul_le_mul_of_nonneg_left hL_le (by positivity)
        have hstep2 : (12 * (2 * (L + 1) ^ 2) * L) * ((Nat.log 2 (N / U) + 1 : ℕ) : ℝ) ≤
            (12 * (2 * (L + 1) ^ 2) * (L + 1)) * (2 * (L + 1)) :=
          mul_le_mul hstep1 hlogM5 (Nat.cast_nonneg _) (by positivity)
        have hstep3 : (12 * (2 * (L + 1) ^ 2) * L * ((Nat.log 2 (N / U) + 1 : ℕ) : ℝ)) * (2 * L + 6) ≤
            (12 * (2 * (L + 1) ^ 2) * (L + 1) * (2 * (L + 1))) * (6 * (L + 1)) :=
          mul_le_mul hstep2 h2L6 (by positivity) (by positivity)
        linarith only [hstep3, show (12 * (2 * (L + 1) ^ 2) * (L + 1) * (2 * (L + 1))) * (6 * (L + 1)) = 288 * (L + 1) ^ 5 by ring]
      have h4t := h4term (N / U) le_rfl
      have hk5 := hkill 5 (by omega)
      have h4t_nn : 0 ≤ (N : ℝ) / ((Q₀ + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) * (Q : ℝ) +
          ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
            ((N : ℝ) / Real.sqrt (U : ℝ) + Real.sqrt ((N : ℝ) * ((N / U : ℕ) : ℝ))) :=
        add_nonneg
          (add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))
          (mul_nonneg (Nat.cast_nonneg _)
            (add_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
      have hpref_nn : 0 ≤ 288 * (L + 1) ^ 5 :=
        mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hL_pos]) 5)
      calc ∑ r ∈ Finset.Icc (Q₀ + 1) Q, (1 / (r.totient : ℝ)) *
              ∑ χ ∈ MultLargeSieve.primitiveChars r,
                ‖∑ a ∈ Finset.Ioc U (N / U), ∑ m ∈ Finset.Ioc 0 (X r χ / a),
                  (αII U a : ℂ) * (if U < m then (if m ≤ N then (Λ m : ℂ) else 0) else 0) * χ a * χ m‖
          ≤ (288 * (L + 1) ^ 5) * (2 * (N : ℝ) / L ^ (A + 10) + 4 * (L + 1) * ((N : ℝ) / Real.sqrt (U : ℝ))) :=
            le_trans hcb (mul_le_mul hpref h4t h4t_nn hpref_nn)
        _ ≤ 288 * (600 * (N : ℝ) / L ^ A) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hk5 (by norm_num)
        _ ≤ 180000 * (N : ℝ) / L ^ A := by
            have hnn : 0 ≤ (N : ℝ) / L ^ A := div_nonneg (Nat.cast_nonneg N) (pow_nonneg hL_pos.le A)
            linarith only [hnn, show 288 * (600 * (N : ℝ) / L ^ A) = 172800 * ((N : ℝ) / L ^ A) by ring,
              show 180000 * (N : ℝ) / L ^ A = 180000 * ((N : ℝ) / L ^ A) by ring]
    have hnn : 0 ≤ (N : ℝ) / L ^ A := div_nonneg (Nat.cast_nonneg N) (pow_nonneg hL_pos.le A)
    linarith only [htri, hT0, hT1, hT2, hT3, hT4, hT5, hnn,
      show 2 * (N : ℝ) / L ^ A = 2 * ((N : ℝ) / L ^ A) by ring,
      show 8 * (N : ℝ) / L ^ A = 8 * ((N : ℝ) / L ^ A) by ring,
      show 4 * (N : ℝ) / L ^ A = 4 * ((N : ℝ) / L ^ A) by ring,
      show 100000 * (N : ℝ) / L ^ A = 100000 * ((N : ℝ) / L ^ A) by ring,
      show 180000 * (N : ℝ) / L ^ A = 180000 * ((N : ℝ) / L ^ A) by ring,
      show 300010 * (N : ℝ) / L ^ A = 300010 * ((N : ℝ) / L ^ A) by ring]

end VaughanBVLargeConductors

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A
  obtain ⟨B, C, hC, N₀, hN₀⟩ := VaughanBVLargeConductors.vaughan_bv_large_conductors_sup A
  refine ⟨B, C, hC, Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩⟩
  simpa [MultLargeSieve.primitiveChars] using hN₀ N hN

