import FormalConjectures.Wikipedia.HardyLittlewood
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Compare logarithmically truncated and complete divisor sums at shift two.
The cutoff parameter u is the natural logarithm of the divisor cutoff. -/

open Finset ArithmeticFunction Filter
open scoped Topology ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace HardyTwinTruncation

noncomputable def truncated (u : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (moebius d : ℝ) * max (u - Real.log d) 0

noncomputable def discarded (u : ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (moebius d : ℝ) * min (u - Real.log d) 0

lemma full_decomposition (u : ℝ) {m : ℕ} (hm : 1 < m) :
    truncated u m + discarded u m = vonMangoldt m := by
  have hi : (∑ d ∈ m.divisors, moebius d) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne (by omega : m ≠ 1)]
  have hr : (∑ d ∈ m.divisors, (moebius d : ℝ)) = 0 := by exact_mod_cast hi
  rw [truncated, discarded, ← sum_add_distrib]
  calc
    _ = ∑ d ∈ m.divisors, ((moebius d : ℝ)*u - (moebius d : ℝ)*Real.log d) := by
      apply sum_congr rfl
      intro d _
      rw [← mul_add, max_add_min, add_zero, mul_sub]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, hr, zero_mul, zero_sub]
      simpa [ArithmeticFunction.log_apply] using congrArg Neg.neg (sum_moebius_mul_log_eq (n := m))

/-- On the last factor-of-two interval, the only possible omitted divisor is m itself. -/
lemma last_interval {R m : ℕ} (hm : 0 < m) (hupper : m ≤ 2*R) :
    discarded (Real.log R) m = (moebius m : ℝ) * min (Real.log R - Real.log m) 0 := by
  unfold discarded
  apply sum_eq_single m
  · intro d hd hne
    obtain ⟨hdiv, _⟩ := Nat.mem_divisors.mp hd
    have hdpos := Nat.pos_of_dvd_of_pos hdiv hm
    have hdR : d ≤ R := by
      obtain ⟨j, hj⟩ := hdiv
      have hj2 : 2 ≤ j := by
        by_contra! h
        interval_cases j <;> simp_all
      have hh := Nat.mul_le_mul_left d hj2
      omega
    rw [min_eq_right (sub_nonneg.mpr
      (Real.log_le_log (by exact_mod_cast hdpos) (by exact_mod_cast hdR))), mul_zero]
  · intro hn
    exact (hn (Nat.mem_divisors_self m hm.ne')).elim

noncomputable def mixed (u : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, vonMangoldt n * truncated u (n+2)
noncomputable def tail (u : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, vonMangoldt n * discarded u (n+2)
noncomputable def full (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, vonMangoldt n * vonMangoldt (n+2)

theorem balance (u : ℝ) (N : ℕ) : mixed u N + tail u N = full N := by
  rw [mixed, tail, full, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [← mul_add, full_decomposition u (by omega)]

theorem tail_criterion (u : ℕ → ℝ) (C : ℝ)
    (h : Tendsto (fun N : ℕ => mixed (u N) N / N) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => full N / N) atTop (𝓝 C) ↔
      Tendsto (fun N : ℕ => tail (u N) N / N) atTop (𝓝 0) := by
  have he (N : ℕ) := balance (u N) N
  constructor
  · intro hf
    have hh := hf.sub h
    simp only [sub_self] at hh
    apply hh.congr
    intro N
    rw [← he N, add_div]
    ring
  · intro ht
    have hh := h.add ht
    simp only [add_zero] at hh
    exact hh.congr fun N => by simp [← add_div, he]

/-- A logarithmic tent supported on u < log d < w. -/
noncomputable def tent (u w t : ℝ) : ℝ := max 0 (min (t-u) (w-t))

lemma tent_identity {u v w : ℝ} (huv : u ≤ v) (hv : 2*v = u+w) (t : ℝ) :
    max (w-t) 0 - 2*max (v-t) 0 + max (u-t) 0 = tent u w t := by
  unfold tent
  rcases le_total t u with h | h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      min_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · rcases le_total t v with h' | h'
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)]
      linarith
    · rcases le_total t w with h'' | h''
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right (by linarith), max_eq_left (by linarith)]
        ring

noncomputable def band (u w : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, vonMangoldt n *
    ∑ d ∈ (n+2).divisors, (moebius d : ℝ) * tent u w (Real.log d)

theorem band_identity {u v w : ℝ} (huv : u ≤ v) (hv : 2*v = u+w) (N : ℕ) :
    band u w N = mixed w N - 2*mixed v N + mixed u N := by
  have lin (s : Finset ℕ) (a f g h : ℕ → ℝ) :
      (∑ i ∈ s, a i * (f i - 2*g i + h i)) =
        (∑ i ∈ s, a i * f i) - 2*(∑ i ∈ s, a i * g i) + ∑ i ∈ s, a i*h i := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have inner (m : ℕ) : (∑ d ∈ m.divisors, (moebius d : ℝ) * tent u w (Real.log d)) =
      truncated w m - 2*truncated v m + truncated u m := by
    simp_rw [← tent_identity huv hv]
    exact lin m.divisors _ _ _ _
  unfold band mixed
  simp_rw [inner]
  exact lin _ _ _ _ _

/-- Unsigned tail mass at the upper endpoint counts precisely squarefree shifted integers. -/
theorem last_absolute {m R : ℕ} (hm : 0 < m) (hupper : m ≤ 2*R) :
    |discarded (Real.log R) m| =
      if Squarefree m then max (Real.log m - Real.log R) 0 else 0 := by
  rw [last_interval hm hupper, abs_mul]
  have ha : |(moebius m : ℝ)| = if Squarefree m then 1 else 0 := by
    split_ifs with h
    · exact_mod_cast abs_moebius_eq_one_of_squarefree h
    · simp [moebius_eq_zero_of_not_squarefree h]
  rw [ha, abs_of_nonpos (min_le_right _ _)]
  by_cases h : Squarefree m
  · simp only [h, if_true, one_mul]
    rcases le_total (Real.log m) (Real.log R) with ht | ht
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), neg_zero]
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · simp [h]

theorem band_limit (u v w : ℕ → ℝ) (C : ℝ)
    (huv : ∀ N, u N ≤ v N) (hv : ∀ N, 2*v N = u N+w N)
    (h : ∀ f ∈ [u,v,w], Tendsto (fun N : ℕ => mixed (f N) N / N) atTop (𝓝 C)) :
    Tendsto (fun N : ℕ => band (u N) (w N) N / N) atTop (𝓝 0) := by
  have hh := ((h w (by simp)).sub ((h v (by simp)).const_mul 2)).add (h u (by simp))
  rw [show C-2*C+C = 0 by ring] at hh
  apply hh.congr
  intro N
  rw [band_identity (huv N) (hv N)]
  ring

/-- Switch every omitted divisor b of m to its cofactor a=m/b.
A term survives exactly when a*R < m. -/
theorem cofactor_switch (R m : ℕ) (hR : 0 < R) :
    discarded (Real.log R) m =
      ∑ a ∈ m.divisors, if a*R < m then
        (moebius (m/a) : ℝ) * (Real.log R - Real.log (m/a : ℕ)) else 0 := by
  unfold discarded
  rw [← Nat.sum_div_divisors m
    (fun b => (moebius b : ℝ) * min (Real.log R - Real.log b) 0)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨hdiv, hm⟩ := Nat.mem_divisors.mp ha
  have ha0 := Nat.pos_of_dvd_of_pos hdiv (Nat.pos_of_ne_zero hm)
  have hab := Nat.div_mul_cancel hdiv
  have hb : 0 < m/a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdiv) ha0
  by_cases h : a*R < m
  · have hr : R < m/a := by
      by_contra! he
      have := Nat.mul_le_mul_right a he
      rw [hab, Nat.mul_comm R] at this
      omega
    rw [if_pos h, min_eq_left (sub_nonpos.mpr
      (Real.log_le_log (by exact_mod_cast hR) (by exact_mod_cast hr.le)))]
  · have hr : m/a ≤ R := by
      by_contra! he
      have := Nat.mul_lt_mul_of_pos_right he ha0
      rw [hab, Nat.mul_comm R] at this
      omega
    rw [if_neg h, min_eq_right (sub_nonneg.mpr
      (Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hr))), mul_zero]

theorem tail_on_scales (u : ℕ → ℝ) (s : ℕ → ℕ) (C : ℝ)
    (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun N : ℕ => mixed (u N) N / N) atTop (𝓝 C))
    (hf : Tendsto (fun j => full (s j) / (s j : ℝ)) atTop (𝓝 C)) :
    Tendsto (fun j => tail (u (s j)) (s j) / (s j : ℝ)) atTop (𝓝 0) := by
  have h := hf.sub (hm.comp hs)
  rw [sub_self] at h
  apply h.congr
  intro j
  change (full (s j) / _ - mixed (u (s j)) (s j) / _) = _
  rw [← balance (u (s j)) (s j), add_div]
  ring

lemma full_monotone : Monotone full := by
  intro i j hij
  apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hij)
  exact fun n _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

/-- Monotonicity upgrades information at nearby bounding scales to all scales.
The hypotheses on the two ratios make the required coverage explicit. -/
theorem fill_scales (lo hi : ℕ → ℕ) (C : ℝ)
    (hb : ∀ᶠ n : ℕ in atTop, 0 < lo n ∧ lo n ≤ n ∧ n ≤ hi n)
    (hl : Tendsto (fun n : ℕ => full (lo n) / lo n) atTop (𝓝 C))
    (hh : Tendsto (fun n : ℕ => full (hi n) / hi n) atTop (𝓝 C))
    (rl : Tendsto (fun n : ℕ => (lo n : ℝ) / n) atTop (𝓝 1))
    (rh : Tendsto (fun n : ℕ => (hi n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => full n / n) atTop (𝓝 C) := by
  have transfer (s : ℕ → ℕ) (hs : ∀ᶠ n in atTop, 0 < s n)
      (hf : Tendsto (fun n : ℕ => full (s n) / s n) atTop (𝓝 C))
      (hr : Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (𝓝 1)) :
      Tendsto (fun n : ℕ => full (s n) / n) atTop (𝓝 C) := by
    have ht := hf.mul hr
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [hs] with n hn
    have hz : (s n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    change (full (s n) / (s n : ℝ)) * ((s n : ℝ) / n) = _
    field_simp [hz]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (transfer lo (hb.mono fun _ h => h.1) hl rl)
    (transfer hi (hb.mono fun _ h => h.1.trans_le (h.2.1.trans h.2.2)) hh rh)
  · exact hb.mono fun n h => div_le_div_of_nonneg_right (full_monotone h.2.1) (Nat.cast_nonneg n)
  · exact hb.mono fun n h => div_le_div_of_nonneg_right (full_monotone h.2.2) (Nat.cast_nonneg n)

/-- Pair the moduli e and qe after imposing q ∣ n+2. Their progression moduli
are equal, while their Möbius coefficients have opposite signs. -/
lemma forced_factor_pair {q e : ℕ} (hp : q.Prime) (he : q.Coprime e) (A B : ℝ) :
    (moebius e : ℝ) * A / (Nat.lcm q e).totient +
        (moebius (q*e) : ℝ) * B / (Nat.lcm q (q*e)).totient =
      (moebius e : ℝ) / (e.totient : ℝ) / (q.totient : ℝ) * (A-B) := by
  rw [he.lcm_eq_mul, Nat.lcm_eq_right (dvd_mul_right q e), Nat.totient_mul he,
    isMultiplicative_moebius.map_mul_of_coprime he, moebius_apply_prime hp]
  push_cast
  ring

/-- A fixed prime gives a strict geometric contraction in the unrestricted sum. -/
lemma odd_factor_contraction {q : ℕ} (hp : q.Prime) (hq : 3 ≤ q) :
    0 < (q.totient : ℝ)⁻¹ ∧ (q.totient : ℝ)⁻¹ < 1 := by
  have h : 1 < (q.totient : ℝ) := by rw [Nat.totient_prime hp]; exact_mod_cast (by omega : 1 < q-1)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ h⟩

lemma rough_input {R m : ℕ} (hR : 1 ≤ R) (hm : 1 < m)
    (hrough : ∀ d ∈ m.divisors, d ≠ 1 → R < d) :
    discarded (Real.log R) m = vonMangoldt m - Real.log R := by
  have hcut : truncated (Real.log R) m = Real.log R := by
    unfold truncated
    rw [sum_eq_single 1]
    · simp [max_eq_left (Real.log_nonneg (by exact_mod_cast hR : (1:ℝ) ≤ R))]
    · intro d hd hne
      have hle := Real.log_le_log (by exact_mod_cast (by omega : 0 < R) : 0 < (R:ℝ))
        (by exact_mod_cast (hrough d hd hne).le : (R:ℝ) ≤ d)
      rw [max_eq_right (by linarith), mul_zero]
    · intro h
      exact (h (Nat.one_mem_divisors.mpr (by omega))).elim
  linarith [full_decomposition (Real.log R) hm]

lemma two_divisors {p : ℕ} (hp : p.Prime) : p.divisors = {1,p} := by
  ext d
  simp [Nat.mem_divisors, Nat.dvd_prime hp, hp.ne_zero]

theorem prime_response (u : ℝ) (hu : 0 ≤ u) {p : ℕ} (hp : p.Prime) :
    discarded u p = max (Real.log p - u) 0 := by
  rw [discarded, two_divisors hp]
  have h1 : (1:ℕ) ≠ p := hp.ne_one.symm
  simp [h1, moebius_apply_prime hp, min_eq_right hu]
  rcases le_total u (Real.log p) with h | h
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), neg_zero]

theorem semiprime_response {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (u : ℝ) (hu : 0 ≤ u) (hlarge : u ≤ Real.log q) :
    discarded u (p*q) = -min u (Real.log p) := by
  classical
  have hc := (Nat.coprime_primes hp hq).mpr hlt.ne
  have hs : (p*q).divisors = {1,p,q,p*q} := by
    rw [Nat.divisors_mul, two_divisors hp, two_divisors hq]
    ext d
    simp [Finset.mem_mul]
    tauto
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hpm : p < p*q := by nlinarith
  have hqm : q < p*q := by nlinarith
  have h1m : 1 < p*q := hp1.trans hpm
  have hmul := isMultiplicative_moebius.map_mul_of_coprime hc
  have hlog := Real.log_nonneg (by exact_mod_cast hp1.le : 1 ≤ (p:ℝ))
  rw [discarded, hs]
  simp only [sum_insert (by simp [hp1.ne, hq1.ne, h1m.ne] : (1:ℕ) ∉ ({p,q,p*q}:Finset ℕ)),
    sum_insert (by simp [hlt.ne,hpm.ne] : p ∉ ({q,p*q}:Finset ℕ)),
    sum_insert (by simp [hqm.ne] : q ∉ ({p*q}:Finset ℕ)), sum_singleton]
  rw [hmul, moebius_apply_prime hp, moebius_apply_prime hq]
  simp only [moebius_apply_one, Int.cast_one, Nat.cast_one, Real.log_one, sub_zero,
    min_eq_right hu, mul_zero, Int.cast_neg, neg_mul, one_mul, neg_neg,
    Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℝ) ≠ 0)
      (Nat.cast_ne_zero.mpr hq.ne_zero : (q:ℝ) ≠ 0),
    min_eq_left (by linarith : u - Real.log q ≤ 0),
    min_eq_left (by linarith : u - (Real.log p + Real.log q) ≤ 0)]
  rcases le_total u (Real.log p) with h | h
  · rw [min_eq_left h, min_eq_left (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, min_eq_right (sub_nonneg.mpr h)]; ring

/-- On a finite group of surviving inputs where the larger semiprime factor
exceeds both cutoffs, their signed prime-plus-semiprime sum drops by at least
the cutoff increment times the total weight of the prime inputs. -/
theorem cutoff_drop (P S : Finset ℕ) (w l : ℕ → ℝ) (hw : ∀ n ∈ S, 0 ≤ w n)
    (u v : ℝ) (huv : u ≤ v) :
    (∑ n ∈ P, w n * (l n - v)) - (∑ n ∈ S, w n * min v (l n)) +
      (v-u) * (∑ n ∈ P, w n) ≤
    (∑ n ∈ P, w n * (l n - u)) - (∑ n ∈ S, w n * min u (l n)) := by
  have hP : (∑ n ∈ P, w n * (l n - v)) + (v-u) * (∑ n ∈ P, w n) =
      ∑ n ∈ P, w n * (l n - u) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hS := sum_le_sum (s := S) (fun n hn =>
    mul_le_mul_of_nonneg_left (min_le_min_right (l n) huv) (hw n hn))
  linarith

private theorem sum_new_prime {A : Type*} [AddCommMonoid A]
    {r m : ℕ} (hr : r.Prime) (hc : r.Coprime m) (f : ℕ → A) :
    (∑ d ∈ (r*m).divisors, f d) =
      (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f (r*d) := by
  classical
  rw [hc.divisors_mul, sum_map]
  change (∑ x ∈ (r.divisors ×ˢ m.divisors).attach,
    (fun b : ℕ × ℕ => f (b.1*b.2)) x.val) = _
  rw [sum_attach _ (fun b : ℕ × ℕ => f (b.1*b.2)), sum_product, two_divisors hr]
  simp [hr.ne_one.symm]

/-- Multiplication by a new prime takes one difference in the log cutoff. -/
theorem split_prime {r m : ℕ} (hr : r.Prime) (hc : r.Coprime m) (u : ℝ) :
    truncated u (r*m) = truncated u m - truncated (u - Real.log r) m := by
  unfold truncated
  rw [sum_new_prime hr hc]
  apply congrArg₂ (· + ·) rfl
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
  have hd0 := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm)
  rw [isMultiplicative_moebius.map_mul_of_coprime (hc.coprime_dvd_right hdm),
    moebius_apply_prime hr, Nat.cast_mul, Real.log_mul (by exact_mod_cast hr.ne_zero)
      (by exact_mod_cast hd0.ne'), ← sub_sub]
  simp

noncomputable def pairWeight (x y t : ℝ) := max 0 (min x (min t (x+y-t)))

lemma pairWeight_eq {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (t : ℝ) :
    max t 0 - max (t-x) 0 - max (t-y) 0 + max (t-x-y) 0 = pairWeight x y t := by
  unfold pairWeight
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem triple_formula {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (u : ℝ) :
    truncated u (r*(q*p)) = pairWeight (Real.log p) (Real.log q) u -
      pairWeight (Real.log p) (Real.log q) (u - Real.log r) := by
  have hc := (Nat.coprime_primes hq hp).mpr hpq.ne.symm
  have hrc := ((Nat.coprime_primes hr hq).mpr hqr.ne.symm).mul_right
    ((Nat.coprime_primes hr hp).mpr (hpq.trans hqr).ne.symm)
  have hx := Real.log_nonneg (by exact_mod_cast hp.one_le : 1 ≤ (p:ℝ))
  have hxy := Real.log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ)) (by exact_mod_cast hpq.le : (p:ℝ) ≤ q)
  have onePrime (t : ℝ) : truncated t p = max t 0 - max (t - Real.log p) 0 := by
    simp [truncated, two_divisors hp, hp.ne_one.symm, moebius_apply_prime hp, sub_eq_add_neg]
  have twoPrimes (t : ℝ) : truncated t (q*p) = pairWeight (Real.log p) (Real.log q) t := by
    rw [split_prime hq hc, onePrime, onePrime, ← pairWeight_eq hx hxy]
    rw [show t - Real.log q - Real.log p = t - Real.log p - Real.log q by ring]
    ring
  rw [split_prime hr hrc, twoPrimes, twoPrimes]

/-- The third difference changes sign at the log midpoint. -/
theorem triple_sign (x y z t : ℝ) (hz : 0 ≤ z) :
    (2*t ≤ x+y+z → pairWeight x y (t-z) ≤ pairWeight x y t) ∧
    (x+y+z ≤ 2*t → pairWeight x y t ≤ pairWeight x y (t-z)) := by
  unfold pairWeight
  constructor <;> intro h <;> apply max_le_max_left <;> apply min_le_min_left
  · exact le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_left _ _).trans (by linarith))
  · exact le_min ((min_le_right _ _).trans (by linarith))
      ((min_le_right _ _).trans (by linarith))

lemma truncated_nonpositive_cutoff (m : ℕ) {t : ℝ} (ht : t ≤ 0) : truncated t m = 0 := by
  unfold truncated
  apply sum_eq_zero
  intro d hd
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
  have hd0 := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm)
  have hl := Real.log_nonneg (by exact_mod_cast hd0 : 1 ≤ (d:ℝ))
  rw [max_eq_right (by linarith), mul_zero]

/-- If the large prime is beyond the cutoff and its cofactor fits in full,
the truncated sum sees precisely the von Mangoldt weight of the cofactor. -/
theorem large_prime_small_cofactor {s a : ℕ} (hs : s.Prime) (hc : s.Coprime a)
    (ha : 1 < a) (u : ℝ) (hsa : Real.log a ≤ u) (hus : u ≤ Real.log s) :
    truncated u (s*a) = vonMangoldt a := by
  rw [split_prime hs hc, truncated_nonpositive_cutoff _ (sub_nonpos.mpr hus), sub_zero]
  have hz : discarded u a = 0 := by
    unfold discarded
    apply sum_eq_zero
    intro d hd
    obtain ⟨hdv, hanz⟩ := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hanz)
    have hda := Nat.le_of_dvd (Nat.pos_of_ne_zero hanz) hdv
    have hl := Real.log_le_log (by exact_mod_cast hd0 : 0 < (d:ℝ))
      (by exact_mod_cast hda : (d:ℝ) ≤ a)
    rw [min_eq_right (by linarith), mul_zero]
  simpa [hz] using full_decomposition u ha

theorem four_large_factor {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (u : ℝ) (hlarge : u ≤ Real.log s)
    (hsize : Real.log p + Real.log q + Real.log r + Real.log s ≤ 3*u) :
    truncated u (s*(r*(q*p))) ≤ 0 := by
  have hsc := ((Nat.coprime_primes hs hr).mpr hrs.ne.symm).mul_right
    (((Nat.coprime_primes hs hq).mpr (hqr.trans hrs).ne.symm).mul_right
      ((Nat.coprime_primes hs hp).mpr ((hpq.trans hqr).trans hrs).ne.symm))
  rw [split_prime hs hsc, truncated_nonpositive_cutoff _ (sub_nonpos.mpr hlarge),
    sub_zero, triple_formula hp hq hr hpq hqr]
  exact sub_nonpos.mpr ((triple_sign _ _ _ _
    (Real.log_nonneg (by exact_mod_cast hr.one_le))).2 (by linarith))

/-- After replacing the outside prime weight by a second divisor sum, the
exact error is the correlation of the two discarded divisor sums. -/
theorem two_truncation_errors (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n) (v u : ℝ) :
    (∑ n ∈ A, vonMangoldt n * discarded u (n+2)) -
      (∑ n ∈ A, truncated v n * discarded u (n+2)) =
        ∑ n ∈ A, discarded v n * discarded u (n+2) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  rw [← sub_mul, ← full_decomposition v (hA n hn), add_sub_cancel_left]

/-- On rough inputs the outside truncation is constant. The cost of replacing
its discarded weight by the true prime weight is controlled even absolutely. -/
theorem rough_outer_energy (A : Finset ℕ) (v u : ℝ) (hv : 0 ≤ v)
    (hA : ∀ n ∈ A, 1 < n)
    (hr : ∀ n ∈ A, ∀ d ∈ n.divisors, d ≠ 1 → v ≤ Real.log d) :
    (∑ n ∈ A, |(discarded v n - vonMangoldt n) * discarded u (n+2)|)^2 ≤
      v^2 * ((A.card : ℝ) * ∑ n ∈ A, (discarded u (n+2))^2) := by
  have he (n : ℕ) (hn : n ∈ A) : truncated v n = v := by
    unfold truncated
    rw [sum_eq_single 1]
    · simp [max_eq_left hv]
    · intro d hd hd1
      rw [max_eq_right (sub_nonpos.mpr (hr n hn d hd hd1)), mul_zero]
    · intro hh
      exact (hh (Nat.one_mem_divisors.mpr (by have := hA n hn; omega))).elim
  have hs : (∑ n ∈ A, |(discarded v n - vonMangoldt n) * discarded u (n+2)|) =
      v * ∑ n ∈ A, |discarded u (n+2)| := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have h := full_decomposition v (hA n hn)
    rw [he n hn] at h
    rw [show discarded v n - vonMangoldt n = -v by linarith, abs_mul, abs_neg, abs_of_nonneg hv]
  rw [hs, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg v)
  simpa using (sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun n => |discarded u (n+2)|))

/-- Beyond the cube-root cutoff, a surviving composite has a unique least
prime factor and its complementary factor is prime, allowing equality. -/
theorem late_sieve_composite {m X y : ℕ} (hm : 1 < m) (hmX : m ≤ X)
    (hX : X < (y+1)^3) (hc : ¬m.Prime)
    (hr : ∀ p : ℕ, p.Prime → p ∣ m → y < p) :
    ∃ q r : ℕ, q = m.minFac ∧ q.Prime ∧ r.Prime ∧ y < q ∧
      q ≤ r ∧ q^2 ≤ X ∧ m = q*r := by
  let q := m.minFac
  let r := m/q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ m := Nat.minFac_dvd m
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hc
  have hfac : q*r = m := Nat.mul_div_cancel' hd
  have hsmall := hr q hq hd
  have hrpos : 1 < r := hq.one_lt.trans_le hqr
  have hprime : r.Prime := by
    by_contra h
    have ht := Nat.minFac_prime (show r ≠ 1 by omega)
    have hdr : r ∣ m := ⟨q, by rw [← hfac, Nat.mul_comm]⟩
    have hmin := hr _ ht ((Nat.minFac_dvd r).trans hdr)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) h
    have hle : (y+1)^2 ≤ r := (Nat.pow_le_pow_left (by omega : y+1 ≤ r.minFac) 2).trans hsq
    have hh := Nat.mul_le_mul (show y+1 ≤ q by omega) hle
    rw [hfac, show (y+1)*(y+1)^2 = (y+1)^3 by ring] at hh
    omega
  exact ⟨q, r, rfl, hq, hprime, hsmall, hqr,
    (Nat.minFac_sq_le_self (by omega) hc).trans hmX, hfac.symm⟩

/-- Dirichlet convolution form of Vaughan's identity, allowing a tapered
Möbius cutoff M and an arbitrary small-prime-power cutoff B. -/
theorem vaughan_split (M B : ArithmeticFunction ℝ) :
    vonMangoldt = B + M * ArithmeticFunction.log - (M * ζ) * B +
      (1 - M * ζ) * (vonMangoldt - B) := by
  rw [← vonMangoldt_mul_zeta]
  ring

/-- The bilinear coefficient vanishes on every cofactor where M still
agrees with the full Möbius function on its divisors. -/
theorem vaughan_cofactor_zero (M : ArithmeticFunction ℝ) (d : ℕ)
    (h : ∀ a ∈ d.divisors, M a = (moebius a : ℝ)) :
    ((1 - M * ζ : ArithmeticFunction ℝ) d) = 0 := by
  have he : (M * ζ : ArithmeticFunction ℝ) d =
      ((moebius : ArithmeticFunction ℝ) * ζ) d := by
    rw [coe_mul_zeta_apply, coe_mul_zeta_apply]
    exact sum_congr rfl h
  change (1 : ArithmeticFunction ℝ) d - (M * ζ : ArithmeticFunction ℝ) d = 0
  rw [he, coe_moebius_mul_coe_zeta, sub_self]

/-- Switch the truncated cofactor weight to its omitted divisors. -/
theorem cofactor_moebius_tail (U d : ℕ) (hd : 1 < d) :
    (∑ a ∈ d.divisors, if a ≤ U then moebius a else 0) =
      -(∑ a ∈ d.divisors, if U < a then moebius a else 0) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← sum_add_distrib]
  have h : (∑ a ∈ d.divisors, moebius a) = 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hd.ne']
  convert h using 1
  apply sum_congr rfl
  intro a _
  by_cases ha : a ≤ U <;> simp [ha, Nat.lt_of_not_ge, not_lt_of_ge]

/-- Pairing divisors differing by p leaves only those that cross the cutoff. -/
theorem cofactor_prime_window {p m : ℕ} (hp : p.Prime) (hc : p.Coprime m) (U : ℕ) :
    (∑ a ∈ (p*m).divisors, if a ≤ U then moebius a else 0) =
      ∑ a ∈ m.divisors, if a ≤ U ∧ U < p*a then moebius a else 0 := by
  rw [sum_new_prime hp hc, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [isMultiplicative_moebius.map_mul_of_coprime
    (hc.coprime_dvd_right (Nat.mem_divisors.mp ha).1), moebius_apply_prime hp]
  have hle : a ≤ p*a := by simpa using Nat.mul_le_mul_right a hp.one_le
  by_cases h : p*a ≤ U
  · simp [h, hle.trans h, not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

/-- All integral cofactor pairs for fixed coprime coefficients lie on one line. -/
theorem determinant_cofactor_line {r q d₀ k₀ d k : ℤ} (hc : IsCoprime q r)
    (hq : q ≠ 0) (h₀ : r*d₀ - q*k₀ = 2) :
    r*d - q*k = 2 ↔ ∃ t : ℤ, d = d₀ + q*t ∧ k = k₀ + r*t := by
  constructor
  · intro h
    have hdiv : q ∣ r*(d-d₀) := ⟨k-k₀, by linear_combination h - h₀⟩
    obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hdiv
    refine ⟨t, by linarith only [ht], ?_⟩
    apply mul_left_cancel₀ hq
    linear_combination h₀ - h + r * ht
  · rintro ⟨t, rfl, rfl⟩
    linear_combination h₀

/-- On a semiprime with a distinct factor above B, the shorter factor
determines the value of the unweighted truncated Möbius sum. -/
theorem semiprime_divisor_test {p s B : ℕ} (hp : p.Prime) (hs : s.Prime)
    (hc : p.Coprime s) (hB : 1 ≤ B) (hlarge : B < p) :
    (∑ a ∈ (p*s).divisors, if a ≤ B then moebius a else 0) =
      if s ≤ B then 0 else 1 := by
  have hps : B < p*s := lt_of_lt_of_le hlarge (by
    simpa using Nat.mul_le_mul_left p hs.one_le)
  rw [cofactor_prime_window hp hc, two_divisors hs]
  by_cases h : s ≤ B <;>
    simp [h, hB, hlarge, hps, hs.ne_one.symm, moebius_apply_prime hs]

/-- The two Bettin–Chandee exponents after Poisson normalization,
uniformly over the exponent square and the low-frequency range. -/
theorem low_frequency_exponents {x y t : ℝ}
    (hx : 59/100 ≤ x) (hx' : x ≤ 61/100)
    (hy : 59/100 ≤ y) (hy' : y ≤ 61/100) (ht : t ≤ 1/40) :
    1 - 3/20*(x+y) + 1/4*max x y + 17/20*t ≤ 159/160 ∧
    1 - 1/8*(x+y) + 1/8*max x y + t ≤ 761/800 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

/-- Pascadi's short-frequency condition and the corresponding exponent
on the same square. -/
theorem short_trilinear_exponent {x y t : ℝ}
    (hx : 59/100 ≤ x) (hx' : x ≤ 61/100)
    (hy : 59/100 ≤ y) (hy' : y ≤ 61/100) (ht : t ≤ 1/25) :
    t < max x y / 14 ∧
    1 - (x+y)/2 + 11/12*max x y + 2*t/3 ≤ 1183/1200 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

/-- The inverse phase enumerates exactly the shifted multiples counted
by the frequency kernel, including negative representatives. -/
theorem inverse_phase_multiples {M N u m : ℤ} (hc : IsCoprime N M)
    (hu : N ∣ M*u-1) :
    (M ∣ m ∧ N ∣ m-2) ↔ ∃ z : ℤ, m=M*(2*u+N*z) := by
  obtain ⟨w, hw⟩ := hu
  constructor
  · rintro ⟨⟨d, rfl⟩, ⟨k, hk⟩⟩
    have hd : N ∣ M*(d-2*u) := ⟨k-2*w, by linear_combination hk - 2*hw⟩
    obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_left hd
    exact ⟨z, by linear_combination M * hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨2*w+M*z, by linear_combination 2*hw⟩⟩

theorem sparse_frequency_exponent {x y t : ℝ}
    (hx : 59/100 ≤ x) (hx' : x ≤ 61/100)
    (hy : 59/100 ≤ y) (hy' : y ≤ 61/100) (ht : t ≤ 1/25) :
    1 - (x+y)/2 + 11/12*max x y + t ≤ 1199/1200 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- A shifted multiple near a rational slope has proportional cofactors
when the cross product is too small to be a nonzero multiple of N. -/
theorem resonance_gap {M N d k u v : ℤ} (h : M*d-N*k=2)
    (hs : |(v*M-u*N)*d-2*v| < N) : v*k=u*d := by
  have hn := lt_of_le_of_lt (abs_nonneg _) hs
  have he : (v*M-u*N)*d-2*v=N*(v*k-u*d) := by linear_combination v*h
  rw [he, abs_mul, abs_of_pos hn] at hs
  have hlt : |v*k-u*d| < 1 := by
    by_contra! hh
    have hge := mul_le_mul_of_nonneg_left hh hn.le
    rw [mul_one] at hge
    exact (not_lt_of_ge hge) hs
  have hz := abs_lt.mp hlt
  omega

/-- For a reduced slope the only exceptional determinants divide the shift. -/
theorem resonance_gap_divisor {M N d k u v : ℤ} (h : M*d-N*k=2)
    (hc : IsCoprime v u) (hv : v ≠ 0)
    (hs : |(v*M-u*N)*d-2*v| < N) : v*M-u*N ∣ 2 := by
  have he := resonance_gap h hs
  obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_left (show v ∣ u*d from ⟨k, he.symm⟩)
  have hk : k=u*z := by
    apply mul_left_cancel₀ hv
    linear_combination he + u*hz
  exact ⟨z, by linear_combination -h + M*hz - N*hk⟩

open MeasureTheory in
/-- Affine cofactor integration preserves the vanishing mean of a packet. -/
theorem packet_affine_mean_zero (g : ℝ → ℂ) (h : (∫ x : ℝ, g x) = 0)
    (a c : ℝ) : (∫ x : ℝ, g (a*x+c)) = 0 := by
  calc
    _ = |a⁻¹| • ∫ y : ℝ, g (y+c) :=
      Measure.integral_comp_mul_left (fun y : ℝ => g (y+c)) a
    _ = 0 := by rw [integral_add_right_eq_self g c, h, smul_zero]

/-- The medium-prime divisor polynomial vanishes if its entire product
fits inside the cutoff and at least one medium prime occurs. -/
theorem complete_medium_divisor_cutoff {n Q : ℕ} (hn : 1 < n) (hQ : n ≤ Q) :
    (∑ l ∈ n.divisors, if l ≤ Q then moebius l else 0) = 0 := by
  calc
    _ = ∑ l ∈ n.divisors, moebius l := by
      apply sum_congr rfl
      intro l hl
      exact if_pos ((Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hl).1).trans hQ)
    _ = 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hn.ne']

/-- When precisely the full product exceeds the cutoff, the truncated
Möbius sum has the opposite sign to that omitted coefficient. -/
theorem single_omitted_divisor {P Q : ℕ} (hP : 1 < P) (hQ : Q < P)
    (hproper : ∀ d ∈ P.divisors, d ≠ P → d ≤ Q) :
    (∑ d ∈ P.divisors, if d ≤ Q then moebius d else 0) = -moebius P := by
  rw [cofactor_moebius_tail Q P hP]
  congr 1
  rw [Finset.sum_eq_single P]
  · simp [hQ]
  · intro d hd hne
    simp [not_lt_of_ge (hproper d hd hne)]
  · intro h
    exact False.elim (h (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩))

/-- Strict exponent margins in the off-diagonal application of the
triple convolution estimate, before subpower factors and dyadic endpoints. -/
theorem off_diagonal_convolution_exponents {α σ : ℝ}
    (hα : 59/100 ≤ α) (hα' : α ≤ 3/5) (hs : 0 < σ) (hs' : σ ≤ 1/1000)
    (hgap : 2*σ < 6/5-2*α) :
    let n := 1/5+σ
    let l := α-1/5
    let m := 1-α-σ
    let θ : ℝ := 7/32
    0 < n ∧ n+l < 2/3 ∧ l < m ∧ m < α ∧ α < n+l ∧
      2*n+3*l < 1+α ∧ (7-4*θ)*n+(4-θ)*l < 2-2*θ+(2+θ)*α := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Transfer a signed packet from an upper sieve to the true weight,
charging the pointwise positive gap between upper and lower sieves. -/
theorem signed_sieve_gap {ι : Type*} (s : Finset ι) (g U a D : ι → ℝ)
    (hD : ∀ i ∈ s, D i ≤ a i) (hU : ∀ i ∈ s, a i ≤ U i) :
    |∑ i ∈ s, g i * a i| ≤ |∑ i ∈ s, g i * U i| +
        ∑ i ∈ s, |g i| * (U i - D i) := by
  have split : (∑ i ∈ s, g i * a i) = (∑ i ∈ s, g i * U i) +
      ∑ i ∈ s, g i * (a i - U i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hU i hi))]
  exact mul_le_mul_of_nonneg_left (by linarith [hD i hi]) (abs_nonneg _)

/-- Every term other than the product of the two sieve errors has an
upper-sieve polynomial in at least one coordinate. -/
theorem two_sieve_errors (i j upperI upperJ : ℝ) :
    i*j = upperI*j + i*upperJ - upperI*upperJ +
      (upperI-i)*(upperJ-j) := by ring

/-- Dyadic completion levels complementary across the central product shell. -/
theorem complementary_sieve_levels {α β h : ℝ} (hs : α+β=6/5)
    (hα : α ≤ 61/100) (hβ : β ≤ 61/100) (hh : h < 1/50) :
    let dr := 1-3*β/2-13/200-h
    let dq := 1-3*α/2-13/200-h
    0 < dr ∧ 0 < dq ∧ dr+dq=7/100-2*h ∧
    3*α/2+13/200+dq=1-h ∧ 3*β/2+13/200+dr=1-h := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The reciprocal phases agree modulo one after the correction 1/(M*N).
The numerator of their difference is a multiple of M*N. -/
theorem inverse_phase_reciprocity {M N u v : ℤ}
    (hu : N ∣ M*u-1) (hv : M ∣ N*v-1) : M*N ∣ M*u+N*v-1 := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := hv
  refine ⟨u*v-c*d, ?_⟩
  rw [show M*N*(u*v-c*d) = (M*u)*(N*v)-(N*c)*(M*d) by ring, ← hc, ← hd]
  ring

end HardyTwinTruncation

#print axioms HardyTwinTruncation.inverse_phase_reciprocity

#print axioms HardyTwinTruncation.two_sieve_errors
#print axioms HardyTwinTruncation.complementary_sieve_levels

#print axioms HardyTwinTruncation.signed_sieve_gap

#print axioms HardyTwinTruncation.single_omitted_divisor
#print axioms HardyTwinTruncation.off_diagonal_convolution_exponents

#print axioms HardyTwinTruncation.packet_affine_mean_zero
#print axioms HardyTwinTruncation.complete_medium_divisor_cutoff

#print axioms HardyTwinTruncation.resonance_gap
#print axioms HardyTwinTruncation.resonance_gap_divisor

#print axioms HardyTwinTruncation.split_prime
#print axioms HardyTwinTruncation.triple_formula
#print axioms HardyTwinTruncation.triple_sign
#print axioms HardyTwinTruncation.four_large_factor
#print axioms HardyTwinTruncation.large_prime_small_cofactor
#print axioms HardyTwinTruncation.two_truncation_errors
#print axioms HardyTwinTruncation.rough_outer_energy
#print axioms HardyTwinTruncation.late_sieve_composite
#print axioms HardyTwinTruncation.vaughan_split
#print axioms HardyTwinTruncation.vaughan_cofactor_zero
#print axioms HardyTwinTruncation.cofactor_moebius_tail
#print axioms HardyTwinTruncation.cofactor_prime_window
#print axioms HardyTwinTruncation.determinant_cofactor_line
#print axioms HardyTwinTruncation.semiprime_divisor_test
#print axioms HardyTwinTruncation.low_frequency_exponents
#print axioms HardyTwinTruncation.short_trilinear_exponent
#print axioms HardyTwinTruncation.inverse_phase_multiples
#print axioms HardyTwinTruncation.sparse_frequency_exponent

#print axioms HardyTwinTruncation.last_interval
#print axioms HardyTwinTruncation.tail_criterion
#print axioms HardyTwinTruncation.band_limit
#print axioms HardyTwinTruncation.last_absolute
#print axioms HardyTwinTruncation.cofactor_switch
#print axioms HardyTwinTruncation.tail_on_scales
#print axioms HardyTwinTruncation.fill_scales
#print axioms HardyTwinTruncation.forced_factor_pair
#print axioms HardyTwinTruncation.odd_factor_contraction
#print axioms HardyTwinTruncation.rough_input
#print axioms HardyTwinTruncation.prime_response
#print axioms HardyTwinTruncation.semiprime_response
#print axioms HardyTwinTruncation.cutoff_drop

/-
Analytic deductions (the cited analytic inputs are not formalized in this file).

Let C₂ = ∏_{p>2 prime}(1-1/(p-1)²). Taking shifts (2,0), k=r=2 in
Goldston–Yıldırım, Theorem 1.4, gives mixed(log R,N)/N → 2 C₂ whenever
R=N^a for a fixed 0<a<1/2. Bombieri–Vinogradov suffices in this range.
Thus tail_criterion at a=1/3 reduces the exact coefficient problem to tail/N → 0.

Here is one band where composite-modulus cancellation reaches o(N) accuracy.
Take (a,b,c)=(1/8,1/4,3/8) and set (u,v,w)=(a,b,c)log N. By band_limit the
signed sum for the tent weight is o(N). After switching the two finite sums, the
term on prime moduli is -∑_p tent(u,w,log p) ψ(N;p,-2). Bombieri–Vinogradov
replaces ψ(N;p,-2) by N/(p-1) at total cost o(N), since the weights are O(log N),
p≤N^(3/8), and p=2 is outside the support eventually. Replacing p-1 by p costs
o(N) since p≥N^(1/8). Partial summation of the quantitative prime number theorem
on [N^a,N^c] now gives the prime term -I N log N + o(N), where
I=∫_a^b (t-a)/t dt + ∫_b^c (c-t)/t dt = c log(c/b) - a log(b/a).
For example one can use π(x)=li(x)+O(x/log⁴ x); the summation-by-parts error in
the reciprocal-prime sum with tent weight is o(1). Therefore the composite
term with THIS tent weight is +I N log N + o(N). This only accounts for the
specified interior band. The support and the taper are essential.

At the other end take R=ceil((N+2)/2). By last_interval the remaining signed
tail is -∑_{R<n+2≤N+2} Λ(n) μ(n+2) log((n+2)/R).
The sum of the absolute values of these summands is

    [κ (log 2 - 1/2) + o(1)] N,    κ=∏_{p>2 prime}(1-1/(p(p-1))).

To see this, first establish ∑_{n≤x} Λ(n) |μ(n+2)| = κ x + o(x).
Terms where n is a proper prime power contribute O(√x log x), by ψ(x)-θ(x). On the
remaining primes n, the square modulus 4 excludes only the possible prime n=2.
For a fixed finite set of odd primes, inclusion-exclusion, CRT and the prime
number theorem in each reduced progression give the corresponding product
of (1-1/φ(p²)). For Y<p≤x^(1/4), Brun–Titchmarsh gives a total discarded
weight O(x ∑_{p>Y}1/φ(p²)). For p>x^(1/4), counting multiples of p² up to x+2
gives O(x log x ∑_{p>x^(1/4)}1/p²) = o(x). Let Y → ∞.
Partial summation against the last-interval logarithm gives κ∫_{1/2}¹ log(2t)dt
after normalization. In the signed sum the factor μ(n+2) distinguishes squarefree
integers with odd and even numbers of prime factors. Cancellation for a fixed
shift is therefore necessary for any attempt that discards this endpoint in isolation.

For the original composite sum B(N), write J(N)=B(N)/N+log N and
K=∑_{p>2 prime}log(p)/(p-1)². The preceding prime-part evaluation gives
J(N)=1+K+full(N)/N+o(1). The prediction is 1+K+2 C₂, about 2.85415.
Unconditionally every limit point lies in [1+K,1+K+3.2290·2 C₂]:
use Lichtman's Theorem 1.1, the bound log N log(N+2) for the weight of
a genuine pair, and the o(N) contribution of nonprime prime powers.

Sources: https://arxiv.org/pdf/math/0111212 (Theorem 1.4);
https://arxiv.org/pdf/2309.08522 (Theorem 1.1);
https://doi.org/10.4064/aa157-3-3 (Theorem 1.1).
For the difference between fixed-shift and averaged Möbius estimates see
https://arxiv.org/abs/2009.08969.
-/

/-
Full discarded range on inputs with a fixed odd prime factor of n+2

Let R=N^(1/3), let q be any fixed odd prime, and weight n≤N by Λ(n).
Then the signed sum of discarded(log R,n+2) over q | n+2 is o(N).
The proof below uses published analytic inputs. The finite pairing and the inequality
0 < 1/φ(q) < 1 are checked above.

Write w_R(d)=max(log(R/d),0) and define F(R)=Σ_{d odd} μ(d) w_R(d)/φ(d).
For all real R→∞, F(R)→2 C₂. Indeed, choose N=floor(R³). Goldston–Yıldırım
Theorem 1.4 gives the mixed correlation divided by N tending to 2 C₂ at this R.
Expand the truncated divisor sum and apply Bombieri–Vinogradov to the class -2
for odd moduli d≤R. The coefficients are O(log N), so a log-saving of power 3
in Bombieri–Vinogradov is enough. Even moduli force n to be a power of 2 wherever
Λ(n) is nonzero. There are O(log N) such n and at most 2√(N+2) divisors per n+2,
giving O(√N log² N) in total. This justifies the asserted scalar limit.

Delete the multiples of q in F to obtain F_q. Put b=1/φ(q). Möbius multiplicativity
and totient multiplicativity give F(R)=F_q(R)-b F_q(R/q). Therefore
F_q(R)=Σ_{j≥0} b^j F(R/q^j). The sum terminates since F(t)=0 for t≤1.
F is bounded on all t>0 by its limit at infinity and local boundedness. Geometric
domination now gives F_q(R)→2 C₂/(1-b).

In the mixed correlation restricted to q|n+2, the progression modulus for d is
lcm(q,d). It is ≤qR, within Bombieri–Vinogradov for every fixed q.
Each modulus has at most two squarefree preimages d, namely e and qe with q∤e
(moduli with nonzero Möbius weight only). Even moduli are negligible as above.
Pairing e and qe gives the restricted mixed correlation divided by N as
  b [F_q(R) - F_q(R/q)] + o(1) = o(1).
In the complete correlation on these inputs, Λ(n+2) vanishes unless n+2=q^j.
That contributes O_q(log² N). Subtraction proves the full signed-tail estimate.
At q=3 the original Λ-weight of these inputs is asymptotic to N/2 by the
prime number theorem in the progression -2 modulo 3.

For any fixed odd squarefree Q>1, impose Q|n+2. Define F_Q by omitting moduli
with gcd(d,Q)>1. Put T_p f(R)=f(R/p) and b_p=1/(p-1). The unrestricted series is
F = ∏_{p|Q}(1-b_p T_p) F_Q, so successive geometric inversions give
F_Q(R)→2 C₂/∏_{p|Q}(1-b_p). The restricted main term is
  (1/φ(Q)) ∏_{p|Q}(1-T_p) F_Q(R),
which tends to zero. To see the formula, group d=e g with gcd(e,Q)=1 and g|Q.
All have the same modulus Qe, Möbius weight μ(e)μ(g), and cutoff R/g.
Multiplicity is bounded by the number of divisors of fixed Q. The complete
correlation vanishes if Q has two distinct prime factors. Inclusion-exclusion
therefore gives o(N) for the full signed tail on the union of any fixed finite
list of such divisibility conditions.

For primes 3≤p≤Y, the remaining Λ-weight divided by N tends, for fixed Y,
to ∏(1-1/(p-1)): apply the prime number theorem in the reduced residue classes
modulo the product. This product tends to zero with Y by divergence of prime
reciprocals. A diagonal choice Y(N)→∞ sufficiently slowly gives both the o(N)
estimate on the removed inputs and o(N) underlying Λ-weight on the survivors.
The discarded weight itself is unbounded on these survivors. For R-rough m>1
it is exactly Λ(m)-log R. Its sign distinguishes large primes from products
of two distinct large primes. This proof supplies neither the uniformity up to
R nor the signed estimate on the surviving inputs.

There is a separate conditional result on the original full range, at shift two
with no restrictions on n. Under a sequence of Siegel zeros of quality η→∞,
Tao–Teräväinen Corollary 1.8(i) gives full(N)/N=2 C₂+O((log η)^(-1/20))
on q^(41/2+ε)≤N≤q^(sqrt η), with fixed 0<ε<1 and conductor q. If their shift
convention requires positive shifts use (1,3); moving the endpoints costs
O(log² N/N) in the normalized sum. Subtracting the unconditional truncated
asymptotic gives o(N) for the whole remainder along such scales as N→∞.
The exceptional-zero hypothesis and the coverage of N are both substantive.
fill_scales explains the additional multiplicative coverage needed for a
monotonicity extension. Source: https://arxiv.org/pdf/2109.06291.

The survivor obstruction is quantitative. Theorem 6.1 in Green–Tao
(https://arxiv.org/pdf/math/0405581) supplies ≫N/log² N primes n in (N/2,N]
for which m=n+2 is prime or a product of two primes each > n^(3/11).
O(√N) possible squares can be omitted. All remaining examples survive the
fixed small-prime removals (and the diagonal removal chosen slowly enough).
For prime m the discarded sum is log(m/R). For m=ab with distinct primes
a<b, b≥√m>R, the only possible divisors at most R are 1 and a.
Thus the discarded sum equals -min(log R,log a). In both cases its absolute
value is ≫log N. The additional weight Λ(n)=log n is also ≫log N.
Consequently, even after removing the fixed-prime classes, the absolute
mass of the full-range remainder is ≫N. The signs must be exploited.
-/

/-
Two-cutoff test for the proposed prime–semiprime balance

Fix a finite set F of excluded primes. Use the same survivor condition at each
cutoff: m=n+2 has no prime divisor in F. Sum over prime n≤N with weight log n.
Let T_a(N) be just the subtotal from m prime or a product of two distinct primes,
with u=a log N, 0<a<1/2. Squares of primes, if included, change the sum by
O(√N log² N). Higher powers of primes among the base inputs n can also be
omitted at that cost with additional logarithmic factors for this subtotal.

For m prime its response is max(log m-u,0). For m=rs with r<s prime and
u≤log s its response is -min(u,log r). These identities and the finite-sum
inequality cutoff_drop are Lean theorems above.

Unconditional deduction using Chen's theorem: T_a(N)=o(N) can hold for
at most one fixed a in (0,1/2). Moreover, at any one such exponent it would
already imply ≫N/log² N twin-prime pairs up to N for all sufficiently large N.

Proof. The quantitative version of Chen's theorem in Green–Tao, Theorem 6.1,
gives ≫N/log² N primes n in (N/2,N] with m prime or m=rs, r,s>n^(3/11).
Drop the O(√N) possible squares. All remaining inputs survive F eventually.
Since s≥√m>N^a for the semiprimes, the formulas give absolute response
≫_a log N on both classes. Thus their combined absolute weighted mass is ≫_a N.
Small m≤N^(2a) contribute o(N) absolutely: there are at most four divisors
per m and every individual weighted term is O(log² N). On the rest, only
the prime class has positive sign. If T_a=o(N), the positive prime mass is
therefore ≫_a N. Each such term is at most log N log(N+2), proving the asserted
twin-prime lower bound. In fact the log n weights of the twin pairs sum to
≫_a N/log N, since the response alone is at most log(N+2).

Now suppose 0<a<b<1/2. Remove m≤N^(2b), still at total cost o(N) at both
cutoffs. Every remaining prime response drops by exactly (b-a)log N, and each
remaining distinct-semiprime response decreases or stays fixed. Consequently
T_a-T_b ≥ (b-a)log N times the remaining twin-pair log n weight, up to o(N).
If either subtotal balances, that weight is ≫N/log N by the preceding argument
(the removed inputs carry O(N^(2b)log N) ordinary log n weight). The two
subtotals therefore differ by ≫N. In particular they cannot both be o(N).
In contrast, the conjectured full signed tail is o(N) at every one of these
cutoffs by Goldston–Yıldırım. The two-cutoff test does not decide whether the
prime–semiprime subtotal can balance at the isolated choice a=1/3.

Independent numerical check. Enumerate primes n≤10,000,000, discard n+2
divisible by 2,3,5,7, and sum the signed tail by enumerating squarefree divisors
of n+2 in the cutoff weight. At a=1/3 the prime and distinct-semiprime terms
divided by N are +0.85240656 and -0.60732069. Other surviving factorizations
give -0.14501616. This is a finite sum and gives no limiting assertion.
Source for the analytic lower bound: https://arxiv.org/pdf/math/0405581, Theorem 6.1.

Heuristic check specific to a=1/3 (no theorem is claimed in this paragraph).
Write S=2 C₂. Suppose the twin-prime asymptotic and a uniform prime-pair
model for r and qr-2, with q itself prime, strong enough to sum the errors
over q up to √N. This extra uniformity does not follow from the fixed-tuple
conjecture. For a large odd q the local factor is S(q-1)/(q-2): modulo q
only one residue is excluded instead of two. With q=N^t the model assigns
the weighted count of pairs r,qr-2 the density dr/log r after weighting
by log(qr-2) and multiplying by this local factor. Summing over q by prime
density predicts normalized semiprime magnitude
  S ∫₀^(1/2) min(t,a)/(t(1-t)) dt
  = S [-log(1-a) + a log((1-a)/a)].
Indeed dr/log r up to N/q contributes about N/(q(1-t)log N);
the weight min(log q, a log N) and the prime q density supply the stated
integrand. Endpoints here require uniform integrability in the model; for
example a uniform two-form upper sieve suffices to truncate at small t.
The normalized prime term is predicted to be S(1-a). Fixed prime exclusions
do not change these predicted leading constants. At a=1/3 the difference
is S[2/3-log(3/2)-(log 2)/3], about +0.03981. Thus even this model gives a
linear contribution for other factorizations to cancel at the chosen cutoff.
-/

/-
Three and four factors at the cube-root cutoff (analytic deductions).

Put X=N+2, R=X^(1/3), u=log R, m=n+2. Write D(m)=Λ(m)-truncated u m.
All bounds below allow any further restriction to surviving inputs when an
absolute bound is stated. We use the nonnegative outside weight Λ(n).

For m=pqr with distinct primes p<q<r, write x=log p, y=log q, z=log r.
The kernel-checked formula above gives D(m)=B(u-z)-B(u), where
B(t)=max(0,min(x,t,x+y-t)). It gives D(m)≤0 for m≥R², and D(m)≥0
for m≤R². The latter inputs have total absolute weight O(R² log² X).
When r≥R, D(m)=-B(u); it vanishes if pq≤R. The triples with r≤R cost
O(N/log N) in absolute value since there are at most π(R)^3 such products,
and each weighted response is O(log² X). Thus up to o(N) the squarefree
triple subtotal is the negative sum of Λ(pqr-2) B(u) in the window
R<r<R² and R<pq<R², p<q<r, pqr≤X. Boundary terms with r=R are
absorbed by the preceding bound. No primality assumption on pqr-2 is made.

There is also an exact support restriction uniform in the number of factors.
If m has at least three distinct primes and any prime s≥R² dividing it,
the cofactor a=m/s≤R is coprime to s for R>1, and a has at least two distinct
prime divisors. Thus both Λ(a) and Λ(m) vanish. large_prime_small_cofactor
gives D(m)=0 identically, even if a contains repeated factors.

For m=pqrs with distinct primes p<q<r<s and s≥R, split_prime gives
D(m)=-truncated u (pqr), since u-log s≤0. Here pqr≤R²; four_large_factor
therefore gives D(m)≥0. If s≤R there is instead an absolute o(N) bound
for the whole class. To prove it, put δ=log(X/m)≥0. In the truncation the
constant and four singleton terms sum to -δ. For any subset of at least
two of the four primes, its complementary product is ≤R², so its log
cutoff weight is ≤δ. There are eleven such subsets and hence |D(m)|≤12δ.

For each fixed K let A_K(t)=Σ_{n≤t, ω(n+2)≤K} Λ(n), with ω the number of
distinct prime divisors. Then A_K(t)=o(t). For a fixed finite set S of odd
primes, the prime number theorem in fixed coprime progressions and CRT give
the limiting joint law of the indicators [p divides n+2] under normalized
Λ-weight: they are independent Bernoulli variables of means 1/(p-1).
The sum has mean M=Σ_{p∈S}1/(p-1) and variance at most M; Chebyshev
bounds the limiting weight of at most K successes by M/(M-K)^2 for M>K.
Let S increase so M tends to infinity. Integrating A_4(t)/(t+2) from
0 to N now gives o(N), and bounds the four-small-factor sum divided by 12.

Repeated factors are also negligible in absolute value when ω(m)≤K is fixed.
For any p|m pair the squarefree divisors e and pe with p not dividing e.
The function t ↦ min(t,0) is 1-Lipschitz; each pair contributes at most
log p in absolute value to D. Thus |D(m)|≤2^(K-1) log p. If p²|m for a
p≤Y the absolute sum is at most 2^(K-1) log(Y) A_K(N)=o_Y(N).
For the remaining m, choose any repeated p>Y≥2. Proper prime powers n can
be dropped at total cost O_K(sqrt(N) log³ X). For Y<p≤N^(1/4), use
Brun–Titchmarsh in the reduced class -2 modulo p². Multiplying the prime
count by log N bounds its Λ-weight by O(N/φ(p²)), uniformly in this range.
For p>N^(1/4) count all multiples of p² up to X, obtaining at most X/p².
The resulting two absolute bounds are
O_K(N Σ_{p>Y} log(p)/φ(p²)) and O_K(N^(3/4) log² X), respectively.
First let N grow and then Y grow. The bound is for fixed K.
Reference for Brun–Titchmarsh: https://arxiv.org/abs/1201.1777.

It follows that, up to o(N), products of exactly three prime factors counted
with multiplicity contribute a nonpositive sum and products of exactly four
contribute a nonnegative sum. The inequalities give no asymptotic value for
their difference. The mixed correlation already has leading constant 2 C₂
by Goldston–Yıldırım Theorem 1.4, https://arxiv.org/pdf/math/0111212.
Its transfer to the full twin-prime correlation requires estimating the
remaining signed sum over all factorizations.

Finite check: enumerate prime n≤10^7 with gcd(n+2,210)=1. For each m=n+2,
factor it, enumerate all squarefree divisors d<R with their Möbius signs,
and add log(n)D(m)/10^7. The normalized subtotals are +0.85240655 for
primes, -0.60732069 for distinct semiprimes, -0.13680589 for squarefree
triples, +0.00831017 for squarefree quadruples, +0.00057754 for squarefree
five-prime products, and -0.01709797 for all nonsquarefree m. This is a
single finite check at R=(10^7+2)^(1/3); the analytic bounds above hold
as N tends to infinity.
-/

/-
Counting shifted triple products. The following analytic argument is on paper.
The finite identity two_truncation_errors above is checked in Lean.

Write X=N+2, R=X^(1/3), L=log X, a=1/3 and S=2C₂. In the surviving window
p<q<r, R<pq,r<R², pqr≤X, the positive magnitude of the discarded weight is
B=max(0,min(log p,log R,log(pq/R))). Fix p,q. Put Y=X/(pq), so R<Y<R².
The upper-bound sieve on the two forms t,pqt-2 gives O(Y/log² Y) prime pairs,
uniformly: for odd pq there are two forbidden residues at each odd prime
outside pq, one at p and q, and one at 2. The singular factors for the two
exceptional odd primes are bounded. Even pq gives no relevant prime pairs.
Since X^(1/6)<q≤sqrt(X), its reciprocal prime sum is bounded. Summing over p
gives O(X loglog X/L²) genuine triples. Since B≤log p, their weighted sum
is O(X), and the portion with p≤X^η is O(ηX+X/L) for 0<η≤1/3, by
Σ_{p≤T} log p/p ≪ log(2T). Thus any p≤X^o(1) edge costs o(X).
Upper sieve reference: Ford, Sieve Methods, Thm 2.5,
https://ford126.web.illinois.edu/sieve2023.pdf .

The same small-factor conclusion holds for the genuine shifted primes at
every fixed multiplicity k≥2. Work first with squarefree m>sqrt(X) and fix
the k-1 smaller primes, with product c and smallest prime p. The largest
prime is at least X^(1/(2k)), so log(X/c) ≫_k L. The same two-form upper
sieve is uniform at fixed k because c has at most k-1 prime divisors.
Using |D_R(m)|≤2^(k-1)log p and log(m-2)≤L bounds the absolute subtotal
for p≤X^η by the reciprocal-prime expression in the small-factor estimate
below. Its limsup divided by X is O_k(η(1+|log η|)^(k-2)).
The omitted m≤sqrt(X) cost O_k(sqrt(X)L²); the repeated-factor estimate
from the previous section covers nonsquarefree m. This removes a subpower
smallest factor at each fixed k. The constants depend on k.

An exactly soluble comparison uses H=sqrt(log X) and replaces Λ(n) by
Λ_H(n)=Σ_{d|n} μ(d) log(H/d)_+, with (v)_+=max(v,0). Keep inputs
2≤n≤N with gcd(n(n+2),W)=1, W=210. On prime n this is the earlier survivor
condition apart from finitely many small n. The individual replacement on a
large prime changes its outside weight from log n to log H; composites also
enter the comparison. All constants below concern sums with this divisor weight.

First, the complete comparison sum Σ Λ_H(n) D_R(n+2)=o(X), where
D_R=Λ-Λ_R. Here is a direct proof. Fix an admissible residue b mod W
(b and b+2 are units), of which there are J=15. Expand Λ_H(n) using e≤H,
(e,W)=1. The sum against Λ(n+2) is, by Siegel-Walfisz mod We,
  X/φ(W) Σ_e μ(e) log(H/e)/φ(e) + o(X)
on each b. Against Λ_R(n+2), also expand over f≤R. CRT contributes X/(Wef)
exactly as a density when (f,We)=1 and contributes zero otherwise, since
2 divides W. The total rounding error is O(HR log H log R)=o(X).
Goldston-Yıldırım, Lemma 2.1 with j=0, gives
  Σ_{f≤R,(f,We)=1} μ(f)log(R/f)/f = We/φ(We)+O_A((log R)^(-A))
uniformly here. Substitution gives the identical main term. With j=1 the
e-sum tends to S₂(W)=S Π_{l|W,l>2} (l-1)/(l-2). As J S₂(W)/φ(W)=S,
each of the two correlations summed over all b equals SX+o(X).
Reference: https://arxiv.org/pdf/math/0111212, Lemma 2.1 and (2.8)-(2.9).

The comparison can also count triples and quadruples separately. Fix the
cofactor c (the product of all but the largest prime v), with (c,W)=1.
In the range v≥R, c≤R², let Y=X/c. In any subinterval I of [R,Y],
  Σ_{v∈I prime, (cv(cv-2),W)=1} Λ_H(cv-2)
    = J/φ(W) [∫_I dt/log t] Σ_{e≤H,(e,Wc)=1} μ(e)log(H/e)/φ(e)
       + O_A(Y L^(-A)).
Indeed for each e the condition e|cv-2 fixes one reduced class modulo e
if (e,Wc)=1, and e not coprime to Wc cannot occur. There are J allowed
classes for v modulo W. Siegel-Walfisz applies uniformly since We≪sqrt(L)
with fixed W and Y≥R. The sum of errors over e is absorbed by taking a
larger log saving. The e-sum is uniformly bounded for ≤3 odd prime factors
of c, using Lemma 2.1 (2.14), whose m(Wc)=Π_{l|Wc}(1+1/sqrt(l)) is bounded.
Its value times J/φ(W) tends uniformly to S if all factors of c exceed X^η,
for fixed η>0: all are then above H. The prime-class case c=1 works as well.
The formula remains valid with a cutoff weight of bounded variation after
partial summation, multiplying the error by its supremum plus its variation.

For triples and quadruples with largest prime ≥R, the weights previously
derived are independent of that prime. Summing the errors costs
O_A(X L^(1-A)(1+loglog X)^3). For primes the weight is log(m/R)_+; for
distinct semiprimes with largest prime ≥R it is -min(log R,log p).
Products with all primes ≤R are negligible for these evaluations. For the
semi/triple classes, count at most π(R)^k products (k=2,3) and multiply by
O(H L), using |Λ_H|≤Σ_{d≤H}log(H/d)≤H. For squarefree quadruples with all
primes ≤R use the previous |D_R|≤12 log(X/m). The count of m≤t with
1≤Ω(m)≤4 is O(t(1+loglog(3t))^3/log(2t)): discard m≤sqrt(t) and count
its largest prime (at least t^(1/8)) last using Chebyshev and reciprocal
prime sums. Integration against dt/t, then multiplication by H, gives o(X).
Repeated factors for Ω≤4 cost o(X) as well. For p²|m use |D_R(m)|≤8log p.
If p≤X^(1/8), the cofactor m/p² has Ω≤2 (also allow 1); apply the same
count at X/p² and sum log(p)/p². For larger p just count multiples of p².
Multiplication by H still yields o(X).

For fixed k≤4 and smallest prime p≤X^η, the signed main term from the
progression formula for k≥2 is bounded by
  O(X/L Σ_{p≤X^η} (log p)/p (1+log(L/log p))^(k-2)).
Indeed |D_R|≤2^(k-1)log p, each remaining cofactor prime is ≥p, and the
largest prime has integral at most O(X/(cL)). Mertens and partial summation
give, after division by X and taking limsup, O(η(1+|log η|)^(k-2)).
Hence one may first work away from zero logarithmic exponents.

Let x_i=log(p_i)/L in increasing order. On x_i≥η, the reciprocal prime
measures tend to dx_i/x_i by Mertens. Counting the last prime of a tuple
of cofactor c gives X/(cL x_k) to leading order, x_k=1-Σ_{i<k}x_i:
on compact subsets with x_k>max(1/3,x_{k-1}), the lower endpoint of the
interval costs a power saving. For the prime class interpret separately by
partial summation. The diagonal and cutoff boundaries have measure zero,
and the integrands are bounded on x_i≥η. Thus a discarded weight L times
a function g gives normalized limit S ∫g/(x₁…x_k) dx₁…dx_{k-1} over this
ordered region. The small-prime bound justifies letting η decrease to zero.

For the prime and semiprime terms this gives S(1-a) and
 -S∫₀^(1/2) min(t,a)/(t(1-t))dt, respectively, with a=1/3.
Their sum is about +0.03981106. For triples put t=x₁+x₂,
max(0,2t-1)≤x₁≤t/2. Where 1/3<t<2/3 the magnitude g=min(x₁,t-1/3);
else it vanishes. Integrating first over x₁ gives the negative coefficient
 -S ∫_{1/3}^{2/3} [log(3 min(t,1-t))+(1-1/(3t))log(1/(3t-1))]/(1-t) dt
 ≈ -0.34490200. Since the whole comparison tail is o(X), subtraction gives
the combined Ω≥4 coefficient +0.30509095 (rounded).

One can evaluate Ω=4 independently. Put t=x₁+x₂, z=x₃, w=1-t-z=x₄.
Integrate over 0<t<4/9, t/2<z<min((1-t)/2,2/3-t); the x₁ range is
h=max(0,t-z)<x₁<t/2. Set K(v)=max(0,min(v,t-v)) and
 J_t(h,k)=∫_h^(t/2) min(x,k)/(x(t-x)) dx.
Then the Ω=4 coefficient is
 S ∫∫ [J_t(h,K(1/3-z))-J_t(h,K(1/3))]/(z w) dz dt ≈ +0.19502.
This follows from the four-factor sign formula above. At k=0 set J=0;
for 0<k≤h it is (k/t)log((t-h)/h); for h<k≤t/2 it is
log((t-h)/(t-k))+(k/t)log((t-k)/k). Hence Ω≥5 gives about +0.11007
by subtraction. Decimal values are quadratures, not certified enclosures.

For the actual Λ(n), two_truncation_errors identifies precisely what remains:
one needs Σ D_H(n)D_R(n+2)=o(X) on the same survivors. The progression
estimate above controls the truncated part only. The fixed-pq upper sieve
does not determine the sign or the main term of this remaining correlation.

Finite verification by factoring n+2 over prime n≤N. Counts in the strict
triple window with pqr-2 prime, all inputs / gcd(pqr,210)=1:
N=10^6: 11707 / 3582; N=10^7: 96474 / 38620; N=10^8: 806225 / 375631.
The final pair was also checked by enumerating the sorted triples directly.
At 10^8 on the coprime inputs, the normalized signed terms are +0.209755
for primes and distinct semiprimes combined, -0.164169 for all squarefree
triples (-0.159942 in the strict window), +0.017745 for squarefree
quadruples, +0.003379 for squarefree products of at least five primes,
and -0.013106 for repeated factors of all ranks. Their sum is +0.0536045.
-/

/-
Localizing the actual double-tail correlation at shift two.

Put X=N+2, L=log X, R=X^(1/3), H=sqrt(L), W=210, and S=2 C₂. Write
A={2≤n≤N : gcd(n(n+2),W)=1}. For a large parameter u put z=X^(1/u)
and A_z={2≤n≤N : every prime divisor of n(n+2) exceeds z}. Write
C(B)=Σ_{n∈B} D_H(n)D_R(n+2), where D_Y=Λ-Λ_Y as above. Then, for
fixed sufficiently large u and some absolute c>0,
  limsup_{N→∞} |C(A)-C(A_z)|/X ≪ u² exp(-c u).
The proof also gives C(A)-C(A_z)=o(X) for the explicit growing choice
u=log log log X. All assertions involving this choice are asymptotic.

1. On A, expansion and the preceding comparison give
 C(A)=F(A)-S X+o(X), with F(B)=Σ_{n∈B} Λ(n)Λ(n+2).
Indeed the mixed sum with Λ(n)Λ_R(n+2) is SX+o(X) by Bombieri-Vinogradov
over moduli Wf with f≤R, (f,W)=1, for the fixed admissible residues mod W,
and Goldston-Yıldırım Lemma 2.1(j=1). The two remaining terms involving
Λ_H cancel to o(X) by the preceding section. Also F(A)-F(A_z)=o(X):
prime powers of exponent ≥2 on either side cost O(sqrt(X) L³), and the
omitted twin primes with smaller prime ≤z cost O(z L²).

2. Consider M_z=Σ_{n∈A_z} Λ(n)Λ_R(n+2). Up to a negligible error, count
prime n using weight log n, sieve n+2 at odd primes ≤z, and expand Λ_R
over squarefree divisors f≤R having no prime factor ≤z. To justify this
replacement, all prime powers of exponent ≥2 contribute O(X^(1/2+o(1)))
using |Λ_R(m)|≤τ(m)L; prime n≤z cost O(z X^o(1)). The even prime has
no effect on odd prime n. Apply the fundamental lemma to the nonnegative
sequence of primes n with f|n+2 separately for each such f. For squarefree
e supported on the odd primes ≤z, f and e are coprime, so the density is
1/(φ(e)φ(f)), by the reduced residue class -2 modulo ef. Use level
D=X^(1/12) and s=log D/log z=u/12; integer rounding is harmless. Put
V(z)=Π_{3≤p≤z}(1-1/(p-1)), products indexed by primes. The sieve density
g(p)=1/(p-1) has dimension one by Mertens. The main term for each f is
(X/φ(f)) V(z)(1+O(exp(-c u))). Both upper and lower bounds are required
because μ(f) changes sign.

The total progression error after summing over f is bounded by
 L Σ_{q≤RD} τ(q)|θ(N;q,-2)-N/φ(q)| over odd q.
The sieve coefficients have absolute value ≤1. Bombieri-Vinogradov gives
any required power of log saving here since RD=X^(5/12). More explicitly,
apply Cauchy-Schwarz to split off the unweighted sum of progression errors;
the τ(q)²-weighted sum of absolute errors is O(X L^C) for an absolute C,
by the trivial progression bound and Σ_{q≤X} τ(q)^j/q ≪_j L^(2^j) for
fixed j. Replacing N by X in main terms costs at most a polylogarithm.
The absolute main-term loss from the relative sieve error is
 O(X e^(-c u) V(z) L Π_{z<p≤R}(1+1/(p-1))) ≪ X u² e^(-c u),
since V(z)≪1/log z and the second product is O(log R/log z).

3. Let F_z(T)=Σ_{f≤T, all prime factors of f>z} μ(f)log(T/f)/φ(f);
define it as zero for T<1. The preceding main term is X V(z) F_z(R).
The function F_2(T) is bounded and tends to S as T→∞ by Lemma 2.1(j=1,
k=2) of Goldston-Yıldırım. Inverting the omitted finite Euler factors gives
  V(z) F_z(R) = E[F_2(R/J)].
Here J=Π_{3≤p≤z} p^G_p, and the G_p are independent geometric variables
with P(G_p=j)=(1-a_p)a_p^j, a_p=1/(p-1), j≥0. This identity follows by
convolution of the coefficients before summation with log(R/f); the inverse
of 1-a_p p^(-s) has coefficients a_p^j at powers p^j. Let b=1/log z.
For all large z, a_p p^b stays uniformly below one (handle p=3 separately).
Thus
 log E[J^b] ≪ Σ_{3≤p≤z} (p^b-1)/(p-1)
            ≪ b Σ_{p≤z} log(p)/p ≪ 1.
Markov gives P(J>sqrt(R))≪exp(-u/6). On J≤sqrt(R), R/J≥sqrt(R) tends to
infinity. Consequently V(z) F_z(R)=S+O(exp(-u/6))+o(1), uniformly as
z→∞. This evaluates the signed rough-divisor main term without treating
the primorial of all primes ≤z as a small modulus.

4. On A_z we have Λ_H(n)=log H once H<z. The number of such n is
O(X/(log z)²) by the dimension-two upper sieve on n(n+2), with level
X^(1/4) and local root counts 1 at 2, 2 at odd primes. Its total
remainder is O(X^(1/4) L) by CRT. Also Σ_{m≤X}|D_R(m)|²≪X L by the
prime number theorem and Goldston-Yıldırım's second moment for Λ_R
(Thm 1.1 with k=2 and one shift). Cauchy-Schwarz, whose finite form
rough_outer_energy is Lean-checked above, gives the absolute estimate
 Σ_{n∈A_z}|(D_H(n)-Λ(n))D_R(n+2)| ≪ X u log(H)/sqrt(L).
Thus C(A_z)=F(A_z)-M_z+O(X u log(H)/sqrt(L)). Combining 1–4 proves
the asserted bound. The constants in the fundamental lemma, the weighted
Bombieri-Vinogradov bound, and the geometric moment bound are uniform
for u=log log log X with N sufficiently large. This choice makes all
three errors u² exp(-c u), u log(H)/sqrt(L), and the o(1) tend to zero.

On A_z both integers have at most floor(u) prime factors counted with
multiplicity. The remaining outside sum can be taken over primes n: proper
prime powers cost O(X^(1/2+o(1))) again. Shifted numbers m=n+2 containing
a square p², p>z, cost o(X) for fixed u and for u=log log log X: there
are O(X/z) such m, and on this set |D_R(m)|≤(1+2^floor(u))L.

The surviving absolute mass is still ≫X. Green-Tao Thm 6.1 supplies
≫X/L² primes n∈(N/2,N] with n+2 prime or a product of two primes each
above n^(3/11). Discard O(sqrt(X)) squares. All these pairs lie in A_z.
Here D_H(n)=log(n/H)≫L, and |D_R(n+2)|≫L by prime_response and
semiprime_response. This shows why a signed estimate on the remaining
prime inputs is essential. The localization has not estimated that sum.

There is a counting interpretation for the explicit growing u. Taking f=1
in step 2 gives Σ log p ∼ X V(z) over the candidate primes p>z for which
p+2 has no prime factor ≤z. Here Mertens gives
 V(z) ∼ S exp(-γ)/log z,
since (1-1/(l-1))/(1-1/l)=1-1/(l-1)^2 for odd primes l. To pass from
logarithmic weights to counts, p≤X/L⁴ costs O(X/L⁴) in count, while
log p=L+O(log L) on the rest. Thus the candidate count is asymptotic
to S exp(-γ) u X/L². The twin-prime asymptotic is equivalent to the
fraction of those candidates with p+2 prime being (exp(γ)+o(1))/u.
For this growing u the candidate denominator tends to its stated main
term unconditionally. The relative precision of the prime fraction is
the unresolved part.

Analytic sources: Ford, Sieve Methods, Theorem 3.6
(https://ford126.web.illinois.edu/sieve2023.pdf); Goldston-Yıldırım,
Theorem 1.1, Lemma 2.1 and the Bombieri-Vinogradov estimate (1.30)
(https://arxiv.org/pdf/math/0111212); Green-Tao, Theorem 6.1
(https://arxiv.org/pdf/math/0405581).
-/

/-
Sieving the candidate fraction a second time, at the fixed shift 2.

Let X=N+2, L=log X, S=2C₂, u=log log log X, and z=X^(1/u). Retain the
same lower bound p>z on the outside prime at every stage. Write C(t) for
the number of such primes p≤N with least prime factor of p+2 greater than
t, and T for the number of them with p+2 prime. The initial count is
C(z)~S exp(-γ)uX/L². The desired assertion is T/C(z)=(exp(γ)+o(1))/u.

Initial range. Set v=sqrt(u) and Y₀=X^(1/v). The fraction surviving as far
as Y₀ is (v+o(1))/u, with an additive o(1/u) error despite v tending to
infinity. For t=X^(1/w), w=u or v, apply the fundamental lemma of the
sieve to prime p in the single residue -2 mod d, at level D=X^(1/3).
Bombieri-Vinogradov for π controls the total progression error by O_A(X/L^A).
The prime 2 and p≤z cost O(z+1). Thus C(t)=Li(X)V(t)(1+O(exp(-c w)))
+O_A(X/L^A+z), where V(t)=Π_{2<l≤t}(1-1/(l-1)). Mertens with the PNT
remainder gives V(t)=S exp(-γ)/log(t) times (1+O(1/log t)). Consequently
 C(X^(1/w)) = S exp(-γ) Li(X)/L · (w+o(1))
for both w. The ratio has the stated precision. In particular the least-factor
band (z,Y₀] already has a count determined to o(X/L²).

Final range. Take Y₁=sqrt(X)/2. A composite m=p+2 surviving at Y₁ has
the form qr with primes Y₁<q≤sqrt(X), q≤r≤X/q. Three factors above Y₁
would exceed X for X>64. The finite statement late_sieve_composite gives
the factorization and allows q=r. For each q, Ford's two-form upper sieve
(Theorem 2.5) on r and qr-2 gives O((X/q)/log²(X/q)) possibilities,
uniformly: q is odd for large X, and the only exceptional primes for
the local factors are 2,q. Chebyshev gives Σ_{Y₁<q≤sqrt(X)}1/q≪1/L,
as the interval is within a factor of two of its upper endpoint. Hence
the composite count is O(X/L³). Genuine twins excluded because p+2≤Y₁
cost O(sqrt(X)). This proves |C(Y₁)-T|≪X/L³, or O(1/(uL)) as a fraction
of the original candidates. It gives no lower bound for T.

It now suffices, and is necessary, to show
 (C(Y₀)-C(Y₁))/C(z) = (v-exp(γ)+o(1))/u.
This is a count of first prime factors in (Y₀,Y₁]. The order-v term alone
does not determine its constant correction. Lichtman's published upper
bound gives T/C(z)≤(3.29956 exp(γ)+o(1))/u. In particular the middle loss
is (v+O(1))/u, while the value of its bounded correction remains open.
Sources: https://ford126.web.illinois.edu/sieve2023.pdf, Thms 2.5, 3.6;
https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf, Thm 1.2.
Finite check at N=10^8, omitting the outside lower cutoff in this check:
468583 primes survive Y₁, including 28397 with composite p+2. Direct
enumeration of the pairs q,r also gave 28397.

Parity test calibrated to the shifted-prime divisibility densities.
For odd m let h(m)=Π_{l|m}(l-1)/(l-2) over prime l, and put h(1)=1.
Write λ(m)=(-1)^Ω(m). For -1≤a≤1 place weight
 W_a(m)=S h(m)(1+a λ(m)) on odd m and zero on even m.
These are comparison sequences on integers, with no condition on m-2.
For every fixed 0<δ<1, A>0 and odd squarefree d, their aggregate errors satisfy
 Σ_{d≤X^(1-δ), d odd squarefree}
   |Σ_{m≤X,d|m} W_a(m)-X/φ(d)| ≪_{δ,A} X/L^A.
Even moduli have zero mass. Nevertheless, for m>z+2 with all prime factors
above z, their weighted fraction on primes is
 ((1-a)exp(γ)+o(1))/u. In particular the two extremes have the same local
densities and asymptotic candidate total, but numerators zero and twice
the predicted main term. This is a specialization of Selberg's parity
construction; a proof of the particular densities and uniformity follows.

Let b(k)=Π_{l|k}1/(l-2) on odd squarefree k and zero otherwise, with b(1)=1.
The Euler product gives Σ b(k)/sqrt(k)<∞. For odd d, m=dj with j odd,
 h(dj)=h(d) Σ_{k|j,(k,d)=1} b(k).
At Y=X/d, counting odd multiples of k yields the unperturbed sum
 S h(d) Y/2 · Π_{l∤2d}(1+1/(l(l-2))) + O(h(d)sqrt(Y)).
The error follows from Σ_{k≤Y} b(k)≪sqrt(Y) and
Σ_{k>Y} b(k)/k≪1/sqrt(Y). By the Euler product for C₂ the main term
at d=1 is X, and each prime factor l of squarefree d supplies the
additional ratio ((l-1)/(l-2))/(1+1/(l(l-2)))=l/(l-1). Hence for such
d the main term is X/φ(d).

For the λ-perturbation, complete multiplicativity reduces the inner
sum to Σ_{k≤Y,(k,d)=1} b(k)λ(k) Σ_{j≤Y/k, j odd} λ(j), up to the factor
S h(d)λ(d). The classical quantitative PNT gives
Σ_{j≤t,j odd}λ(j)≪_B t/log^B(2t) for every fixed B: use
λ(n)=Σ_{r²|n} μ(n/r²), the PNT bound for the summatory Möbius function,
and subtract the even part using λ(2)=-1. Splitting at k=sqrt(Y), the
error is O_B(h(d)(Y/log^B(2Y)+Y^(3/4))). This is uniform in d.
Since Y≥X^δ and Σ_{odd d≤X} h(d)/d≪log X (expand h by b), summing
the errors with B>A+2 proves the stated level estimate.

Apply the fundamental lemma at level X^(1/3) to these nonnegative
sequences with g(l)=1/(l-1) for odd l and g(2)=0. Their masses on the
rough candidates are all (1+o(1)) X V(z); omitting m≤z+2 is negligible,
for example by the unperturbed summatory estimate there. At a prime
m>z+2 the weight is S(1-a)(1+O(1/z)), so the numerator is
S(1-a)(1+o(1)) X/L for a<1 and exactly zero for a=1. This proves the
claimed fractions. Matching these local divisibility statistics, even
up to every fixed level below one, is insufficient to select a=0.
The models leave open what additional property of the genuine primes
p=m-2 fixes the correction in the middle band. For the original parity
example see https://www.ford126.web.illinois.edu/wwwpapers/asymsieve.pdf .

A positive check using actual primes with a varying shift. For all but
O_A(H/log^A X) even h in [2,H], H=floor(X^(1/3)), the fraction of primes
z<p≤N with P^-(p+h)>z for which p+h is prime is (exp(γ)+o(1))/u.
Here the error in the fraction is uniform outside the exceptional set.
For the denominator, omit primes dividing h from the sieve on p+h (as
p>z, they cannot obstruct the conditions at primes ≤z dividing h).
Apply the fundamental lemma and Bombieri-Vinogradov as above with local
density 1/(l-1) at odd l not dividing h and zero otherwise. One can sieve
over all p first with just those primes, then discard O(z) small p. The
dimension-one upper product condition holds uniformly by comparison with
h=2, and Bombieri-Vinogradov bounds the maximum over reduced residue classes.
The new product is V(z) times Π_{2<l≤z,l|h}(l-1)/(l-2). Extending the
last product to l>z changes it by a relative O(L/z). The denominator is
therefore (1+o(1)) S(h) exp(-γ) u X/L² uniformly, where
 S(h)=S Π_{l>2,l|h}(l-1)/(l-2).

For the numerator, apply Matomäki-Radziwiłł-Tao Thm 1.3(i) on dyadic
intervals (Y,2Y] from N down to X/L⁶. The same H is between Y^(8/33+ε)
and Y^(1-ε) throughout for a fixed small ε>0. Use an extra logarithmic
saving in the theorem to take the union of O(log log X) exceptional sets.
Below X/L⁶ the trivial correlation bound is O(X/L⁴); the omitted main term
is negligible relative to S(h)X. Proper prime powers on either side cost
O(sqrt(X)L³), and on the retained intervals both logarithmic weights equal
L+O(log L). This gives (1+o(1)) S(h) X/L² prime pairs outside the stated
exceptional set. As S(h)≥S>0, division proves the fraction formula there.
In particular it holds for almost all shifts in h≡2 mod Q for any even
Q≤L^B with fixed B (take A>B+1). The exceptional-set bound still permits
h=2 itself to be exceptional for every X. Source:
https://arxiv.org/pdf/1707.01315 , Theorem 1.3(i).
-/

/-
Fixed shift 2: a signed sum over composite shifts using actual primes.
This analytic argument uses classical sieve estimates. The two Vaughan
identities above are the portion checked by Lean.

Use X,L,u,v,z,C,T,S as in the preceding sections. Put y=X^(1/v),
δ=1/sqrt(v), U=D=X^δ and V=X^(1/2-3δ), for sufficiently large X.
Write t(m)=log(m-2) if m-2 is prime and zero otherwise. Write w=W₀
for the unperturbed comparison weight above. Call n rough if P⁻(n)>y,
including n=1. Put K(d)=Σ_{a|d,a≤U} μ(a) and define for primes r>y

 F(r)=Σ_{U<d≤X/r, d rough} K(d) (t(dr)-S).

The lower range satisfies Σ_{y<r≤V, r prime} log(r)|F(r)|=o(X).
Put Bhi=Σ_{V<r≤X/U, r prime} log(r)F(r). Then

  u (C(y)-C(sqrt(X)/2))/C(z) = v-exp(γ)+exp(γ) Bhi/(S X)+o(1).

Thus the missing constant requires a signed estimate on products dr with
d>U and r>V. No primality independence assumption enters this reduction.

1. Divisibility comparison. For rough k≤UV let E(k) be the supremum over
H≤X of |Σ_{m≤H, k|m, m rough} (t(m)-w(m))|. On odd moduli q the
unsieved t-progression corresponds to primes in the residue -2 mod q.
We may omit p=2 throughout. The calculation of w above gives unsieved
main term H/φ(q) even for nonsquarefree odd q: the product adjustment
depends on rad(q), and the prefactor is H/q. Its maximal error is
O(h(q)(1+sqrt(X/q))). Write Δ(q) for the sum of the two maximal
unsieved errors. Sieve the two nonnegative sequences supported on k|m
separately at the odd primes ≤y. These primes are coprime to k, so both
sequences have the same dimension-one local densities 1/(l-1). Write
P=Π_{2<l≤y}(1-1/(l-1)), of order v/L. The fundamental lemma gives

 E(k) ≪ X P exp(-c sqrt(v))/φ(k) + Σ_e Δ(ke),

where e runs over odd squarefree y-smooth integers ≤D. Here log D/log y
=sqrt(v). The dimension-one product bound is uniform. The combined
moduli satisfy ke≤UVD=X^(1/2-δ), below sqrt(X)/L^B for any fixed B.
For any fixed j,A the sum of the additive errors over k≤UV with weight
τ(k)^j is O_A,j(X/L^A). Indeed the multiplicities are divisor-bounded.
For the prime errors use maximal Bombieri–Vinogradov and Cauchy–Schwarz:
the trivial progression bound Δ_prime(q) ≪ (X/q+1)L+X/φ(q) supplies
Σ_{q≤UVD} τ(q)^(2j+2) Δ_prime(q) ≪ X L^O_j(1). For the model use its
pointwise error and h(q)≤τ(q), giving X^(3/4+o(1)) in total.

2. Vaughan's identity. With convolution *, M(a)=μ(a)1_{a≤U},
B(b)=Λ(b)1_{b≤V}, K=M*ζ and ε the unit, write
 Λ = B + M*log - K*B + (ε-K)*(Λ-B).
Sum on rough m≤X against t-w. The B term costs O(V L²). By partial
summation the M*log term costs O(L Σ_{a≤U, rough} |μ(a)| E(a)).
The K*B term costs at most Σ_{a≤U,b≤V, both rough}|μ(a)|Λ(b) E(ab).
For the leading error use φ(ab)≥φ(a)φ(b),
Σ_{a≤U, rough}|μ(a)|/φ(a) ≤ Π_{y<l≤U}(1+1/(l-1)) ≪ v, and
Σ_{b≤V}Λ(b)/φ(b) ≪ L. Thus both errors are
O(X v² exp(-c sqrt(v)))+O_A(X/L^A)=o(X); a fixed power of τ bounds
the multiplicities in the additive errors, and extra log factors are
absorbed by increasing A.

On rough m, Ω(m)≤v and w(m)=S(1+O(v/y)). The prime number theorem
therefore gives Σ_{m≤X, rough} Λ(m)w(m)=SX+o(X) (prime powers of
exponent ≥2 and primes ≤y contribute o(X) to the unweighted Λ mass).
In the last convolution we may discard terms with a proper prime power
from Λ-B: such rough m are divisible by l² for some l>y and number
O(X/y). The absolute convolution per m is at most (1+2^v)L since
Σ_{b|m} Λ(b)=log m. Multiplying by t-w costs O(L), still o(X) in total.
Now (ε-K)(d)=0 for d≤U and equals -K(d) thereafter. Replacing w(dr)
by S costs O(X 2^v L v/y)=o(X). This proves
 Σ_{m≤X, rough} Λ(m)t(m)=SX-Bhi+o(X).

For the claimed lower-range comparison first keep w in F and include
d=1. Expand K under each absolute value and use the triangle inequality.
Multiples dr with a|d are exactly multiples of ar, even if r|a.
The result costs at most Σ_{y<r≤V} log(r) Σ_{a≤U,rough} |μ(a)| E(ar)
over prime r, covered by the bounds for K*B. Removing d=1 costs
O(V L²), all 1<d≤U have K(d)=0, and replacing w by S costs o(X) as above.

3. Counts. On the left of the weighted identity, proper prime powers m
cost O(sqrt(X)L³). Excluding p≤z or m≤y costs O((y+z)L²). Restrict
to p>X/L⁴ at o(X) cost, where the two logarithms are L+O(log L).
The two-form upper sieve gives T≪X/L², so the weighted side is
L²T+o(X). The earlier estimates C(sqrt(X)/2)=T+O(X/L³),
u C(y)/C(z)=v+o(1), and C(z)~S exp(-γ)uX/L² now give the formula.
In particular Bhi=O(X); the improvement to o(X) remains open here.
For r>V the progression comparison would require moduli a·r·e beyond
its proven level for part of the sum (a≤U and e≤D are sieve divisors).
Fixing d instead asks about simultaneous primality of r and dr-2,
averaged with the signed K(d). No bound above evaluates that average.

Sources: Kevin Ford, Sieve Methods, Theorems 2.5 and 3.6,
https://ford126.web.illinois.edu/sieve2023.pdf ;
R. C. Vaughan, The Bombieri–Vinogradov Theorem,
https://personal.science.psu.edu/rcv4/Bombieri.pdf .
-/

/-
Averaging over the cofactor in the entire large-r range

Keep the parameters of the preceding section and set Y=U^(1/(log v)^2).
Eventually y<Y<V. For a function f of the shifted value put
 A_r(f)=Σ_{U<d≤X/r, P⁻(d)>y} K(d) f(dr-2).
All r sums below are over primes V<r≤X/U. Both of the following hold:

 Σ_r log(r)|A_r(1)| = o(X),
 Σ_r log(r)|A_r(log(n) 1_{P⁻(n)>Y})| = o(X).

Here the logarithm is the actual logarithm of n. In particular, writing
G(n)=log(n) 1_{n composite, P⁻(n)>Y}, the previous remainder satisfies

 Bhi = -Σ_r log(r) A_r(G) + o(X).

It also equals the signed sum restricted to actual prime pairs, with
the constant comparison term absorbed into o(X). These estimates retain
the primality of r. The comparison of the prime and composite portions
of the second sum does not evaluate either portion separately.

Proof. For d>U, the full divisor sum of μ is zero, hence
 K(d)=-Σ_{a|d,a>U} μ(a).
Write d=ab. For each r and rough b≤X/(rU), put s=rb, H=X/s≥U.
The inner sum is now over U<a≤H, P⁻(a)>y with signed weight -μ(a).
The factor b and the prime r can be held fixed throughout the sieve.

For U≤T≤H and odd y-rough s≤X, consider a≤T with P⁻(a)>y and
P⁻(sa-2)>Y. Here s≥V, as in the application. Let λ(n)=(-1)^Ω(n).
Apply the fundamental lemma to the two nonnegative weights 1+λ(a)
and 1-λ(a), with level T^(1/3). For each prime l≤y, exclude a=0
and sa=2 modulo l. There is one excluded class at 2 and two at odd l.
For y<l≤Y exclude only sa=2, one class unless l|s, when it is empty.
The two weights have the same sieve main term. The product of the local
survival probabilities is ≪1/(log y log Y). Indeed the small odd primes
contribute factors 1-2/l; for the larger primes dividing s the product
adjustment is exp(O(v/y)), since Ω(s)≤v. These local densities satisfy
the dimension-two upper product condition uniformly in s. Thus subtraction
bounds the signed λ sum, and replacing λ by μ loses O(T/y) since the two
agree on squarefree inputs. For any fixed A the resulting bound is

 ≪ T [ exp(-c (log v)^2)/(log y log Y) + (log T)^(-A) + 1/y ].

The same proof omitting the sa-2 condition gives denominator log y in
the first error instead, with at least as much exponential saving.
The exponential follows from log(T^(1/3))/log Y ≥ (log v)^2/3.

Progression errors in this application. For reduced classes the
Bombieri–Vinogradov discrepancy bound for λ to level t^(1/3) follows
from Granville–Shao, Theorem 1.1(b). On primes λ is -1, and its
Siegel–Walfisz bound follows from the one for μ using
λ(n)=Σ_{k²|n} μ(n/k²) (split k at a large power of log t).
Its convolution inverse is μ²; both functions are in the class C
of that theorem, as seen from their Euler products. The principal mean
can also be discarded with arbitrary logarithmic saving in total:
expand 1_{(n,q)=1} over f|q and use complete multiplicativity and the
quantitative PNT bound for Σ_{m≤t/f}λ(m). Here f≤q≤t^(1/3), and
Σ_{q≤t}τ(q)^j/φ(q) is logarithmically bounded for each fixed j,
meaning bounded by a fixed power of log(2t). The discrepancy bounds
admit a fixed divisor-power weight by Cauchy–Schwarz and the trivial
bound O(t/q+1) for each raw progression sum.

For a possibly nonreduced class c mod squarefree q≤T^(1/3), take
g=(c,q), q'=q/g, and a=gm. The new class c/g mod q' is reduced,
λ(a)=λ(g)λ(m), and q'≤(T/g)^(1/3). Sum the reduced-class bound at
T/g over g, absorbing any fixed divisor weights with the harmonic sum
Σ_{g≤T^(1/3)}τ(g)^j/g. This costs only log powers. There are at most
2^ω(q) excluded-root combinations by CRT, absorbed in these bounds.
The constant sequence has counting error O(2^ω(q)) per modulus.
This proves the O_A(T/log^A T) aggregate sieve remainder uniformly in s.

Finally subtract the prefix at U. Partial summation costs O(log X) for
the weight log(sa-2), uniformly for U<a≤H. Write L=log X. We have
Σ_{r≤X} log(r)/r ≪ L over primes and
Σ_{b≤X, rough} 1/b ≤ Π_{y<l≤X}(1-1/l)^(-1) ≪ v.
Summing the displayed bound at cost H=X/(rb) proves the second estimate:
its leading term divided by X is
 O(v L² exp(-c(log v)^2)/(log y log Y))
 = O(v^(5/2) (log v)^2 exp(-c(log v)^2)) = o(1).
The remaining terms cost O(v L² ((log U)^(-A)+1/y))=o(1) with A=5.
For A_r(1), omit one factor of L and the denominator log Y. In fact,
before summing over r, these estimates give o(X/(r L)) uniformly for
each of the two cofactor sums, since the bound for Σ_b 1/b is uniform.
As dr-2>Y, every prime dr-2 contributes to the sifted sum. Splitting
that sum into primes and composites yields the asserted identity for Bhi.

Where the prime test fails. If Y were raised to sqrt(X), then the
condition on dr-2 would select primes up to endpoint conventions. But
for T near U the ratio log(T^(1/3))/log Y would tend to zero, so the
fundamental lemma would give no asymptotic at the required precision.
One additional range of factors can be removed. Set Z=U^(1/4) and
J_Z(n)=Σ_{l>Z prime, j≥1, l^j|n} log l. Then

 Bhi = -Σ_r log(r) A_r(1_{n composite, P⁻(n)>Y} J_Z(n)) + o(X).

To see this, first weight the sifted sum by
Σ_{Y<l≤Z prime, l|sa-2} log l. For each such l with l not dividing s,
restrict a to the unique class 2/s mod l. Sieve the two positive weights
in this class, now at level T^(1/12); its moduli are e composed of
primes ≤Y. The prime l is coprime to e and the sieve main term in the
class is T/l times the same local product as before. The moduli le are
at most T^(1/3) since l≤U^(1/4) and T≥U. If l|s the class is empty.
Subtract, multiply by log l and sum over l. The fundamental-lemma error
is ≪ T L exp(-c'(log v)^2)/(log y log Y), since Σ_{l≤Z} log(l)/l ≪ L.
In the progression errors le has at most τ(le) representations, and
the weight log l costs at most L. The divisor-weighted λ estimate above
therefore still applies. The change from λ to μ costs O(T L/y), since
Σ_{l|sa-2} log l ≤ log(sa-2) ≤ L on this range. Subtract the prefix
at U and sum over r and b exactly as before. This proves an o(X) bound
even after taking an absolute value for each prime r.

Restoring the higher powers of these l costs o(X): any affected n≤X
is divisible by l² for some l>Y, giving O(X/Y) such n. For each n,
Σ_{r|n+2} log(r) |K((n+2)/r)| ≪ 2^v L on the rough inputs, and the
sum of the additional logarithms is at most L. Subtracting the resulting
estimate from the sifted log estimate leaves J_Z, by prime factorization.
Every prime n in the sum exceeds Z and has J_Z(n)=log n. This proves the
new identity. More generally Z=U^η works for any fixed 0<η<1/2:
choose η<θ<1/2, use sieve level T^(θ-η) and apply the same discrepancy
bound up to T^θ throughout. Only composites with P⁻(n)>Y and a prime
factor above Z can contribute. An o(X) bound for their signed sum remains
open here. Taking absolute values term by term in the original sum would
already lose order X on prime cofactors. Indeed, let d run over primes
in (X^(1/4),X^(1/3)] and r over primes in (X/(2d),X/d]. Here K(d)=1
and |t(dr)-S|≥S once X is large, for prime and composite dr-2 alike.
The prime number theorem uniformly in X/d and Mertens' theorem give a
lower bound (S log(4/3)/2+o(1))X for this subsum of absolute values.
The finite Möbius identity cofactor_moebius_tail is the Lean-checked
part of this argument.

Sources: A. Granville and X. Shao, Theorem 1.1(b),
https://arxiv.org/pdf/1706.05710 ;
K. Ford, Sieve Methods, Theorem 3.6,
https://ford126.web.illinois.edu/sieve2023.pdf .
-/

/-
Grouping the surviving composite shifts by a large prime factor

Use the previous X,L,v,y,U,V,Y,Z,K. In particular δ=1/sqrt(v),
U=X^δ, V=X^(1/2-3δ), y=X^(1/v), Y=U^(1/(log v)^2), Z=U^(1/4).
Let n=dr-2, P⁻(d)>y, U<d≤X/r, and r>V prime. Mark a prime factor q
of n when q>Q(r)=sqrt(r)/U², counting its multiplicity. Write J(n,r)
for the sum of log q over these marks. The contribution to the previous
composite remainder from Z<q≤Q(r) is o(X). Furthermore the absolute
contribution from n with four marks is o(X), and five marks are impossible
for sufficiently large X. Consequently

 Bhi = -Σ_{r,d} log(r) K(d) J(n,r)
             1_{n composite, P⁻(n)>Y, 1≤number of marks≤3} + o(X).

1. Average over the prime r with d fixed. Divide r>V into intervals
(R,2R], R=2^j V. Fix d≤X/R. If Z<q≤sqrt(2R)/U² and (q,d)=1,
then q|dr-2 requires one reduced class for r modulo q. Intersect
(R,2R] with r≥q²U⁴ and r≤X/d. The inclusive boundary is handled by
the left limit of the progression counting function. Sieve
dr-2 at the odd primes ≤Y at level U. Primes dividing d impose no
restriction. The density product and the conditional main term are

 P_d=Π_{2<l≤Y, l∤d}(1-1/(l-1)),    length · P_d/(q-1).

Indeed, each auxiliary modulus e supported by this sieve is coprime
to qd, and r lies in the reduced class 2/d mod qe. Maximal
Bombieri–Vinogradov applies at scale 2R: qe≤sqrt(2R)/U, with
R≥V=X^(1/2-o(1)). Multiplicities and log q are absorbed by divisor
powers and arbitrary log savings as above. Applied to each interval,
then summed with weight log q, the fundamental lemma and this theorem
give error O(R P_d L exp(-c(log v)^2))+O_A(R/L^A), uniformly in d.
When q|d there are no terms. The factor 2 causes no sieve condition
because both r and d are odd.

The harmonic sum of |K(d)| over rough d≤X is O(v^(3/2)): expand K in
absolute value, then bound the reciprocal sums of rough a≤U and rough
b≤X by O(sqrt(v)) and O(v) via Mertens' product. Summing R for fixed
d costs O(X/d), hence the stated errors total o(X). Write P=P_1.
We can replace P_d by P at relative cost O(v/y), and restore excluded
q|d in the main term at cost O(L/(Z-1)) in its prime harmonic sum.
Both replacements cost o(X) in total by the same reciprocal bound.
Interchanging the remaining sums yields the main term

 P ∫_{V}^{X/U} (Σ_{Z<q≤sqrt(t)/U²} log(q)/(q-1))
                  (Σ_{U<d≤X/t, d rough} K(d)) dt.

The inner cofactor sum is O_A(X/(t L v^A)) for every fixed A. The
preceding section proves this for every real t in this interval: its
A_r(1) proof uses only H=X/(tb), and exp(-c(log v)^2) beats any
power of v. The prime harmonic sum is O(L) and P≪1/log Y. Integration
therefore costs o(X). Prime powers q^j, j≥2, cost O(X 2^v L²/Y)
as above. In this removed range q≤sqrt(r)<dr-2, so every marked
divisor really does belong to a composite n.

2. Bound the four-mark case in absolute value. Every mark exceeds
X^(1/4-7δ/2). Five such factors exceed X eventually. With four marks
we may write n=m q1 q2 q3 q4, where each qi is prime in
I=[X^(1/4-4δ),X^(1/4+12δ)], m≤X^(16δ), and P⁻(m)>Y. Counting all
such representations overcounts harmlessly, including repeated factors.
The two logarithmic weights together cost at most L² per n, after a
common upper bound for |K(d)| is taken: Σ_{r|n+2}log r≤L and J≤L.

The cofactor weight needs a sharper bound here than the direct divisor
sum. Take W=y^(v^(1/6)). If d has a prime divisor y<p≤W, pair each
squarefree divisor a coprime to p with pa. Both divide d, even if p²|d.
Opposite Möbius signs cancel unless U/p<a≤U. Hence |K(d)| is bounded
by the count of such a with ap|n+2, P⁻(a)>y and (a,p)=1, summed over
y<p≤W. We also have P⁻(n+2)>y. In the other case P⁻(n+2)>W since
r>V>W. Use |K(d)|≤Σ_{a≤U, a|n+2, P⁻(a)>W}1. Adding these two
positive bounds gives a majorant depending only on n, valid for each
eligible r. The Lean lemma cofactor_prime_window checks the divisor
pairing for d=pm, (p,m)=1.

Fix m,q1,q2,q3, put M=m q1 q2 q3, H=X/M. For a nonempty interval
of q4 we have H≥X^(1/4-4δ). The modulus t is ap in the first case and
a in the second, with t≤UW and (M,t)=1 necessary (t is odd).
Let w=y or W, respectively; t has no prime factor ≤w. The count of
q4∈I up to H with q4 prime, t|M q4+2 and P⁻(M q4+2)>w is

 ≪ H/(t L log w).

Indeed q4 lies in one class mod t; parametrize by q4=c+tj. Sieve this
form at primes up to X^(1/100) and Mq4+2 up to w. The interval for j
has length at most H/t+1 with H/t≥X^(1/4-o(1)). At odd primes up to
w the two excluded roots are distinct unless the prime divides M or t.
The local product differs from the generic one by a bounded factor,
since M is Y-rough and t is w-rough. In particular missing roots at
primes dividing M or t cost at most exp(O(v/y)). The prime 2 costs a
constant. An upper sieve at level X^(1/10) gives the displayed bound;
its divisor-counting remainder is O(X^(1/10) L^O(1)), absorbed
uniformly. Every q4 in I exceeds the prime sieve cutoff.

The three sums of 1/qi over I cost O(δ³) by Mertens with the PNT
remainder. The reciprocal sum over m costs O((log v)^2) by the rough
Euler product up to X^(16δ). For the small-p case, the rough harmonic
sum over U/p<a≤U is O((1+log p)/log y), uniformly since U/W≫y²:
use the one-dimensional upper sieve on dyadic intervals. Also
Σ_{y<p≤W}1/p≪1+log v. Thus the contribution, divided by X, is

 ≪ δ³ (log v)^2 · (L/log y) · v^(1/6)(1+log v).

For the other case the a-sum costs O(log U/log W)=O(v^(1/3)), giving
 ≪ δ³ (log v)^2 · (L/log W) · v^(1/3).
Here L/log y=v, L/log W=v^(5/6), and δ=v^(-1/2), so both bounds are
O(v^(-1/3)(1+log v)^3)=o(1). This proves the four-mark assertion.

For one to three marks the exact grouped equation is dr-qk=2 with
k=n/q>1 and P⁻(k)>Y. Distinct q are marked separately. The four-mark
argument used three short reciprocal prime sums, which these cases
need not supply. For instance the size ranges r,q of order X^(3/5)
and d,k of order X^(2/5) fit the product constraints. In this range
both q and its complement k exceed the square-root distribution level
for r. If d,k are fixed and a solution exists, they are odd and
coprime since (d,k)|2. The two prime variables then run in the forms
r=r₀+kt and q=q₀+dt, over an interval of length O(X^(1/5)). An
upper sieve on these forms supplies no signed asymptotic. This example
describes a size regime, without assuming a supply of prime solutions
in it. The signed sum on the one-to-three-mark cases remains unevaluated.

Analytic inputs: R. C. Vaughan, The Bombieri–Vinogradov Theorem,
https://personal.science.psu.edu/rcv4/Bombieri.pdf ;
K. Ford, Sieve Methods, Theorem 3.6,
https://ford126.web.illinois.edu/sieve2023.pdf .
-/

/-
Two cofactor averages for dr-qk=2

Use X,L,v,y,U,V,Y,Q(r),K(d) as above. A marked prime q>Q(r)
contributes log(r) log(q) K(d), with r>V prime, d>U y-rough, k>1
Y-rough and dr=qk+2≤X. Rough means having no prime divisor up to the
specified cutoff. Repeated factors q²|dr-2 cost o(X) absolutely as above.

1. The central box. Put h=v^(-9/10). For both prime variables in
[X^(3/5-h),X^(3/5+h)] the sum of the ABSOLUTE weights is o(X). This
also applies to each mark-count stratum separately. Here even the
presence of a third mark is impossible eventually: q Q(r)^2>X.

To see the uniformity, take r∈(R,2R], q∈(P,2P] within a fixed
exponent neighborhood [0.59,0.61] (constant endpoint factors harmless).
Set D=X/R. Fixing odd d,k requires (d,k)=1 since (d,k)|2.
The prime variables vary as r=r₀+kt, q=q₀+dt, in an interval of
length at most R/k. Whenever feasible, k≤X/P and R/k≥RP/X≫X^0.17.
An upper sieve gives O(R/(k L²)) simultaneous primes uniformly.
Indeed sieve the two forms at primes up to X^0.01, level X^0.1.
At odd primes outside dk the two forbidden roots are distinct since
the determinant is 2; primes dividing dk cost exp(O(v/y)) since
both cofactors are y-rough. The elementary CRT error at this level
is O(X^0.1 L^O(1)), absorbed in the bound. Both primes exceed the
sieve cutoff. For each d, k lies between (dR-2)/(2P) and 2dR/P,
a bounded-ratio interval. Its Y-rough k>1 have reciprocal sum
O(1/log Y), by the one-dimensional upper sieve (or an empty sum if
the upper endpoint is below Y).

We use Σ_{d≤D, y-rough}|K(d)| ≪ D v^(7/6)(1+log v)/L for these D.
Put W=y^(v^(1/6)) as in the four-factor argument. For d divisible by
a prime y<p≤W, pair squarefree divisors that differ by p. Count rough
multiples of ap for y-rough U/p<a≤U. Their number is
O(D/(ap log y)), since D/(ap)≫X^0.3. The a reciprocal sum is
O((1+log p)/log y); sum over p with Σ1/p≪1+log v. For W-rough d
count W-rough multiples of W-rough a≤U, obtaining
O((D/log W)(log U/log W)). These give the asserted bound.

Multiplying the two-prime bound by L² and summing over d,k now gives,
per dyadic rectangle, O(X v^(5/3)(1+log v)^3 / L²).
There are O((1+hL)^2) rectangles in the central box. The resulting
bound divided by X is O(v^(-2/15)(1+log v)^3)=o(1).
The same estimate works along the entire diagonal 0.59≤log r/L≤0.61
with |log(q/r)|≤L/v²: only O(L(1+L/v²)) boxes occur there.
For a fixed positive area in exponent coordinates there can be order
L² boxes, so this absolute estimate does not suffice there.

2. A signed estimate keeping BOTH primes fixed. Throughout the marked
range the entire portion rq≤X/U⁴ is o(X), even with an absolute value
for each prime pair after summing over its cofactors. Unlike the first
estimate, this is for all marks combined before imposing any exact
mark count. The restriction only involves r,q; adding further
restrictions on the factorization of k would change the sieve.

First record Σ_{a≤U, y-rough} μ(a)/a = O_A(v^(-A)) for every fixed A.
One way to deduce it from the preceding cofactor estimates is to expand
Σ_{D<d≤2D, y-rough}K(d), taking D=X^(1/3). From the proof for A_r(1),
both prefix sums on d>U are O_B(D/(L v^B)) for arbitrary B. On the
other hand, write d=ab and sieve b at y at level U. This gives the
main term D Π_{p≤y}(1-1/p) Σ_{a≤U, y-rough}μ(a)/a, with error
O(D exp(-c sqrt(v)) sqrt(v)/log y + U² L^O(1)). Here
Σ_{a≤U, rough}1/a≪sqrt(v) and the product is of order 1/log y.
Division proves the assertion.

Let r,q be distinct primes in the range of step 2 (equal odd primes
cannot satisfy the determinant). Both exceed U and Y. Parametrize the
cofactors by d=d₀+qt, k=k₀+rt. Their allowed real interval has length
H+O(1), H=X/(rq)≥U⁴: removing d≤U, or k≤1, shortens it by O(1)
since q>U and r>V. Expand K in a≤U. A contributing divisor a is
y-rough; a|d fixes one class for t modulo a. In that class sieve d at
y and k at Y at level U. At 2 exclude one class since d and k have
the same parity. At odd primes up to y there are two distinct excluded
classes, and at y<p≤Y one class, except that p|a forces k nonzero
mod p by dr-qk=2. Thus the density product is

 P₀ Π_{y<p≤Y, p|a}(1-1/p)^(-1),
 P₀=(1/2) Π_{2<p≤y}(1-2/p) Π_{y<p≤Y}(1-1/p) ≍ 1/(log y log Y).

The extra factor is 1+O(v/y) uniformly. The sieve parameter is
log U/log Y=(log v)^2. For each a the CRT counting errors at level U
cost O(U L^O(1)), including roundoff of the endpoints. Multiplying
the main term by μ(a) and summing, the signed harmonic estimate and
the absolute bound O(sqrt(v)) give a uniform cofactor bound

 O_A(H P₀ v^(-A)) + O(U² L^O(1)).

Sum its absolute value over eligible r,q with weights log(r)log(q).
The H term costs at most X P₀ L² v^(-A), with L²P₀ of polynomial
size in v and log v. For the additive error, the total weight of
prime pairs with rq≤X/U⁴ is O((X/U⁴)L²), by elementary harmonic
summation. This proves o(X) with both primality conditions intact.
In fact put E=U^(1/sqrt(log v)). In the cofactor-line sieve use level
E instead of U, with parameter (log v)^(3/2). The harmonic estimate
for μ is unchanged, and U² in the additive error becomes U E.
Restricting rq≤X/(U E²) makes its total O(X L^O(1)/E)=o(X).
Thus the result reaches rq≤X/U^(1+2/sqrt(log v)), in particular
rq≤X/U^(1+ε) for each fixed ε>0 and all sufficiently large X.

3. Where the two arguments stop. After summing all marks together,
only rq>X/(U E²) is needed. In the three-mark stratum the other two marks
already contribute a product greater than r/U⁴, so any remaining mark
there satisfies X/(U E²)<rq<X U⁴. This confines that stratum to the
transition around rq=X but does not bound it separately. For one and
two marks the region rq>X U⁴ can have positive exponent area. Around
the three-fifths point, fixing r,q then gives H=X/(rq) of order
X^(-1/5): an individual cofactor line can contain just one lattice
point, and step 2 has no pointwise averaging to exploit. Step 1 removes
the indicated shrinking neighborhoods but yields no full signed estimate.

4. Testing the local main term on a fixed exponent square. Let BOTH r
and q range from X^0.59 to X^0.61. For each coprime odd pair d,k let
I(d,k) be its real t interval in the prime-variable parametrization in
step 1, imposing these ranges and dr≤X. The two-linear-form singular
series here is
 S(d,k)=2 C₂ Π_{p|dk}(p-1)/(p-2),    C₂=Π_{p>2}(1-1/(p-1)^2).
The generic two forbidden roots coincide at 2; an odd prime dividing
dk suppresses one root. In particular S(d,k)=2 C₂(1+O(v/y)).
Unconditionally the signed sum of the proposed local main terms
K(d) S(d,k) |I(d,k)| is o(X) on this whole square (as usual d>U is
y-rough and k>1 is Y-rough). Indeed |I|≤X/(dk), so the sum of
|K(d)| |I| is O(X v² (1+log v)^2) by the reciprocal rough bounds.
For the constant main term use |I|=k⁻¹ ∫ 1_{q=(dr-2)/k in range,
dr≤X} dr over the r range. This expression makes sense also for
noncoprime d,k. Extending the sum to such pairs costs at most
O(X 2^v L²/Y), by summing 1/p² for a common prime p>Y. For each
k,r the eligible d form an interval with upper endpoint ≤X/r.
The signed prefix estimate in the preceding sections bounds its sum
by O_A(X/(r L v^A)), also when its lower endpoint is below U.
Integrate in r and sum 1/k over rough k to obtain o(X).

There is an actual sieve comparison realizing this calculation. Replace
each of the two logarithmic prime weights by the weight
ν_Y(j)=1_{P⁻(j)>Y}/Π_{p≤Y}(1-1/p), and retain the determinant equation
over all integers r,q in the indicated ranges. For fixed d,k coprime,
sieve the two linear forms on I(d,k) to Y at level U. After normalization
the local product is S(d,k)(1+O(v/y+1/Y)), by the same root counts.
The fundamental-lemma error on its main term is exp(-c(log v)^2)
relative, and the counting remainder after normalization is O(U L^O(1))
per cofactor pair, even for short intervals. There are O(X^0.82)
pairs since d,k≤X^0.41. With |K(d)|≤2^v the remainders sum to o(X).
Thus the double sifted approximation has signed total o(X) even on this
fixed exponent square. For the actual primes, what remains on the
square is the signed discrepancy between simultaneous primality and
these local densities, summed over d,k. Neither this sieve comparison
nor the upper bound per box controls that discrepancy on the full square.

Inputs: K. Ford, Sieve Methods, Theorems 2.5 and 3.6,
https://ford126.web.illinois.edu/sieve2023.pdf .
The finite parametrization is verified in determinant_cofactor_line.
-/

/-
One genuine prime on the full exponent square, and the remaining correlation

Let T(f,g) sum K(d) f(r) g(q) over dr-qk=2, dr≤X, d>U y-rough,
k>1 Y-rough, and both r,q in [X^0.59,X^0.61], now as integer variables.
As before K(d)=Σ_{a|d,a≤U}μ(a). Write θ(n)=log n on primes, zero otherwise.
Set B=X^(1/200), and on this square define

 F(n)=log(n) 1_{P⁻(n)>Y} Σ_{e|n,e≤B} μ(e),       C(n)=F(n)-θ(n).

Then T(θ,F), T(F,θ), and T(F,F) are all o(X), with these FIXED
exponent endpoints. Consequently T(θ,θ)=T(C,C)+o(X). The preceding
section bounds the summed singular-series main term by o(X), so this is
also a reduction of the signed simultaneous-primality discrepancy.
Here C is supported on composites. For example, on semiprimes of
distinct primes it vanishes if the smaller prime is ≤B. On a product
of two primes above B it equals log n. This leaves a double composite
correlation which is not bounded by the following argument.

Proof of the mixed estimates. Fix one variable p in the square, with
weight w(p)=θ(p) or F(p); p can be composite in the second case, but
is odd and Y-rough. Test the other large variable z with F. If p=r,
use the two free variables (x,z)=(k,q) and xz≡-2 mod p, d=(xz+2)/p.
If p=q, use (x,z)=(d,r) and xz≡2 mod p, k=(xz-2)/p.
Dropping d>U, k>1 and restricting back to positive cofactors costs
O(X^(0.61+o(1))) in total for the low-product endpoints: on d≤U or
k≤1 the products are at most X^(0.61+o(1)), and divisor bounds control
the number and weights of representations. We count positive x,z.
The upper hyperbola is xz≤X-2 or xz≤X, respectively. Replace it by
rectangles, splitting z into intervals of endpoint ratio 1+X^(-1/200)
and using the corresponding inner boundary for x. The loss in the
original sum is O(X^(1-1/200+o(1))): only O(X^(1-1/200)+1) consecutive
product values are affected, each with X^o(1) total weight by divisor
bounds for the two neighbors. On these rectangles x≪X^0.41.
The log z weight is handled by partial summation on each interval.

Expand μ(a), a|d, a≤U and μ(e), e|z, e≤B, keeping their roughness
P⁻(a)>y, P⁻(e)>Y. We may impose pairwise coprimality of p,a,e.
The pair p,z is necessarily coprime since p,z are odd and divide
opposite sides at distance two. A common prime of a and p, or of a
and e, is likewise impossible on opposite sides. On the same side
it forces a square divisor l²|dr with l>y. There are O(X/y) such dr.
Both dr and qk are y-rough in the original terms, so all divisor
choices and weights on these inputs cost at most 2^O(v) L² per dr.
Thus the removed terms are o(X), even in absolute value.

Fix a,e as above. The divisibility conditions on (x,z) are e|z and
either xz≡-2 mod a (p=r) or a|x (p=q). Sieve d at y and k,z at Y,
using the dimension-three fundamental lemma at level U. Its remainders
can be estimated by the following elementary completion. For each
auxiliary squarefree j≤U supported on primes ≤Y put m=lcm(a,e,j).
Then (m,p)=1. All the small-modulus conditions, including bad classes
for j, are a union of at most m² class pairs mod m. In each class
write x=m i+c, z=m t+b. Translating i,t modulo p gives a modular
hyperbola with unit right-hand side ±2/m². For intervals of lengths
at most p the rectangle count equals its area times φ(p)/p² with
error O(p^(1/2+o(1))) by completion and the Weil bound for Kloosterman
sums. For longer intervals split at lengths p. In the i,t variables
at most O(1+X^0.02) such pieces are needed, since x<p and z≤X^0.61.
The area in a single class is the original rectangle area divided by
m², with endpoint rounding absorbed by the same bound. This handles
composite p as well. All bounds hold for every subinterval in z.

Summing the completion errors costs O(X^(0.955+o(1))): there are at
most X^0.61 choices of p, the Weil cost is at most X^0.305, the splits
cost X^0.02 and the geometric mesh costs X^(1/200+o(1)). The sum over
a,e,j and the m² class pairs costs at most B³ X^o(1) since U=X^o(1).
Weights |w(p)| and log z cost X^o(1) here. This is an absolute error.

For the principal term, the small congruences therefore have exactly
their ordinary densities in two independent residue coordinates, times
φ(p)/p² and rectangle area. Before fixing a,e the local survival product
is
 D₀= (1/4) Π_{2<l≤y}(1-1/l)(1-2/l) Π_{y<l≤Y}(1-1/l)^2
    ≍ 1/(log y (log Y)^2).
For l≤y odd the excluded events are x=0, z=0 or xz=±2. For y<l≤Y
the p=r orientation excludes x=0 or z=0, and the p=q orientation
excludes z=0 or xz=2. Both leave the same number of classes. At 2
both coordinates must be odd. In the p=r orientation xz≡-2 mod a
costs a⁻¹ Π_{l|a}(1-1/l); in the p=q orientation a|x costs 1/a.
Conditioning at primes of a in (y,Y] changes the remaining survival
product by a factor 1+O(v/y). The e primes are above Y, so e|z costs
exactly 1/e. Consequently the main density including divisibility is
D₀/(ae) times 1+O(v/y) in either orientation. The conditional upper
product bound for the fundamental lemma is uniform (at most dimension
three). Its relative error in this approximation is O(exp(-c(log v)^2)).

Now restore coprimality omissions in the density sums. The absolute
reciprocal sums over rough a≤U and e≤B are polynomial in v and log v
by Mertens. Terms sharing a prime of p cost at most those bounds times
Σ_{l|p}1/l≪v/y. Terms with (a,e)>1 cost at most those bounds times
Σ_{l>Y}1/l²≪1/Y. The sums therefore separate. The a sum with sign is
Σ_{a≤U, rough}μ(a)/a=O_A(v^(-A)) for every A as proved above. It is
enough to bound the e sum absolutely. The rectangle areas per p sum to
O(X L); the z weight costs at most L. Also
 Σ_p |w(p)|/p ≪ L (1+log X/log Y)^2
by expanding the truncated divisor sum on Y-rough p. Thus the leading
absolute scale before the cofactor saving is at most X times a fixed
power of v and 1+log v: the three logarithms L are absorbed by D₀.
This proves both mixed estimates and the one with w=F. Every bound
also allows a multiplier of absolute value ≤1 depending on the fixed
p alone; thus one can take an absolute value per p after the cofactor
sum. Bilinearity gives the asserted identity for C.

In particular this calculation also controls the ordinary mixed tests
with ν_Y in place of F, by omitting the e sum and using a constant
normalization O(log Y) instead of the weight log z.

Directly keeping both prime coefficients in the modular inverse sum
leads to a different scale: fixing r,q near X^0.6 leaves a cofactor
interval of relative length X/(rq)≈X^(-0.2). For example, even for
smooth untwisted cofactor weights at the central dyadic scales, the
general determinant error in Bettin–Chandee, Corollary 1, is of size
X^(1.17+o(1)) on inserting both prime coefficient norms ≪X^(0.3+o(1))
and N₁,N₂≈X^0.6. This estimate does not give the needed saving. The
mixed estimates above do not bound T(C,C), in particular configurations
where each of r and q is a product of two primes of order X^0.3.

Sources: I. Shparlinski, Modular Hyperbolas, Theorem 13 (the rectangle
case), https://arxiv.org/pdf/1103.2879 ;
K. Ford, Sieve Methods, Theorem 3.6,
https://ford126.web.illinois.edu/sieve2023.pdf ;
S. Bettin and V. Chandee, Corollary 1, https://arxiv.org/pdf/1502.00769 .
Lean checks the semiprime cutoff identity in semiprime_divisor_test.
-/

/-
Balanced semiprimes and Fourier frequencies of the full composite remainder

1. Put h=v^(-3/5) and I=[X^(3/10-h),X^(3/10+h)]. In the previous
T(C,C), the contribution with r and q each a product of two primes in
I is O(X v^(-2/15)(1+log v)^3) even in absolute value. This includes
any fixed multiplicative neighborhood of X^(3/10) asymptotically.

Write r=p₁p₂ and q=p₃p₄, ordering the factors or overcounting by a
constant for an upper bound. All the factors exceed B, so C(r)=log r
and C(q)=log q, including on prime squares. Fix p₁,p₂,p₃. If p₃|r
there is no solution. Otherwise write w=(rd-2)/p₃=p₄k. The solutions
for d,w run along a line with steps p₃,r and length at most H+O(1),
H=X/(rp₃)≥X^(1/10-3h). Necessarily d is y-rough and w is Y-rough.
There are at most four choices for p₄|w in I for large X. Drop this
last primality constraint after charging that bounded multiplicity.

Use the previous cofactor-window bound on |K(d)| with W=y^(v^(1/6)).
If y<l≤W divides d, pair squarefree divisors differing by l and sum
over y-rough, (a,l)=1, U/l<a≤U with al|d. The parameter lies in one
class mod al since p₃>UW. Sieve the two forms d,w at y,Y respectively:
the result is ≪ H/(al log y log Y). At small odd primes the forbidden
roots are distinct by rd-p₃w=2. The primes of al are >y and cost at
most exp(O(v/y)) in the local product; the fixed marked primes are
above Y. An upper sieve of level U has counting error U L^O(1), which
is absorbed since H/(al)≥X^(1/10-o(1)). The reciprocal sum over a,l
costs O(v^(1/6)(1+log v)), as in the four-mark argument. If d is
W-rough use all W-rough divisors a≤U instead. This costs O(v^(1/3))
in reciprocal weight, and the sieve denominator is log W log Y.
Multiplying by L², both bounds are O(H v^(5/3)(1+log v)^3).
The three independent prime reciprocal sums over I each cost O(h)
by Mertens with the PNT remainder. Thus the result is
O(X h³ v^(5/3)(1+log v)^3). The saving uses the shrinking width in
the exponent and does not hold by this calculation for fixed h.

2. On the entire original square, the double-composite sum has a
Poisson expansion in which the zero frequency and all frequencies
0<|b|≤X^(1/40) together contribute o(X). A newer bound extends the
cutoff to X^(1/20). Here C is the actual signed residual from the
preceding section; no restriction on the factorization type is imposed.

To justify the reduction put n=rd and insert a smooth weight f(n/X)
equal to 1 on [η,1-η], zero outside [0,1], η=X^(-1/1000), with the
j-th derivative O_j(η^(-j)). The discarded endpoint strips cost
X^(1-1/1000+o(1)) by divisor bounds on the two neighbors. The
conditions d>U and k>1 can be dropped at cost X^(0.61+o(1)), keeping
both products positive (the lower smoothing endpoint ensures this).
The support of C ensures r,q are Y-rough; hence roughness for the
cofactors is equivalent to y-rough n and Y-rough n-2.

Expand K(d) with y-rough a≤U and μ(a). Impose ar|n, q|n-2, so that
shared prime factors of a and r keep their full multiplicities. On
the multiples of a one can approximate the remaining roughness test
by the upper sieve weights of Ford's Theorem 3.6 at level
D=X^(1/sqrt(log v)). Use the odd bad roots 0 and 2 through y, and
just 2 between y and Y except at primes dividing a. Use root 0 for
parity. The common density on multiples of a is
 Π_a=(1/2) Π_{2<p≤y}(1-2/p) Π_{y<p≤Y,p∤a}(1-1/p)
     =Π_1(1+O(v/y)),     Π_1 ≍ 1/(log y log Y).

The replacement needs an absolute error estimate because C and K are
signed. On any n the sum of |C(r)C(q)| over Y-rough divisors of n
and n-2 is at most L² exp(O(V₀)), V₀=L/log Y=sqrt(v)(log v)^2.
Indeed, even if small primes divide n, its Y-rough part has at most
V₀ prime factors with multiplicity, and its divisor count is ≤2^V₀.
The same bound controls each truncated Möbius weight in C. The upper
minus lower sieve is pointwise nonnegative. Drop r,q from this gap
estimate and sum the gap over all multiples of a, then over y-rough
a≤U with |μ(a)|. For each a its sum is
 O((X/a) Π_a exp(-c s log s) + D L^O(1)),   s=log D/log Y.
This follows by summing each sieve weight over the bad-root classes,
with at most 2^ω(j) endpoint errors for modulus j≤D, and using both
main-term bounds in Ford's theorem. The constants in its dimension-two
condition are uniform. Here s=V₀/sqrt(log v) and s log s/V₀→∞.
Together with Σ_{a≤U, rough}1/a≪sqrt(v) this absorbs the absolute
weight above, giving o(X). The term UD L^O(1) exp(O(V₀)) is X^o(1).

For each auxiliary squarefree j≤D, split its bad-root choices into
j₀|n and j₂|n-2 with j₀j₂=j. We have (a,j)=1: primes dividing a
exceed y, and are omitted from the second bad-root list. There are
X^o(1) choices including a,j and roots. Set M=r a j₀, N=q j₂.
Only (r,q)=(a,q)=1 contribute, and (M,N)=1 there. Poisson summation
on n/M≡2 M⁻¹ (mod N) gives

  X/(MN) Σ_{b∈ℤ} f̂(b X/(MN)) e(2b M⁻¹/N).

At b=0 the sieve weights recombine into Π_a with relative error
O(exp(-c s log s)), because r,q have no prime divisor ≤Y. For each
coprime pair r,q one now sums μ(a)/a. Omitting a sharing a prime
with q changes the sum by O(sqrt(v) v/Y), and replacing Π_a by Π_1
costs relative O(v/y) times the absolute harmonic bound. The signed
harmonic estimate above gives O_A(v^(-A)) for the remaining sum.
Since Σ |C(r)|/r ≪ L(1+L/log Y)^2, the total zero mode is o(X).

For the nonzero low modes split r,q,|b| dyadically, and put
x=log R/L, y'=log P/L, t=log H/L for the respective scales.
Constant dyadic endpoint factors cause only o(1) changes to exponents.
For |b|≤X^(1/20), replace f̂(b X/(MN)) by f̂(0) at cost O(|b|X/(MN))
pointwise by the bounded support and first moment of f. In total the
error is ≤X^(2-x-y'+2t+o(1))=o(X) on all blocks. The remaining weights
are separate functions of M,N,b. For each fixed a,j₀,j₂ the sequences
on M,N inherit |C|≤X^o(1) and have norms ≤R^(1/2)X^o(1), P^(1/2)X^o(1)
after extracting the outer factor X/(RP) and absorbing the bounded
reciprocal weights. Coprimality is exactly the condition in the
Kloosterman-fraction theorem. The norm in b is O(H^(1/2)).

With multiplier 2, Bettin–Chandee Theorem 1 gives the larger of the
two exponents below, up to o(1), after normalization:
   1-3(x+y')/20+max(x,y')/4+17t/20,
   1-(x+y')/8+max(x,y')/8+t.
For t≤1/40 the first is ≤159/160 and the second ≤761/800 on this
square. The Lean lemma low_frequency_exponents checks this arithmetic.

Alternatively Pascadi's Nov. 2026 preprint, Theorem 1.2, gives
‖α‖‖β‖‖ν‖ Z₀^(11/12+o(1)) A^(1/6) for A≪Z₀^(1/14), where the
modulus variables are padded to length Z₀=X^(max(x,y')+o(1)).
Use A of order 2H with coefficients on even indices and conjugate
for negative phases (all arithmetic weights here are real). In the
whole range t≤1/25 we have 1/25<0.59/14. This gives exponent
   1-(x+y')/2+(11/12)max(x,y')+2t/3 ≤ 1183/1200.
The power savings absorb all small divisor choices and dyadic blocks.

Pascadi's Corollary 4.10 allows t≤1/20. Before its four saving
factors the exponent is 1+m-(x+y')/2+t, m=max(x,y'), so its excess
over 1 is at most 0.01+t. The first three saving exponents are
 m/12+t/3,
 ((1-2θ)m+2(2-7θ)t)/(12-28θ),
 3m/28+(2-7θ)t/(14-28θ).
Each exceeds 0.01+t by a fixed positive margin. It suffices to check
m=0.59, t=0.05, since each slope in t is below one. The last two
expressions are fractional linear in θ, so check the endpoints of
0≤θ≤7/32 (a conservative Kim–Sarnak bound). The three minima at these
m,t exceed 0.062, while 0.01+t=0.06. The fourth saving, m-t/2,
is larger. This extension again uses the even-frequency embedding.

Modes |b|>X^0.23 cost o(X) by repeated integration by parts, since
MN/X≤X^(0.22+o(1)) and η=X^(-0.001). Thus it suffices to bound the
signed band X^(1/20)<|b|≤X^0.23 (use X^(1/40) with Bettin–Chandee
alone). At the central scales the integral detects |b| of order X^0.2.
Substituting x=y'=0.6, t=0.2 in Bettin–Chandee gives exponents up
to 1.14 even before confronting the Fourier weight. That estimate
does not close the argument. The high-frequency band remains open
here, as does the asserted o(X) bound for the full double-composite sum.

Sources: K. Ford, Theorem 3.6, https://ford126.web.illinois.edu/sieve2023.pdf ;
S. Bettin and V. Chandee, Theorem 1, https://arxiv.org/pdf/1502.00769 ;
A. Pascadi, Theorem 1.2 and Corollary 4.10, https://arxiv.org/html/2611.34917v1 .
-/

/-
The critical Fourier band with the frequency sum taken first

Keep the preceding square, C, L=log X, f and sieve expansion. Write
s=a j₀, t=j₂, M=sr, N=tq, δ=X/(MN), and e(u)=exp(2πiu). Here
(s,t)=1, t is odd (the prime 2 was assigned to j₀), s,t≤X^o(1).
The summand before summing b has kernel δ f̂(bδ)e(2b M⁻¹/N).

1. Sparse packets anywhere in the critical band. For every individual
0<|b|≤X^0.23 the full signed coefficient is O(X^(1151/1200+o(1))),
uniformly even at |b| of order X^(1/5). Hence any set of at most
X^(1/25) such frequencies has total absolute coefficient mass at most
X^(1199/1200+o(1))=o(X). This estimate does not require a packet
near zero or even contiguous frequencies.

To separate the Fourier weight on dyadic modulus blocks, use a smooth
fixed cutoff in u=log(MN/(stRP)), equal to one on the block, times
f̂(λ exp(-u)), λ=bX/(stRP). Its H¹ norm is bounded independently of λ
and X. Indeed f has bounded support and bounded total variation
uniformly (the two transition intervals have length O(η) and derivative
O(1/η)). Integration by parts applied to x f(x) gives
sup_ξ |ξ f̂'(ξ)|=O(1). Cauchy–Schwarz and Plancherel then bound the
L¹ norm of the Fourier transform in u. Fourier inversion separates
the M and N weights at constant cost; the induced imaginary powers
preserve the coefficient norms. Thus there is no small-argument
assumption on f̂ in this application.

Pascadi's Theorem 1.1 applies with multiplier 2b, since
2|b|≪Z^(4/3) for Z of order max(M,N)≥X^(0.59+o(1)). For modulus
exponents x,y' the resulting exponent including X/(stRP) is at most
1-(x+y')/2+(11/12)max(x,y')+o(1). Its maximum is 1151/1200. Summing
the X^o(1) sieve and dyadic choices preserves this exponent. The lemma
sparse_frequency_exponent checks the bound after adding the packet size.

2. The entire interval, with actual arithmetic weights. For any sharp
interval of positive b≤X^0.23 the full contribution is
 O_ε(X (log X)^(6+ε))
for every fixed ε>0, uniformly in its endpoints. The same holds for
negative b. This saves the excess fixed power of X in the earlier
trilinear estimate, but still costs logarithms at the desired scale.

Group rq by dyadic product, so that MN is within a fixed factor of Q
and δ≍X/Q. Fourier inversion in the original variable writes the
unnormalized frequency kernel as an integral against f(z), 0≤z≤1,
of Σ_b e(bu), u=2 M⁻¹/N-zX/(MN). The geometric sum is bounded by
min(K,1/||u||) up to an absolute constant for K consecutive frequencies.
If ||u||≤1/J, some integer m satisfies M|m, N|m-2 and
 |m-zX| ≪ Q/J.
Indeed choose the nearest integer and multiply by MN. Conversely the
compatible m are exactly M(2 M⁻¹+N j), j∈ℤ; inverse_phase_multiples
verifies this congruence identity. Neither m=0 nor m=2 is possible
on these large moduli. Both signs of m must be counted.

Here is the weighted count that keeps the bound logarithmic. For
W₁≍Q/J, 1≤J≤X^0.23, it is
 ≪ (W₁/(st)) L² (1+L/log Y)^8
for each s,t,dyadic product block and z. Count the candidate integers
m in the indicated interval with s|m and t|m-2, allowing all their
possible r,q. Put G(n)=Σ_{l|n, P⁻(l)>Y} τ(l) on positive integers.
The possible |C(r)C(q)| weights per m are bounded by
L² G(|m|/s) G(|m-2|/t).
By Cauchy–Schwarz it suffices to bound the two squared moments over
the progression. For the first one |m|/s runs in a reduced class mod t
on each side of zero. For the second, divide |m-2|/t and s by
g=(s,2)≤2 to obtain a reduced class mod s/g. This division does not
affect G because 2≤Y. The nonnegative multiplicative function G² is
bounded by τ⁴ and satisfies Shiu's hypotheses with uniform constants.
It equals 1 on primes ≤Y and 9 on primes >Y. Shiu's theorem therefore
bounds each moment by O((W₁/(st))(1+L/log Y)^8): in its Euler bound
the primes omitted at the modulus absorb the factor modulus/φ(modulus),
using that G²(p)≥1. The reciprocal sum at primes >Y contributes the
eighth power displayed above. The progression intervals after scaling
have length ≥X^(0.95-o(1)), modulus X^o(1), and endpoints O(X^(1.23)).
If splitting at zero produces a short piece, enlarge it in the positive
absolute-value variable to the original scaled length. These ranges
satisfy the short-interval and modulus conditions with fixed margins.

Split the geometric sum bound into dyadic levels J≤K including the
last level at K. At each level the weighted count times J costs
O(Q L² (1+L/log Y)^8/(st)). Multiply by X/Q and integrate |f|.
There are O(L) levels and O(L) product blocks. Sieve coefficients have
absolute value at most one per root choice; the total reciprocal weight
Σ 1/(st) is O(sqrt(v)(log Y)^2), using the rough reciprocal bound for
a and Π_{p≤Y}(1+2/p) for j. This proves the claimed complete interval
bound since v and 1+L/log Y grow more slowly than any power of L.

For the COMPLETE outstanding band (as opposed to an arbitrary frequency
interval) a stronger upper bound already follows from the physical
prime-pair comparison above. Its signed sum equals T(C,C)+o(X) and
hence T(θ,θ)+o(X). Summing the previously established absolute bound
O(X v^(5/3)(1+log v)^3/L²) for each actual-prime dyadic rectangle
over O(L²) rectangles gives O(X v^(5/3)(1+log v)^3). This uses all
frequencies left after the negligible tails; it cannot be applied to
each central frequency packet individually.

3. The large-frequency side relative to each pair of moduli can be
removed. On H≤b≤2H integrate f by parts to put the frequency sum under
an integral against f'(z), now with coefficients 1/(2πib) in place
of the prefactor δ. Partial summation bounds that kernel by
O(H^(-1) min(H,1/||u||)), also for any subinterval of that block.
The preceding weighted count applies since ∫|f'|≪1. The extra saving
in each block is Q/(XH). Thus all terms with
 |b|≥(MN/X) L^10
contribute o(X) together in the original band. The lower cutoff may
depend on M,N since the geometric-sum bound is uniform over subintervals.
For blocks meeting the cutoff Q/(XH)≪L^(-10); the extra O(L) dyadic
frequency blocks cost less than the saving. In particular for
X^(1/5)≤|b|≤2X^(1/5) and rq≤X^(6/5-ε), the result is o(X) for
each fixed ε>0. No change of the original physical smoothing is needed.

For a smooth frequency block with fixed smooth cutoff ψ(b/H), summation
by parts gives O_A(H(1+H||u||)^(-A)). By the same counting bound,
the region H||u||>L inside the z integral costs O_J(X L^(-J)) for
any fixed J by taking A sufficiently large. In particular pairs having
no witness m with M|m, N|m-2 and -O(QL/H)≤m≤X+O(QL/H) are negligible
on this smooth block. When M,N=X^(3/5+o(1)) and H≍X^(1/5), at most
X^(1+o(1)) pairs admit such a witness: count m then its divisors.
That count still permits an order-X signed contribution. Absolute
values after summing over b leave precisely this loss of precision.

4. A modest improvement at the low end. In Pascadi, Corollary 4.10,
use the published bound θ≤7/64. With m=max(x,y'), l=min(x,y') and
t'=log H/L, compare each of the four saving exponents in the previous
section with (m-l)/2+t'. For the first three the smallest margin is
at m=0.61,l=0.59,t'=1/17 (for t'≤1/17); their slopes in m are below
1/2 and in t' below one. At these values each margin exceeds 1/2000:
check θ=0 and 7/64 since the θ dependence is fractional linear.
The fourth saving m-t'/2 exceeds the same threshold throughout.
The replacement of f̂ by its value at zero costs X^(2-x-y'+2t'+o(1)),
still o(X). Thus the full lower slice X^(1/20)<|b|≤X^(1/17) is o(X).
The unresolved range includes intervals of length comparable to X^(1/5)
at the central product scales. A logarithmic upper bound, or a power
saving on individual frequencies, gives no o(X) estimate for their sum.

Sources: A. Pascadi, Theorem 1.1 and Corollary 4.10,
https://arxiv.org/html/2611.34917v1 ;
P. Shiu, A Brun–Titchmarsh theorem for multiplicative functions,
https://doi.org/10.1515/crll.1980.313.161 .
-/

/-
The central product strip and a smooth packet at its natural frequency

Keep the fixed exponent square, the weights C,F,θ,K and the cutoffs
from above. Put S={r,q : |log(rq)/L-κ|≤h}, with κ=6/5, h=v⁻².
Write T_S for the physical sum with this additional condition. Its
signed mass is o(X). More precisely, the following proof is uniform
in κ and in the upper product endpoint Z between X^0.99 and X^1.01,
with X still defining the square and every cutoff. Allow dr-qk=±2.

First keep genuine primes. For each dyadic r interval at most
O(1+hL) dyadic q intervals meet S. There are O(L) r intervals.
The two-prime bound proved above on one rectangle is uniform with
leading numerator Z: d≤Z/R, Z/R≫X^0.37, and R/k≫RP/Z≫X^0.16.
These margins absorb the elementary sieve errors at level X^0.1.
The progression determinant ±2 has the same bad primes for either
sign. Thus the sum of the absolute prime-pair weights is at most
 O(Z v^(5/3)(1+log v)^3 (h+1/L)).

The mixed estimates apply directly to S without summing their errors
over rectangles. In each orientation fix the weighted variable p.
The other variable z now lies in the intersection of the original
interval with [X^(κ-h)/p,X^(κ+h)/p], a single interval. Clip each
interval of the original geometric mesh exactly at these endpoints.
The number of completion estimates per p stays O(X^(1/200+o(1))).
Replacing the hyperbolic boundary by its inner rectangle still loses
only products within O(Z X^(-1/200)+1) of the common upper endpoint,
with divisor-bounded total weight per product. Either sign gives a
unit right-hand side modulo p. The cofactor x≪X^0.42 is still below
p. The total completion error is O(X^(0.955+o(1))). The main density,
including the signed harmonic sum over a, is unchanged, and the sum
of areas per p is O(ZL). Thus the three mixed sums on S are
O_A(Z v^(-A)) for any fixed A, also for the reflected shift.
Bilinearity now gives for the signed C,C prefix
 |T_S(C,C;Z)| ≪ Z (v^(-1/3)(1+log v)^3 + v^(-A)).
The implicit constants are independent of Z in the stated range.

There is also a direct absolute bound on a thinner strip. For rough
composites majorize |C(r)| by L times the number of e|r, e≤B,
and do the same with f|q. For fixed eligible d,k, their coprimality
gives one cofactor-line parameter. Necessarily (e,f)=(e,k)=(f,d)=1;
e|r and f|q select one class modulo ef. Sieve both forms at Y in
that class. Apart from 2, primes dividing dk cost a bounded product
factor by roughness, and ef has no prime ≤Y. Since R/(kef)≫X^0.15,
the upper sieve at level U gives O(R/(kef (log Y)^2)). Each of the
two sums of reciprocal rough divisors up to B costs O(V₀), with
V₀=L/log Y. Including the log weights gives O(R V₀^4/k). Sum 1/k
over the bounded-ratio interval of Y-rough k>1 and use the bound
above for Σ|K(d)| up to Z/R. This gives a per-rectangle bound
 O(Z v^(7/6)(1+log v) V₀^5/L²).
Consequently h=v⁻⁴ gives o(Z) even for the sum of |K(d)C(r)C(q)|.

For the signed result take any fixed smooth ψ supported where
1/2≤|ξ|≤2. In the preceding Poisson expansion on S insert ψ(bX/(MN)).
Define g(w)=∫ f̂(ξ)ψ(ξ)e(ξw)dξ. All its Schwartz bounds are uniform
in X, since f has uniformly bounded support and L¹ norm. For each
coprime M,N, Poisson summation identifies this entire frequency packet
exactly with Σ g(m/X) over M|m, N|m-2. Crucially the same function
g occurs for every a and every sieve modulus. We can now combine the
sieve and Möbius coefficients in the physical variable.

For either sign of m the cumulative absolute error in undoing the
upper sieve on |m|≤Z is O_A(Z v^(-A)) in the same range of Z. Indeed
the previous sieve-gap proof has interval length Z/a, the same endpoint
error D L^O(1), and at most L² exp(O(V₀)) divisor weight per m. Its
nonnegative majorant allows the strip restriction to be dropped.
The exceptional positions m=0,2 cannot occur since r,q exceed 2.
Outside X^0.99≤|m|≤X^1.01, divisor bounds and rapid decay contribute
o(X): for any fixed ε>0 the weight is ≪_ε X^ε(1+|m|)^ε, and the
Schwartz exponent can be chosen after ε. Cofactors d≤U or k≤1 have
|m|≤X^(0.61+o(1)). Negative m gives the reflected shift after taking
absolute values of the cofactors. Partial summation of the signed
prefix bound above against g(±Z/X) costs O(X) times the displayed
vanishing factor, since ∫₀^∞ w |g'(±w)|dw is uniformly bounded.
This proves o(X) for the smooth packet on S. On this strip its
frequencies have |b|=X^(1/5+o(1)), including pairs with substantially
different r and q.

The entire outstanding band on S, with its original endpoints and
both signs, is also o(X). Start with the signed physical estimate
and subtract the zero mode, low modes and upper tail as above. The
zero-mode proof first saves in a for each r,q, so the mask is harmless.
The high-tail bound is absolute. For the low-mode estimate on each
dyadic rectangle, separate the mask by Fourier inversion in log(rq).
Move its product endpoints to half-integers giving the same integer
set, then smooth across distances <1/4 in the product coordinate.
Multiply by a fixed smooth cutoff on log(rq/(RP)) equal to one on
the rectangle. Its transform is O(min(1,1/|t|,X²/|t|²)), using
bounded variation and the L¹ norm of the second derivative in the
log coordinate (rq≪X^1.22). Its L¹ norm is O(L). The separated
factors r^(it), q^(it) preserve the norms in the low-mode estimate;
the extra logarithm is absorbed by its power saving.

This argument uses a shrinking product strip. Summing the available
bound over v² such strips loses the saving. A packet with fixed
endpoints H≤|b|≤2H also changes its rescaled endpoints with MN, so
the common physical test g used for the smooth packet no longer
follows. For an individual witness M d-N k=2 the Lean lemmas
resonance_gap and resonance_gap_divisor give an additional exact test:
if |(v'M-u'N)d-2v'|<N for a reduced slope u'/v', v'≠0, then
v'M-u'N divides 2. The test alone gives no aggregate signed estimate.
-/

/-
A fixed smooth frequency block on the actual product of moduli

Take H=X^(1/5), 1/2≤S≤2, and 1/2≤s=MN/(XH)≤S, using the M,N of the
Poisson expansion. Take a fixed smooth W supported on 1≤|b|/H≤2,
meaning that the multiplier is W(b/H) with supp W in {1≤|t|≤2}.
The inverse kernel g_s is the inverse Fourier transform of
f̂(ξ) W(sξ). Its mean vanishes and its Schwartz seminorms, also after
any fixed number of s derivatives, are bounded uniformly on this shell.
Poisson inversion gives the sum of g_s(m/X) on M|m, N|m-2. The
absolute estimates below are taken after this inversion. They do not
assert absolute cancellation over individual frequencies.

1. Two ranges with the ORIGINAL arithmetic weights. Put L=log X,
ell=log L, w=X^(1/ell²), and let Ω_w count primes ≤w with multiplicity.
For each witness put K_small=Ω_w(|m|)+Ω_w(|m-2|). On the original
Y-rough support of C(r)C(q) this equals the count in the cofactors
d=|m|/r and k=|m-2|/q. The parts with K_small≤ell/4 or K_small≥40ell
together contribute O(X/L^(1/20)) in absolute value, uniformly in S.
The estimate includes every witness satisfying both original cofactor
roughness tests since w<y<Y eventually.

Here are the counts before inserting g_s. Restrict first to a dyadic
physical interval Z/2≤|m|≤Z, X^0.99/2≤Z≤2X^1.01. Ignore m=0,2,
which are impossible. On the low-count range write b₀,b₂ for the full
w-smooth parts of d,k. Their product is ≤w^(ell/4)=X^o(1).
Split j into primes ≤w and primes >w. The former can be selected and
assigned in at most 2^Ω(b₀b₂) ways: at odd primes the two roots
cannot both divide neighbors at distance 2, and 2 has one prescribed
root. Write j'₀,j'₂ for the two remaining root products. The positive
cofactors satisfy a b₀ j'₀|d and b₂ j'₂|k by compatibility and
(a,j)=1; a is y-rough. After dividing by these factors both residual
cofactors are w-rough.

For fixed auxiliary factors the actual shell ajrq≍XH meets O(L)
dyadic rectangles r≍R,q≍P. For fixed d,k with a solution, (d,k)
divides 2. Divide the linear equation by that gcd and parametrize its
primitive line in r,q. Majorize each |C| by L times the sum over
its divisors e≤B on its Y-rough support. For the two divisor choices
e,f the line is confined to one parameter class mod ef, or is empty;
e,f are odd and (e,f)=1. The progression length available is at most
O(R/(kef)+1), with R/(kef)≫X^0.15. Sieve both linear forms at Y
at level U as before. Odd primes dividing dk may lose a root; their
total cost is at most ell^O(1) even for arbitrary d,k, by splitting
the prime divisors at L² and using Mertens below L². Primes of ef
exceed Y, and 2 costs a constant. The two divisor harmonic sums are
O(V₀²) together, V₀=L/log Y. Including the log weights gives a bound
 O(ell^O(1) R V₀^4/k)
for each d,k. For d≤Z/R the one-dimensional upper sieve for the
residual cofactor gives O(Z/(R a b₀ j'₀ log w)) choices. In the
permitted bounded-ratio k interval the reciprocal sum is
O(1/(b₂ j'₂ log w)). Here the scaled cofactor ranges that are sieved
have upper endpoints ≥X^(0.37-o(1)) on a nonempty physical block.
The sum over a of 1/a costs O(sqrt(v)), and the large primes of j
cost at most ∏_{w<p≤Y}(1+2/p)≪ell^4. Combining with O(L)
rectangles and (log w)^(-2) leaves Z L^(-1+o(1)) before summing
the w-smooth parts.

For t=1/16, Rankin's inequality bounds the remaining positive sum by
 t^(-ell/4) ∏_{p≤w}(1-2t/p)^(-2) ≪ L^((log 16)/4+1/4).
The exponent left after the preceding L^(-1) is less than -1/20.
For the high-count range, all absolute coefficients per m cost at
most L^(2+o(1)) 2^(ω(|m|)+ω(|m-2|)): rough divisor choices cost
exp(O(v+V₀)), and j is squarefree with uniquely assigned roots.
Set ρ=5/4. Weight by ρ^(Ω(|m|)+Ω(|m-2|)-40ell) and use Cauchy
on the neighbors. Each second moment is at most
 Σ_{n≤2Z+2}4^ω(n) (25/16)^Ω(n) ≪ Z L^(25/4).
Indeed use the Euler product for the sum divided by n and multiply
by 2Z+2. The coefficient at p is 25/4 and the higher prime powers
give a bounded residual product since 25/16<2. The resulting log
exponent 2+25/4-40 log(5/4) is less than -0.67. Multiply the
physical bounds by (1+Z/X)^(-J) for any fixed large J and sum the
geometric scales. Outside X^0.99≤|m|≤X^1.01 apply divisor bounds
and Schwartz decay as in the previous section. This proves the claim.

2. A mixed test with a power saving on the same actual shell. Leave
C(r) intact. In the frequency expansion replace C(q) by
log q Σ_{e|q,e≤B}c_e, |c_e|≤1, keeping the condition (M,N)=1.
Here q has no extra roughness or primality restriction. This model
has size O(X^(0.94+o(1))) for every S. Put t=j₂ and fix a,j,r,e.
Write q=e u, m=2+teux, with x an unrestricted signed integer.
We need (te,M)=1, (u,M)=1 and ux≡-2(te)⁻¹ mod M. The q square
and shell give one u interval. At a possible factor 2 of M split
by parity, leaving a unit right-hand side modulo the odd part. On
rectangles of lengths ≤M, completion and the Weil bound give the
constant modular density times area with error M^(1/2+o(1)).
Splitting u costs O(1+X^0.02) intervals, and the cutoff |x|≤X^0.42
costs a negligible Schwartz tail since q≥X^0.59. Two-dimensional
partial summation inserts log(eu) g_s((2+teux)/X), at cost L^O(1).
Indeed s is proportional to u, its log-derivative is bounded on the
shell, and integration in x of the mixed derivative reduces to
Schwartz moments times du/u. Boundary terms satisfy the same bound.
For each real u the integral over the full x-line vanishes because
g_s has mean zero. The lemma packet_affine_mean_zero verifies this
affine-integral step. The truncation error in this integral has
arbitrary power saving. Summing the discrepancy over r,e and the
X^o(1) auxiliary choices costs at most
 X^(0.61+0.005+0.305+0.02+o(1)).
One can also retain 1_{P⁻(q)>w}, where w=X^(1/ell²) as in part 1.
Use coefficients c_e supported on w-rough e, and a one-dimensional
upper/lower sieve at level E=X^0.02. The added squarefree divisor
l≤E of q is coprime to e, and l sharing a prime with M gives no
solutions. The same completion with el in place of e costs at most
X^(0.96+o(1)) after summation. All upper-polynomial area terms vanish.
For the pointwise nonnegative upper-minus-lower gap, take absolute
outer weights and replace |g_s(h)| by G(h)=C_J(1+h²)^(-J) for fixed
large J and a uniform C_J. With q=elu, integration in x now gives
the positive factor X/(tq) times the integral of G. The remaining
q interval is independent of l, the Jacobian gives 1/(el), and the
modular density is φ(M)/M² throughout. Thus the active sieve primes
have density 1/p for p∤M, and primes dividing M are omitted. Ford's
fundamental lemma bounds the relative gap by exp(-c log E/log w),
where log E/log w=0.02 ell². The reciprocal sums over a,j,r,e and
the log weights cost at most L^O(1), which this gap absorbs. Thus
this smaller true roughness cutoff still gives O_A(X/L^A) for each A.
To obtain the actual C(q) one would also need the sieve up to Y and
the prime subtraction θ(q). The exponent log E/log Y available in
the same error estimate does not absorb these logarithmic losses.

The smaller cutoff gives a signed reduction for both actual
coefficients. Define F*(n) by the last test, taking c_e=μ(e) on
w-rough e and zero otherwise. On its w-rough support this is the
full truncated divisor polynomial, including factors from (w,Y]. Set
 R*(n)=θ(n)+F*(n) 1_{w<P⁻(n)≤Y}.
On the square C=F*-R* exactly, since F=F* 1_{P⁻(n)>Y}.
Define the bilinear packet on these extra coefficients by retaining
the literal M=raj₀ and N=qj₂ and the original (M,N)=1 condition.
This agrees with the original packet on C,C. The mixed proof needs
only pointwise X^o(1) and a harmonic sum of size L^O(1) on the
fixed coefficient; F*,R* both satisfy these by the divisor bound
and the reciprocal sum of the divisor function. They are odd on
their support. In the reverse orientation with q fixed and r=eu,
write m=aj₀eu x and impose m≡2 mod qj₂, taking u invertible there.
This is the same one-interval completion with exponent 0.96.
Imposing oddness where needed amounts to splitting by parity.
Bilinearity gives packet(C,C)=packet(R*,R*)+O_A(X/L^A) on the full
central shell, for the smooth fixed W. Thus the residual expression
only samples primes and numbers with a least prime in (w,Y] in its
two large variables. There is a further restriction: write l=P⁻(n)
in the latter case. Pair each squarefree divisor h coprime to l
with lh. This leaves only h|n, (h,l)=1 and B/l<h≤B in the signed
sum. The pairing also holds for l²|n because higher powers have zero
Möbius weight. Hence every composite in the support has a squarefree
divisor in (B/Y,B] coprime to l. In particular R* vanishes on every
semiprime in the square. If its least prime is in (w,Y], its other
prime exceeds B and only 1 and l enter the cutoff, with opposite signs.
All other composite least-prime ranges give R*=0 by definition.
The signed reduction does not bound the individual semiprime stratum
of the original packet. This identity is for the signed shell as a
whole; a restriction on K_small inside the packet would require
checking the mixed tests again.

One can remove every fixed number of prime factors from the composite
support in this reduction. Let Q=X^0.06 and let P_mid(n) be the
product of the distinct primes dividing n in (w,Y]. Replace F* by
 F♯(n)=log n 1_{P⁻(n)>w}
   (Σ_{e|n,e≤B,P⁻(e)>Y} μ(e)) (Σ_{l|P_mid(n),l≤Q} μ(l)).
Each divisor el≤BQ has a unique split between the two disjoint prime
ranges, so its coefficient has absolute value at most one. Use level
E=X^0.01 for the sieve at w. In the previous completion the
combined extra divisor bound is BQE=X^0.075. To keep the saving,
sum the number of u intervals as O(1+X^0.02/h) for a combined
divisor h: the length of the u interval is O(X^0.61/h). There are
at most τ(h)^O(1)=X^o(1) possible splittings including the sieve
divisor. Thus the completion errors cost
 X^(0.61+0.305+o(1)) (X^0.075+X^0.02 log X)=X^(0.99+o(1)).
The sieve parameter log E/log w=0.01 ell² still absorbs every fixed
logarithmic loss. The argument applies in both orientations, with
the same harmonic-norm requirement on the fixed coefficient.

Now set R♯=θ+F♯ 1_{w<P⁻≤Y}. We still have C=F♯-R♯, since
F♯=F on Y-rough numbers. If 1<P_mid(n)≤Q the second sum in F♯
equals Σ_{l|P_mid(n)}μ(l)=0. Therefore, uniformly in the upper
endpoint S of the actual central shell,
 packet(C,C)=packet(R♯,R♯)+O_A(X/L^A),
and every composite in the support of R♯ has P_mid(n)>X^0.06.
It has more than 0.06 log X/log Y distinct medium prime factors,
a quantity tending to infinity. The prime-prime term and the terms
with such composites are still unevaluated. Counting this exceptional
support by its relative density alone gives no requisite log saving.

3. A simple obstruction to using the original cofactor sieve here.
If XH<rq≤2XH and MN≤2XH then aj=MN/(rq)<2. Only a=j=1 remains.
Consequently the shell can remove every nontrivial cofactor sieve
term for an entire subregion. The estimates in part 1 still allow
the middle range ell/4<K_small<40ell. Part 2 controls the polynomial
model in that range, while the original C(q) correlation remains open.

Analytic inputs: Ford, Sieve Methods, Theorem 3.6,
https://ford126.web.illinois.edu/sieve2023.pdf ; the modular-hyperbola
completion used earlier, Shparlinski, Theorem 13,
https://arxiv.org/pdf/1103.2879 .
-/

/-
### Exceptional composites on the fixed block

Keep the preceding smooth fixed block and the literal shell
1/2≤s=MN/(XH)≤S≤2. Write L=log X, ell=log L, Q=X^0.06,
w=X^(1/ell²), V₀=L/log Y, and P_mid for the squarefree product
of primes in (w,Y] dividing its argument. The exceptional coefficient
is R♯-θ as defined above. The following are analytic arguments.

**A range on the whole shell, including the diagonal.** Put
z=X^(1/ell), so w<z<Y for all sufficiently large X. In either
coordinate the contribution from the actual exceptional coefficient
restricted to P⁻(n)≤z is O_A(X/L^A) for every fixed A, against
R♯, θ or the exceptional coefficient in the other coordinate.
To see this, let D(n) be the product of the two divisor polynomials
in F♯, including log n. On that range the exceptional coefficient
is exactly D(n)(1_{P⁻(n)>w}-1_{P⁻(n)>z}). The mixed test for
the first term was proved above. Repeat it at z for the second,
discarding polynomial divisors that are not z-rough (they cannot
divide a surviving n). The completion budget BQE=X^0.075 is
unchanged. With E=X^0.01 the dimension-one fundamental lemma has
sieve parameter 0.01 ell. Its relative error is at most
exp(-(1+o(1))sieve_parameter·log(sieve_parameter)), by Ford,
Theorem 3.6. This beats L^(-A) for every A and absorbs the previous
fixed log losses. The proof applies also when the fixed coefficient
has a least-prime cutoff, so bilinearity discards the union of both
low least-prime ranges without charging their intersection twice.

**An off-diagonal case with signed cancellation.** Fix γ,η>0. The
part in which q is exceptional, q≥r X^γ and P_mid(q)≥X^(1/5+η)
is O_A(X/L^A) for every fixed A. The coefficient at r can be R♯,
its composite part, or θ. Interchanging the two coordinates gives
the corresponding result when r is the larger variable. All cutoffs
here are on the given packet and use its original value of Y.

First discard a repeated prime >w in q. This costs O_A(X/L^A) after
Poisson inversion: the affected neighbor is divisible by a square
p² with p>w, and there are O(Z/w+sqrt Z) such positions up to Z.
Cauchy–Schwarz and fixed divisor-function moments bound the total
cost on physical dyadic scales; multiply by the uniform Schwartz
bound as before. This also permits extending a separated model back
to nonsquarefree q provided it is w-rough and divisor-bounded.

Choose 0<σ<min(η,γ/10,1/1000), T=X^(1/5+σ). Expand a summand of
R♯(q)-θ(q), with medium divisor l≤Q and Y-rough divisor e≤B.
Start v'=l and adjoin the remaining medium primes of q in increasing
order until v'≥T. The hypothesis ensures a unique stopping point and
T≤v'≤TY. Write q=u v'. All prime divisors of v' are medium and e|u.
Conversely the boundary prime p=P⁺(v'/l) satisfies v'/p<T and
p<P⁻(u), with P⁻(1)=∞. These conditions recover the construction on
squarefree inputs. Separation costs at most X^o(1): the order test
on the two integer primes has a Fourier expansion of L¹ norm O(log X)
on a cyclic group longer than twice their range. The sharp cut on
P_mid(q)=v' P_mid(u) and the size cuts separate by Fourier inversion
in logarithms. An integer product cut can be placed between successive
integers, and a ratio cut between successive admissible rationals,
whose spacing for these denominators is at least X^(-O(1)). Smoothing
within those gaps costs O(log X) in transform norm. The coefficients
on u and v' after summing e or l are divisor-bounded. Both stay
w-rough in the extension. Smooth functions of logarithms on dyadic
blocks, including g_s(m/X), have bounded transform norm up to log
powers, by bounded derivatives; the Schwartz majorant permits extra
decay on the large physical scales.

Use Pascadi's Proposition 6.3 on the three factors u, j₂ v' and
the free signed cofactor (m-2)/(q j₂), with modulus r a j₀. Take
the two signs separately for the progression estimate. An even
modulus has exactly one factor 2; the cofactor is then even and
division by 2 gives the shift ±1 on the odd modulus. For the reverse
orientation use modulus q j₂ and absorb a j₀ into the factor from r.
All factors from a,j are X^o(1), and the shifts are fixed.
For |m| on scale X, let α=log r/L. The exponents for the three
lengths M₁,N₁,L₁ and modulus R, up to o(1), are respectively
  1-α-σ,  1/5+σ,  α-1/5,  α.
Indeed the actual shell gives log(rq)/L=6/5+o(1), so
6/5-2α≥γ-o(1). The proposition requires, with fixed positive
margins, N₁≫1, N₁L₁<X^(2/3), L₁<M₁<R<N₁L₁,
N₁²L₁³<XR and N₁^(7-4θ)L₁^(4-θ)<X^(2-2θ)R^(2+θ), θ=7/32.
These follow by direct substitution; off_diagonal_convolution_exponents
checks the limiting inequalities. The compact range and γ give fixed
margins also for X^(1-d₀)≤|m|≤X^(1+d₀) with sufficiently small
fixed d₀>0. Outside this interval use divisor bounds and Schwartz
decay. On dyadic scales Z inside it use x≈Z in the proposition;
its O(x^(1-δ)) error summed with rapid decay is power-saving vs X.
The X^o(1) coefficient bounds, dyadic choices, auxiliary moduli and
Fourier separations fit into this saving.

For precision about the character terms subtracted in the proposition,
reinsert the original smooth kernel and sum in the free cofactor k for
each fixed u,v',r and each auxiliary choice. On any dyadic k interval a
nonprincipal primitive character of conductor ≤x^ε has partial sums
O(x^ε); enforcing coprimality with the modulus costs τ(R_mod). Smooth
partial summation preserves this bound up to log powers. There are at
most x^(2ε) small characters per modulus, and the factor 1/φ(R_mod)
cancels the length cost of summing the fixed r. Thus the discrepancy
from these terms and the principal coprimality roundoff is at most
X^(0.61+O(ε)+o(1)), taking ε sufficiently small. The principal
continuous density is identical on the two signs. Its full integral
in k vanishes by the affine mean-zero lemma. Restoring the tails to
that principal integral costs O(X^(1-d₀+o(1))) at the lower endpoint
and an arbitrarily small error at the upper endpoint by rapid decay.
This proves the off-diagonal assertion. In particular it does not
require an independence assumption on the prime factors of q.

More generally, the extracted product may use primes above Y as
well. For a fixed gap γ choose 0<σ,ρ<min(γ/30,1/3000).
It suffices that the product of the distinct primes ≤X^ρ in the
exceptional q be at least X^(1/5+σ). Start the construction with
v'=el (≤X^0.065), and adjoin the remaining primes of q in increasing
order to reach T. The product hypothesis forces the last prime to
be ≤X^ρ; hence T≤v'≤T X^ρ. The sums over both e and l are now
in the coefficient of v'. Enforce the boundary by
p=P⁺(v'/(el))<P⁻(u) and v'/p<T. On squarefree q the product test for
primes ≤X^ρ separates into the product for v' times that for u.
The same separation holds for P_mid and for the least-prime test.
Retain the w-roughness indicators on both coordinates when extending
off the squarefree support. The exponent n for N₁ now lies between
1/5+σ and 1/5+σ+ρ, with the corresponding decrease for M₁.
Every inequality still has fixed slack, using 2(σ+ρ)<γ. This gives
the same signed bound and includes composites whose medium factors
alone supply less than X^(1/5).

**A lower bound on the actual double-exceptional absolute mass.**
On the full central shell S=2, for any nonzero fixed smooth W as above,
even a subfamily with a=j=1 has absolute physical contribution at least
  X L exp(-O(V₀ log V₀)) = X L^(1-o(1)).
Here absolute values are taken after Poisson inversion, before summing
the witnesses. The statement gives no lower bound for their signed sum.

Fix s₀ strictly between 1 and 2. Since f tends in L¹ to the interval
indicator, g_s tends uniformly there to the inverse transform of
the limiting product. At s₀ this is a nonzero entire function
of its physical argument: the transform of the interval has isolated
zeros and W is smooth and nonzero. Choose fixed small positive
intervals around s₀ and a physical argument where |g_s| is bounded
below uniformly for large X. On this product range XH<rq<2XH,
the actual shell forces a=j=1.

Take k=ceil(0.06 V₀)+2 and I=(Q^(1/k),Q^(1/(k-1))]. Then I⊂(w,Y]
eventually and its prime reciprocal sum is ≫1/k by the prime number
theorem with its classical remainder. The product P of k distinct
primes in I exceeds Q, but every proper divisor is ≤Q and
P≤X^(0.06+o(1)). Its cutoff sum is exactly -μ(P), verified by
single_omitted_divisor. The sum of 1/P over such products is at
least exp(-O(k log k)): choose the primes in order and divide by k!;
deleting up to 2k previously used primes removes o(1/k) reciprocal
mass since the lower endpoint is exponentially large in L/k.
In a dyadic block r≈R in [X^0.598,X^0.602] take r=Pp with prime
p≈R/P>B. The representation is unique and the prime number theorem
gives ≫(R/L)exp(-O(k log k)) such r, with R♯(r)=-μ(P) log r.

Fix r, take a second product P' of k primes from I coprime to r,
and write q=P'z. Impose P⁻(z)>B; then R♯(q)=-μ(P') log q and the
choice of P' is unique. Count positive x,z satisfying
  P'zx ≡ -2 mod r,   m=2+P'zx.
Use short fixed relative intervals z≈XH/(rP') and x≈r/H, chosen so
that both rq/(XH) and m/X remain in the selected intervals. These
q lie inside the original exponent square. Before sieving z, the
area is ≍X/P'. For squarefree d|z coprime to r, substitute z=dt.
The modular-hyperbola rectangle theorem gives the main area scaled by
φ(r)/(d r²) with error O(X^(0.301+o(1))). Both dimension lengths
are below r here; d sharing a prime with r gives no solutions.
The one-dimensional lower linear sieve at level X^0.015 gives a
positive proportion of the local product at B=X^0.005 (s=3>2).
The active primes have density 1/p; omitting primes of r only improves
the lower product, and φ(r)/r≫1 for this rough r. Thus after summing
P', the main lower bound per r is
  ≫ X/(rL) exp(-O(k log k)).
All the progression errors together cost at most
X^(0.301+0.015+0.06+o(1)), below the main term since r≤X^0.602.
There is at most one compatible x in the physical window for each
r,q since rq≫X. Multiply by the two log weights and the lower
bound for |g_s|. Summing r over ≫L dyadic blocks proves the claim.
Since k log k=o(log L), this absolute mass is larger than X. The
explicit P and P' in this construction are only X^(0.06+o(1));
the off-diagonal estimate above does not cover them.

Analytic inputs include A. Pascadi, On the exponents of distribution
of primes and smooth numbers, Proposition 6.3,
https://arxiv.org/html/2505.00653v1 ; the modular-hyperbola rectangle
estimate and the dimension-one lower linear sieve at s=3, as in Ford,
https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf .
-/

/-
Signed cancellation on a family of products just above Q

Use the transformed R♯ weights and the same nonzero real smooth
frequency test with support 1≤|b|/H≤2. For a complex physical test
take a fixed real projection when measuring its two signs. Write
V=L/log Y, k=ceil(0.06 V)+2 and I₀=(Q^(1/k),Q^(1/(k-1))].
Let I be a subinterval of I₀. Let A consist of all products of k
distinct primes in I, and put σ=Σ_{P∈A}1/P. Every such P exceeds Q,
every proper divisor is ≤Q, and P≤X^(0.06+o(1)).

First use the part XH<rq≤2XH of the fixed central shell with S=2.
Only a=j=1 occurs. Impose P_mid(r),P_mid(q)∈A on BOTH exceptional
coordinates. Keep all their actual Y-rough complementary coefficients.
For this signed sum the following uniform upper bound holds:
   O(X L σ² V⁴ exp(-cV)) + O(X^(0.995+o(1))).
The estimate applies over the entire exponent square. It does not put
an absolute value on a whole physical dyadic block before integrating
the continuous main term in the free cofactor.

To prove it, ignore square factors p² of r or q with p>w, at total
cost O_A(X/L^A) by the previous square-divisor bound. More precisely
this cost is O(X L^C/sqrt(w)) for a fixed C, plus a fixed power-saving
tail, and must be added to the displayed two-term upper bound if those
squares are included. The fixed power-saving tail can be taken ≤
X^0.995: sum over |m|≤X^1.01 on dyadic intervals with Schwartz decay
and the divisor bound for the square-count tail O(sqrt(|m|)). One
only needs to drop repeated *medium* primes when making the following
identification; powers in the Y-rough complementary factors are allowed.
Write q=P'z with P'∈A and z Y-rough. Then
 R♯(q)=-μ(P') log(q) Σ_{e|z,e≤B} μ(e).
Keep only Y-rough e in this expression. Define r=Pz₁ analogously.
The sign -μ(P') follows from the single omitted divisor identity.

Fix r,P',e. In the congruence P'z x≡-2 mod r put z=ed u for each
extra sieve divisor d at level X^0.015 supported on primes ≤Y.
If (P'e,r)>1 the term is empty. Omitting the primes of r in
the sieve is exact since r is odd. Complete the modular hyperbola
in the signed cofactor x and u; the resulting density is φ(r)/r².
The u interval has length O(X^0.61/P')<r, and |x|≤X^0.42 suffices
by Schwartz decay. The variable q is clipped to the original square
and product shell. Partial summation with log q and g_s((2+q x)/X)
costs only log powers, as in the fixed-block mixed estimate. At
each q, integration over the full x-line kills the upper-polynomial
main term. Taking both signs of x here is essential.

The absolute upper-minus-lower sieve gap can instead be tested against
C_J(1+(m/X)²)^(-J), with uniformly bounded integral. Integration in
x now gives O(X/q). The shell clips q to a bounded-ratio interval,
giving a reciprocal integral O(1). The local gap at sieve parameter
0.015 V is O(exp(-cV)) times the ordinary roughness product. Omitting
primes of r causes no loss since
 (φ(r)/r) ∏_{p≤Y,p∤r}(1-1/p) ≤ ∏_{p≤Y}(1-1/p).
Summing the positive area bound over P' and e, including log q, costs
 O((X/r) σ V² exp(-cV)).
Indeed Σ_{e≤B,Y-rough}1/e ≪ V and L/log Y=V. On any dyadic r
block, Σ |R♯(r)|/r ≪ σ V² on the indicated support: expand e|z₁,
sieve z₁/e at Y on its bounded-ratio interval, then sum 1/(Pe).
There are O(L) dyadic blocks. All completion errors, including the
positive-gap test, cost X^(0.61+0.305+0.06+0.005+0.015+o(1)).
This proves the estimate. Ford's Theorem 3.6 supplies the sieve
gap, and signed_sieve_gap formalizes the elementary signed comparison.

For I=I₀ the previous lower construction gives mass ≫XLσ² on
each sign of an appropriate real projection. To see both signs,
use that the limiting kernel is nonzero with mean zero, and choose
small intervals on the real line of opposite sign, treating negative
m by reflection. Use a fixed s₀∈(1,2), and shrink its neighborhood
so these signs persist. Requiring z₁ prime and z B-rough gives
subsets of the family just bounded. Removing primes of r from the
choices for P' loses a negligible relative fraction of σ (only k
medium primes of r, each with inverse ≤Y^(-0.7)). Hence the signed
sum is o(its absolute mass) for this broad family. The resulting
upper bound for the broad family is still too large for o(X).

There is also a full-exponent-square instance with signed o(X) and
each sign larger than X. Set σ₀=L^(-1/2) V^5,
 t=(k! σ₀)^(1/k), A₀=(0.06V+1/4)/k, I=(Y^A₀,Y^(A₀ exp(t))].
Here kt→0 and I⊂I₀ eventually. The prime reciprocal sum on I is
t(1+o(1/k)) by the quantitative prime number theorem. Its endpoint
error exp(-c sqrt(log(Y^A₀))) is negligible compared with t/k.
Deleting repeated primes in the k-fold product costs a relative
O(k² Y^(-0.7)/t)=o(1), so σ=(1+o(1))σ₀. The same estimate permits
excluding the k prime divisors from the other coordinate in the lower
bound. The signed upper bound becomes O(X V^14 exp(-cV))+o(X);
each sign has mass ≫X V^10. Thus absolute estimates cannot establish
this instance. I is an explicit extra restriction on the prime factors.
The o(X) bound is for the full Y-rough complements, and does not
assert it for the smaller B-rough-only subfamily used for the lower
bound. Nor can a support cutoff be carried back through the earlier
unlocalized C,C to R♯,R♯ identity.

With the same prime sets there is a quantitative tradeoff for
auxiliary moduli. For any subcollection of a,j and root assignments
let D_aux be the sum of 1/(aj) over it. Use every rq allowed by
the actual shell for each of those choices. The signed upper bound
above becomes O(X L σ² V⁴ D_aux exp(-cV)) with the same completion
and square error. Indeed the compound modulus is M=r a j₀ and the
free cofactor step is j₂ q. The integrated gap now gains 1/(aj)
since j₀j₂=j. Primes of M omitted by the sieve are absorbed exactly
as before by φ(M)/M. If 2|M then q is odd and the free cofactor
is even; parity splitting changes the density by at most a constant.
All auxiliary choices together are X^o(1) in the completion error.
For square omissions bound the total multiplicity per m by products
of fixed divisor-function powers for the two neighbors. In particular
the instance σ~L^(-1/2)V⁵ continues to give o(X) for collections
with D_aux≤exp(o(V)); this includes aj≤exp(exp(sqrt V)) since such
a are 1 eventually and Σ_{j≤K}2^ω(j)/j ≪ (1+log K)^2. For all
moduli one has D_aux≪sqrt(v)(log Y)^2. The same construction with
σ₀=L^(-3/2)V⁵ thus gives o(X) for the entire actual shell, uniformly
in S. The lower bound ≫XV^10 for each sign applies to the first
choice of σ₀ at a=j=1; we have not proved it for this thinner choice.

A one-coordinate result uses the literal layer Q<P_mid(q)≤2Q
and makes no restriction on the other exceptional prime factors.
Assume the primes of P_mid(q) all exceed sqrt(Y). For a=j=1
the signed contribution against the FULL opposite R♯ is o(X).
First write R♯(r)=F♯(r)-C(r); the earlier mixed completion kills
F♯ against the q weight with its mask held fixed. For C one has
Σ|C(r)|/r ≪ L V². The squarefree products P' now run through a
fixed-ratio interval (Q,2Q]; the one-dimensional upper sieve gives
Σ_{P'}1/P' ≪ 1/log Y = V/L using the lower prime cutoff sqrt(Y).
Every proper divisor is ≤Q. Repeat the Y-rough-complement proof,
with |μ(P')|≤1 in place of a constant sign. Its area gap is now
≪ X V⁵ exp(-cV), and the completion exponents are unchanged.
Inserting D_aux multiplies this gap by at most D_aux, so the same
reasoning works for D_aux≤exp(o(V)). This handles all factorizations
in that layer satisfying the lower prime cutoff.

For completeness there is a bound on the literal thin layers over
ALL auxiliary moduli, without a special interval for the primes.
Let δ≥L^(-C) for fixed C, δ≤1, and require Q<P_mid≤(1+δ)Q in
one or both R♯ coordinates. With h=P_mid all proper divisors are
≤Q, so the medium polynomial has absolute value 1 and h divides
the coordinate. The available h have reciprocal sum ≪δ/log w,
by a one-dimensional upper sieve on this power-length interval.
On a primitive cofactor line the marked divisibility modulus is he
with e≤B and (h,e)=1. For an unmarked R♯ use its two divisor sums
with combined modulus ≤BQ, also majorizing θ by the unit-divisor
term. The two moduli together cost at most O((BQ)^2); the remaining
length ≫X^0.03 permits the two-form upper sieve at w. Its cost per
line after reciprocal summations and the log weights is
 O((R/k') L^o(1) (δ/L)^b),
where k' is the positive cofactor of q and b=1 or 2 is the number
of marked coordinates. Primes dividing the line coefficients cost
at most a power of log log X as before. For fixed a,j₀,j₂ there are
O(L) rectangles, with a j₀|d', j₂|k' on the cofactors; their counts
give the harmonic factor 1/(a j). The remaining sum over a,j and root
choices costs L^(2+o(1)). Thus the absolute physical sums are bounded
by X L^(3-b+o(1)) δ^b uniformly in the prefix S. In particular the
two-coordinate layer of relative width L^(-1/2-ε) is o(X); with one
coordinate a relative width L^(-2-ε) suffices. Neither estimate proves
the unrestricted signed threshold claim.
-/

/-
Two sieve gaps at the original cutoff

On a dyadic rectangle let A,B be the marked coefficients of the
preceding near-Q families, with harmonic masses σ_r,σ_q for the
allowed medium products P,P'. In particular we may instead take all
squarefree (w,Y]-smooth products in (Q,Q(1+Δ)] for Δ≤1. All their
proper divisors are then ≤Q. Drop repeated medium primes at the
previous O_A(X/L^A) cost. Arithmetic weights can still be summed as
divisor polynomials on inputs where the true sieve has been relaxed:
if a marked P is no longer unique, sum over all admissible P|n.
The resulting multiplicities are bounded by fixed divisor powers.

Replace each complementary Y-rough indicator separately by an upper
sieve. Terms with an upper polynomial in EITHER coordinate have a
zero continuous main term by completion, since the other coordinate
is held fixed. Explicitly IJ=I'J+IJ'-I'J'+(I'-I)(J'-J) for the
indicators and their upper sieves (two_sieve_errors). Majorize the
last product by the two positive upper-minus-lower gaps, and test
with a uniform Schwartz envelope. As in the one-sided proof, fixing
r gives O(X σ_q V² ε_q/(r aj)), where ε_q is the relative sieve gap.
The bound is uniform even after the r sieve has been relaxed: the
factor φ(M)/M absorbs the missing local factors of M. On the r dyadic
interval the harmonic mass of the remaining positive gap, including
the absolute divisor and log weights, is O(σ_r V² ε_r) plus a
power-saving error. To check this, set r=P e n in its interval,
e≤B Y-rough; the sieve on n has ordinary density 1/p. Counting
multiples for either sieve gives an endpoint error O(E_r) per P,e;
after harmonic normalization the total is ≪X^(0.06+0.005+log_X(E_r)
-0.59+o(1)). Keep oddness explicitly on the relaxed coordinates.

For fixed a,j let α,β be the dyadic exponents of r,q. The central
shell has α+β=1.2+o(1). For a fixed small margin h>0 take
 log_X E_q=1-1.5α-0.065-h,  log_X E_r=1-1.5β-0.065-h.
They are positive uniformly. Each mixed completion sums the Weil
cost on the fixed coordinate and at most X^(0.065+o(1)) marked and
Möbius divisor choices, followed by its own sieve level. Intervals
for the other large factor after division by P' or P are shorter than
the modulus. This costs O(X^(1-h+o(1))) including polynomial weights
on the fixed coordinate; the two sieve levels are never multiplied
in this completion error. Their exponents sum to 0.07-2h+o(1).
Ford's Theorem 3.6 has relative error exp(-(1+o(1))s log s) for
s=log E/log Y tending to infinity. Consequently, for any fixed
c<0.07, the signed bound, at the original v, is
 O(X L D_aux σ_rσ_q V⁴ exp(-c V log V))+O_A(X/L^A).
Here D_aux sums reciprocal weights 1/(aj) over the retained terms;
for each r dyadic block only O(1) q blocks meet the product condition.
The polynomial log losses in completion are absorbed by the fixed
power margin. The bound uses the full product of the two gap factors.

This extends the preceding large-cancellation example: choose the
narrow interval as before, now with Lσ²=exp(0.06 V log V) and a=j=1.
This choice is attainable by the same PNT calculation because
V log V=o(log L) for the original parameters. Each sign has magnitude
at least a constant times X exp(0.06 V log V), whereas the signed
sum is o(X) on XH<rq≤2XH. On the broad I₀ family the displayed
bound still leaves a factor of L^(1-o(1)) relative to X.

An estimate for a complete layer does not require a selected prime
interval. Let M(t) sum 1/n on t<n≤(1+Δ)t for squarefree n with all
primes in (w,Y]. Multiplying by log t and marking a prime divisor gives
 M(t) ≤ (log t)⁻¹ Σ_{w<p≤Y} (log p)/p M(t/p).
For t=Q=X^0.06 iterate J=floor(0.06V-sqrt V) times. All remaining
arguments are ≥Y^sqrt(V). The elementary upper sieve on each final
interval gives O(Δ/log w) provided Δ≥L^(-C) for fixed C. The numerator
at each step is ≤(1+o(1))log Y by Mertens, and the denominators are
at least (0.06V-i)log Y after i steps. The resulting falling factorial
gives σ≤(Δ/log w) exp(-(0.06+o(1))V log V). Inserting this on both
sides and D_aux≪sqrt(v)(log Y)^2 proves o(X) over ALL auxiliary moduli
and the whole central shell, for example at the relative width
 Δ=L^(-1/2) (log L)^(-2) exp(0.08 V log V).
Indeed the net exponential exponent is 0.16-0.12-c<0 for c>0.04;
the remaining factors polynomial in v,V are absorbed. On restricting
all marked primes to (sqrt(Y),Y], the base upper sieve costs O(Δ/log Y)
and the factor (log L)^(-2) can be omitted from this example.
-/

/-
Sharp nonzero frequency intervals on the full square

Fix any interval of positive integers b≤X^0.23; negative intervals
follow by conjugation for real weights. Use the full square without
restricting MN/(XH). Denote the literal Poisson packet by Π(A,B).
We give the details because a Schwartz inverse kernel cannot simply
be assumed for a growing interval with sharp edges.

First consider a test log q Σ_{h|q,h≤X^0.075} c_h on the q side,
|c_h|≤τ(h)^O(1). Its signed packet is O(X^(0.992+o(1))) when the
fixed coefficient at r is X^o(1), with all auxiliary choices X^o(1).
The same estimate holds with the variables reversed. Write q=h u,
N=t h u, t=j₂, M=r a j₀. Keep (t h,M)=1 and (u,M)=1. Reciprocity
changes the inverse phase to
 e(2b/(MN)) e(-2b (t h)⁻¹ u⁻¹/M).
For u in an interval, completion and the Weil bound for the (possibly
composite) modulus M give O(M^(1/2+o(1)) (b,M)^(1/2)(1+P/(hM))),
where q≍P. Indeed the complete sums are Kloosterman sums with one
argument -2b(th)⁻¹ modulo M; the Fourier coefficients of a length
≤M interval have normalized L¹ norm O(log M). This includes the
zero completion frequency. Extra oddness when M is odd can be
imposed by subtracting the even progression; if M is even it is
already forced. Constant factors at 2 have no effect on the bound.
Partial summation inserts the Fourier weight at cost O(X/(MtP))
times log powers since |ξ f̂'(ξ)|≪1. The small reciprocity phase
has bounded logarithmic derivative in this range.

On each dyadic modulus block discard |b|>C (MtP/X) X^0.002 at
arbitrary power saving: f's smooth transitions have width X^(-0.001)
and repeated integration by parts absorbs all polynomial counts.
The upper endpoint in this discard can be constant on each block.
Summing (b,M)^(1/2) up to T costs ≤T τ(M) by grouping divisors.
Thus the Fourier prefactor times the frequency sum costs X^(0.002+o(1)).
Summing the u-interval count over h costs X^(0.075+o(1)) since the
additional term is at most X^0.02 Σ1/h. Finally r and its Weil
cost contribute X^(0.61+0.305+o(1)). In the reverse orientation
the original inverse phase is already a reciprocal of the variable
modulo the fixed N. The use of b≠0 is essential.

For an additional true roughness condition at cutoff z, use upper
and lower sieves at E=X^0.01. For F♯ the original coefficient
has combined divisor budget BQ=X^0.065, so multiplying by E fits
the polynomial test. For F the original budget is only B=X^0.005.
Keep only z-rough divisors in the pre-sieve test, since the others
do not occur on the true support. The signed upper test is handled
as above. The sieve gap requires a positive bound in physical space.
Extend the sharp b indicator to a real function by taking its interval
with half-integer endpoints and convolving with a smooth bump of
integral one supported in (-1/4,1/4). This changes no integer b.
If J₀ is the number of integers in the interval, the inverse Fourier
transform of the extension is bounded by
 C_A min(J₀,1/|t|)(1+|t|)^(-A).
After rescaling by D₀=MN/X and convolving with f, the physical kernel
on w'=m/X is O(log(2J₀)) for |w'|≤2 and
 O_A(|w'|⁻¹(1+|w'|/D₀)^(-A)) for |w'|>2.
These bounds are uniform over all moduli, D₀≤X^(0.22+o(1)).

On a dyadic |m|≍Z≤X^1.3 the positive gap is bounded using a single
rectangle for each q≍P: enlarge the free cofactor interval to
|x|≪(Z+2)/(tP) using positivity, with u=q/h as above after all
divisor substitutions. Split both intervals into lengths at most M.
The completion error is the previous square-root error times
(1+P/(hM))(1+Z/(tPM)); the kernel envelope contributes at most
O(L min(1,X/Z)). This absorbs the extra x-interval count since
tPM≫X^1.17. The gap polynomial completion errors over all blocks
are O(X^(0.99+o(1))). The density area for each pre-sieve divisor e
is O((Z+2)φ(M)/(t e M²)); the additional sieve divisor gives its
ordinary 1/d density, with primes dividing M omitted. If M is even,
the parity splitting gives the same bound up to a constant. The sieve
gap on this area costs exp(-(1+o(1))s log s), s=log E/log z, times
the roughness product. After the envelope and the reciprocal sums,
the total is O(X L^C exp(-(1+o(1))s log s)) for some fixed C.
Here the opposite coefficient must have harmonic sum ≤L^C in
addition to its pointwise divisor bound. All coefficients used here
satisfy this by fixed divisor moments, as do the sums over the
pre-sieve divisors. Beyond X^1.3 use the envelope's rapid tail and
divisor bounds on m,m-2. This proves the sharp-interval mixed estimate
with arbitrary log saving whenever s log s / log L tends to infinity.

At the ORIGINAL choice of v this applies to F♯ (z=w). Consequently
 Π(C,C)=Π(R♯,R♯)+O_A(X/L^A)
on the full square for every such sharp interval, in particular
X^(1/5)≤|b|≤2X^(1/5), by applying both orientations and bilinearity.
The medium-product exceptions in the original R♯ still need evaluation.

An ALTERNATIVE choice of the sieve parameters in the twin-prime
reduction isolates the actual prime weights on the whole sharp
block. Write ell=log log X, choose v=ell²/4, u=v² instead of
u=log ell, and keep the definitions of y,U,Y and w. Then
 y=w^4,  U=X^(2/ell),  V=L/log Y=(ell/2)(log v)².
Thus w<y<Y, V/ell→∞, and the preceding mixed estimate applies
directly to the actual F with z=Y. Since C=F-θ, we obtain
 Π(C,C)=Π(θ,θ)+O_A(X/L^A)
for every sharp interval 1≤|b|≤X^0.23 as above on the entire
exponent square, with the retuned cofactor sieve used on both sides.
This does not claim that changing the parameters preserves the
numerical value of any one of the old packets.

There is also a direct absolute check on the alternative R♯ exceptions.
Any m with an exceptional r|m or q|m-2 has, on at least one neighbor n,
 ∏_{p|n,p≤Y} p > X^0.06.
Take t=1/log Y. Expanding the t-th power of this squarefree product
and counting multiples gives its total for n≤Z bounded by
 Z ∏_{p≤Y}(1+(p^t-1)/p) ≪ Z.
Indeed p^t-1≤e t log p and Σ_{p≤Y}(log p)/p≪log Y. Markov bounds
the exceptional count by O(Z exp(-0.06V)). Cauchy–Schwarz with
fixed divisor moments for the neighbors bounds the total absolute
arithmetic mass on a physical dyadic block by O(Z L^C exp(-0.03V))
for Z≤X^1.3. All sieve, factor and root multiplicities per m are
bounded by fixed powers of τ(|m|)τ(|m-2|) times L². Neither m=0 nor
m=2 can contribute. Summing with the sharp kernel envelope above
costs O_A(X/L^A) for every A, also with all auxiliary moduli.
This absolute estimate is after physical inversion. At the original
cutoff V/ell→0 and the same density argument is insufficient.

For using the alternate parameters in the earlier twin-prime reductions,
the sizes worth checking are u log(sqrt L)/sqrt L=o(1),
2^u L²/X^(1/u)=o(1), and 2^(O(v))L^C/y=o(1) for fixed C.
All hold because log X dominates every fixed power of ell.
The distribution-level margin U exceeds every fixed power of L;
log U=2L/ell. The reciprocal-weight losses polynomial in v and
log v remain smaller than every fixed power of L, and are absorbed
by exp(-c(log v)²) in the relative cofactor-sieve estimates.
The X^o(1) divisor factors still fit within the fixed power savings
from modular completion. The original outer sieve level
X^(1/sqrt(log v)) has parameter s=V/sqrt(log v), with s log s/V→∞,
so it still absorbs exp(O(V)) after the roughness product cancels
the log weights. The prime–prime contribution itself and the full
Hardy–Littlewood asymptotic have not been estimated by this change.
-/
