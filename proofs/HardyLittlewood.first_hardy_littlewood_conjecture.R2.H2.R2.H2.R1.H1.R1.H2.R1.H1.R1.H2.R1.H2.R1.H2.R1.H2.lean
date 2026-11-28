import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof of H2 for Level-10 Type Ib CRT Reduction

Proves `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2`:
the elementary AP-count and small-`n` (`n + c₁ ≤ U`) remainder bound for `b * d ∣ (n + c₁)`
with `b, d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`.
-/

open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction

private lemma crt_residue {W d c₁ : ℕ} (hcop : Nat.Coprime d W) (r : ZMod W) :
    ∃ a : ZMod (W * d),
      ∀ n : ℕ, ((n : ZMod W) = r ∧ d ∣ (n + c₁)) ↔ (n : ZMod (W * d)) = a := by
  let e : ZMod (W * d) ≃+* ZMod W × ZMod d := ZMod.chineseRemainder hcop.symm
  refine ⟨e.symm (r, -(c₁ : ZMod d)), fun n => ?_⟩
  rw [← e.injective.eq_iff, e.apply_symm_apply]
  have he_nat : e (n : ZMod (W * d)) = ((n : ZMod W), (n : ZMod d)) := by
    rw [map_natCast]
    rfl
  rw [he_nat, Prod.mk.injEq]
  constructor
  · rintro ⟨hnW, hnd⟩
    refine ⟨hnW, ?_⟩
    have h0 : ((n + c₁ : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff (n + c₁) d).mpr hnd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  · rintro ⟨hnW, hnd⟩
    refine ⟨hnW, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hnd, neg_add_cancel]

private lemma card_Ioc_zmod_bounds {M : ℕ} (hM : 0 < M) (a : ZMod M) (x : ℕ) :
    x / M ≤ ((Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)).card ∧
      ((Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)).card ≤ x / M + 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  let b : ℕ := if a.val = 0 then M else a.val
  have hb1 : 1 ≤ b := by
    dsimp [b]
    split_ifs with h
    · omega
    · omega
  have hbM : b ≤ M := by
    dsimp [b]
    split_ifs with h
    · exact le_rfl
    · exact le_of_lt a.val_lt
  have hba : (b : ZMod M) = a := by
    dsimp [b]
    split_ifs with h
    · rw [ZMod.natCast_self]
      have hcast : (a.val : ZMod M) = a := ZMod.natCast_zmod_val a
      rw [h, Nat.cast_zero] at hcast
      exact hcast
    · exact ZMod.natCast_zmod_val a
  have hmod : ∀ n : ℕ, 1 ≤ n → (n : ZMod M) = a → b ≤ n ∧ M ∣ (n - b) := by
    intro n hn1 hna
    have hnb : (n : ZMod M) = (b : ZMod M) := hna.trans hba.symm
    have hrem : n % M = b % M := (ZMod.natCast_eq_natCast_iff' n b M).mp hnb
    have hble : b ≤ n := by
      by_contra hlt
      have hlt : n < b := Nat.lt_of_not_ge hlt
      have hnM : n < M := lt_of_lt_of_le hlt hbM
      have hn_mod : n % M = n := Nat.mod_eq_of_lt hnM
      dsimp [b] at hlt hrem
      split_ifs at hlt hrem with h0
      · rw [Nat.mod_self, hn_mod] at hrem
        omega
      · have hb_mod : a.val % M = a.val := Nat.mod_eq_of_lt a.val_lt
        rw [hb_mod, hn_mod] at hrem
        omega
    refine ⟨hble, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hble, hnb, sub_self]
  by_cases hxb : x < b
  · have hempty : (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hna
      have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have hnx : n ≤ x := (Finset.mem_Ioc.mp hn).2
      have hble : b ≤ n := (hmod n hn1 hna).1
      omega
    have hdiv0 : x / M = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hxb hbM)
    rw [hempty, Finset.card_empty, hdiv0]
    omega
  · have hbx : b ≤ x := Nat.le_of_not_lt hxb
    have hEq : (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a) =
        (Finset.range ((x - b) / M + 1)).image (fun k => b + k * M) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hn0, hnx⟩, hna⟩
        obtain ⟨hble, ⟨k, hk⟩⟩ := hmod n hn0 hna
        rw [Nat.mul_comm] at hk
        refine ⟨k, ?_, ?_⟩
        · have hkm : k * M ≤ x - b := by omega
          have hkle : k ≤ (x - b) / M := (Nat.le_div_iff_mul_le hM).mpr hkm
          omega
        · omega
      · rintro ⟨k, hk, rfl⟩
        have hkm : k * M ≤ x - b := (Nat.le_div_iff_mul_le hM).mp (by omega)
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hba]
    have hinj : Function.Injective (fun k => b + k * M) := by
      intro k₁ k₂ h
      have h1 : k₁ * M = k₂ * M := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_right hM h1
    rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hle1 : (x - b) / M ≤ x / M := Nat.div_le_div_right (Nat.sub_le x b)
    have hle2 : x / M ≤ (x - b) / M + 1 := by
      have hxle : x ≤ (x - b) + M := by omega
      calc
        x / M ≤ ((x - b) + M) / M := Nat.div_le_div_right hxle
        _ = (x - b) / M + 1 := Nat.add_div_right (x - b) hM
    omega

private lemma abs_div_sub_card_le {M c₂ x : ℕ} (hM : 0 < M) (a : ZMod M) :
    |((x + c₂ : ℕ) : ℝ) / (M : ℝ) -
        (((Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)).card : ℝ)| ≤
      1 + (c₂ : ℝ) := by
  set F := (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)
  obtain ⟨hlo, hhi⟩ := card_Ioc_zmod_bounds hM a x
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdiv_lo : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self x M
  have hdiv_hi : (x : ℝ) / (M : ℝ) ≤ ((x / M : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hMpos]
    have hlt : x < (x / M + 1) * M := by
      have := Nat.div_add_mod x M
      have := Nat.mod_lt x hM
      nlinarith
    have hle : (x : ℝ) ≤ (((x / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast hlt.le
    push_cast at hle
    linarith
  have hloR : ((x / M : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hlo
  have hhiR : (F.card : ℝ) ≤ ((x / M : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  have habs1 : |(x : ℝ) / (M : ℝ) - (F.card : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hc2 : (c₂ : ℝ) / (M : ℝ) ≤ (c₂ : ℝ) := div_le_self (by positivity) hM1
  have hsplit : ((x + c₂ : ℕ) : ℝ) / (M : ℝ) - (F.card : ℝ) =
      ((x : ℝ) / (M : ℝ) - (F.card : ℝ)) + (c₂ : ℝ) / (M : ℝ) := by
    push_cast
    ring
  rw [hsplit]
  have hc2_nonneg : 0 ≤ (c₂ : ℝ) / (M : ℝ) := by positivity
  calc
    |((x : ℝ) / (M : ℝ) - (F.card : ℝ)) + (c₂ : ℝ) / (M : ℝ)|
        ≤ |(x : ℝ) / (M : ℝ) - (F.card : ℝ)| + |(c₂ : ℝ) / (M : ℝ)| := abs_add_le _ _
    _ = |(x : ℝ) / (M : ℝ) - (F.card : ℝ)| + (c₂ : ℝ) / (M : ℝ) := by
          rw [abs_of_nonneg hc2_nonneg]
    _ ≤ 1 + (c₂ : ℝ) := by linarith

private lemma exists_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, 0 < d → ∃ m d' : ℕ, d = p ^ m * d' ∧ Nat.Coprime p d' := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases hdvd : p ∣ d
    · obtain ⟨q, rfl⟩ := hdvd
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp at hd
        · exact hq
      have hqlt : q < p * q := lt_mul_of_one_lt_left hqpos hp.one_lt
      obtain ⟨m, d', hqeq, hcop⟩ := ih q hqlt hqpos
      refine ⟨m + 1, d', ?_, hcop⟩
      rw [hqeq, pow_succ']
      ring
    · exact ⟨0, d, by simp, hp.coprime_iff_not_dvd.mpr hdvd⟩

private lemma vonMangoldt_mul_bd_div_totient_le (b d : ℕ) (hd : 0 < d) :
    Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) ≤ 2 * (d : ℝ) * Λ b := by
  by_cases h : IsPrimePow b
  · obtain ⟨p, k, hp_prime, hk, rfl⟩ := h
    have hp : p.Prime := Nat.prime_iff.mpr hp_prime
    obtain ⟨m, d', hd_eq, hcop⟩ := exists_pow_mul_coprime hp d hd
    have hd'pos : 0 < d' := by
      rcases Nat.eq_zero_or_pos d' with rfl | hpos
      · simp at hd_eq; omega
      · exact hpos
    have hbd_eq : p ^ k * d = p ^ (k + m) * d' := by
      rw [hd_eq, pow_add]
      ring
    have hcop_pow : Nat.Coprime (p ^ (k + m)) d' := hcop.pow_left (k + m)
    have htot : (p ^ k * d).totient = p ^ (k + m - 1) * (p - 1) * d'.totient := by
      rw [hbd_eq, Nat.totient_mul hcop_pow, Nat.totient_prime_pow hp (by omega)]
    have htot_pos : 0 < (p ^ k * d).totient :=
      Nat.totient_pos.mpr (Nat.mul_pos (pow_pos hp.pos k) hd)
    have htot_posR : (0 : ℝ) < ((p ^ k * d).totient : ℝ) := by exact_mod_cast htot_pos
    have hle : p ^ k * d ≤ 2 * d * (p ^ k * d).totient := by
      rw [htot, hbd_eq, hd_eq]
      have hpow : p ^ (k + m) = p ^ (k + m - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k + m), pow_succ]
      have hp2 : p ≤ 2 * (p - 1) := by
        have := hp.two_le
        omega
      have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      have hd'tot1 : 1 ≤ d'.totient := Nat.totient_pos.mpr hd'pos
      have h1 : p ^ (k + m) ≤ p ^ (k + m - 1) * (2 * (p - 1)) := by
        rw [hpow]
        exact Nat.mul_le_mul_left _ hp2
      have h2 : p ^ (k + m) * d' ≤ 2 * d' * (p ^ (k + m - 1) * (p - 1)) := by
        calc
          p ^ (k + m) * d' ≤ (p ^ (k + m - 1) * (2 * (p - 1))) * d' := Nat.mul_le_mul_right d' h1
          _ = 2 * d' * (p ^ (k + m - 1) * (p - 1)) := by ring
      have h3 : 2 * d' * (p ^ (k + m - 1) * (p - 1)) ≤
          2 * (p ^ m * d') * (p ^ (k + m - 1) * (p - 1) * d'.totient) := by
        calc
          2 * d' * (p ^ (k + m - 1) * (p - 1))
              = 2 * (1 * d') * (p ^ (k + m - 1) * (p - 1) * 1) := by ring
          _ ≤ 2 * (p ^ m * d') * (p ^ (k + m - 1) * (p - 1) * d'.totient) := by gcongr
      exact le_trans h2 h3
    have hdiv : ((p ^ k * d : ℕ) : ℝ) / ((p ^ k * d).totient : ℝ) ≤ 2 * (d : ℝ) := by
      rw [div_le_iff₀ htot_posR]
      exact_mod_cast hle
    calc
      Λ (p ^ k) * (((p ^ k * d : ℕ) : ℝ) / ((p ^ k * d).totient : ℝ))
          ≤ Λ (p ^ k) * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left hdiv vonMangoldt_nonneg
      _ = 2 * (d : ℝ) * Λ (p ^ k) := by ring
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
    simp

private lemma eventually_u_cube_log_pow_div_lt (C : ℝ) (c₂ k : ℕ) (hC : 0 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      C * (((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ) ^ 3 *
        (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ)) < ε := by
  set M : ℝ := C + 1
  have hMpos : 0 < M := by positivity
  have hlim : Tendsto
      (fun N : ℕ =>
        (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (1 * (((N + c₂ : ℕ) : ℝ) + 2) + 0))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (4 * k) one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N => Nat.le_add_right N c₂) tendsto_id)).atTop_add
        tendsto_const_nhds)
  have hlt := (tendsto_order.mp hlim).2 ((ε / M) ^ 4 / 8192) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop (c₂ + 3)] with N hN hge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log (((N + c₂ : ℕ) : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c₂ + 2))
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
  have hN2 : ((N + c₂ : ℕ) : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (by omega : N + c₂ + 2 ≤ 2 * N)
  have hdiv : (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (((N + c₂ : ℕ) : ℝ) + 2) <
      (ε / M) ^ 4 / 8192 := by
    simpa only [one_mul, add_zero] using hN
  have hpow4 :
      ((((y + 1 : ℕ) : ℝ) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ)) ^ 4) <
        (ε / M) ^ 4 := by
    have h12 : (((y + 1 : ℕ) : ℝ) ^ 12) ≤ (16 * (N : ℝ)) ^ 3 := by
      have hrew : (((y + 1 : ℕ) : ℝ) ^ 12) = ((((y + 1 : ℕ) : ℝ) ^ 4) ^ 3) := by ring
      rw [hrew]
      exact pow_le_pow_left₀ (by positivity) hy4R 3
    have hstep1 :
        ((((y + 1 : ℕ) : ℝ) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ)) ^ 4) ≤
          4096 * ((Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ)) := by
      have hrew :
          ((((y + 1 : ℕ) : ℝ) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ)) ^ 4) =
            (((y + 1 : ℕ) : ℝ) ^ 12) * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ) ^ 4 := by
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 4]
      rw [hrew]
      have hnum : (((y + 1 : ℕ) : ℝ) ^ 12) * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) ≤
          (16 * (N : ℝ)) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      calc
        (((y + 1 : ℕ) : ℝ) ^ 12) * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ) ^ 4
            ≤ (16 * (N : ℝ)) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = 4096 * ((Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ)) := by
              field_simp [hNpos.ne']
              ring
    have hstep2 :
        4096 * ((Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ)) ≤
          8192 * ((Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (((N + c₂ : ℕ) : ℝ) + 2)) := by
      have hle : (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (2 * (N : ℝ)) ≤
          (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (((N + c₂ : ℕ) : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN2
      have hrew : 4096 * ((Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (N : ℝ)) =
          8192 * ((Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ (4 * k) / (2 * (N : ℝ))) := by ring
      rw [hrew]
      linarith
    linarith
  have hlt1 : ((y + 1 : ℕ) : ℝ) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ) < ε / M :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  have hC_le : C ≤ M := by dsimp [M]; linarith
  calc
    C * (((y + 1 : ℕ) : ℝ) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ))
        ≤ M * (((y + 1 : ℕ) : ℝ) ^ 3 * (Real.log (((N + c₂ : ℕ) : ℝ) + 2)) ^ k / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt1 hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro W c₁ c₂ hW r ε hε
  have hWtot_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hW)]
    exact_mod_cast Nat.totient_le W
  have hT1_ev := eventually_u_cube_log_pow_div_lt
    ((W.totient : ℝ) * (2 * (c₂ : ℝ) + 5)) c₂ 1 (by positivity) (ε / 2) (by positivity)
  have hT2_ev := eventually_u_cube_log_pow_div_lt
    (W.totient : ℝ) c₂ 2 (by positivity) (ε / 2) (by positivity)
  filter_upwards [hT1_ev, hT2_ev, eventually_ge_atTop 1] with N hT1N hT2N hN1
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  set L : ℝ := Real.log (((N + c₂ : ℕ) : ℝ) + 2)
  have hL0 : 0 ≤ L :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c₂ + 2))
  have hU_le_N : U ≤ N + 1 := by
    have h1 : Nat.sqrt (Nat.sqrt N) ≤ Nat.sqrt N := Nat.sqrt_le_self _
    have h2 : Nat.sqrt N ≤ N := Nat.sqrt_le_self _
    dsimp [U]
    omega
  have hDcard : (D.card : ℝ) ≤ (U : ℝ) := by
    have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 U).card = U := by
      rw [Nat.card_Icc]
      omega
    exact_mod_cast (h1.trans_eq h2)
  have hΛb_le : ∀ b ∈ D, Λ b ≤ L := by
    intro b hb
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hbU : b ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    have hlog_le : Real.log (b : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast (by omega : b ≤ N + c₂ + 2))
    exact le_trans ArithmeticFunction.vonMangoldt_le_log hlog_le
  have hterm_le : ∀ b ∈ D, ∀ d ∈ D,
      Λ b *
        (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
            |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
              (((Finset.Ioc 0 N).filter
                (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))).card : ℝ)| +
          (W.totient : ℝ) / (W : ℝ) *
            ∑ n ∈ (Finset.Ioc 0 N).filter
                (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁)),
              Λ (n + c₂)) ≤
        (2 * (c₂ : ℝ) + 5) * (U : ℝ) * L + (U : ℝ) * L ^ 2 := by
    intro b hb d hd
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hbd1 : 0 < b * d := Nat.mul_pos hb1 hd1
    have hWbd1 : 0 < W * (b * d) := Nat.mul_pos hW hbd1
    have hcop_bd : Nat.Coprime (b * d) W :=
      (Finset.mem_filter.mp hb).2.mul_left (Finset.mem_filter.mp hd).2
    set F_hi := (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))
    set F_lo := (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁))
    set F_all := (Finset.Ioc 0 N).filter
      (fun n : ℕ => (n : ZMod W) = r ∧ b * d ∣ (n + c₁))
    obtain ⟨a, ha⟩ := crt_residue (c₁ := c₁) hcop_bd r
    have hF_all_eq : F_all = (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod (W * (b * d))) = a) := by
      ext n
      simp only [F_all, Finset.mem_filter]
      exact and_congr_right fun _ => ha n
    have hF_card_eq : F_all.card = F_hi.card + F_lo.card := by
      have hunion : F_all = F_hi ∪ F_lo := by
        ext n
        simp only [F_all, F_hi, F_lo, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hn, hrn, hdvd⟩
          by_cases hlt : U < n + c₁
          · exact Or.inl ⟨hn, hrn, hlt, hdvd⟩
          · exact Or.inr ⟨hn, hrn, Nat.le_of_not_lt hlt, hdvd⟩
        · rintro (⟨hn, hrn, _, hdvd⟩ | ⟨hn, hrn, _, hdvd⟩) <;> exact ⟨hn, hrn, hdvd⟩
      have hdisj : Disjoint F_hi F_lo := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [F_hi, F_lo, Finset.mem_filter] at h1 h2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hF_lo_sub_ap : F_lo ⊆ (Finset.Ioc 0 U).filter (fun n : ℕ => (n : ZMod (W * (b * d))) = a) := by
      intro n hn
      simp only [F_lo, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨hn.1.1, by omega⟩, (ha n).mp ⟨hn.2.1, hn.2.2.2⟩⟩
    have hF_lo_card_ap : (F_lo.card : ℝ) ≤ (U : ℝ) / ((b * d : ℕ) : ℝ) + 1 := by
      have h1 : F_lo.card ≤ ((Finset.Ioc 0 U).filter (fun n : ℕ => (n : ZMod (W * (b * d))) = a)).card :=
        Finset.card_le_card hF_lo_sub_ap
      have h2 := (card_Ioc_zmod_bounds hWbd1 a U).2
      have h3 : (F_lo.card : ℝ) ≤ ((U / (W * (b * d)) : ℕ) : ℝ) + 1 := by
        exact_mod_cast le_trans h1 h2
      have hdiv_le : ((U / (W * (b * d)) : ℕ) : ℝ) ≤ (U : ℝ) / ((W * (b * d) : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hWbd1)]
        exact_mod_cast Nat.div_mul_le_self U (W * (b * d))
      have hWbd_ge : ((b * d : ℕ) : ℝ) ≤ ((W * (b * d) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (b * d) hW
      have hdiv_le2 : (U : ℝ) / ((W * (b * d) : ℕ) : ℝ) ≤ (U : ℝ) / ((b * d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hbd1) hWbd_ge
      linarith
    have habs_hi :
        |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ)| ≤
          (2 + (c₂ : ℝ)) + (U : ℝ) / ((b * d : ℕ) : ℝ) := by
      have hrew :
          ((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ) =
            (((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_all.card : ℝ)) + (F_lo.card : ℝ) := by
        have hcast : (F_all.card : ℝ) = (F_hi.card : ℝ) + (F_lo.card : ℝ) := by
          exact_mod_cast hF_card_eq
        linarith
      rw [hrew]
      have habs_all : |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_all.card : ℝ)| ≤
          1 + (c₂ : ℝ) := by
        rw [hF_all_eq]
        exact abs_div_sub_card_le hWbd1 a
      calc
        |(((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_all.card : ℝ)) + (F_lo.card : ℝ)|
            ≤ |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_all.card : ℝ)| + |(F_lo.card : ℝ)| :=
              abs_add_le _ _
        _ = |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_all.card : ℝ)| + (F_lo.card : ℝ) := by
              rw [abs_of_nonneg (a := (F_lo.card : ℝ)) (Nat.cast_nonneg F_lo.card)]
        _ ≤ (1 + (c₂ : ℝ)) + ((U : ℝ) / ((b * d : ℕ) : ℝ) + 1) := by linarith
        _ = (2 + (c₂ : ℝ)) + (U : ℝ) / ((b * d : ℕ) : ℝ) := by ring
    have hbd_tot_ratio :
        Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) ≤ 2 * (U : ℝ) * Λ b := by
      have hdU_R : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hdU
      calc
        Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))
            ≤ 2 * (d : ℝ) * Λ b := vonMangoldt_mul_bd_div_totient_le b d hd1
        _ ≤ 2 * (U : ℝ) * Λ b := by
              have h1 : 2 * (d : ℝ) ≤ 2 * (U : ℝ) := by linarith
              exact mul_le_mul_of_nonneg_right h1 (vonMangoldt_nonneg (n := b))
    have hpart1 :
        Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
            |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ)|) ≤
          (2 * (c₂ : ℝ) + 5) * (U : ℝ) * L := by
      have hbdtot1 : (1 : ℝ) ≤ ((b * d).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hbd1
      have hbd0 : ((b * d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hbd1.ne'
      have hUdiv : ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) * ((U : ℝ) / ((b * d : ℕ) : ℝ)) ≤ (U : ℝ) := by
        have hrew : ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) * ((U : ℝ) / ((b * d : ℕ) : ℝ)) =
            (U : ℝ) / ((b * d).totient : ℝ) := by
          field_simp [hbd0]
        rw [hrew]
        exact div_le_self (by positivity) hbdtot1
      calc
        Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
            |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) - (F_hi.card : ℝ)|)
            ≤ Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                ((2 + (c₂ : ℝ)) + (U : ℝ) / ((b * d : ℕ) : ℝ))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left habs_hi (by positivity)) (vonMangoldt_nonneg (n := b))
        _ = (Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))) * (2 + (c₂ : ℝ)) +
              Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) * ((U : ℝ) / ((b * d : ℕ) : ℝ))) := by
              ring
        _ ≤ (2 * (U : ℝ) * Λ b) * (2 + (c₂ : ℝ)) + Λ b * (U : ℝ) :=
              add_le_add
                (mul_le_mul_of_nonneg_right hbd_tot_ratio (by positivity : 0 ≤ 2 + (c₂ : ℝ)))
                (mul_le_mul_of_nonneg_left hUdiv (vonMangoldt_nonneg (n := b)))
        _ = (2 * (c₂ : ℝ) + 5) * (U : ℝ) * Λ b := by ring
        _ ≤ (2 * (c₂ : ℝ) + 5) * (U : ℝ) * L :=
              mul_le_mul_of_nonneg_left (hΛb_le b hb) (by positivity)
    have hpart2 :
        Λ b * ((W.totient : ℝ) / (W : ℝ) * ∑ n ∈ F_lo, Λ (n + c₂)) ≤ (U : ℝ) * L ^ 2 := by
      have hF_lo_card_U : (F_lo.card : ℝ) ≤ (U : ℝ) := by
        have hsub : F_lo ⊆ Finset.Ioc 0 U := by
          intro n hn
          simp only [F_lo, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
          exact ⟨hn.1.1, by omega⟩
        have h1 : F_lo.card ≤ (Finset.Ioc 0 U).card := Finset.card_le_card hsub
        rw [Nat.card_Ioc] at h1
        exact_mod_cast (by omega : F_lo.card ≤ U)
      have hsum_lo : ∑ n ∈ F_lo, Λ (n + c₂) ≤ (U : ℝ) * L := by
        calc
          ∑ n ∈ F_lo, Λ (n + c₂)
              ≤ ∑ _n ∈ F_lo, L := by
                apply Finset.sum_le_sum
                intro n hn
                simp only [F_lo, Finset.mem_filter, Finset.mem_Ioc] at hn
                have hpos : 0 < n + c₂ := by omega
                have hle : n + c₂ ≤ N + c₂ + 2 := by omega
                exact le_trans ArithmeticFunction.vonMangoldt_le_log
                  (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle))
          _ = (F_lo.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (U : ℝ) * L := mul_le_mul_of_nonneg_right hF_lo_card_U hL0
      have hsum_nonneg : 0 ≤ ∑ n ∈ F_lo, Λ (n + c₂) :=
        Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
      calc
        Λ b * ((W.totient : ℝ) / (W : ℝ) * ∑ n ∈ F_lo, Λ (n + c₂))
            ≤ Λ b * (1 * ((U : ℝ) * L)) := by
              have h1 : (W.totient : ℝ) / (W : ℝ) * ∑ n ∈ F_lo, Λ (n + c₂) ≤ 1 * ((U : ℝ) * L) :=
                mul_le_mul hWtot_le hsum_lo hsum_nonneg (by positivity)
              exact mul_le_mul_of_nonneg_left h1 vonMangoldt_nonneg
        _ = Λ b * ((U : ℝ) * L) := by ring
        _ ≤ L * ((U : ℝ) * L) := mul_le_mul_of_nonneg_right (hΛb_le b hb) (by positivity)
        _ = (U : ℝ) * L ^ 2 := by ring
    rw [mul_add]
    linarith
  have hdouble_sum :
      ∑ b ∈ D, ∑ d ∈ D,
        Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
              |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                (((Finset.Ioc 0 N).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))).card : ℝ)| +
            (W.totient : ℝ) / (W : ℝ) *
              ∑ n ∈ (Finset.Ioc 0 N).filter
                  (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁)),
                Λ (n + c₂)) ≤
        (2 * (c₂ : ℝ) + 5) * (U : ℝ) ^ 3 * L + (U : ℝ) ^ 3 * L ^ 2 := by
    calc
      ∑ b ∈ D, ∑ d ∈ D,
          Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁)),
                  Λ (n + c₂))
          ≤ ∑ _b ∈ D, ∑ _d ∈ D, ((2 * (c₂ : ℝ) + 5) * (U : ℝ) * L + (U : ℝ) * L ^ 2) :=
            Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun d hd => hterm_le b hb d hd
      _ = (D.card : ℝ) * ((D.card : ℝ) * ((2 * (c₂ : ℝ) + 5) * (U : ℝ) * L + (U : ℝ) * L ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ (U : ℝ) * ((U : ℝ) * ((2 * (c₂ : ℝ) + 5) * (U : ℝ) * L + (U : ℝ) * L ^ 2)) := by
            have hconst_nonneg : 0 ≤ (2 * (c₂ : ℝ) + 5) * (U : ℝ) * L + (U : ℝ) * L ^ 2 := by
              positivity
            gcongr
      _ = (2 * (c₂ : ℝ) + 5) * (U : ℝ) ^ 3 * L + (U : ℝ) ^ 3 * L ^ 2 := by ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  calc
    ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D,
          Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) *
                |((N + c₂ : ℕ) : ℝ) / ((W * (b * d) : ℕ) : ℝ) -
                  (((Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ U < n + c₁ ∧ b * d ∣ (n + c₁))).card : ℝ)| +
              (W.totient : ℝ) / (W : ℝ) *
                ∑ n ∈ (Finset.Ioc 0 N).filter
                    (fun n : ℕ => (n : ZMod W) = r ∧ n + c₁ ≤ U ∧ b * d ∣ (n + c₁)),
                  Λ (n + c₂))
        ≤ ((W.totient : ℝ) / (N : ℝ)) *
            ((2 * (c₂ : ℝ) + 5) * (U : ℝ) ^ 3 * L + (U : ℝ) ^ 3 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hdouble_sum (by positivity)
    _ = ((W.totient : ℝ) * (2 * (c₂ : ℝ) + 5)) * ((U : ℝ) ^ 3 * L ^ 1 / (N : ℝ)) +
          (W.totient : ℝ) * ((U : ℝ) ^ 3 * L ^ 2 / (N : ℝ)) := by
          ring
    _ < ε / 2 + ε / 2 := add_lt_add hT1N hT2N
    _ = ε := add_halves ε
