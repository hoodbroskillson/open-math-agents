import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Proof of H2 for Level-10 Type Ib Singular-Series Tail Reduction

Proves `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2`:
the elementary AP-count rounding remainder for `b * d ∣ (n + m i₁)`
with `b, d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`.
-/

open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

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

private lemma abs_card_sub_div_le_one {M x : ℕ} (hM : 0 < M) (a : ZMod M) :
    |(((Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)).card : ℝ) -
        (x : ℝ) / (M : ℝ)| ≤ 1 := by
  set F := (Finset.Ioc 0 x).filter (fun n : ℕ => (n : ZMod M) = a)
  obtain ⟨hlo, hhi⟩ := card_Ioc_zmod_bounds hM a x
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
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
  rw [abs_le]
  constructor <;> linarith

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

private lemma abs_moebius_le_one (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma eventually_u_cube_log_div_lt (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      C * (((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ) ^ 3 *
        Real.log ((N : ℝ) + 2) / (N : ℝ)) < ε := by
  set M : ℝ := C + 1
  have hMpos : 0 < M := by positivity
  have hlim : Tendsto
      (fun N : ℕ =>
        (Real.log ((N : ℝ) + 2)) ^ 4 / (1 * ((N : ℝ) + 2) + 0))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlt := (tendsto_order.mp hlim).2 ((ε / M) ^ 4 / 8192) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop 3] with N hN hge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : 0 ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2))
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
  have hN2 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
    exact_mod_cast (by omega : N + 2 ≤ 2 * N)
  have hdiv : (Real.log ((N : ℝ) + 2)) ^ 4 / ((N : ℝ) + 2) <
      (ε / M) ^ 4 / 8192 := by
    simpa only [one_mul, add_zero] using hN
  have hpow4 :
      ((((y + 1 : ℕ) : ℝ) ^ 3 * Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ 4) <
        (ε / M) ^ 4 := by
    have h12 : (((y + 1 : ℕ) : ℝ) ^ 12) ≤ (16 * (N : ℝ)) ^ 3 := by
      have hrew : (((y + 1 : ℕ) : ℝ) ^ 12) = ((((y + 1 : ℕ) : ℝ) ^ 4) ^ 3) := by ring
      rw [hrew]
      exact pow_le_pow_left₀ (by positivity) hy4R 3
    have hstep1 :
        ((((y + 1 : ℕ) : ℝ) ^ 3 * Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ 4) ≤
          4096 * ((Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ)) := by
      have hrew :
          ((((y + 1 : ℕ) : ℝ) ^ 3 * Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ 4) =
            (((y + 1 : ℕ) : ℝ) ^ 12) * (Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ) ^ 4 := by
        rw [div_pow, mul_pow, ← pow_mul]
      rw [hrew]
      have hnum : (((y + 1 : ℕ) : ℝ) ^ 12) * (Real.log ((N : ℝ) + 2)) ^ 4 ≤
          (16 * (N : ℝ)) ^ 3 * (Real.log ((N : ℝ) + 2)) ^ 4 :=
        mul_le_mul_of_nonneg_right h12 (by positivity)
      calc
        (((y + 1 : ℕ) : ℝ) ^ 12) * (Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ) ^ 4
            ≤ (16 * (N : ℝ)) ^ 3 * (Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = 4096 * ((Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ)) := by
              field_simp [hNpos.ne']
              ring
    have hstep2 :
        4096 * ((Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ)) ≤
          8192 * ((Real.log ((N : ℝ) + 2)) ^ 4 / ((N : ℝ) + 2)) := by
      have hle : (Real.log ((N : ℝ) + 2)) ^ 4 / (2 * (N : ℝ)) ≤
          (Real.log ((N : ℝ) + 2)) ^ 4 / ((N : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN2
      have hrew : 4096 * ((Real.log ((N : ℝ) + 2)) ^ 4 / (N : ℝ)) =
          8192 * ((Real.log ((N : ℝ) + 2)) ^ 4 / (2 * (N : ℝ))) := by ring
      rw [hrew]
      linarith
    linarith
  have hlt1 : ((y + 1 : ℕ) : ℝ) ^ 3 * Real.log ((N : ℝ) + 2) / (N : ℝ) < ε / M :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow4
  have hC_le : C ≤ M := by dsimp [M]; linarith
  calc
    C * (((y + 1 : ℕ) : ℝ) ^ 3 * Real.log ((N : ℝ) + 2) / (N : ℝ))
        ≤ M * (((y + 1 : ℕ) : ℝ) ^ 3 * Real.log ((N : ℝ) + 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt1 hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro k m _ _ _ _ i₁ i₂ _ ε hε
  refine Filter.Eventually.of_forall fun s => ?_
  intro W r _
  have hW : 0 < W := by
    refine Nat.mul_pos (by decide) ?_
    exact Finset.prod_pos fun q _ => q.2.1.pos
  have hev := eventually_u_cube_log_div_lt (5 * (W.totient : ℝ)) (by positivity) ε hε
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  set L : ℝ := Real.log ((N : ℝ) + 2)
  have hL0 : 0 ≤ L :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2))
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
      Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast (by omega : b ≤ N + 2))
    exact le_trans ArithmeticFunction.vonMangoldt_le_log hlog_le
  have hterm_le : ∀ b ∈ D, ∀ d ∈ D,
      |(μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
            (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| ≤
        5 * (U : ℝ) * L := by
    intro b hb d hd
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have hbd1 : 0 < b * d := Nat.mul_pos hb1 hd1
    have hWbd1 : 0 < W * (b * d) := Nat.mul_pos hW hbd1
    have hcop_bd : Nat.Coprime (b * d) W :=
      (Finset.mem_filter.mp hb).2.mul_left (Finset.mem_filter.mp hd).2
    set F_hi := S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))
    set F_lo := S.filter (fun n => n + m i₁ ≤ U ∧ b * d ∣ (n + m i₁))
    set F_all := S.filter (fun n => b * d ∣ (n + m i₁))
    obtain ⟨a, ha⟩ := crt_residue (c₁ := m i₁) hcop_bd r
    have hF_all_eq : F_all = (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod (W * (b * d))) = a) := by
      ext n
      simp only [F_all, S, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hn, hrn⟩, hdvd⟩
        exact ⟨hn, (ha n).mp ⟨hrn, hdvd⟩⟩
      · rintro ⟨hn, hna⟩
        obtain ⟨hrn, hdvd⟩ := (ha n).mpr hna
        exact ⟨⟨hn, hrn⟩, hdvd⟩
    have hF_card_eq : F_all.card = F_hi.card + F_lo.card := by
      have hunion : F_all = F_hi ∪ F_lo := by
        ext n
        simp only [F_all, F_hi, F_lo, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hnS, hdvd⟩
          by_cases hlt : U < n + m i₁
          · exact Or.inl ⟨hnS, hlt, hdvd⟩
          · exact Or.inr ⟨hnS, Nat.le_of_not_lt hlt, hdvd⟩
        · rintro (⟨hnS, _, hdvd⟩ | ⟨hnS, _, hdvd⟩) <;> exact ⟨hnS, hdvd⟩
      have hdisj : Disjoint F_hi F_lo := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [F_hi, F_lo, Finset.mem_filter] at h1 h2
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hF_lo_sub_ap : F_lo ⊆ (Finset.Ioc 0 U).filter (fun n : ℕ => (n : ZMod (W * (b * d))) = a) := by
      intro n hn
      simp only [F_lo, S, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨hn.1.1.1, by omega⟩, (ha n).mp ⟨hn.1.2, hn.2.2⟩⟩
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
        |(F_hi.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)| ≤
          2 + (U : ℝ) / ((b * d : ℕ) : ℝ) := by
      have hrew :
          (F_hi.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ) =
            ((F_all.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)) - (F_lo.card : ℝ) := by
        have hcast : (F_all.card : ℝ) = (F_hi.card : ℝ) + (F_lo.card : ℝ) := by
          exact_mod_cast hF_card_eq
        linarith
      rw [hrew]
      have habs_all : |(F_all.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)| ≤ 1 := by
        rw [hF_all_eq]
        exact abs_card_sub_div_le_one hWbd1 a
      calc
        |((F_all.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)) - (F_lo.card : ℝ)|
            ≤ |(F_all.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)| + |(F_lo.card : ℝ)| :=
              abs_sub _ _
        _ = |(F_all.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)| + (F_lo.card : ℝ) := by
              rw [abs_of_nonneg (a := (F_lo.card : ℝ)) (Nat.cast_nonneg F_lo.card)]
        _ ≤ 1 + ((U : ℝ) / ((b * d : ℕ) : ℝ) + 1) := by linarith
        _ = 2 + (U : ℝ) / ((b * d : ℕ) : ℝ) := by ring
    have hratio_ge_one : 1 ≤ ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) := by
      have htot_pos : (0 : ℝ) < ((b * d).totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hbd1
      rw [one_le_div htot_pos]
      exact_mod_cast Nat.totient_le (b * d)
    have habs_ratio :
        |((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1| ≤
          ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hratio_ge_one)]
      linarith
    have hbd_tot_ratio :
        Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) ≤ 2 * (U : ℝ) * Λ b := by
      have hdU_R : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hdU
      calc
        Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))
            ≤ 2 * (d : ℝ) * Λ b := vonMangoldt_mul_bd_div_totient_le b d hd1
        _ ≤ 2 * (U : ℝ) * Λ b := by
              have h1 : 2 * (d : ℝ) ≤ 2 * (U : ℝ) := by linarith
              exact mul_le_mul_of_nonneg_right h1 (vonMangoldt_nonneg (n := b))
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
      |(μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((F_hi.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))|
          = |(μ d : ℝ)| * |Λ b| * |((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1| *
              |(F_hi.card : ℝ) - (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)| := by
            simp only [abs_mul]
      _ ≤ 1 * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) *
            (2 + (U : ℝ) / ((b * d : ℕ) : ℝ)) := by
            rw [abs_of_nonneg (vonMangoldt_nonneg (n := b))]
            have hmu := abs_moebius_le_one d
            have h1 : |(μ d : ℝ)| * Λ b ≤ 1 * Λ b :=
              mul_le_mul_of_nonneg_right hmu (vonMangoldt_nonneg (n := b))
            have h2 : |(μ d : ℝ)| * Λ b * |((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1| ≤
                1 * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) :=
              mul_le_mul h1 habs_ratio (abs_nonneg _) (by positivity)
            exact mul_le_mul h2 habs_hi (abs_nonneg _) (by positivity)
      _ = (Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))) * 2 +
            Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) * ((U : ℝ) / ((b * d : ℕ) : ℝ))) := by
            ring
      _ ≤ (2 * (U : ℝ) * Λ b) * 2 + Λ b * (U : ℝ) :=
            add_le_add
              (mul_le_mul_of_nonneg_right hbd_tot_ratio (by positivity : (0 : ℝ) ≤ 2))
              (mul_le_mul_of_nonneg_left hUdiv (vonMangoldt_nonneg (n := b)))
      _ = 5 * (U : ℝ) * Λ b := by ring
      _ ≤ 5 * (U : ℝ) * L :=
            mul_le_mul_of_nonneg_left (hΛb_le b hb) (by positivity)
  have hdouble_sum :
      |∑ b ∈ D, ∑ d ∈ D,
          (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
              (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| ≤
        5 * (U : ℝ) ^ 3 * L := by
    calc
      |∑ b ∈ D, ∑ d ∈ D,
          (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
              (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))|
          ≤ ∑ b ∈ D, |∑ d ∈ D,
              (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
                (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
                  (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ D, ∑ d ∈ D,
            |(μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
              (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
                (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ D, ∑ _d ∈ D, (5 * (U : ℝ) * L) :=
            Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun d hd => hterm_le b hb d hd
      _ = (D.card : ℝ) * ((D.card : ℝ) * (5 * (U : ℝ) * L)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * ((U : ℝ) * (5 * (U : ℝ) * L)) := by
            have hconst_nonneg : 0 ≤ 5 * (U : ℝ) * L := by positivity
            gcongr
      _ = 5 * (U : ℝ) ^ 3 * L := by ring
  have hWN_nonneg : 0 ≤ (W.totient : ℝ) / (N : ℝ) := by positivity
  calc
    |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D,
          (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
              (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))|
        = ((W.totient : ℝ) / (N : ℝ)) *
            |∑ b ∈ D, ∑ d ∈ D,
              (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
                (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
                  (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| := by
          rw [abs_mul, abs_of_nonneg hWN_nonneg]
    _ ≤ ((W.totient : ℝ) / (N : ℝ)) * (5 * (U : ℝ) ^ 3 * L) :=
          mul_le_mul_of_nonneg_left hdouble_sum hWN_nonneg
    _ = (5 * (W.totient : ℝ)) * ((U : ℝ) ^ 3 * L / (N : ℝ)) := by ring
    _ < ε := hN
