import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Proof of H2 for Level-10 Bombieri-Vinogradov Reduction

Proves `OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2`:
the elementary uniform arithmetic-progression count remainder bound over
`d ≤ ⌊N^(1/4)⌋ + 1` coprime to `W`.
-/

open Filter Finset
open scoped Topology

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

private lemma eventually_ap_bound (W c₁ c₂ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      ((W.totient : ℝ) / (N : ℝ)) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) *
        ((((Nat.sqrt (Nat.sqrt N) + 1 : ℕ) : ℝ) ^ 2) * (1 + (c₂ : ℝ))) < ε := by
  set K : ℝ := (W.totient : ℝ) * (1 + (c₂ : ℝ)) + 1
  have hKpos : 0 < K := by positivity
  have hlim : Tendsto
      (fun N : ℕ =>
        (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (1 * (((N + c₁ : ℕ) : ℝ) + 2) + 0))
      atTop (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun N => Nat.le_add_right N c₁) tendsto_id)).atTop_add
        tendsto_const_nhds)
  have hlt := (tendsto_order.mp hlim).2 ((ε / K) ^ 2 / 32) (by positivity)
  filter_upwards [hlt, eventually_ge_atTop (c₁ + 3)] with N hN hge
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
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
  have hdiv : (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (((N + c₁ : ℕ) : ℝ) + 2) <
      (ε / K) ^ 2 / 32 := by
    simpa only [one_mul, add_zero] using hN
  have hpow2 :
      ((((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 2) <
        (ε / K) ^ 2 := by
    have hstep1 :
        ((((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 2) ≤
          16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) := by
      have hnum : (((y + 1 : ℕ) : ℝ) ^ 4) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 ≤
          (16 * (N : ℝ)) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 :=
        mul_le_mul_of_nonneg_right hy4R (by positivity)
      calc
        ((((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) ^ 2)
            = (((y + 1 : ℕ) : ℝ) ^ 4) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ) ^ 2 := by
              ring
        _ ≤ 16 * (N : ℝ) * (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right hnum (by positivity)
        _ = 16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) := by
              field_simp [hNpos.ne']
    have hstep2 :
        16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) ≤
          32 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (((N + c₁ : ℕ) : ℝ) + 2)) := by
      have hle : (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (2 * (N : ℝ)) ≤
          (Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (((N + c₁ : ℕ) : ℝ) + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hN2
      have : 16 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (N : ℝ)) =
          32 * ((Real.log (((N + c₁ : ℕ) : ℝ) + 2)) ^ 2 / (2 * (N : ℝ))) := by ring
      rw [this]
      linarith
    linarith
  have hlt1 : ((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ) < ε / K :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hpow2
  have hKge : (W.totient : ℝ) * (1 + (c₂ : ℝ)) ≤ K := by dsimp [K]; linarith
  have hrew :
      ((W.totient : ℝ) / (N : ℝ)) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) *
          ((((y + 1 : ℕ) : ℝ) ^ 2) * (1 + (c₂ : ℝ))) =
        ((W.totient : ℝ) * (1 + (c₂ : ℝ))) *
          (((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) := by
    ring
  rw [hrew]
  calc
    ((W.totient : ℝ) * (1 + (c₂ : ℝ))) *
        (((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ))
        ≤ K * (((y + 1 : ℕ) : ℝ) ^ 2 * Real.log (((N + c₁ : ℕ) : ℝ) + 2) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hKge (by positivity)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hlt1 hKpos
    _ = ε := mul_div_cancel₀ ε hKpos.ne'

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro W c₁ c₂ hW r ε hε
  filter_upwards [eventually_ap_bound W c₁ c₂ ε hε, eventually_ge_atTop 1] with N hN hN1
  intro x_of _
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set D := (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W)
  have hlog0 : 0 ≤ Real.log (((N + c₁ : ℕ) : ℝ) + 2) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + c₁ + 2))
  have hsum_le :
      ∑ d ∈ D, (d : ℝ) / (d.totient : ℝ) *
          |((x_of d + c₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
            (((Finset.Ioc 0 (x_of d)).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + c₁))).card : ℝ)| ≤
        ((U : ℝ) ^ 2) * (1 + (c₂ : ℝ)) := by
    have hterm : ∀ d ∈ D,
        (d : ℝ) / (d.totient : ℝ) *
          |((x_of d + c₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
            (((Finset.Ioc 0 (x_of d)).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + c₁))).card : ℝ)| ≤
          (U : ℝ) * (1 + (c₂ : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdU : d ≤ U := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      have hcop : Nat.Coprime d W := (Finset.mem_filter.mp hd).2
      obtain ⟨a, ha⟩ := crt_residue (c₁ := c₁) hcop r
      have hfilter_eq :
          (Finset.Ioc 0 (x_of d)).filter (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + c₁)) =
            (Finset.Ioc 0 (x_of d)).filter (fun n : ℕ => (n : ZMod (W * d)) = a) := by
        ext n
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ => ha n
      rw [hfilter_eq]
      have habs : |((x_of d + c₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
          (((Finset.Ioc 0 (x_of d)).filter (fun n : ℕ => (n : ZMod (W * d)) = a)).card : ℝ)| ≤
          1 + (c₂ : ℝ) :=
        abs_div_sub_card_le (Nat.mul_pos hW hd1) a
      have hdtot1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have hdratio : (d : ℝ) / (d.totient : ℝ) ≤ (U : ℝ) := by
        calc
          (d : ℝ) / (d.totient : ℝ) ≤ (d : ℝ) := div_le_self (by positivity) hdtot1
          _ ≤ (U : ℝ) := by exact_mod_cast hdU
      exact mul_le_mul hdratio habs (abs_nonneg _) (by positivity)
    have hDcard : (D.card : ℝ) ≤ (U : ℝ) := by
      have h1 : D.card ≤ (Finset.Icc 1 U).card := Finset.card_filter_le _ _
      have h2 : (Finset.Icc 1 U).card = U := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast (h1.trans_eq h2)
    calc
      ∑ d ∈ D, (d : ℝ) / (d.totient : ℝ) *
          |((x_of d + c₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
            (((Finset.Ioc 0 (x_of d)).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + c₁))).card : ℝ)|
          ≤ ∑ _d ∈ D, (U : ℝ) * (1 + (c₂ : ℝ)) := Finset.sum_le_sum hterm
      _ = (D.card : ℝ) * ((U : ℝ) * (1 + (c₂ : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * ((U : ℝ) * (1 + (c₂ : ℝ))) :=
            mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = ((U : ℝ) ^ 2) * (1 + (c₂ : ℝ)) := by ring
  calc
    ((W.totient : ℝ) / (N : ℝ)) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) *
        ∑ d ∈ D, (d : ℝ) / (d.totient : ℝ) *
          |((x_of d + c₂ : ℕ) : ℝ) / ((W * d : ℕ) : ℝ) -
            (((Finset.Ioc 0 (x_of d)).filter
              (fun n : ℕ => (n : ZMod W) = r ∧ d ∣ (n + c₁))).card : ℝ)|
        ≤ ((W.totient : ℝ) / (N : ℝ)) * Real.log (((N + c₁ : ℕ) : ℝ) + 2) *
            (((U : ℝ) ^ 2) * (1 + (c₂ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ < ε := hN
