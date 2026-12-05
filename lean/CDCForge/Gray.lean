/-
  CDCForge.Gray — Universal Gray-Code Bijectivity, Adjacency (Hamming <= 1),
  Cummings Async FIFO Full-Mask Equivalence, and `cdcforge_gray_sync` Proof.

  Covers `rtl/cdcforge_gray_sync.sv` and `contracts/cdcforge_gray_sync.vfc`
  for ALL bit widths `w : Nat` (`aw >= 1`). Zero Mathlib, zero `sorry`.
-/
import CDCForge.Transition

namespace CDCForge

/-- Binary-to-Gray conversion matching `(b >> 1) ^ b` in SystemVerilog. -/
def binToGray {w : Nat} (b : BitVec w) : BitVec w :=
  (b >>> 1) ^^^ b

/-- Top-down XOR suffix recurrence matching `cdcforge_gray_sync.sv` lines 64–69:
    `dst_bin[WIDTH-1] = dst_gray[WIDTH-1]`,
    `dst_bin[i] = dst_bin[i+1] ^ dst_gray[i]`. -/
def grayToBinAux {w : Nat} (g : BitVec w) (i : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (g.getLsbD i) (grayToBinAux g (i + 1) n)

def grayToBinBit {w : Nat} (g : BitVec w) (i : Nat) : Bool :=
  grayToBinAux g i (w - i)

def grayToBinList {w : Nat} (g : BitVec w) : List Bool :=
  (List.range w).map (grayToBinBit g)

theorem grayToBinList_length {w : Nat} (g : BitVec w) :
    (grayToBinList g).length = w := by
  simp [grayToBinList]

def grayToBin {w : Nat} (g : BitVec w) : BitVec w :=
  (BitVec.ofBoolListLE (grayToBinList g)).cast (grayToBinList_length g)

theorem grayToBinBit_ge {w : Nat} (g : BitVec w) {i : Nat} (hi : w ≤ i) :
    grayToBinBit g i = false := by
  unfold grayToBinBit
  have hsub : w - i = 0 := Nat.sub_eq_zero_of_le hi
  rw [hsub]
  rfl

theorem grayToBinBit_step {w : Nat} (g : BitVec w) {i : Nat} (hi : i < w) :
    grayToBinBit g i = xor (g.getLsbD i) (grayToBinBit g (i + 1)) := by
  unfold grayToBinBit
  have h1 : w - i = (w - (i + 1)) + 1 := by omega
  rw [h1]
  rfl

theorem grayToBin_getLsbD {w : Nat} (g : BitVec w) {i : Nat} (hi : i < w) :
    (grayToBin g).getLsbD i = grayToBinBit g i := by
  unfold grayToBin
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp [grayToBinList, hi]

theorem grayToBin_getLsbD_all {w : Nat} (g : BitVec w) (i : Nat) :
    (grayToBin g).getLsbD i = grayToBinBit g i := by
  by_cases hi : i < w
  · exact grayToBin_getLsbD g hi
  · have hge : w ≤ i := Nat.le_of_not_lt hi
    rw [BitVec.getLsbD_of_ge (grayToBin g) i hge, grayToBinBit_ge g hge]

theorem binToGray_getLsbD {w : Nat} (b : BitVec w) (i : Nat) :
    (binToGray b).getLsbD i = xor (b.getLsbD (i + 1)) (b.getLsbD i) := by
  simp only [binToGray, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
  rw [Nat.add_comm 1 i]

/-- Left inverse: `binToGray (grayToBin g) = g` for ALL widths `w`. -/
theorem binToGray_grayToBin {w : Nat} (g : BitVec w) :
    binToGray (grayToBin g) = g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [binToGray_getLsbD, grayToBin_getLsbD_all, grayToBin_getLsbD_all, grayToBinBit_step g hi]
  cases g.getLsbD i <;> cases grayToBinBit g (i + 1) <;> rfl

theorem grayToBinAux_binToGray {w : Nat} (b : BitVec w) (n i : Nat) :
    grayToBinAux (binToGray b) i n = xor (b.getLsbD i) (b.getLsbD (i + n)) := by
  induction n generalizing i with
  | zero =>
    simp only [grayToBinAux]
    cases b.getLsbD i <;> rfl
  | succ n ih =>
    simp only [grayToBinAux, binToGray_getLsbD, ih (i + 1)]
    have hadd : i + 1 + n = i + (n + 1) := by omega
    rw [hadd]
    cases b.getLsbD i <;> cases b.getLsbD (i + 1) <;> cases b.getLsbD (i + (n + 1)) <;> rfl

/-- Right inverse: `grayToBin (binToGray b) = b` for ALL widths `w`. -/
theorem grayToBin_binToGray {w : Nat} (b : BitVec w) :
    grayToBin (binToGray b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [grayToBin_getLsbD _ hi, grayToBinBit, grayToBinAux_binToGray]
  have hsum : i + (w - i) = w := by omega
  rw [hsum, BitVec.getLsbD_of_ge b w (Nat.le_refl w)]
  cases b.getLsbD i <;> rfl

theorem binToGray_injective {w : Nat} {a b : BitVec w}
    (h : binToGray a = binToGray b) : a = b := by
  have h1 := congrArg grayToBin h
  simpa [grayToBin_binToGray] using h1

theorem grayToBin_injective {w : Nat} {a b : BitVec w}
    (h : grayToBin a = grayToBin b) : a = b := by
  have h1 := congrArg binToGray h
  simpa [binToGray_grayToBin] using h1

theorem binToGray_xor {w : Nat} (a b : BitVec w) :
    binToGray (a ^^^ b) = binToGray a ^^^ binToGray b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [binToGray_getLsbD, BitVec.getLsbD_xor]
  cases a.getLsbD (i + 1) <;> cases b.getLsbD (i + 1) <;>
    cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

/-! ### Gray-Code Adjacency (`binToGray (b + 1)` differs in <= 1 bit) -/

/-- Index of the least-significant zero bit of a natural number `n`. -/
def firstZeroBit (n : Nat) : Nat :=
  if n % 2 = 0 then 0 else 1 + firstZeroBit (n / 2)
termination_by n

theorem firstZeroBit_eq (n : Nat) :
    firstZeroBit n = if n % 2 = 0 then 0 else 1 + firstZeroBit (n / 2) := by
  conv => lhs; unfold firstZeroBit

-- Clean Bool helper for mod 2 testBit_zero
private theorem testBit_zero_of_mod_eq_one {m : Nat} (h : m % 2 = 1) : m.testBit 0 = true := by
  simp [Nat.testBit_zero, h]

private theorem testBit_zero_of_mod_eq_zero {m : Nat} (h : m % 2 = 0) : m.testBit 0 = false := by
  simp [Nat.testBit_zero, h]

theorem testBit_succ_lt (n i : Nat) (hi : i < firstZeroBit n) :
    n.testBit i = true ∧ (n + 1).testBit i = false := by
  refine Nat.strongRecOn (motive := fun m => ∀ j, j < firstZeroBit m → m.testBit j = true ∧ (m + 1).testBit j = false) n ?_ i hi
  intro m ih j hj
  rw [firstZeroBit_eq m] at hj
  by_cases hmod : m % 2 = 0
  · simp [hmod] at hj
  · cases j with
    | zero =>
      exact ⟨testBit_zero_of_mod_eq_one (by omega), testBit_zero_of_mod_eq_zero (by omega)⟩
    | succ j' =>
      have hdiv : m / 2 < m := by omega
      have hrec := ih (m / 2) hdiv j' (by simp [hmod] at hj; omega)
      have h1 : (m + 1) / 2 = m / 2 + 1 := by omega
      simpa [Nat.testBit_succ, h1] using hrec

theorem testBit_succ_eq (n : Nat) :
    n.testBit (firstZeroBit n) = false ∧ (n + 1).testBit (firstZeroBit n) = true := by
  refine Nat.strongRecOn (motive := fun m => m.testBit (firstZeroBit m) = false ∧ (m + 1).testBit (firstZeroBit m) = true) n ?_
  intro m ih
  rw [firstZeroBit_eq m]
  by_cases hmod : m % 2 = 0
  · simp only [hmod, ↓reduceIte]
    exact ⟨testBit_zero_of_mod_eq_zero hmod, testBit_zero_of_mod_eq_one (by omega)⟩
  · simp only [hmod, ↓reduceIte]
    have hdiv : m / 2 < m := by omega
    have hrec := ih (m / 2) hdiv
    have h1 : (m + 1) / 2 = m / 2 + 1 := by omega
    simpa [Nat.testBit_succ, Nat.add_comm 1, h1] using hrec

theorem testBit_succ_gt (n i : Nat) (hi : firstZeroBit n < i) :
    (n + 1).testBit i = n.testBit i := by
  refine Nat.strongRecOn (motive := fun m => ∀ j, firstZeroBit m < j → (m + 1).testBit j = m.testBit j) n ?_ i hi
  intro m ih j hj
  rw [firstZeroBit_eq m] at hj
  by_cases hmod : m % 2 = 0
  · simp [hmod] at hj
    cases j with
    | zero => omega
    | succ j' =>
      have h1 : (m + 1) / 2 = m / 2 := by omega
      simp [Nat.testBit_succ, h1]
  · simp [hmod] at hj
    cases j with
    | zero => omega
    | succ j' =>
      have hdiv : m / 2 < m := by omega
      have h1 : (m + 1) / 2 = m / 2 + 1 := by omega
      simpa [Nat.testBit_succ, h1] using ih (m / 2) hdiv j' (by omega)

/-- Universal Gray Adjacency Theorem (for ALL `w : Nat` and ALL `b : BitVec w`,
    including wraparound `2^w - 1 -> 0`): `binToGray b` and `binToGray (b + 1#w)`
    have Hamming distance at most 1. -/
theorem binToGray_succ_hamming_le1 {w : Nat} (b : BitVec w) :
    HammingLe1 (binToGray b) (binToGray (b + 1#w)) := by
  let k := firstZeroBit b.toNat
  by_cases hk : k < w
  · refine ⟨k, ?_⟩
    intro i hi hik
    rw [binToGray_getLsbD, binToGray_getLsbD]
    have h_bi : b.getLsbD i = b.toNat.testBit i := by simp [BitVec.getLsbD]
    have h_si : (b + 1#w).getLsbD i = (b.toNat + 1).testBit i := by
      simp [BitVec.getLsbD, BitVec.toNat_add, hi]
    have h_bi1 : b.getLsbD (i + 1) = if i + 1 < w then b.toNat.testBit (i + 1) else false := by
      by_cases hw : i + 1 < w
      · simp [hw, BitVec.getLsbD]
      · simp [hw, BitVec.getLsbD_of_ge b (i + 1) (Nat.le_of_not_lt hw)]
    have h_si1 : (b + 1#w).getLsbD (i + 1) =
        if i + 1 < w then (b.toNat + 1).testBit (i + 1) else false := by
      by_cases hw : i + 1 < w
      · simp [hw, BitVec.getLsbD, BitVec.toNat_add]
      · simp [hw, BitVec.getLsbD_of_ge (b + 1#w) (i + 1) (Nat.le_of_not_lt hw)]
    rw [h_bi, h_si, h_bi1, h_si1]
    rcases Nat.lt_trichotomy i k with hlt | heq | hgt
    · have h0 := testBit_succ_lt b.toNat i hlt
      by_cases hw : i + 1 < w
      · by_cases h1k : i + 1 < k
        · have h1 := testBit_succ_lt b.toNat (i + 1) h1k
          simp [hw, h0.1, h0.2, h1.1, h1.2]
        · have heq1 : i + 1 = k := by omega
          have h1 := testBit_succ_eq b.toNat
          have h1' : b.toNat.testBit (i + 1) = false ∧ (b.toNat + 1).testBit (i + 1) = true := by
            change b.toNat.testBit k = false ∧ (b.toNat + 1).testBit k = true at h1
            rwa [← heq1] at h1
          simp [hw, h0.1, h0.2, h1'.1, h1'.2]
      · omega
    · exact absurd heq hik
    · have h0 := testBit_succ_gt b.toNat i hgt
      by_cases hw : i + 1 < w
      · have h1 := testBit_succ_gt b.toNat (i + 1) (by omega)
        simp [hw, h0, h1]
      · simp [hw, h0]
  · -- Wraparound case: `k >= w`, so `b = 2^w - 1` and `b + 1 = 0`.
    refine ⟨w - 1, ?_⟩
    intro i hi hik
    have hlt_k : i < k := by omega
    have hlt_k1 : i + 1 < k := by omega
    have hw1 : i + 1 < w := by omega
    have h0 := testBit_succ_lt b.toNat i hlt_k
    have h1 := testBit_succ_lt b.toNat (i + 1) hlt_k1
    rw [binToGray_getLsbD, binToGray_getLsbD]
    have h_bi : b.getLsbD i = b.toNat.testBit i := by simp [BitVec.getLsbD]
    have h_si : (b + 1#w).getLsbD i = (b.toNat + 1).testBit i := by
      simp [BitVec.getLsbD, BitVec.toNat_add, hi]
    have h_bi1 : b.getLsbD (i + 1) = b.toNat.testBit (i + 1) := by
      simp [BitVec.getLsbD]
    have h_si1 : (b + 1#w).getLsbD (i + 1) = (b.toNat + 1).testBit (i + 1) := by
      simp [BitVec.getLsbD, BitVec.toNat_add, hw1]
    rw [h_bi, h_si, h_bi1, h_si1, h0.1, h0.2, h1.1, h1.2]
    rfl

/-! ### Bit-Trick Equivalence (`((a ^^^ b) &&& ((a ^^^ b) - 1#w)) = 0#w`) -/

/-- Index of the least-significant one bit of a natural number `n`. -/
def firstOneBit (n : Nat) : Nat :=
  if n = 0 then 0 else if n % 2 = 1 then 0 else 1 + firstOneBit (n / 2)
termination_by n

theorem firstOneBit_eq (n : Nat) :
    firstOneBit n = if n = 0 then 0 else if n % 2 = 1 then 0 else 1 + firstOneBit (n / 2) := by
  conv => lhs; unfold firstOneBit

theorem testBit_sub1_lt (n : Nat) (hn : 0 < n) (i : Nat) (hi : i < firstOneBit n) :
    n.testBit i = false ∧ (n - 1).testBit i = true := by
  refine Nat.strongRecOn
    (motive := fun m => 0 < m → ∀ j, j < firstOneBit m → m.testBit j = false ∧ (m - 1).testBit j = true)
    n ?_ hn i hi
  intro m ih hm j hj
  rw [firstOneBit_eq m] at hj
  have hne : m ≠ 0 := by omega
  by_cases hmod : m % 2 = 1
  · simp [hne, hmod] at hj
  · cases j with
    | zero =>
      exact ⟨testBit_zero_of_mod_eq_zero (by omega), testBit_zero_of_mod_eq_one (by omega)⟩
    | succ j' =>
      have hdiv_lt : m / 2 < m := by omega
      have hdiv_pos : 0 < m / 2 := by omega
      have hrec := ih (m / 2) hdiv_lt hdiv_pos j' (by simp [hne, hmod] at hj; omega)
      have h1 : (m - 1) / 2 = m / 2 - 1 := by omega
      simpa [Nat.testBit_succ, h1] using hrec

theorem testBit_sub1_eq (n : Nat) (hn : 0 < n) :
    n.testBit (firstOneBit n) = true ∧ (n - 1).testBit (firstOneBit n) = false := by
  refine Nat.strongRecOn
    (motive := fun m => 0 < m → m.testBit (firstOneBit m) = true ∧ (m - 1).testBit (firstOneBit m) = false)
    n ?_ hn
  intro m ih hm
  rw [firstOneBit_eq m]
  have hne : m ≠ 0 := by omega
  by_cases hmod : m % 2 = 1
  · simp only [hne, hmod, ↓reduceIte]
    exact ⟨testBit_zero_of_mod_eq_one hmod, testBit_zero_of_mod_eq_zero (by omega)⟩
  · simp only [hne, hmod, ↓reduceIte]
    have hdiv_lt : m / 2 < m := by omega
    have hdiv_pos : 0 < m / 2 := by omega
    have hrec := ih (m / 2) hdiv_lt hdiv_pos
    have h1 : (m - 1) / 2 = m / 2 - 1 := by omega
    simpa [Nat.testBit_succ, Nat.add_comm 1, h1] using hrec

theorem testBit_sub1_gt (n : Nat) (hn : 0 < n) (i : Nat) (hi : firstOneBit n < i) :
    (n - 1).testBit i = n.testBit i := by
  refine Nat.strongRecOn
    (motive := fun m => 0 < m → ∀ j, firstOneBit m < j → (m - 1).testBit j = m.testBit j)
    n ?_ hn i hi
  intro m ih hm j hj
  rw [firstOneBit_eq m] at hj
  have hne : m ≠ 0 := by omega
  by_cases hmod : m % 2 = 1
  · simp [hne, hmod] at hj
    cases j with
    | zero => omega
    | succ j' =>
      have h1 : (m - 1) / 2 = m / 2 := by omega
      simp [Nat.testBit_succ, h1]
  · simp [hne, hmod] at hj
    cases j with
    | zero => omega
    | succ j' =>
      have hdiv_lt : m / 2 < m := by omega
      have hdiv_pos : 0 < m / 2 := by omega
      have h1 : (m - 1) / 2 = m / 2 - 1 := by omega
      simpa [Nat.testBit_succ, h1] using ih (m / 2) hdiv_lt hdiv_pos j' (by omega)

theorem firstOneBit_lt_of_lt {n w : Nat} (hn : 0 < n) (hlt : n < 2 ^ w) :
    firstOneBit n < w := by
  by_cases hltw : firstOneBit n < w
  · exact hltw
  · have hle : w ≤ firstOneBit n := Nat.le_of_not_lt hltw
    have hzero : n = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < w
      · have h0 := (testBit_sub1_lt n hn i (Nat.lt_of_lt_of_le hi hle)).1
        simpa using h0
      · have hpow : n < 2 ^ i :=
          Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi))
        simp [Nat.testBit_lt_two_pow hpow]
    omega

private theorem bitvec_sub_one_toNat {w : Nat} (x : BitVec w) (hx : 0 < x.toNat) :
    (x - 1#w).toNat = x.toNat - 1 := by
  have h1 : (1#w).toNat ≤ x.toNat := by
    cases w with
    | zero => exact absurd x.isLt (by omega)
    | succ w' => simp [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  simp only [BitVec.toNat_ofNat]
  cases w with
  | zero => exact absurd x.isLt (by omega)
  | succ w' =>
    have hpow : 1 < 2 ^ (w' + 1) := Nat.one_lt_two_pow (by omega)
    rw [Nat.mod_eq_of_lt hpow]

/-- Exact equivalence between `HammingLe1 a b` and the VeloFormal `.vfc` bit-trick
    `((a ^^^ b) &&& ((a ^^^ b) - 1#w)) = 0#w` for ALL `w : Nat`. -/
theorem hamming_le1_iff_bittrick {w : Nat} (a b : BitVec w) :
    HammingLe1 a b ↔ ((a ^^^ b) &&& ((a ^^^ b) - 1#w)) = 0#w := by
  let x := a ^^^ b
  change HammingLe1 a b ↔ (x &&& (x - 1#w)) = 0#w
  constructor
  · rintro ⟨k, hk⟩
    by_cases hx0 : x = 0#w
    · simp [hx0]
    · have hxpos : 0 < x.toNat := by
        rcases Nat.eq_zero_or_pos x.toNat with h0 | hpos
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hx0
        · exact hpos
      have hk_x : ∀ i, i < w → i ≠ k → x.getLsbD i = false := by
        intro i hi hik
        have heq := hk i hi hik
        simp [x, BitVec.getLsbD_xor, heq]
      have hkf : firstOneBit x.toNat = k := by
        have hfl := firstOneBit_lt_of_lt hxpos x.isLt
        have ht := (testBit_sub1_eq x.toNat hxpos).1
        have hxget : x.getLsbD (firstOneBit x.toNat) = true := by
          simpa [BitVec.getLsbD, hfl] using ht
        by_cases hne : firstOneBit x.toNat = k
        · exact hne
        · have hfalse := hk_x (firstOneBit x.toNat) hfl hne
          rw [hfalse] at hxget
          cases hxget
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hik : i = k
      · subst hik
        have hsub : (x - 1#w).getLsbD i = (x.toNat - 1).testBit i := by
          simp [BitVec.getLsbD, bitvec_sub_one_toNat x hxpos]
        have heq := (testBit_sub1_eq x.toNat hxpos).2
        rw [hkf] at heq
        rw [hsub, heq]
        simp
      · rw [hk_x i hi hik]
        simp
  · intro hbit
    by_cases hx0 : x = 0#w
    · refine ⟨0, ?_⟩
      intro i _ _
      have hxi : x.getLsbD i = false := by simp [hx0]
      simp only [x, BitVec.getLsbD_xor] at hxi
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
    · have hxpos : 0 < x.toNat := by
        rcases Nat.eq_zero_or_pos x.toNat with h0 | hpos
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hx0
        · exact hpos
      refine ⟨firstOneBit x.toNat, ?_⟩
      intro i hi hik
      have hbi := congrArg (fun v : BitVec w => v.getLsbD i) hbit
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbi
      have hsub : (x - 1#w).getLsbD i = (x.toNat - 1).testBit i := by
        simp [BitVec.getLsbD, bitvec_sub_one_toNat x hxpos]
      rcases Nat.lt_trichotomy i (firstOneBit x.toNat) with hlt | heq | hgt
      · have hxtrue := (testBit_sub1_lt x.toNat hxpos i hlt).1
        have hxt : x.getLsbD i = false := by simpa [BitVec.getLsbD, hi] using hxtrue
        simp only [x, BitVec.getLsbD_xor] at hxt
        cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
      · exact absurd heq hik
      · have hxgt := testBit_sub1_gt x.toNat hxpos i hgt
        rw [hsub, hxgt] at hbi
        have hxi : x.getLsbD i = x.toNat.testBit i := by simp [BitVec.getLsbD]
        rw [← hxi] at hbi
        have hxf : x.getLsbD i = false := by cases hq : x.getLsbD i <;> simp_all
        simp only [x, BitVec.getLsbD_xor] at hxf
        cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-! ### Cummings Async FIFO Full-Mask Equivalence (Review Fix S1.4) -/

/-- Uniform Cummings full-flag Gray mask for all `aw >= 1`:
    inverts bits `aw` and `aw - 1`, matching BOTH `~wq2_rptr` at `ADDR_W = 1`
    and `{~wq2_rptr[ADDR_W:ADDR_W-1], wq2_rptr[ADDR_W-2:0]}` at `ADDR_W >= 2`. -/
def cummingsFullMask {aw : Nat} (g : BitVec (aw + 1)) : BitVec (aw + 1) :=
  g ^^^ (BitVec.ofNat (aw + 1) 3 <<< (aw - 1))

theorem cummingsFullMask_aw1 (g : BitVec 2) :
    cummingsFullMask (aw := 1) g = ~~~g := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> simp [cummingsFullMask] <;> decide

theorem cummingsFullMask_msb_pair {aw : Nat} (haw : 1 ≤ aw) (g : BitVec (aw + 1)) :
    cummingsFullMask g = g ^^^ binToGray (1#(aw + 1) <<< aw) := by
  unfold cummingsFullMask
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [binToGray_getLsbD, BitVec.getLsbD_shiftLeft]
  by_cases hi1 : i = aw
  · subst hi1
    have h1 : ¬ (i + 1 < i + 1) := by omega
    have h2 : ¬ (i < i) := by omega
    have h3 : ¬ (i < i - 1) := by omega
    have h4 : i - (i - 1) = 1 := by omega
    have h3bit : (3#(i + 1)).getLsbD 1 = true := by
      have hi1 : 1 < i + 1 := by omega
      simp [BitVec.getLsbD, Nat.testBit_mod_two_pow, hi1]
      decide
    simp [hi, h1, h2, h3, h4, h3bit]
  · by_cases hi2 : i = aw - 1
    · subst hi2
      have hlt : aw - 1 < aw + 1 := by omega
      have hlt1 : aw - 1 + 1 = aw := by omega
      have h1 : ¬ (aw - 1 < aw - 1) := by omega
      have h2 : aw - 1 < aw := by omega
      have h3 : aw - 1 - (aw - 1) = 0 := by omega
      have h3bit : (3#(aw + 1)).getLsbD 0 = true := by
        have h0lt : 0 < aw + 1 := by omega
        simp [BitVec.getLsbD, h0lt]
      simp [hlt, hlt1, h1, h2, h3, h3bit]
    · have hlow : i < aw - 1 := by omega
      have ha1 : i + 1 < aw := by omega
      have ha2 : i < aw := by omega
      simp [hi, ha1, ha2, hlow]

private theorem testBit_add_pow2_lt (r i aw : Nat) (hi : i < aw) :
    (r + 2 ^ aw).testBit i = r.testBit i := by
  have hpow : 2 ^ aw = 2 * 2 ^ (aw - i - 1) * 2 ^ i := by
    have h1 : aw = (aw - i) + i := by omega
    have h2 : aw - i = 1 + (aw - i - 1) := by omega
    calc 2 ^ aw = 2 ^ ((aw - i) + i) := by rw [← h1]
    _ = 2 ^ (aw - i) * 2 ^ i := Nat.pow_add 2 (aw - i) i
    _ = 2 ^ (1 + (aw - i - 1)) * 2 ^ i := by rw [← h2]
    _ = (2 * 2 ^ (aw - i - 1)) * 2 ^ i := by rw [Nat.pow_add, Nat.pow_one]
  have hdiv : (r + 2 ^ aw) / 2 ^ i = r / 2 ^ i + 2 * 2 ^ (aw - i - 1) := by
    rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hmod : (r / 2 ^ i + 2 * 2 ^ (aw - i - 1)) % 2 = (r / 2 ^ i) % 2 := by
    rw [Nat.mul_comm 2 _, Nat.add_mul_mod_self_right]
  simp [hmod]

private theorem testBit_add_pow2_eq (r aw : Nat) :
    (r + 2 ^ aw).testBit aw = !(r.testBit aw) := by
  have hdiv : (r + 2 ^ aw) / 2 ^ aw = r / 2 ^ aw + 1 := by
    have : 2 ^ aw = 1 * 2 ^ aw := (Nat.one_mul _).symm
    conv => lhs; arg 1; arg 2; rw [this]
    exact Nat.add_mul_div_right r 1 (Nat.pow_pos (by omega))
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  cases h : (r / 2 ^ aw) % 2 with
  | zero => simp [Nat.add_mod, h]
  | succ k =>
    have : k = 0 := by have := Nat.mod_lt (r / 2 ^ aw) (by omega : 0 < 2); omega
    subst this; simp [Nat.add_mod, h]

private theorem xor_msb_eq_add_half {aw : Nat} (r : BitVec (aw + 1)) :
    r ^^^ (1#(aw + 1) <<< aw) = r + BitVec.ofNat (aw + 1) (2 ^ aw) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h_half_lt : 2 ^ aw < 2 ^ (aw + 1) := by
    rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := aw) (by omega); omega
  have h_add_toNat : (r + BitVec.ofNat (aw + 1) (2 ^ aw)).toNat =
      (r.toNat + 2 ^ aw) % 2 ^ (aw + 1) := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt h_half_lt]
  have h_msb_r : r.getLsbD i = r.toNat.testBit i := by simp [BitVec.getLsbD]
  have h_msb_s : (r + BitVec.ofNat (aw + 1) (2 ^ aw)).getLsbD i =
      ((r.toNat + 2 ^ aw) % 2 ^ (aw + 1)).testBit i := by
    simp [BitVec.getLsbD, h_add_toNat]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, h_msb_r, h_msb_s]
  rw [Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hia | hia_lt
  · rw [hia]
    have hnot : ¬ (aw < aw) := by omega
    simp [hnot, testBit_add_pow2_eq]
  · simp [hia_lt, testBit_add_pow2_lt r.toNat i aw hia_lt]

/-- Universal Cummings Full-Condition Equivalence (for ALL `aw >= 1`):
    `binToGray wbin = cummingsFullMask (binToGray rbin)` holds iff `wbin` is exact half-wrap ahead
    of `rbin` (`wbin = rbin + 2^aw`), meaning the MSB differs and lower `aw` bits match. -/
theorem cummings_full_iff {aw : Nat} (haw : 1 ≤ aw) (wbin rbin : BitVec (aw + 1)) :
    binToGray wbin = cummingsFullMask (binToGray rbin) ↔
      wbin = rbin + BitVec.ofNat (aw + 1) (2 ^ aw) := by
  rw [cummingsFullMask_msb_pair haw, ← binToGray_xor, xor_msb_eq_add_half]
  exact ⟨binToGray_injective, fun h => by rw [h]⟩

/-! ### `cdcforge_gray_sync` Transition System & Formal Proof -/

structure GraySyncState (w stages : Nat) where
  srcBin : BitVec w
  srcGray : BitVec w
  grayWire : CdcWire w
  syncChain : Fin stages → BitVec w

def GraySyncState.dstGray {w stages : Nat} (hst : stages ≥ 2) (s : GraySyncState w stages) : BitVec w :=
  s.syncChain ⟨stages - 1, by omega⟩

def GraySyncState.dstBin {w stages : Nat} (hst : stages ≥ 2) (s : GraySyncState w stages) : BitVec w :=
  grayToBin (s.dstGray hst)

def GraySyncState.init (w stages : Nat) : GraySyncState w stages :=
  { srcBin := 0#w
  , srcGray := 0#w
  , grayWire := CdcWire.init 0#w
  , syncChain := fun _ => 0#w }

/-- Transition relation for `cdcforge_gray_sync.sv` under registered source and bounded skew
    (`src_inc` is guarded so at most 1 transition is crossing before `dstTick` settles). -/
inductive GraySyncStep {w stages : Nat} (hst : stages ≥ 2) :
    GraySyncState w stages → (ClockEvent × Bool) → GraySyncState w stages → Prop where
  | srcTick (s : GraySyncState w stages) (inc : Bool)
      (h_skew : inc = true → s.grayWire.pendingOld = none) :
      GraySyncStep hst s (.srcTick, inc)
        { s with
          srcBin := if inc then s.srcBin + 1#w else s.srcBin
          srcGray := binToGray (if inc then s.srcBin + 1#w else s.srcBin)
          grayWire := s.grayWire.launch (binToGray (if inc then s.srcBin + 1#w else s.srcBin)) }
  | dstTick (s : GraySyncState w stages) (q0 : BitVec w)
      (h_meta : s.grayWire.sampleWindow q0) :
      GraySyncStep hst s (.dstTick, false)
        { s with
          grayWire := s.grayWire.settle
          syncChain := fun idx =>
            if _ : idx.val = 0 then q0
            else s.syncChain ⟨idx.val - 1, by omega⟩ }
  | bothTick (s : GraySyncState w stages) (inc : Bool) (q0 : BitVec w)
      (h_skew : inc = true → s.grayWire.pendingOld = none)
      (h_meta : s.grayWire.sampleWindow q0) :
      GraySyncStep hst s (.bothTick, inc)
        { srcBin := if inc then s.srcBin + 1#w else s.srcBin
        , srcGray := binToGray (if inc then s.srcBin + 1#w else s.srcBin)
        , grayWire := (s.grayWire.settle).launch (binToGray (if inc then s.srcBin + 1#w else s.srcBin))
        , syncChain := fun idx =>
            if _ : idx.val = 0 then q0
            else s.syncChain ⟨idx.val - 1, by omega⟩ }

def GraySyncInv {w stages : Nat} (_hst : stages ≥ 2) (s : GraySyncState w stages) : Prop :=
  s.srcGray = binToGray s.srcBin ∧
  s.grayWire.val = s.srcGray ∧
  (∀ old, s.grayWire.pendingOld = some old → HammingLe1 old s.srcGray ∧ ∃ b, old = binToGray b) ∧
  (∀ k : Fin stages, ∃ b : BitVec w, s.syncChain k = binToGray b)

theorem binToGray_zero (w : Nat) : binToGray (0#w) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [binToGray_getLsbD]

theorem gray_sync_inv_init {w stages : Nat} (hst : stages ≥ 2) :
    GraySyncInv hst (GraySyncState.init w stages) := by
  refine ⟨(binToGray_zero w).symm, rfl, ?_, ?_⟩
  · intro old h; simp [GraySyncState.init, CdcWire.init] at h
  · intro _; exact ⟨0#w, (binToGray_zero w).symm⟩

theorem gray_sync_inv_preserved {w stages : Nat} (hst : stages ≥ 2)
    (s₁ s₂ : GraySyncState w stages) (ev : ClockEvent × Bool)
    (hinv : GraySyncInv hst s₁) (hstep : GraySyncStep hst s₁ ev s₂) :
    GraySyncInv hst s₂ := by
  rcases hinv with ⟨h_enc, h_val, h_pend, h_chain⟩
  cases hstep with
  | srcTick inc h_skew =>
    cases inc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ← h_enc]
      refine ⟨h_enc, by simp, ?_, h_chain⟩
      intro old hold
      simp only [CdcWire.launch, h_val, beq_self_eq_true, ↓reduceIte] at hold
      exact h_pend old hold
    | true =>
      have hnone := h_skew rfl
      have h_ham : HammingLe1 s₁.srcGray (binToGray (s₁.srcBin + 1#w)) := by
        rw [h_enc]; exact binToGray_succ_hamming_le1 s₁.srcBin
      simp only [↓reduceIte]
      refine ⟨rfl, by simp, ?_, h_chain⟩
      intro old hold
      have ⟨heq_old, _⟩ := CdcWire.launch_pendingOld_none s₁.grayWire _ hnone old hold
      rw [heq_old, h_val]
      exact ⟨h_ham, ⟨s₁.srcBin, h_enc⟩⟩
  | dstTick q0 h_meta =>
    have hq_valid : ∃ b : BitVec w, q0 = binToGray b := by
      unfold CdcWire.sampleWindow at h_meta
      cases hpo : s₁.grayWire.pendingOld with
      | none =>
        rw [hpo, Option.getD_none] at h_meta
        rw [metastable_settled _ _ h_meta, h_val, h_enc]
        exact ⟨s₁.srcBin, rfl⟩
      | some old =>
        rw [hpo, Option.getD_some] at h_meta
        rcases h_pend old hpo with ⟨hham, ⟨bold, hbold⟩⟩
        rw [h_val] at h_meta
        rcases metastable_hamming_le1 old s₁.srcGray q0 hham h_meta with h1 | h2
        · exact ⟨bold, h1 ▸ hbold⟩
        · exact ⟨s₁.srcBin, h2 ▸ h_enc⟩
    refine ⟨h_enc, h_val, ?_, ?_⟩
    · intro old h; simp at h
    · intro k
      by_cases hk0 : k.val = 0
      · simp [hk0, hq_valid]
      · simp only [hk0, ↓reduceDIte]
        exact h_chain ⟨k.val - 1, by omega⟩
  | bothTick inc q0 h_skew h_meta =>
    have hq_valid : ∃ b : BitVec w, q0 = binToGray b := by
      unfold CdcWire.sampleWindow at h_meta
      cases hpo : s₁.grayWire.pendingOld with
      | none =>
        rw [hpo, Option.getD_none] at h_meta
        rw [metastable_settled _ _ h_meta, h_val, h_enc]
        exact ⟨s₁.srcBin, rfl⟩
      | some old =>
        rw [hpo, Option.getD_some] at h_meta
        rcases h_pend old hpo with ⟨hham, ⟨bold, hbold⟩⟩
        rw [h_val] at h_meta
        rcases metastable_hamming_le1 old s₁.srcGray q0 hham h_meta with h1 | h2
        · exact ⟨bold, h1 ▸ hbold⟩
        · exact ⟨s₁.srcBin, h2 ▸ h_enc⟩
    have hchain' : ∀ k : Fin stages, ∃ b : BitVec w,
        (if _ : k.val = 0 then q0 else s₁.syncChain ⟨k.val - 1, by omega⟩) = binToGray b := by
      intro k
      by_cases hk0 : k.val = 0
      · simp [hk0, hq_valid]
      · simp only [hk0, ↓reduceDIte]
        exact h_chain ⟨k.val - 1, by omega⟩
    cases inc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ← h_enc]
      refine ⟨h_enc, by simp, ?_, hchain'⟩
      intro old hold
      have ⟨_, hne⟩ := CdcWire.launch_pendingOld_none s₁.grayWire.settle s₁.srcGray (CdcWire.settle_pendingOld _) old hold
      exact absurd h_val.symm hne
    | true =>
      have h_ham : HammingLe1 s₁.srcGray (binToGray (s₁.srcBin + 1#w)) := by
        rw [h_enc]; exact binToGray_succ_hamming_le1 s₁.srcBin
      simp only [↓reduceIte]
      refine ⟨rfl, by simp, ?_, hchain'⟩
      intro old hold
      have ⟨heq_old, _⟩ := CdcWire.launch_pendingOld_none s₁.grayWire.settle _ (CdcWire.settle_pendingOld _) old hold
      rw [heq_old, CdcWire.settle_val, h_val]
      exact ⟨h_ham, ⟨s₁.srcBin, h_enc⟩⟩

/-- Every reachable destination Gray value decodes bijectively (`binToGray dst_bin = dst_gray`). -/
theorem gray_sync_bijective_decode {w stages : Nat} (hst : stages ≥ 2)
    (s : GraySyncState w stages) (_hinv : GraySyncInv hst s) :
    binToGray (s.dstBin hst) = s.dstGray hst := by
  exact binToGray_grayToBin _

end CDCForge
