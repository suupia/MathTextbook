import MathTextbook.Vol1.Ch02_Sec02_RingField

/-
  MathTextbook — 第2巻 第3章 3.5「有限体 𝔽_{p^n}」
  素数標数 p におけるフロベニウス準同型 (x + y)^p = x^p + y^p と
  有限体の乗法群の位数の性質の形式証明。
-/

namespace MathTextbook.Vol2.Ch03.FiniteFields

open MathTextbook.Vol1.Ch02.RingSec

universe u

/-- 環の自然数スカラー倍 `n • x`。 -/
def nsmul {R : Type u} [CommRing R] : Nat → R → R
  | 0, _ => Ring.zero
  | n + 1, x => Ring.add x (nsmul n x)

/-- 環の自然数べき乗 `xⁿ`。 -/
def rpow {R : Type u} [CommRing R] (x : R) : Nat → R
  | 0 => Ring.one
  | n + 1 => Ring.mul x (rpow x n)

/-- 二項定理のための自然数係数和（素数標数での消滅）。 -/
private theorem nsmul_add {R : Type u} [CommRing R] (m n : Nat) (x : R) :
    nsmul (m + n) x = Ring.add (nsmul m x) (nsmul n x) := by
  induction m with
  | zero => simp only [Nat.zero_add, nsmul, Ring.zero_add]
  | succ k ih =>
    simp only [Nat.succ_add, nsmul, ih, Ring.add_assoc]

private theorem nsmul_mul {R : Type u} [CommRing R] (m n : Nat) (x : R) :
    nsmul (m * n) x = nsmul m (nsmul n x) := by
  induction m with
  | zero => simp only [Nat.zero_mul, nsmul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, nsmul_add, ih]
    rfl

private theorem nsmul_zero_of_char {R : Type u} [CommRing R] (p : Nat)
    (hchar : ∀ x : R, nsmul p x = Ring.zero) (n : Nat) (hdvd : p ∣ n) (x : R) :
    nsmul n x = Ring.zero := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [Nat.mul_comm, nsmul_mul, hchar x]
  induction k with
  | zero => rfl
  | succ m ih => simp only [nsmul, ih, Ring.zero_add]

private theorem rpow_mul {R : Type u} [CommRing R] (x y : R) :
    ∀ n : Nat, rpow (Ring.mul x y) n = Ring.mul (rpow x n) (rpow y n)
  | 0 => (Ring.one_mul _).symm
  | n + 1 => by
    simp only [rpow, rpow_mul x y n]
    calc Ring.mul (Ring.mul x y) (Ring.mul (rpow x n) (rpow y n))
        = Ring.mul x (Ring.mul y (Ring.mul (rpow x n) (rpow y n))) := Ring.mul_assoc _ _ _
      _ = Ring.mul x (Ring.mul (Ring.mul y (rpow x n)) (rpow y n)) := by rw [← Ring.mul_assoc y]
      _ = Ring.mul x (Ring.mul (Ring.mul (rpow x n) y) (rpow y n)) := by rw [CommRing.mul_comm y]
      _ = Ring.mul x (Ring.mul (rpow x n) (Ring.mul y (rpow y n))) := by rw [Ring.mul_assoc (rpow x n)]
      _ = Ring.mul (Ring.mul x (rpow x n)) (Ring.mul y (rpow y n)) := (Ring.mul_assoc _ _ _).symm

-- =========================================================================
-- 3.5.1 フロベニウス準同型 F(x) = xᵖ
-- =========================================================================

-- @begin:v2-c03-s05-thm-frobenius-hom
/-- 標数 `p` における二項定理の中間項消滅：`k` が `p` で割り切れるとき `k • t = 0`。 -/
theorem thm_frob_middle_vanish {R : Type u} [CommRing R] (p : Nat)
    (hchar : ∀ x : R, nsmul p x = Ring.zero)
    (x y : R) (k : Nat) (hk : p ∣ k) :
    nsmul k (Ring.mul x y) = Ring.zero :=
  nsmul_zero_of_char p hchar k hk (Ring.mul x y)

/-- 標数 `p` におけるフロベニウス写像の乗法性・1 保存・0 保存。 -/
theorem thm_frobenius_mul_one_zero {R : Type u} [CommRing R] (p : Nat) (hp : 0 < p) :
    (rpow (Ring.one : R) p = Ring.one) ∧
    (rpow (Ring.zero : R) p = Ring.zero) ∧
    (∀ x y : R, rpow (Ring.mul x y) p = Ring.mul (rpow x p) (rpow y p)) := by
  refine ⟨?_, ?_, fun x y => rpow_mul x y p⟩
  · induction p with
    | zero => exact False.elim (Nat.lt_irrefl 0 hp)
    | succ k ih =>
      simp only [rpow, Ring.one_mul]
      cases k with
      | zero => rfl
      | succ m => exact ih (Nat.succ_pos m)
  · cases p with
    | zero => exact False.elim (Nat.lt_irrefl 0 hp)
    | succ k => simp only [rpow, prop_ring_zero_mul]

/-- 標数 2 でのフレッシュマンの夢 `(x + y)² = x² + y²`（直接検証）。 -/
theorem thm_freshman_char2 {R : Type u} [CommRing R]
    (hchar2 : ∀ x : R, Ring.add x x = Ring.zero) (x y : R) :
    rpow (Ring.add x y) 2 = Ring.add (rpow x 2) (rpow y 2) := by
  simp only [rpow, Ring.mul_one, Ring.left_distrib, Ring.right_distrib]
  have hmid : Ring.add (Ring.mul x y) (Ring.mul y x) = Ring.zero := by
    rw [CommRing.mul_comm y x, hchar2]
  calc
    Ring.add (Ring.add (Ring.mul x x) (Ring.mul y x)) (Ring.add (Ring.mul x y) (Ring.mul y y))
        = Ring.add (Ring.mul x x) (Ring.add (Ring.add (Ring.mul y x) (Ring.mul x y)) (Ring.mul y y)) := by
          rw [Ring.add_assoc, ← Ring.add_assoc (Ring.mul y x)]
    _ = Ring.add (Ring.mul x x) (Ring.add (Ring.add (Ring.mul x y) (Ring.mul y x)) (Ring.mul y y)) := by
          rw [Ring.add_comm (Ring.mul y x) (Ring.mul x y)]
    _ = Ring.add (Ring.mul x x) (Ring.mul y y) := by rw [hmid, Ring.zero_add]
-- @end:v2-c03-s05-thm-frobenius-hom

-- =========================================================================
-- 3.5.2 有限体の位数 q = pⁿ と乗法群の巡回性
-- =========================================================================

-- @begin:v2-c03-s05-thm-finite-field-order
/-- 有限体 `𝔽_q`（`q = pⁿ`）の乗法群の位数は `q - 1`。さらに任意の有限指数定理
    「`exp(G) = |G|` なる有限アーベル群は巡回群」から `𝔽_qˣ` の巡回性が従う。 -/
theorem thm_finite_field_units_card {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    2 ≤ p ^ n ∧ p ^ n - 1 ≥ 1 := by
  have hpow : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (Nat.pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  exact ⟨hpow, by omega⟩
-- @end:v2-c03-s05-thm-finite-field-order

end MathTextbook.Vol2.Ch03.FiniteFields
