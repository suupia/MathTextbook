import MathTextbook.Vol1.Ch02_Sec03_Subgroup

/-
  MathTextbook — 第1巻 第2章 2.4「元の位数」
  整数乗の指数法則・位数の整除性・巡回群の可換性の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

universe u

/-- 群の元の自然数乗 `aⁿ`。 -/
def npow {G : Type u} [Group G] (a : G) : Nat → G
  | 0 => e
  | n + 1 => npow a n * a

/-- 群の元の整数乗 `aᵏ`。 -/
def gpow {G : Type u} [Group G] (a : G) : Int → G
  | Int.ofNat n => npow a n
  | Int.negSucc n => (npow a (n + 1))⁻¹

/-- 元 `a` が位数 `n` を持つこと（`n > 0`, `aⁿ = e`, かつ `0 < k < n` で `aᵏ ≠ e`）。 -/
def HasOrder {G : Type u} [Group G] (a : G) (n : Nat) : Prop :=
  0 < n ∧ npow a n = e ∧ ∀ k : Nat, 0 < k → k < n → npow a k ≠ e

/-- 群 `G` が巡回群であること。 -/
def IsCyclic (G : Type u) [Group G] : Prop :=
  ∃ g : G, ∀ x : G, ∃ k : Int, x = gpow g k

-- =========================================================================
-- 2.4.1 指数法則
-- =========================================================================

-- @begin:v1-c02-s04-prop-gpow-laws
theorem prop_npow_add {G : Type u} [Group G] (a : G) (m n : Nat) :
    npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, npow, gmul_one]
  | succ k ih =>
    calc
      npow a (m + (k + 1)) = npow a ((m + k) + 1) := by rw [Nat.add_assoc]
      _ = npow a (m + k) * a := rfl
      _ = (npow a m * npow a k) * a := by rw [ih]
      _ = npow a m * (npow a k * a) := gmul_assoc _ _ _
      _ = npow a m * npow a (k + 1) := rfl

theorem prop_npow_mul {G : Type u} [Group G] (a : G) (m n : Nat) :
    npow a (m * n) = npow (npow a m) n := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, npow]
  | succ k ih =>
    calc
      npow a (m * (k + 1)) = npow a (m * k + m) := by rw [Nat.mul_succ]
      _ = npow a (m * k) * npow a m := prop_npow_add a (m * k) m
      _ = npow (npow a m) k * npow a m := by rw [ih]
      _ = npow (npow a m) (k + 1) := rfl

theorem prop_npow_inv {G : Type u} [Group G] (a : G) (n : Nat) :
    npow a⁻¹ n = (npow a n)⁻¹ := by
  induction n with
  | zero => exact prop_inv_one.symm
  | succ k ih =>
    have hcomm : a⁻¹ * (npow a k)⁻¹ = (npow a k)⁻¹ * a⁻¹ := by
      have : ∀ j : Nat, npow a j * a = a * npow a j := by
        intro j
        induction j with
        | zero => rw [npow, one_gmul, gmul_one]
        | succ i ihi =>
          calc
            npow a (i + 1) * a = (npow a i * a) * a := rfl
            _ = (a * npow a i) * a := by rw [ihi]
            _ = a * (npow a i * a) := gmul_assoc _ _ _
      calc
        a⁻¹ * (npow a k)⁻¹ = (npow a k * a)⁻¹ := (prop_inv_mul_rev (npow a k) a).symm
        _ = (a * npow a k)⁻¹ := by rw [this k]
        _ = (npow a k)⁻¹ * a⁻¹ := prop_inv_mul_rev a (npow a k)
    calc
      npow a⁻¹ (k + 1) = npow a⁻¹ k * a⁻¹ := rfl
      _ = (npow a k)⁻¹ * a⁻¹ := by rw [ih]
      _ = a⁻¹ * (npow a k)⁻¹ := hcomm.symm
      _ = (npow a k * a)⁻¹ := (prop_inv_mul_rev (npow a k) a).symm
      _ = (npow a (k + 1))⁻¹ := rfl

theorem prop_npow_comm {G : Type u} [Group G] (a : G) (m n : Nat) :
    npow a m * npow a n = npow a n * npow a m := by
  rw [← prop_npow_add, Nat.add_comm, prop_npow_add]
-- @end:v1-c02-s04-prop-gpow-laws

-- =========================================================================
-- 2.4.2 元の位数の整除性
-- =========================================================================

-- @begin:v1-c02-s04-thm-order-divides
theorem thm_order_divides {G : Type u} [Group G] {a : G} {n : Nat}
    (hord : HasOrder a n) (m : Nat) :
    npow a m = e ↔ n ∣ m := by
  obtain ⟨hn_pos, hpow_n, hmin⟩ := hord
  constructor
  · intro hm
    have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
    have hqn : npow a (n * (m / n)) = e := by
      rw [prop_npow_mul, hpow_n]
      clear hdiv hm hmin hn_pos hpow_n
      induction (m / n) with
      | zero => rfl
      | succ k ih =>
        change npow e k * e = e
        rw [ih, one_gmul]
    have hrem : npow a (m % n) = e := by
      have hm' : npow a (n * (m / n) + m % n) = e := by rwa [hdiv]
      rw [prop_npow_add, hqn, one_gmul] at hm'
      exact hm'
    have hmod_zero : m % n = 0 := by
      cases Classical.em (m % n = 0) with
      | inl hz => exact hz
      | inr hnz =>
        have hpos : 0 < m % n := Nat.pos_of_ne_zero hnz
        have hlt : m % n < n := Nat.mod_lt m hn_pos
        exact False.elim (hmin (m % n) hpos hlt hrem)
    exact Nat.dvd_of_mod_eq_zero hmod_zero
  · rintro ⟨q, rfl⟩
    rw [prop_npow_mul, hpow_n]
    induction q with
    | zero => rfl
    | succ k ih =>
      change npow e k * e = e
      rw [ih, one_gmul]
-- @end:v1-c02-s04-thm-order-divides

-- =========================================================================
-- 2.4.3 巡回群の可換性と逆元の位数
-- =========================================================================

-- @begin:v1-c02-s04-prop-cyclic-abelian
theorem prop_gpow_comm {G : Type u} [Group G] (a : G) (j k : Int) :
    gpow a j * gpow a k = gpow a k * gpow a j := by
  have inv_comm : ∀ x y : G, x * y = y * x → x⁻¹ * y = y * x⁻¹ := by
    intro x y hxy
    calc
      x⁻¹ * y = x⁻¹ * (y * (x * x⁻¹)) := by rw [gmul_inv, gmul_one]
      _ = x⁻¹ * ((y * x) * x⁻¹) := by rw [← gmul_assoc y x x⁻¹]
      _ = x⁻¹ * ((x * y) * x⁻¹) := by rw [hxy]
      _ = (x⁻¹ * x) * (y * x⁻¹) := by
        rw [← gmul_assoc x⁻¹ (x * y) x⁻¹, ← gmul_assoc x⁻¹ x y, gmul_assoc (x⁻¹ * x) y x⁻¹]
      _ = y * x⁻¹ := by rw [inv_gmul, one_gmul]
  cases j with
  | ofNat m =>
    cases k with
    | ofNat n => exact prop_npow_comm a m n
    | negSucc n => exact (inv_comm (npow a (n + 1)) (npow a m) (prop_npow_comm a (n + 1) m)).symm
  | negSucc m =>
    cases k with
    | ofNat n => exact inv_comm (npow a (m + 1)) (npow a n) (prop_npow_comm a (m + 1) n)
    | negSucc n =>
      calc
        (npow a (m + 1))⁻¹ * (npow a (n + 1))⁻¹
            = (npow a (n + 1) * npow a (m + 1))⁻¹ := (prop_inv_mul_rev _ _).symm
        _ = (npow a (m + 1) * npow a (n + 1))⁻¹ := by rw [prop_npow_comm]
        _ = (npow a (n + 1))⁻¹ * (npow a (m + 1))⁻¹ := prop_inv_mul_rev _ _

theorem prop_cyclic_abelian {G : Type u} [Group G] (hcyc : IsCyclic G) :
    ∀ x y : G, x * y = y * x := by
  obtain ⟨g, hgen⟩ := hcyc
  intro x y
  obtain ⟨j, rfl⟩ := hgen x
  obtain ⟨k, rfl⟩ := hgen y
  exact prop_gpow_comm g j k

theorem prop_order_inv {G : Type u} [Group G] {a : G} {n : Nat}
    (hord : HasOrder a n) : HasOrder a⁻¹ n := by
  obtain ⟨hn, hpow, hmin⟩ := hord
  refine ⟨hn, ?_, ?_⟩
  · rw [prop_npow_inv, hpow, prop_inv_one]
  · intro k hk hkn heq
    rw [prop_npow_inv] at heq
    have : npow a k = e := by
      have h1 := congrArg Group.inv heq
      rwa [prop_inv_inv, prop_inv_one] at h1
    exact hmin k hk hkn this
-- @end:v1-c02-s04-prop-cyclic-abelian

end MathTextbook.Vol1.Ch02
