import MathTextbook.Vol1.Ch04_Sec05_Sylow

/-
  MathTextbook — 第1巻 第4章 4.10「正多面体群と SO(3) の有限部分群」
  球面上の極の軌道公式 2 - 2/n = ∑ (1 - 1/eᵢ) の整数解の完全分類と、
  5 つのプラトン立体のオイラーの公式・回転群の位数。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

-- =========================================================================
-- 4.10.1 SO(3) の有限部分群の極方程式の完全分類
-- =========================================================================

-- @begin:v1-c04-s10-thm-so3-classification
/-- `SO(3)` の有限部分群の極カウント方程式 `2n - 2 = ∑ (n - n / eᵢ)`（`eᵢ ∣ n`, `2 ≤ eᵢ`）。 -/
def ValidPoleEq (n : Nat) (es : List Nat) : Prop :=
  2 ≤ n ∧
  (∀ e ∈ es, 2 ≤ e ∧ e ∣ n) ∧
  2 * n - 2 = (es.map (fun e => n - n / e)).sum

/-- 分類された 5 種類の解型。 -/
inductive SO3Type where
  | cyclic (n : Nat)
  | dihedral (k : Nat)
  | tetrahedral
  | octahedral
  | icosahedral

theorem thm_so3_pole_classification (n : Nat) (es : List Nat)
    (hsorted : es.Pairwise (· ≤ ·))
    (h : ValidPoleEq n es) :
    (es = [n, n]) ∨
    (∃ k, 2 ≤ k ∧ n = 2 * k ∧ es = [2, 2, k]) ∨
    (n = 12 ∧ es = [2, 3, 3]) ∨
    (n = 24 ∧ es = [2, 3, 4]) ∨
    (n = 60 ∧ es = [2, 3, 5]) := by
  obtain ⟨hn, hdiv, heq⟩ := h
  have hterm_ge : ∀ e, 2 ≤ e → e ∣ n → n ≤ 2 * (n - n / e) := by
    intro e he hd
    obtain ⟨q, hq⟩ := hd
    have hdiv_eq : n / e = q := Nat.div_eq_of_eq_mul_right (by omega) hq
    rw [hdiv_eq]
    have hle : 2 * q ≤ e * q := Nat.mul_le_mul_right q he
    omega
  -- 長さの制限：各 e ≥ 2 なので 1 - 1/e ≥ 1/2。したがって 2 - 2/n ≥ r/2 → r ≤ 3。
  -- また 1 - 1/e < 1 なので 2 - 2/n < r → r ≥ 2。
  have hsum_lower : ∀ (ls : List Nat), (∀ e ∈ ls, 2 ≤ e ∧ e ∣ n) →
      ls.length * n ≤ 2 * (ls.map (fun e => n - n / e)).sum := by
    intro ls hls; induction ls with
    | nil => simp
    | cons a rest ih =>
      have ha := hls a (by simp)
      have h1 := hterm_ge a ha.1 ha.2
      have h2 := ih (fun e he => hls e (by simp [he]))
      simp [Nat.succ_mul] at *; omega
  have hsum_upper : ∀ (ls : List Nat), (∀ e ∈ ls, 2 ≤ e ∧ e ∣ n) →
      (ls.map (fun e => n - n / e)).sum ≤ ls.length * (n - 1) := by
    intro ls hls; induction ls with
    | nil => simp
    | cons a rest ih =>
      have ha := hls a (by simp)
      obtain ⟨q, hq⟩ := ha.2
      have hq_pos : 1 ≤ q := by cases q with | zero => simp at hq; omega | succ _ => omega
      have hdiv_eq : n / a = q := Nat.div_eq_of_eq_mul_right (by omega) hq
      have h2 := ih (fun e he => hls e (by simp [he]))
      simp [Nat.succ_mul] at *; omega
  have hlen_le3 : es.length ≤ 3 := by
    have hlow := hsum_lower es hdiv
    by_cases hgt : 4 ≤ es.length
    · have := Nat.mul_le_mul_right n hgt; omega
    · omega
  have hlen_ge2 : 2 ≤ es.length := by
    have hup := hsum_upper es hdiv
    by_cases hlt : es.length ≤ 1
    · have := Nat.mul_le_mul_right (n - 1) hlt; omega
    · omega
  match es with
  | [e1, e2] =>
    left
    have h1 := hdiv e1 (by simp)
    have h2 := hdiv e2 (by simp)
    obtain ⟨q1, hq1⟩ := h1.2
    obtain ⟨q2, hq2⟩ := h2.2
    have hd1 : n / e1 = q1 := Nat.div_eq_of_eq_mul_right (by omega) hq1
    have hd2 : n / e2 = q2 := Nat.div_eq_of_eq_mul_right (by omega) hq2
    have hq1_pos : 1 ≤ q1 := by cases q1 with | zero => simp at hq1; omega | succ _ => omega
    have hq2_pos : 1 ≤ q2 := by cases q2 with | zero => simp at hq2; omega | succ _ => omega
    simp [hd1, hd2] at heq
    have hq1_eq1 : q1 = 1 := by omega
    have hq2_eq1 : q2 = 1 := by omega
    have he1 : e1 = n := by rw [hq1_eq1, Nat.mul_one] at hq1; exact hq1.symm
    have he2 : e2 = n := by rw [hq2_eq1, Nat.mul_one] at hq2; exact hq2.symm
    rw [he1, he2]
  | [e1, e2, e3] =>
    right
    have h12 : e1 ≤ e2 := (List.pairwise_cons.mp hsorted).1 e2 (by simp)
    have h13 : e1 ≤ e3 := (List.pairwise_cons.mp hsorted).1 e3 (by simp)
    have h23 : e2 ≤ e3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 e3 (by simp)
    have h1 := hdiv e1 (by simp)
    have h2 := hdiv e2 (by simp)
    have h3 := hdiv e3 (by simp)
    obtain ⟨q1, hq1⟩ := h1.2
    obtain ⟨q2, hq2⟩ := h2.2
    obtain ⟨q3, hq3⟩ := h3.2
    have hd1 : n / e1 = q1 := Nat.div_eq_of_eq_mul_right (by omega) hq1
    have hd2 : n / e2 = q2 := Nat.div_eq_of_eq_mul_right (by omega) hq2
    have hd3 : n / e3 = q3 := Nat.div_eq_of_eq_mul_right (by omega) hq3
    simp [hd1, hd2, hd3] at heq
    -- 簡約式：q1 + q2 + q3 = n + 2
    have hqsum : q1 + q2 + q3 = n + 2 := by
      have hq1_le : q1 ≤ n := by
        have h := Nat.mul_le_mul_right q1 h1.1; omega
      have hq2_le : q2 ≤ n := by
        have h := Nat.mul_le_mul_right q2 h2.1; omega
      have hq3_le : q3 ≤ n := by
        have h := Nat.mul_le_mul_right q3 h3.1; omega
      omega
    -- e1 = 2 を示す（もし e1 ≥ 3 なら q1 + q2 + q3 ≤ n）
    have he1_eq2 : e1 = 2 := by
      by_cases hgt : 3 ≤ e1
      · have h3q1 : 3 * q1 ≤ n := by have := Nat.mul_le_mul_right q1 hgt; omega
        have h3q2 : 3 * q2 ≤ n := by have := Nat.mul_le_mul_right q2 (Nat.le_trans hgt h12); omega
        have h3q3 : 3 * q3 ≤ n := by have := Nat.mul_le_mul_right q3 (Nat.le_trans hgt h13); omega
        omega
      · omega
    subst he1_eq2
    -- e2 = 2 または e2 = 3 を示す（もし e2 ≥ 4 なら n/2 + n/4 + n/4 ≤ n）
    have he2_cases : e2 = 2 ∨ e2 = 3 := by
      by_cases hgt : 4 ≤ e2
      · have h4q2 : 4 * q2 ≤ n := by have := Nat.mul_le_mul_right q2 hgt; omega
        have h4q3 : 4 * q3 ≤ n := by have := Nat.mul_le_mul_right q3 (Nat.le_trans hgt h23); omega
        omega
      · omega
    rcases he2_cases with he2_2 | he2_3
    · subst he2_2
      left
      have hq12 : q1 = q2 := by omega
      have hq3_eq2 : q3 = 2 := by omega
      rw [hq3_eq2] at hq3
      have he3_eq : e3 = q1 := by omega
      exact ⟨e3, h23, by rw [he3_eq]; exact hq1, by rw [he3_eq]⟩
    · subst he2_3
      -- e1 = 2, e2 = 3 なので e3 ∈ {3, 4, 5}（e3 ≥ 6 なら n/2 + n/3 + n/6 = n）
      have he3_cases : e3 = 3 ∨ e3 = 4 ∨ e3 = 5 := by
        by_cases hgt : 6 ≤ e3
        · have h6q3 : 6 * q3 ≤ n := by have := Nat.mul_le_mul_right q3 hgt; omega
          omega
        · omega
      rcases he3_cases with he3_3 | he3_4 | he3_5
      · subst he3_3; right; left; exact ⟨by omega, rfl⟩
      · subst he3_4; right; right; left; exact ⟨by omega, rfl⟩
      · subst he3_5; right; right; right; exact ⟨by omega, rfl⟩
-- @end:v1-c04-s10-thm-so3-classification

-- =========================================================================
-- 4.10.2 5 つの正多面体（プラトン立体）のオイラーの公式と回転群の位数
-- =========================================================================

/-- 正多面体の組合せデータ `(頂点数 V, 辺数 E, 面数 F, 各面の辺数 p, 各頂点の次数 q)`。 -/
structure PlatonicSolid where
  V : Nat
  E : Nat
  F : Nat
  p : Nat
  q : Nat

-- @begin:v1-c04-s10-prop-polyhedral-orders
theorem prop_platonic_solids_euler_and_orders :
    let tetra : PlatonicSolid := ⟨4, 6, 4, 3, 3⟩
    let cube  : PlatonicSolid := ⟨8, 12, 6, 4, 3⟩
    let octa  : PlatonicSolid := ⟨6, 12, 8, 3, 4⟩
    let dodec : PlatonicSolid := ⟨20, 30, 12, 5, 3⟩
    let icosa : PlatonicSolid := ⟨12, 30, 20, 3, 5⟩
    let ok (s : PlatonicSolid) (ord : Nat) : Prop :=
      (s.V + s.F = s.E + 2) ∧
      s.F * s.p = ord ∧
      s.E * 2 = ord ∧
      s.V * s.q = ord
    ok tetra 12 ∧ ok cube 24 ∧ ok octa 24 ∧ ok dodec 60 ∧ ok icosa 60 := by
  decide
-- @end:v1-c04-s10-prop-polyhedral-orders

end MathTextbook.Vol1.Ch04
