/-
  MathTextbook — 第2巻 第4章 4.4「定規とコンパスによる作図問題」
  2 次拡大塔で得られる元の次数が 2 の冪であることと、立方体倍積・角の三等分の作図不能性。
-/

namespace MathTextbook.Vol2.Ch04.Constructibility

-- =========================================================================
-- 4.4.1 作図可能な数の次数は 2 の冪
-- =========================================================================

-- @begin:v2-c04-s04-thm-constructible-deg
/-- 1 ステップごとに次数 1 または 2 の拡大を積み重ねた塔の全体次数は必ず `2ᵐ` の形になる。 -/
inductive IsPow2 : Nat → Prop
  | one : IsPow2 1
  | twice {n : Nat} : IsPow2 n → IsPow2 (2 * n)

theorem thm_tower_step_pow2 {d : Nat} (hd : IsPow2 d) {step : Nat}
    (hstep : step = 1 ∨ step = 2) : IsPow2 (step * d) := by
  rcases hstep with rfl | rfl
  · rw [Nat.one_mul]; exact hd
  · exact IsPow2.twice hd

/-- `n` が 2 の冪であり、かつ `d ∣ n` ならば `d` 自身も 2 の冪である（塔の公式の応用）。 -/
theorem thm_divisor_of_pow2_is_pow2 : ∀ {n d : Nat}, IsPow2 n → d ∣ n → IsPow2 d := by
  intro n d hn
  induction hn generalizing d with
  | one =>
    intro ⟨k, hk⟩
    have hd1 : d = 1 := by
      cases d with
      | zero => simp at hk
      | succ d' =>
        cases k with
        | zero => simp at hk
        | succ k' =>
          have : (d' + 1) * (k' + 1) = 1 := hk.symm
          exact Nat.eq_one_of_mul_eq_one_right this
    rw [hd1]; exact IsPow2.one
  | @twice m hm ih =>
    intro ⟨k, hk⟩
    have h2dvd : 2 ∣ d ∨ ∃ q, d = q ∧ q ∣ m := by
      cases (Nat.mod_two_eq_zero_or_one d) with
      | inl hev =>
        left; exact ⟨d / 2, by omega⟩
      | inr hodd =>
        right
        refine ⟨d, rfl, ?_⟩
        have hkeven : k % 2 = 0 := by
          have hmod : (d * k) % 2 = 0 := by rw [← hk]; omega
          rw [Nat.mul_mod, hodd, Nat.one_mul] at hmod
          omega
        refine ⟨k / 2, ?_⟩
        have hk2 : k = 2 * (k / 2) := by omega
        have hmul : 2 * m = 2 * (d * (k / 2)) := by
          calc 2 * m = d * k := hk
            _ = d * (2 * (k / 2)) := congrArg (d * ·) hk2
            _ = 2 * (d * (k / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    rcases h2dvd with ⟨q, rfl⟩ | ⟨_, rfl, hqm⟩
    · have hqm : q ∣ m := by
        refine ⟨k, ?_⟩
        have hmul : 2 * m = 2 * (q * k) := by rw [hk, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
      exact IsPow2.twice (ih hqm)
    · exact ih hqm
-- @end:v2-c04-s04-thm-constructible-deg

-- =========================================================================
-- 4.4.2 立方体倍積（∛2）と角の三等分（cos 20°）は作図不能
-- =========================================================================

-- @begin:v2-c04-s04-cor-impossible-constructions
/-- `3` は 2 の冪ではない。 -/
theorem cor_three_not_pow2 : ¬ IsPow2 3 := by
  have hne : ∀ {n : Nat}, IsPow2 n → n ≠ 3 := by
    intro n hn
    cases hn with
    | one => decide
    | @twice m hm => omega
  exact fun h => hne h rfl

/-- 次数 `3` の代数的数（`∛2` や `cos 20°`）は 2 次拡大の塔には含まれない（作図不能）。 -/
theorem cor_deg3_not_constructible {N : Nat} (hN : IsPow2 N) : ¬ (3 ∣ N) := by
  intro hdvd
  exact cor_three_not_pow2 (thm_divisor_of_pow2_is_pow2 hN hdvd)
-- @end:v2-c04-s04-cor-impossible-constructions

end MathTextbook.Vol2.Ch04.Constructibility
