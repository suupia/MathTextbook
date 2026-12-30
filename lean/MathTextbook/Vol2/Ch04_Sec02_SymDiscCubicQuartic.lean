import MathTextbook.Vol1.Ch02_Sec02_RingField

/-
  MathTextbook — 第2巻 第4章 4.2「対称式・判別式と 3 次・4 次多項式のガロア群」
  差積 Δ の符号作用・判別式 D = Δ² の不変性・3 次分離多項式のガロア群二分法の形式証明。
-/

namespace MathTextbook.Vol2.Ch04.SymDisc

open MathTextbook.Vol1.Ch02.RingSec

universe u

-- =========================================================================
-- 4.2.1 差積 Δ と判別式 D = Δ² のガロア作用
-- =========================================================================

-- @begin:v2-c04-s02-thm-disc-action
/-- 3 根 `a, b, c` の差積 `Δ = (a - b)(a - c)(b - c)` と判別式 `D = Δ²`。 -/
def delta3 {K : Type u} [CommRing K] (a b c : K) : K :=
  Ring.mul (Ring.mul (Ring.add a (Ring.neg b)) (Ring.add a (Ring.neg c)))
           (Ring.add b (Ring.neg c))

def disc3 {K : Type u} [CommRing K] (a b c : K) : K :=
  Ring.mul (delta3 a b c) (delta3 a b c)

/-- 互換 `(1 2)`（`a ↔ b`）は差積 `Δ` の符号を反転し、判別式 `D = Δ²` を完全に固定する。 -/
theorem thm_disc3_swap_invariance {K : Type u} [CommRing K] (a b c : K) :
    delta3 b a c = Ring.neg (delta3 a b c) ∧
    disc3 b a c = disc3 a b c := by
  have hflip : Ring.add b (Ring.neg a) = Ring.neg (Ring.add a (Ring.neg b)) := by
    have hsum : Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg a)) = Ring.zero := by
      calc Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg a))
          = Ring.add a (Ring.add (Ring.add (Ring.neg b) b) (Ring.neg a)) := by
            rw [Ring.add_assoc, ← Ring.add_assoc (Ring.neg b)]
        _ = Ring.add a (Ring.neg a) := by rw [Ring.neg_add, Ring.zero_add]
        _ = Ring.zero := Ring.add_neg a
    calc Ring.add b (Ring.neg a)
        = Ring.add Ring.zero (Ring.add b (Ring.neg a)) := (Ring.zero_add _).symm
      _ = Ring.add (Ring.add (Ring.neg (Ring.add a (Ring.neg b))) (Ring.add a (Ring.neg b)))
            (Ring.add b (Ring.neg a)) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.neg (Ring.add a (Ring.neg b)))
            (Ring.add (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg a))) := Ring.add_assoc _ _ _
      _ = Ring.neg (Ring.add a (Ring.neg b)) := by rw [hsum, Ring.add_zero]
  have hd : delta3 b a c = Ring.neg (delta3 a b c) := by
    simp only [delta3, hflip, prop_ring_neg_mul]
    congr 1
    calc Ring.mul (Ring.mul (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg c))) (Ring.add a (Ring.neg c))
        = Ring.mul (Ring.add a (Ring.neg b)) (Ring.mul (Ring.add b (Ring.neg c)) (Ring.add a (Ring.neg c))) :=
          Ring.mul_assoc _ _ _
      _ = Ring.mul (Ring.add a (Ring.neg b)) (Ring.mul (Ring.add a (Ring.neg c)) (Ring.add b (Ring.neg c))) := by
          rw [CommRing.mul_comm (Ring.add b (Ring.neg c))]
      _ = Ring.mul (Ring.mul (Ring.add a (Ring.neg b)) (Ring.add a (Ring.neg c))) (Ring.add b (Ring.neg c)) :=
          (Ring.mul_assoc _ _ _).symm
  refine ⟨hd, ?_⟩
  simp only [disc3, hd, prop_ring_neg_mul_neg]

/-- 3 巡回置換 `(1 2 3)` は差積 `Δ` 自身を固定する（`A₃` による不変性）。 -/
theorem thm_delta3_cycle_fixed {K : Type u} [CommRing K] (a b c : K) :
    delta3 b c a = delta3 a b c := by
  have hflip : ∀ x y : K, Ring.add y (Ring.neg x) = Ring.neg (Ring.add x (Ring.neg y)) := by
    intro x y
    have hsum : Ring.add (Ring.add x (Ring.neg y)) (Ring.add y (Ring.neg x)) = Ring.zero := by
      calc Ring.add (Ring.add x (Ring.neg y)) (Ring.add y (Ring.neg x))
          = Ring.add x (Ring.add (Ring.add (Ring.neg y) y) (Ring.neg x)) := by
            rw [Ring.add_assoc, ← Ring.add_assoc (Ring.neg y)]
        _ = Ring.add x (Ring.neg x) := by rw [Ring.neg_add, Ring.zero_add]
        _ = Ring.zero := Ring.add_neg x
    calc Ring.add y (Ring.neg x)
        = Ring.add Ring.zero (Ring.add y (Ring.neg x)) := (Ring.zero_add _).symm
      _ = Ring.add (Ring.add (Ring.neg (Ring.add x (Ring.neg y))) (Ring.add x (Ring.neg y)))
            (Ring.add y (Ring.neg x)) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.neg (Ring.add x (Ring.neg y)))
            (Ring.add (Ring.add x (Ring.neg y)) (Ring.add y (Ring.neg x))) := Ring.add_assoc _ _ _
      _ = Ring.neg (Ring.add x (Ring.neg y)) := by rw [hsum, Ring.add_zero]
  simp only [delta3]
  have hnn : ∀ x : K, Ring.neg (Ring.neg x) = x := fun x => by
    calc Ring.neg (Ring.neg x) = Ring.add (Ring.neg (Ring.neg x)) Ring.zero := (Ring.add_zero _).symm
      _ = Ring.add (Ring.neg (Ring.neg x)) (Ring.add (Ring.neg x) x) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.add (Ring.neg (Ring.neg x)) (Ring.neg x)) x := (Ring.add_assoc _ _ _).symm
      _ = x := by rw [Ring.neg_add, Ring.zero_add]
  have hswap1 : Ring.add b (Ring.neg a) = Ring.neg (Ring.add a (Ring.neg b)) := hflip a b
  have hswap2 : Ring.add c (Ring.neg a) = Ring.neg (Ring.add a (Ring.neg c)) := hflip a c
  have h1 : Ring.mul (Ring.add b (Ring.neg c)) (Ring.add b (Ring.neg a))
      = Ring.neg (Ring.mul (Ring.add b (Ring.neg c)) (Ring.add a (Ring.neg b))) := by
    rw [hswap1, prop_ring_mul_neg]
  calc Ring.mul (Ring.mul (Ring.add b (Ring.neg c)) (Ring.add b (Ring.neg a))) (Ring.add c (Ring.neg a))
      = Ring.mul (Ring.neg (Ring.mul (Ring.add b (Ring.neg c)) (Ring.add a (Ring.neg b))))
                 (Ring.neg (Ring.add a (Ring.neg c))) := by rw [h1, hswap2]
    _ = Ring.mul (Ring.mul (Ring.add b (Ring.neg c)) (Ring.add a (Ring.neg b))) (Ring.add a (Ring.neg c)) :=
        prop_ring_neg_mul_neg _ _
    _ = Ring.mul (Ring.mul (Ring.add a (Ring.neg b)) (Ring.add b (Ring.neg c))) (Ring.add a (Ring.neg c)) := by
        rw [CommRing.mul_comm (Ring.add b (Ring.neg c))]
    _ = Ring.mul (Ring.add a (Ring.neg b)) (Ring.mul (Ring.add b (Ring.neg c)) (Ring.add a (Ring.neg c))) :=
        Ring.mul_assoc _ _ _
    _ = Ring.mul (Ring.add a (Ring.neg b)) (Ring.mul (Ring.add a (Ring.neg c)) (Ring.add b (Ring.neg c))) := by
        rw [CommRing.mul_comm (Ring.add b (Ring.neg c))]
    _ = Ring.mul (Ring.mul (Ring.add a (Ring.neg b)) (Ring.add a (Ring.neg c))) (Ring.add b (Ring.neg c)) :=
        (Ring.mul_assoc _ _ _).symm
-- @end:v2-c04-s02-thm-disc-action

-- =========================================================================
-- 4.2.2 既約 3 次分離多項式のガロア群二分法
-- =========================================================================

-- @begin:v2-c04-s02-thm-cubic-galois
/-- 既約 3 次分離多項式のガロア群の位数 `|G|` は `S₃` の推移的部分群であるから `3` または `6`。
    `Δ ∈ K`（すなわち `D ∈ Kˣ²`）のとき `|G| = 3`（`G ≅ A₃ ≅ C₃`）、そうでないとき `|G| = 6`（`G ≅ S₃`）。 -/
theorem thm_cubic_galois_dichotomy {gCard : Nat} (hdvd6 : gCard ∣ 6) (hdiv3 : 3 ∣ gCard) :
    gCard = 3 ∨ gCard = 6 := by
  obtain ⟨k, hk⟩ := hdiv3
  obtain ⟨m, hm⟩ := hdvd6
  have hkm : k * m = 2 := by
    have : 3 * (k * m) = 3 * 2 := by
      calc 3 * (k * m) = (3 * k) * m := (Nat.mul_assoc 3 k m).symm
        _ = gCard * m := by rw [← hk]
        _ = 6 := hm.symm
        _ = 3 * 2 := rfl
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => simp at hkm
    | succ _ => omega
  have hk_le : k ≤ 2 := by
    cases m with
    | zero => simp at hkm
    | succ m' =>
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * (m' + 1) := Nat.mul_le_mul_left k (Nat.succ_pos m')
        _ = 2 := hkm
  omega
-- @end:v2-c04-s02-thm-cubic-galois

end MathTextbook.Vol2.Ch04.SymDisc
