import MathTextbook.Vol1.Ch02_Sec02_RingField

/-
  MathTextbook — 第1巻 第3章 3.1「3 次方程式と 4 次方程式の解法」
  可換環上でのカルダノの恒等式（3 次）とフェラーリの分解恒等式（4 次）の形式証明。
-/

namespace MathTextbook.Vol1.Ch03

open MathTextbook.Vol1.Ch02.RingSec

universe u

section RingHelpers
variable {R : Type u} [CommRing R]

private local instance : Std.Associative (α := R) Ring.add := ⟨Ring.add_assoc⟩
private local instance : Std.Commutative (α := R) Ring.add := ⟨Ring.add_comm⟩

private abbrev rAdd (a b : R) : R := Ring.add a b
private abbrev rMul (a b : R) : R := Ring.mul a b
private abbrev rNeg (a : R) : R := Ring.neg a
private abbrev rSub (a b : R) : R := Ring.add a (Ring.neg b)
private abbrev rZero : R := Ring.zero
private abbrev rOne : R := Ring.one

private def rPow (a : R) : Nat → R
  | 0 => rOne
  | n + 1 => rMul (rPow a n) a

private def rMulNat (n : Nat) (a : R) : R :=
  match n with
  | 0 => rZero
  | k + 1 => rAdd (rMulNat k a) a

-- @begin:v1-c03-s01-thm-vieta-depressed
/-- カルダノの恒等式：`(u + v)³ = (u³ + v³) + 3uv(u + v)`。 -/
theorem thm_cardano_identity (u v : R) :
    rPow (rAdd u v) 3 =
      rAdd (rAdd (rPow u 3) (rPow v 3)) (rMulNat 3 (rMul (rMul u v) (rAdd u v))) := by
  simp only [rPow, rMulNat, rAdd, rMul, rZero, rOne]
  rw [Ring.one_mul, Ring.one_mul, Ring.one_mul, Ring.zero_add]
  have hL :
      Ring.mul (Ring.mul (Ring.add u v) (Ring.add u v)) (Ring.add u v) =
        Ring.add (Ring.add (Ring.mul (Ring.mul u u) u) (Ring.mul (Ring.mul v v) v))
          (Ring.add (Ring.add (Ring.mul (Ring.mul u u) v) (Ring.mul u (Ring.mul v v)))
            (Ring.add (Ring.add (Ring.mul (Ring.mul u u) v) (Ring.mul u (Ring.mul v v)))
                      (Ring.add (Ring.mul (Ring.mul u u) v) (Ring.mul u (Ring.mul v v))))) := by
    simp only [Ring.left_distrib, Ring.right_distrib]
    have h1 : Ring.mul (Ring.mul u v) u = Ring.mul (Ring.mul u u) v := by
      rw [Ring.mul_assoc, CommRing.mul_comm v u, ← Ring.mul_assoc]
    have h2 : Ring.mul (Ring.mul v u) u = Ring.mul (Ring.mul u u) v := by
      rw [CommRing.mul_comm v u, h1]
    have h3 : Ring.mul (Ring.mul v v) u = Ring.mul u (Ring.mul v v) :=
      CommRing.mul_comm _ _
    have h5 : Ring.mul (Ring.mul u v) v = Ring.mul u (Ring.mul v v) :=
      Ring.mul_assoc u v v
    have h6 : Ring.mul (Ring.mul v u) v = Ring.mul u (Ring.mul v v) := by
      rw [CommRing.mul_comm v u, Ring.mul_assoc]
    rw [h1, h2, h3, h5, h6]
    ac_rfl
  have huv : Ring.mul (Ring.mul u v) (Ring.add u v) =
      Ring.add (Ring.mul (Ring.mul u u) v) (Ring.mul u (Ring.mul v v)) := by
    rw [Ring.left_distrib]
    have h1 : Ring.mul (Ring.mul u v) u = Ring.mul (Ring.mul u u) v := by
      rw [Ring.mul_assoc, CommRing.mul_comm v u, ← Ring.mul_assoc]
    have h2 : Ring.mul (Ring.mul u v) v = Ring.mul u (Ring.mul v v) :=
      Ring.mul_assoc u v v
    rw [h1, h2]
  rw [hL, huv]
  ac_rfl

/-- カルダノの解の公式：`u³ + v³ = -q` かつ `3uv = -p` ならば `x = u + v` は `x³ + px + q = 0` の解。 -/
theorem thm_cardano_root (p q u v : R)
    (hsum : rAdd (rPow u 3) (rPow v 3) = rNeg q)
    (hprod : rMulNat 3 (rMul u v) = rNeg p) :
    rAdd (rAdd (rPow (rAdd u v) 3) (rMul p (rAdd u v))) q = rZero := by
  have h3mul : ∀ a b : R, rMul (rMulNat 3 a) b = rMulNat 3 (rMul a b) := by
    intro a b
    simp only [rMulNat, rAdd, rMul, rZero, Ring.zero_add, Ring.right_distrib]
  have hcard := thm_cardano_identity u v
  have hneg_p : rMulNat 3 (rMul (rMul u v) (rAdd u v)) = rNeg (rMul p (rAdd u v)) := by
    rw [← h3mul, hprod]
    exact prop_ring_neg_mul p (rAdd u v)
  rw [hcard, hsum, hneg_p]
  simp only [rAdd, rZero, rNeg]
  calc
    Ring.add (Ring.add (Ring.add (Ring.neg q) (Ring.neg (Ring.mul p (Ring.add u v))))
              (Ring.mul p (Ring.add u v))) q
        = Ring.add (Ring.add (Ring.neg q) q)
            (Ring.add (Ring.neg (Ring.mul p (Ring.add u v))) (Ring.mul p (Ring.add u v))) := by
          ac_rfl
    _ = Ring.add Ring.zero Ring.zero := by rw [Ring.neg_add, Ring.neg_add]
    _ = Ring.zero := Ring.zero_add _
-- @end:v1-c03-s01-thm-vieta-depressed

-- @begin:v1-c03-s01-thm-ferrari-resolvent
/-- フェラーリの 4 次分解恒等式：
    `(x² + t)² - ((2t - p)x² - qx + (t² - r)) = x⁴ + px² + qx + r`。 -/
theorem thm_ferrari_identity (p q r t x : R) :
    rSub (rPow (rAdd (rPow x 2) t) 2)
         (rAdd (rAdd (rMul (rSub (rMulNat 2 t) p) (rPow x 2))
                     (rMul (rNeg q) x))
               (rSub (rPow t 2) r))
    = rAdd (rAdd (rAdd (rPow x 4) (rMul p (rPow x 2))) (rMul q x)) r := by
  simp only [rPow, rMulNat, rSub, rAdd, rMul, rNeg, rZero, rOne]
  rw [Ring.one_mul, Ring.one_mul, Ring.one_mul, Ring.zero_add]
  have neg_add_dist : ∀ a b : R, Ring.neg (Ring.add a b) = Ring.add (Ring.neg a) (Ring.neg b) := by
    intro a b
    exact (@MathTextbook.Vol1.Ch02.prop_inv_mul_rev R (addGroup R) a b).trans (Ring.add_comm _ _)
  have neg_neg : ∀ a : R, Ring.neg (Ring.neg a) = a :=
    @MathTextbook.Vol1.Ch02.prop_inv_inv R (addGroup R)
  simp only [Ring.left_distrib, Ring.right_distrib, prop_ring_neg_mul, neg_add_dist, neg_neg]
  rw [CommRing.mul_comm t (Ring.mul x x)]
  rw [← Ring.mul_assoc (Ring.mul x x) x x]
  let x4 := Ring.mul (Ring.mul (Ring.mul x x) x) x
  let tx2 := Ring.mul (Ring.mul x x) t
  let t2 := Ring.mul t t
  let px2 := Ring.mul p (Ring.mul x x)
  let qx := Ring.mul q x
  show
    Ring.add
      (Ring.add (Ring.add x4 tx2) (Ring.add tx2 t2))
      (Ring.add (Ring.add (Ring.add (Ring.add (Ring.neg tx2) (Ring.neg tx2)) px2) qx)
                (Ring.add (Ring.neg t2) r))
    = Ring.add (Ring.add (Ring.add x4 px2) qx) r
  calc
    Ring.add
        (Ring.add (Ring.add x4 tx2) (Ring.add tx2 t2))
        (Ring.add (Ring.add (Ring.add (Ring.add (Ring.neg tx2) (Ring.neg tx2)) px2) qx)
                  (Ring.add (Ring.neg t2) r))
        = Ring.add (Ring.add (Ring.add (Ring.add x4 px2) qx) r)
            (Ring.add (Ring.add (Ring.add tx2 (Ring.neg tx2)) (Ring.add tx2 (Ring.neg tx2)))
                      (Ring.add t2 (Ring.neg t2))) := by ac_rfl
    _ = Ring.add (Ring.add (Ring.add (Ring.add x4 px2) qx) r)
            (Ring.add (Ring.add Ring.zero Ring.zero) Ring.zero) := by
          rw [Ring.add_neg, Ring.add_neg]
    _ = Ring.add (Ring.add (Ring.add x4 px2) qx) r := by
          rw [Ring.add_zero, Ring.add_zero, Ring.add_zero]
-- @end:v1-c03-s01-thm-ferrari-resolvent

end RingHelpers

end MathTextbook.Vol1.Ch03
