import MathTextbook.Vol2.Ch02_Sec01_ModuleDef

/-
  MathTextbook — 第2巻 第2章 2.2「自由加群・表現行列と行列式」
  自由加群 Rⁿ の普遍性・2×2 行列式の乗法性の形式証明。
-/

namespace MathTextbook.Vol2.Ch02.FreeDet

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch02.ModuleDef

universe u v

/-- 有限直積 `R² = R × R` 上の自由加群構造。 -/
instance prodModInst {R : Type u} [Ring R] {M : Type v} {N : Type v} [Module R M] [Module R N] :
    Module R (M × N) where
  add p q := ((Module.add R) p.1 q.1, (Module.add R) p.2 q.2)
  zero := ((Module.zero R), (Module.zero R))
  neg p := ((Module.neg R) p.1, (Module.neg R) p.2)
  smul r p := (Module.smul r p.1, Module.smul r p.2)
  add_assoc a b c := Prod.ext (Module.add_assoc a.1 b.1 c.1) (Module.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Module.zero_add a.1) (Module.zero_add a.2)
  add_zero a := Prod.ext (Module.add_zero a.1) (Module.add_zero a.2)
  neg_add a := Prod.ext (Module.neg_add a.1) (Module.neg_add a.2)
  add_neg a := Prod.ext (Module.add_neg a.1) (Module.add_neg a.2)
  add_comm a b := Prod.ext (Module.add_comm a.1 b.1) (Module.add_comm a.2 b.2)
  smul_add r a b := Prod.ext (Module.smul_add r a.1 b.1) (Module.smul_add r a.2 b.2)
  add_smul r s a := Prod.ext (Module.add_smul r s a.1) (Module.add_smul r s a.2)
  mul_smul r s a := Prod.ext (Module.mul_smul r s a.1) (Module.mul_smul r s a.2)
  one_smul a := Prod.ext (Module.one_smul a.1) (Module.one_smul a.2)

instance selfModInst {R : Type u} [Ring R] : Module R R where
  add := Ring.add
  zero := Ring.zero
  neg := Ring.neg
  smul := Ring.mul
  add_assoc := Ring.add_assoc
  zero_add := Ring.zero_add
  add_zero := Ring.add_zero
  neg_add := Ring.neg_add
  add_neg := Ring.add_neg
  add_comm := Ring.add_comm
  smul_add := Ring.left_distrib
  add_smul := Ring.right_distrib
  mul_smul := Ring.mul_assoc
  one_smul := Ring.one_mul

-- =========================================================================
-- 2.2.1 自由加群 R² の普遍性
-- =========================================================================

-- @begin:v2-c02-s02-thm-free-univ
theorem thm_free_pair_univ {R : Type u} [Ring R] {M : Type v} [Module R M] (m₁ m₂ : M) :
    ∃ f : LinearMap R (R × R) M,
      (f.toFun (Ring.one, Ring.zero) = m₁ ∧ f.toFun (Ring.zero, Ring.one) = m₂) ∧
      (∀ g : LinearMap R (R × R) M,
        g.toFun (Ring.one, Ring.zero) = m₁ → g.toFun (Ring.zero, Ring.one) = m₂ → g = f) := by
  let f : LinearMap R (R × R) M := {
    toFun := fun p => (Module.add R) (Module.smul p.1 m₁) (Module.smul p.2 m₂)
    map_add := fun a b => by
      show (Module.add R) (Module.smul (Ring.add a.1 b.1) m₁) (Module.smul (Ring.add a.2 b.2) m₂)
        = (Module.add R) ((Module.add R) (Module.smul a.1 m₁) (Module.smul a.2 m₂))
                     ((Module.add R) (Module.smul b.1 m₁) (Module.smul b.2 m₂))
      rw [Module.add_smul, Module.add_smul]
      calc _ = (Module.add R) (Module.smul a.1 m₁) ((Module.add R) ((Module.add R) (Module.smul b.1 m₁) (Module.smul a.2 m₂)) (Module.smul b.2 m₂)) := by
            rw [Module.add_assoc, ← Module.add_assoc (Module.smul b.1 m₁)]
        _ = (Module.add R) (Module.smul a.1 m₁) ((Module.add R) ((Module.add R) (Module.smul a.2 m₂) (Module.smul b.1 m₁)) (Module.smul b.2 m₂)) := by
            rw [Module.add_comm (Module.smul b.1 m₁) (Module.smul a.2 m₂)]
        _ = _ := by rw [Module.add_assoc (Module.smul a.2 m₂), ← Module.add_assoc]
    map_smul := fun r a => by
      show (Module.add R) (Module.smul (Ring.mul r a.1) m₁) (Module.smul (Ring.mul r a.2) m₂)
        = Module.smul r ((Module.add R) (Module.smul a.1 m₁) (Module.smul a.2 m₂))
      rw [Module.mul_smul, Module.mul_smul, Module.smul_add]
  }
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · show (Module.add R) (Module.smul Ring.one m₁) (Module.smul Ring.zero m₂) = m₁
    rw [Module.one_smul, prop_zero_smul, Module.add_zero]
  · show (Module.add R) (Module.smul Ring.zero m₁) (Module.smul Ring.one m₂) = m₂
    rw [prop_zero_smul, Module.one_smul, Module.zero_add]
  · intro g h1 h2
    apply LinearMap.ext
    intro ⟨r, s⟩
    have hsplit : (r, s) = (Module.add R) (Module.smul r (Ring.one, Ring.zero))
                                      (Module.smul s (Ring.zero, Ring.one)) := by
      apply Prod.ext
      · show r = Ring.add (Ring.mul r Ring.one) (Ring.mul s Ring.zero)
        rw [Ring.mul_one, prop_ring_mul_zero, Ring.add_zero]
      · show s = Ring.add (Ring.mul r Ring.zero) (Ring.mul s Ring.one)
        rw [prop_ring_mul_zero, Ring.mul_one, Ring.zero_add]
    rw [hsplit, g.map_add, g.map_smul, g.map_smul, h1, h2, ← hsplit]
-- @end:v2-c02-s02-thm-free-univ

-- =========================================================================
-- 2.2.2 2×2 行列式の乗法性
-- =========================================================================

/-- 2×2 行列。 -/
structure Mat2 (R : Type u) where
  a : R
  b : R
  c : R
  d : R

def mat2Mul {R : Type u} [CommRing R] (A B : Mat2 R) : Mat2 R where
  a := Ring.add (Ring.mul A.a B.a) (Ring.mul A.b B.c)
  b := Ring.add (Ring.mul A.a B.b) (Ring.mul A.b B.d)
  c := Ring.add (Ring.mul A.c B.a) (Ring.mul A.d B.c)
  d := Ring.add (Ring.mul A.c B.b) (Ring.mul A.d B.d)

def det2 {R : Type u} [CommRing R] (A : Mat2 R) : R :=
  Ring.add (Ring.mul A.a A.d) (Ring.neg (Ring.mul A.b A.c))

private local instance matAddA {R : Type u} [CommRing R] : Std.Associative (α := R) Ring.add := ⟨Ring.add_assoc⟩
private local instance matAddC {R : Type u} [CommRing R] : Std.Commutative (α := R) Ring.add := ⟨Ring.add_comm⟩
private local instance matMulA {R : Type u} [CommRing R] : Std.Associative (α := R) Ring.mul := ⟨Ring.mul_assoc⟩
private local instance matMulC {R : Type u} [CommRing R] : Std.Commutative (α := R) Ring.mul := ⟨CommRing.mul_comm⟩

private theorem mat_neg_add {R : Type u} [CommRing R] (x y : R) :
    Ring.neg (Ring.add x y) = Ring.add (Ring.neg x) (Ring.neg y) := by
  have hs : Ring.add (Ring.add x y) (Ring.add (Ring.neg x) (Ring.neg y)) = Ring.zero := by
    calc Ring.add (Ring.add x y) (Ring.add (Ring.neg x) (Ring.neg y))
        = Ring.add (Ring.add x (Ring.neg x)) (Ring.add y (Ring.neg y)) := by ac_rfl
      _ = Ring.zero := by rw [Ring.add_neg, Ring.add_neg, Ring.zero_add]
  calc Ring.neg (Ring.add x y) = Ring.add (Ring.neg (Ring.add x y)) Ring.zero := (Ring.add_zero _).symm
    _ = Ring.add (Ring.neg (Ring.add x y)) (Ring.add (Ring.add x y) (Ring.add (Ring.neg x) (Ring.neg y))) := by rw [hs]
    _ = Ring.add (Ring.add (Ring.neg (Ring.add x y)) (Ring.add x y)) (Ring.add (Ring.neg x) (Ring.neg y)) := (Ring.add_assoc _ _ _).symm
    _ = Ring.add (Ring.neg x) (Ring.neg y) := by rw [Ring.neg_add, Ring.zero_add]

-- @begin:v2-c02-s02-thm-det2-mul
theorem thm_det2_mul {R : Type u} [CommRing R] (A B : Mat2 R) :
    det2 (mat2Mul A B) = Ring.mul (det2 A) (det2 B) := by
  simp only [det2, mat2Mul, Ring.left_distrib, Ring.right_distrib,
             prop_ring_neg_mul, prop_ring_mul_neg, mat_neg_add]
  have h1 : Ring.mul (Ring.mul A.a B.a) (Ring.mul A.c B.b) = Ring.mul (Ring.mul A.a B.b) (Ring.mul A.c B.a) := by ac_rfl
  have h2 : Ring.mul (Ring.mul A.b B.c) (Ring.mul A.d B.d) = Ring.mul (Ring.mul A.b B.d) (Ring.mul A.d B.c) := by ac_rfl
  have h3 : Ring.mul (Ring.mul A.a B.a) (Ring.mul A.d B.d) = Ring.mul (Ring.mul A.a A.d) (Ring.mul B.a B.d) := by ac_rfl
  have h4 : Ring.mul (Ring.mul A.b B.c) (Ring.mul A.c B.b) = Ring.mul (Ring.mul A.b A.c) (Ring.mul B.b B.c) := by ac_rfl
  have h5 : Ring.mul (Ring.mul A.a B.b) (Ring.mul A.d B.c) = Ring.mul (Ring.mul A.a A.d) (Ring.mul B.b B.c) := by ac_rfl
  have h6 : Ring.mul (Ring.mul A.b B.d) (Ring.mul A.c B.a) = Ring.mul (Ring.mul A.b A.c) (Ring.mul B.a B.d) := by ac_rfl
  have mat_neg_neg : ∀ x : R, Ring.neg (Ring.neg x) = x := fun x => by
    calc Ring.neg (Ring.neg x) = Ring.add (Ring.neg (Ring.neg x)) Ring.zero := (Ring.add_zero _).symm
      _ = Ring.add (Ring.neg (Ring.neg x)) (Ring.add (Ring.neg x) x) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.add (Ring.neg (Ring.neg x)) (Ring.neg x)) x := (Ring.add_assoc _ _ _).symm
      _ = x := by rw [Ring.neg_add, Ring.zero_add]
  have h8 : Ring.mul (Ring.mul A.b A.c) (Ring.mul B.b B.c) = Ring.mul (Ring.mul A.b B.c) (Ring.mul A.c B.b) := by ac_rfl
  calc
    _ = Ring.add (Ring.add (Ring.add (Ring.mul (Ring.mul A.a B.a) (Ring.mul A.c B.b))
                                     (Ring.neg (Ring.mul (Ring.mul A.a B.b) (Ring.mul A.c B.a))))
                           (Ring.add (Ring.mul (Ring.mul A.b B.c) (Ring.mul A.d B.d))
                                     (Ring.neg (Ring.mul (Ring.mul A.b B.d) (Ring.mul A.d B.c)))))
                 (Ring.add (Ring.add (Ring.mul (Ring.mul A.a B.a) (Ring.mul A.d B.d))
                                     (Ring.neg (Ring.mul (Ring.mul A.a B.b) (Ring.mul A.d B.c))))
                           (Ring.add (Ring.neg (Ring.mul (Ring.mul A.b B.d) (Ring.mul A.c B.a)))
                                     (Ring.mul (Ring.mul A.b B.c) (Ring.mul A.c B.b)))) := by ac_rfl
    _ = Ring.add (Ring.add (Ring.mul (Ring.mul A.a A.d) (Ring.mul B.a B.d))
                           (Ring.neg (Ring.mul (Ring.mul A.a A.d) (Ring.mul B.b B.c))))
                 (Ring.add (Ring.neg (Ring.mul (Ring.mul A.b A.c) (Ring.mul B.a B.d)))
                           (Ring.mul (Ring.mul A.b A.c) (Ring.mul B.b B.c))) := by
        rw [h1, h2, Ring.add_neg, Ring.add_neg, Ring.zero_add, Ring.zero_add, h3, h4, h5, h6]
    _ = _ := by
        rw [mat_neg_neg, h8]
        ac_rfl
-- @end:v2-c02-s02-thm-det2-mul

end MathTextbook.Vol2.Ch02.FreeDet
