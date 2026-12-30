import MathTextbook.Vol2.Ch02_Sec02_FreeModuleDim

/-
  MathTextbook — 第2巻 第2章 2.4「テンソル積と双対加群」
  双線形写像のカリー化（Tensor-Hom 随伴の核）と二重双対評価写像の形式証明。
-/

namespace MathTextbook.Vol2.Ch02.TensorDual

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch02.ModuleDef
open MathTextbook.Vol2.Ch02.FreeDet

universe u v

/-- 可換環 `R` 上の `Hom_R(M, N)` は再び `R`-加群。 -/
instance homModInst {R : Type u} [CommRing R] {M N : Type v} [Module R M] [Module R N] :
    Module R (LinearMap R M N) where
  add f g := {
    toFun := fun m => (Module.add R) (f.toFun m) (g.toFun m)
    map_add := fun a b => by
      rw [f.map_add, g.map_add]
      calc _ = (Module.add R) (f.toFun a) ((Module.add R) ((Module.add R) (f.toFun b) (g.toFun a)) (g.toFun b)) := by
            rw [Module.add_assoc, ← Module.add_assoc (f.toFun b)]
        _ = (Module.add R) (f.toFun a) ((Module.add R) ((Module.add R) (g.toFun a) (f.toFun b)) (g.toFun b)) := by
            rw [Module.add_comm (f.toFun b) (g.toFun a)]
        _ = _ := by rw [Module.add_assoc (g.toFun a), ← Module.add_assoc]
    map_smul := fun r a => by rw [f.map_smul, g.map_smul, Module.smul_add]
  }
  zero := {
    toFun := fun _ => (Module.zero R)
    map_add := fun _ _ => (Module.zero_add _).symm
    map_smul := fun r _ => (prop_smul_zero r).symm
  }
  neg f := {
    toFun := fun m => (Module.neg R) (f.toFun m)
    map_add := fun a b => by
      rw [f.map_add]
      have hs : (Module.add R) ((Module.add R) (f.toFun a) (f.toFun b))
                           ((Module.add R) ((Module.neg R) (f.toFun a)) ((Module.neg R) (f.toFun b))) = (Module.zero R) := by
        calc _ = (Module.add R) (f.toFun a) ((Module.add R) ((Module.add R) (f.toFun b) ((Module.neg R) (f.toFun a))) ((Module.neg R) (f.toFun b))) := by
              rw [Module.add_assoc, ← Module.add_assoc (f.toFun b)]
          _ = (Module.add R) (f.toFun a) ((Module.add R) ((Module.add R) ((Module.neg R) (f.toFun a)) (f.toFun b)) ((Module.neg R) (f.toFun b))) := by
              rw [Module.add_comm (f.toFun b) ((Module.neg R) (f.toFun a))]
          _ = (Module.add R) (f.toFun a) ((Module.neg R) (f.toFun a)) := by
              rw [Module.add_assoc ((Module.neg R) (f.toFun a)), Module.add_neg, Module.add_zero]
          _ = (Module.zero R) := Module.add_neg _
      calc (Module.neg R) ((Module.add R) (f.toFun a) (f.toFun b))
          = (Module.add R) ((Module.neg R) ((Module.add R) (f.toFun a) (f.toFun b))) (Module.zero R) := (Module.add_zero _).symm
        _ = (Module.add R) ((Module.neg R) _) ((Module.add R) ((Module.add R) (f.toFun a) (f.toFun b))
              ((Module.add R) ((Module.neg R) (f.toFun a)) ((Module.neg R) (f.toFun b)))) := by rw [hs]
        _ = _ := by rw [← Module.add_assoc, Module.neg_add, Module.zero_add]
    map_smul := fun r a => by
      rw [f.map_smul]
      calc (Module.neg R) (Module.smul r (f.toFun a))
          = Module.smul (Ring.neg r) (f.toFun a) := (prop_neg_smul r _).symm
        _ = Module.smul (Ring.mul r (Ring.neg Ring.one)) (f.toFun a) := by
            rw [prop_ring_mul_neg, Ring.mul_one]
        _ = Module.smul r (Module.smul (Ring.neg Ring.one) (f.toFun a)) := Module.mul_smul _ _ _
        _ = Module.smul r ((Module.neg R) (f.toFun a)) := by rw [prop_neg_smul, Module.one_smul]
  }
  smul r f := {
    toFun := fun m => Module.smul r (f.toFun m)
    map_add := fun a b => by rw [f.map_add, Module.smul_add]
    map_smul := fun s a => by
      rw [f.map_smul, ← Module.mul_smul, CommRing.mul_comm r s, Module.mul_smul]
  }
  add_assoc a b c := LinearMap.ext fun m => Module.add_assoc _ _ _
  zero_add a := LinearMap.ext fun m => Module.zero_add _
  add_zero a := LinearMap.ext fun m => Module.add_zero _
  neg_add a := LinearMap.ext fun m => Module.neg_add _
  add_neg a := LinearMap.ext fun m => Module.add_neg _
  add_comm a b := LinearMap.ext fun m => Module.add_comm _ _
  smul_add r a b := LinearMap.ext fun m => Module.smul_add r _ _
  add_smul r s a := LinearMap.ext fun m => Module.add_smul r s _
  mul_smul r s a := LinearMap.ext fun m => Module.mul_smul r s _
  one_smul a := LinearMap.ext fun m => Module.one_smul _

/-- `R`-双線形写像 `M × N → P`。 -/
structure BilinMap (R : Type u) [CommRing R] (M N P : Type v)
    [Module R M] [Module R N] [Module R P] where
  toFun : M → N → P
  map_add_left : ∀ (m₁ m₂ : M) (n : N), toFun ((Module.add R) m₁ m₂) n = (Module.add R) (toFun m₁ n) (toFun m₂ n)
  map_smul_left : ∀ (r : R) (m : M) (n : N), toFun (Module.smul r m) n = Module.smul r (toFun m n)
  map_add_right : ∀ (m : M) (n₁ n₂ : N), toFun m ((Module.add R) n₁ n₂) = (Module.add R) (toFun m n₁) (toFun m n₂)
  map_smul_right : ∀ (r : R) (m : M) (n : N), toFun m (Module.smul r n) = Module.smul r (toFun m n)

@[ext]
theorem BilinMap.ext {R : Type u} [CommRing R] {M N P : Type v}
    [Module R M] [Module R N] [Module R P] {B₁ B₂ : BilinMap R M N P}
    (h : ∀ m n, B₁.toFun m n = B₂.toFun m n) : B₁ = B₂ := by
  cases B₁; cases B₂; congr; funext m n; exact h m n

-- =========================================================================
-- 2.4.1 双線形写像と Tensor-Hom 随伴
-- =========================================================================

-- @begin:v2-c02-s04-thm-tensor-hom-adj
def bilinToHom {R : Type u} [CommRing R] {M N P : Type v}
    [Module R M] [Module R N] [Module R P]
    (B : BilinMap R M N P) : LinearMap R M (LinearMap R N P) where
  toFun m := {
    toFun := fun n => B.toFun m n
    map_add := B.map_add_right m
    map_smul := fun r n => B.map_smul_right r m n
  }
  map_add m₁ m₂ := LinearMap.ext fun n => B.map_add_left m₁ m₂ n
  map_smul r m := LinearMap.ext fun n => B.map_smul_left r m n

def homToBilin {R : Type u} [CommRing R] {M N P : Type v}
    [Module R M] [Module R N] [Module R P]
    (F : LinearMap R M (LinearMap R N P)) : BilinMap R M N P where
  toFun m n := (F.toFun m).toFun n
  map_add_left m₁ m₂ n := congrFun (congrArg LinearMap.toFun (F.map_add m₁ m₂)) n
  map_smul_left r m n := congrFun (congrArg LinearMap.toFun (F.map_smul r m)) n
  map_add_right m n₁ n₂ := (F.toFun m).map_add n₁ n₂
  map_smul_right r m n := (F.toFun m).map_smul r n

theorem thm_bilin_equiv_hom {R : Type u} [CommRing R] {M N P : Type v}
    [Module R M] [Module R N] [Module R P] :
    (∀ B : BilinMap R M N P, homToBilin (bilinToHom B) = B) ∧
    (∀ F : LinearMap R M (LinearMap R N P), bilinToHom (homToBilin F) = F) :=
  ⟨fun _ => rfl, fun _ => rfl⟩
-- @end:v2-c02-s04-thm-tensor-hom-adj

-- =========================================================================
-- 2.4.2 双対加群と自然な二重双対評価写像
-- =========================================================================

-- @begin:v2-c02-s04-prop-double-dual
/-- 双対加群 `M* = Hom_R(M, R)`。 -/
abbrev DualMod (R : Type u) [CommRing R] (M : Type u) [Module R M] :=
  LinearMap R M R

/-- 自然な評価写像 `ev : M → M**`, `m ↦ (φ ↦ φ(m))`。 -/
def evalDoubleDual {R : Type u} [CommRing R] (M : Type u) [Module R M] :
    LinearMap R M (DualMod R (DualMod R M)) where
  toFun m := {
    toFun := fun φ => φ.toFun m
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  map_add m₁ m₂ := LinearMap.ext fun φ => φ.map_add m₁ m₂
  map_smul r m := LinearMap.ext fun φ => φ.map_smul r m

theorem prop_double_dual_eval_apply {R : Type u} [CommRing R] {M : Type u} [Module R M]
    (m : M) (φ : DualMod R M) :
    ((evalDoubleDual M).toFun m).toFun φ = φ.toFun m := rfl
-- @end:v2-c02-s04-prop-double-dual

end MathTextbook.Vol2.Ch02.TensorDual
