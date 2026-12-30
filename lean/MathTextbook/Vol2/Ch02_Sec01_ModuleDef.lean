import MathTextbook.Vol1.Ch02_Sec02_RingField

/-
  MathTextbook — 第2巻 第2章 2.1「環上の加群・部分加群と準同型」
  R-加群の基本則・剰余加群と第1準同型定理の形式証明。
-/

namespace MathTextbook.Vol2.Ch02.ModuleDef

open MathTextbook.Vol1.Ch02.RingSec

universe u v w

/-- 左 `R`-加群。 -/
class Module (R : Type u) [Ring R] (M : Type v) where
  add : M → M → M
  zero : M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add : ∀ a, add (neg a) a = zero
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (Ring.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (Ring.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul Ring.one a = a

/-- `R`-加群準同型（`R`-線形写像）。 -/
structure LinearMap (R : Type u) [Ring R] (M : Type v) (N : Type w) [Module R M] [Module R N] where
  toFun : M → N
  map_add : ∀ (a b : M), toFun ((Module.add R) a b) = (Module.add R) (toFun a) (toFun b)
  map_smul : ∀ (r : R) (a : M), toFun (Module.smul r a) = Module.smul r (toFun a)

@[ext]
theorem LinearMap.ext {R : Type u} [Ring R] {M : Type v} {N : Type w} [Module R M] [Module R N]
    {f g : LinearMap R M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

/-- 部分加群。 -/
structure Submodule (R : Type u) [Ring R] (M : Type v) [Module R M] where
  carrier : M → Prop
  zero_mem : carrier (Module.zero R)
  add_mem : ∀ {a b : M}, carrier a → carrier b → carrier ((Module.add R) a b)
  neg_mem : ∀ {a : M}, carrier a → carrier ((Module.neg R) a)
  smul_mem : ∀ (r : R) {a : M}, carrier a → carrier (Module.smul r a)

private theorem mod_add_left_cancel {R : Type u} [Ring R] {M : Type v} [Module R M]
    (a b c : M) (h : (Module.add R) a b = (Module.add R) a c) : b = c := by
  calc b = (Module.add R) (Module.zero R) b := (Module.zero_add b).symm
    _ = (Module.add R) ((Module.add R) ((Module.neg R) a) a) b := by rw [Module.neg_add]
    _ = (Module.add R) ((Module.neg R) a) ((Module.add R) a b) := Module.add_assoc _ _ _
    _ = (Module.add R) ((Module.neg R) a) ((Module.add R) a c) := by rw [h]
    _ = (Module.add R) ((Module.add R) ((Module.neg R) a) a) c := (Module.add_assoc _ _ _).symm
    _ = (Module.add R) (Module.zero R) c := by rw [Module.neg_add]
    _ = c := Module.zero_add c

private theorem mod_neg_unique {R : Type u} [Ring R] {M : Type v} [Module R M]
    (a b : M) (h : (Module.add R) a b = (Module.zero R)) : b = (Module.neg R) a := by
  apply mod_add_left_cancel (R := R) a b ((Module.neg R) a)
  rw [h, Module.add_neg]

-- =========================================================================
-- 2.1.1 R-加群の基本則
-- =========================================================================

-- @begin:v2-c02-s01-prop-module-basic
theorem prop_zero_smul {R : Type u} [Ring R] {M : Type v} [Module R M] (m : M) :
    Module.smul (Ring.zero : R) m = (Module.zero R) := by
  apply mod_add_left_cancel (R := R) (Module.smul (Ring.zero : R) m) _ (Module.zero R)
  rw [← Module.add_smul, Ring.zero_add, Module.add_zero]

theorem prop_smul_zero {R : Type u} [Ring R] {M : Type v} [Module R M] (r : R) :
    Module.smul r (Module.zero R : M) = (Module.zero R) := by
  apply mod_add_left_cancel (R := R) (Module.smul r (Module.zero R : M)) _ (Module.zero R)
  rw [← Module.smul_add, Module.zero_add, Module.add_zero]

theorem prop_neg_smul {R : Type u} [Ring R] {M : Type v} [Module R M] (r : R) (m : M) :
    Module.smul (Ring.neg r) m = (Module.neg R) (Module.smul r m) := by
  apply mod_neg_unique (R := R) (Module.smul r m)
  rw [← Module.add_smul, Ring.add_neg, prop_zero_smul]
-- @end:v2-c02-s01-prop-module-basic

theorem prop_linearmap_zero {R : Type u} [Ring R] {M : Type v} {N : Type w}
    [Module R M] [Module R N] (f : LinearMap R M N) :
    f.toFun (Module.zero R) = (Module.zero R) := by
  apply mod_add_left_cancel (R := R) (f.toFun (Module.zero R))
  rw [← f.map_add, Module.zero_add, Module.add_zero]

theorem prop_linearmap_neg {R : Type u} [Ring R] {M : Type v} {N : Type w}
    [Module R M] [Module R N] (f : LinearMap R M N) (a : M) :
    f.toFun ((Module.neg R) a) = (Module.neg R) (f.toFun a) := by
  apply mod_neg_unique (R := R) (f.toFun a)
  rw [← f.map_add, Module.add_neg, prop_linearmap_zero]

-- =========================================================================
-- 2.1.2 剰余加群と第 1 準同型定理
-- =========================================================================

/-- 線形写像の核部分加群。 -/
def lker {R : Type u} [Ring R] {M : Type v} {N : Type w} [Module R M] [Module R N]
    (f : LinearMap R M N) : Submodule R M where
  carrier m := f.toFun m = (Module.zero R)
  zero_mem := prop_linearmap_zero f
  add_mem ha hb := by rw [f.map_add, ha, hb, Module.zero_add]
  neg_mem {a} ha := by
    rw [prop_linearmap_neg, ha]
    exact (mod_neg_unique (R := R) (Module.zero R) (Module.zero R) (Module.zero_add _)).symm
  smul_mem r {_} ha := by rw [f.map_smul, ha, prop_smul_zero]

/-- 部分加群 `N` による同値関係 `a - b ∈ N`。 -/
def submodSetoid {R : Type u} [Ring R] {M : Type v} [Module R M] (N : Submodule R M) : Setoid M where
  r a b := N.carrier ((Module.add R) a ((Module.neg R) b))
  iseqv := {
    refl a := by rw [Module.add_neg]; exact N.zero_mem
    symm := by
      intro a b hab
      have h := N.neg_mem hab
      have heq : (Module.neg R) ((Module.add R) a ((Module.neg R) b)) = (Module.add R) b ((Module.neg R) a) := by
        symm; apply mod_neg_unique
        calc (Module.add R) ((Module.add R) a ((Module.neg R) b)) ((Module.add R) b ((Module.neg R) a))
            = (Module.add R) a ((Module.add R) ((Module.add R) ((Module.neg R) b) b) ((Module.neg R) a)) := by
              rw [Module.add_assoc, ← Module.add_assoc ((Module.neg R) b)]
          _ = (Module.add R) a ((Module.neg R) a) := by rw [Module.neg_add, Module.zero_add]
          _ = (Module.zero R) := Module.add_neg a
      rwa [heq] at h
    trans := by
      intro a b c hab hbc
      have h := N.add_mem hab hbc
      have heq : (Module.add R) ((Module.add R) a ((Module.neg R) b)) ((Module.add R) b ((Module.neg R) c))
          = (Module.add R) a ((Module.neg R) c) := by
        calc _ = (Module.add R) a ((Module.add R) ((Module.add R) ((Module.neg R) b) b) ((Module.neg R) c)) := by
              rw [Module.add_assoc, ← Module.add_assoc ((Module.neg R) b)]
          _ = (Module.add R) a ((Module.neg R) c) := by rw [Module.neg_add, Module.zero_add]
      rwa [heq] at h
  }

def QuotMod {R : Type u} [Ring R] {M : Type v} [Module R M] (N : Submodule R M) : Type v :=
  Quotient (submodSetoid N)

def mkMod {R : Type u} [Ring R] {M : Type v} [Module R M] (N : Submodule R M) (a : M) : QuotMod N :=
  Quotient.mk (submodSetoid N) a

private theorem mod_neg_add {R : Type u} [Ring R] {M : Type v} [Module R M] (a b : M) :
    (Module.neg R) ((Module.add R) a b) = (Module.add R) ((Module.neg R) a) ((Module.neg R) b) := by
  symm; apply mod_neg_unique
  calc (Module.add R) ((Module.add R) a b) ((Module.add R) ((Module.neg R) a) ((Module.neg R) b))
      = (Module.add R) a ((Module.add R) ((Module.add R) b ((Module.neg R) a)) ((Module.neg R) b)) := by
        rw [Module.add_assoc, ← Module.add_assoc b]
    _ = (Module.add R) a ((Module.add R) ((Module.add R) ((Module.neg R) a) b) ((Module.neg R) b)) := by
        rw [Module.add_comm b ((Module.neg R) a)]
    _ = (Module.add R) a ((Module.add R) ((Module.neg R) a) ((Module.add R) b ((Module.neg R) b))) := by
        rw [Module.add_assoc ((Module.neg R) a)]
    _ = (Module.zero R) := by rw [Module.add_neg, Module.add_zero, Module.add_neg]

private theorem mod_neg_neg {R : Type u} [Ring R] {M : Type v} [Module R M] (a : M) :
    (Module.neg R) ((Module.neg R) a) = a := by
  symm; exact mod_neg_unique ((Module.neg R) a) a (Module.neg_add a)

instance quotModInst {R : Type u} [Ring R] {M : Type v} [Module R M] (N : Submodule R M) :
    Module R (QuotMod N) where
  add := Quotient.lift₂ (fun a b => mkMod N ((Module.add R) a b)) fun a₁ b₁ a₂ b₂ ha hb => by
    apply Quotient.sound
    show N.carrier ((Module.add R) ((Module.add R) a₁ b₁) ((Module.neg R) ((Module.add R) a₂ b₂)))
    have heq : (Module.add R) ((Module.add R) a₁ b₁) ((Module.neg R) ((Module.add R) a₂ b₂))
        = (Module.add R) ((Module.add R) a₁ ((Module.neg R) a₂)) ((Module.add R) b₁ ((Module.neg R) b₂)) := by
      rw [mod_neg_add]
      calc _ = (Module.add R) a₁ ((Module.add R) ((Module.add R) b₁ ((Module.neg R) a₂)) ((Module.neg R) b₂)) := by
            rw [Module.add_assoc, ← Module.add_assoc b₁]
        _ = (Module.add R) a₁ ((Module.add R) ((Module.add R) ((Module.neg R) a₂) b₁) ((Module.neg R) b₂)) := by
            rw [Module.add_comm b₁ ((Module.neg R) a₂)]
        _ = (Module.add R) a₁ ((Module.add R) ((Module.neg R) a₂) ((Module.add R) b₁ ((Module.neg R) b₂))) := by
            rw [Module.add_assoc ((Module.neg R) a₂)]
        _ = _ := (Module.add_assoc _ _ _).symm
    rw [heq]; exact N.add_mem ha hb
  zero := mkMod N (Module.zero R)
  neg := Quotient.lift (fun a => mkMod N ((Module.neg R) a)) fun a b hab => by
    apply Quotient.sound
    show N.carrier ((Module.add R) ((Module.neg R) a) ((Module.neg R) ((Module.neg R) b)))
    have h := N.neg_mem hab
    rw [mod_neg_add, mod_neg_neg, Module.add_comm] at h
    rw [mod_neg_neg, Module.add_comm]
    exact h
  smul r := Quotient.lift (fun a => mkMod N (Module.smul r a)) fun a b hab => by
    apply Quotient.sound
    show N.carrier ((Module.add R) (Module.smul r a) ((Module.neg R) (Module.smul r b)))
    have heq2 : Module.smul r ((Module.add R) a ((Module.neg R) b))
        = (Module.add R) (Module.smul r a) ((Module.neg R) (Module.smul r b)) := by
      rw [Module.smul_add]
      congr 1
      apply (mod_neg_unique (R := R) (Module.smul r b) (Module.smul r ((Module.neg R) b)) ?_)
      rw [← Module.smul_add, Module.add_neg, prop_smul_zero]
    rw [← heq2]
    exact N.smul_mem r hab
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (mkMod N) (Module.add_assoc x y z)
  zero_add a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.zero_add x)
  add_zero a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.add_zero x)
  neg_add a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.neg_add x)
  add_neg a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.add_neg x)
  add_comm a b := Quotient.inductionOn₂ a b fun x y => congrArg (mkMod N) (Module.add_comm x y)
  smul_add r a b := Quotient.inductionOn₂ a b fun x y => congrArg (mkMod N) (Module.smul_add r x y)
  add_smul r s a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.add_smul r s x)
  mul_smul r s a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.mul_smul r s x)
  one_smul a := Quotient.inductionOn a fun x => congrArg (mkMod N) (Module.one_smul x)

def ImgSubmod {R : Type u} [Ring R] {M : Type v} {N : Type w} [Module R M] [Module R N]
    (f : LinearMap R M N) : Type w :=
  { y : N // ∃ x : M, f.toFun x = y }

instance imgModInst {R : Type u} [Ring R] {M : Type v} {N : Type w} [Module R M] [Module R N]
    (f : LinearMap R M N) : Module R (ImgSubmod f) where
  add a b := ⟨(Module.add R) a.val b.val, by
    obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
    exact ⟨(Module.add R) x y, by rw [f.map_add, hx, hy]⟩⟩
  zero := ⟨(Module.zero R), ⟨(Module.zero R), prop_linearmap_zero f⟩⟩
  neg a := ⟨(Module.neg R) a.val, by
    obtain ⟨x, hx⟩ := a.property
    exact ⟨(Module.neg R) x, by rw [prop_linearmap_neg, hx]⟩⟩
  smul r a := ⟨Module.smul r a.val, by
    obtain ⟨x, hx⟩ := a.property
    exact ⟨Module.smul r x, by rw [f.map_smul, hx]⟩⟩
  add_assoc a b c := Subtype.ext (Module.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (Module.zero_add a.val)
  add_zero a := Subtype.ext (Module.add_zero a.val)
  neg_add a := Subtype.ext (Module.neg_add a.val)
  add_neg a := Subtype.ext (Module.add_neg a.val)
  add_comm a b := Subtype.ext (Module.add_comm a.val b.val)
  smul_add r a b := Subtype.ext (Module.smul_add r a.val b.val)
  add_smul r s a := Subtype.ext (Module.add_smul r s a.val)
  mul_smul r s a := Subtype.ext (Module.mul_smul r s a.val)
  one_smul a := Subtype.ext (Module.one_smul a.val)

-- @begin:v2-c02-s01-thm-module-first-iso
theorem thm_module_first_iso {R : Type u} [Ring R] {M : Type v} {N : Type w}
    [Module R M] [Module R N] (f : LinearMap R M N) :
    ∃ g : LinearMap R (QuotMod (lker f)) (ImgSubmod f),
      (∀ q₁ q₂, g.toFun q₁ = g.toFun q₂ → q₁ = q₂) ∧
      (∀ y, ∃ q, g.toFun q = y) := by
  let gFun : QuotMod (lker f) → ImgSubmod f := Quotient.lift (fun x => ⟨f.toFun x, ⟨x, rfl⟩⟩) fun a b hab => by
    apply Subtype.ext
    show f.toFun a = f.toFun b
    have hsub : f.toFun ((Module.add R) a ((Module.neg R) b)) = (Module.zero R) := hab
    rw [f.map_add, prop_linearmap_neg] at hsub
    calc f.toFun a = (Module.add R) (f.toFun a) (Module.zero R) := (Module.add_zero _).symm
      _ = (Module.add R) (f.toFun a) ((Module.add R) ((Module.neg R) (f.toFun b)) (f.toFun b)) := by rw [Module.neg_add]
      _ = (Module.add R) ((Module.add R) (f.toFun a) ((Module.neg R) (f.toFun b))) (f.toFun b) := (Module.add_assoc _ _ _).symm
      _ = f.toFun b := by rw [hsub, Module.zero_add]
  let g : LinearMap R (QuotMod (lker f)) (ImgSubmod f) := {
    toFun := gFun
    map_add := fun a b => Quotient.inductionOn₂ a b fun x y => Subtype.ext (f.map_add x y)
    map_smul := fun r a => Quotient.inductionOn a fun x => Subtype.ext (f.map_smul r x)
  }
  refine ⟨g, ?_, ?_⟩
  · intro q₁ q₂ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) h
    apply Quotient.sound
    show f.toFun ((Module.add R) a ((Module.neg R) b)) = (Module.zero R)
    have hf : f.toFun a = f.toFun b := congrArg Subtype.val hab
    rw [f.map_add, prop_linearmap_neg, hf, Module.add_neg]
  · intro ⟨y, ⟨x, hx⟩⟩
    exact ⟨mkMod (lker f) x, Subtype.ext hx⟩
-- @end:v2-c02-s01-thm-module-first-iso

end MathTextbook.Vol2.Ch02.ModuleDef
