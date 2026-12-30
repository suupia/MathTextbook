import MathTextbook.Vol2.Ch02_Sec02_FreeModuleDim

/-
  MathTextbook — 第2巻 第2章 2.5「PID 上の有限生成加群の構造定理」
  整域上の捩れ部分加群と商の捩れなし性・互いに素な元の主成分分解の形式証明。
-/

namespace MathTextbook.Vol2.Ch02.PIDModule

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch02.ModuleDef
open MathTextbook.Vol2.Ch02.FreeDet

universe u v

/-- 捩れ部分加群 `M_tor = { m ∈ M | ∃ r ≠ 0, r • m = 0 }`。 -/
def torsionSubmod (R : Type u) [IntegralDomain R] (M : Type v) [Module R M] : Submodule R M where
  carrier m := ∃ r : R, r ≠ Ring.zero ∧ Module.smul r m = (Module.zero R)
  zero_mem := ⟨Ring.one, IntegralDomain.one_ne_zero, prop_smul_zero _⟩
  add_mem := by
    rintro a b ⟨r, hr, hrm⟩ ⟨s, hs, hsn⟩
    refine ⟨Ring.mul r s, fun h0 => ?_, ?_⟩
    · cases IntegralDomain.mul_eq_zero _ _ h0 with
      | inl h => exact hr h
      | inr h => exact hs h
    · rw [Module.smul_add, Module.mul_smul r s b, hsn, prop_smul_zero,
          CommRing.mul_comm r s, Module.mul_smul s r a, hrm, prop_smul_zero, Module.zero_add]
  neg_mem := by
    rintro a ⟨r, hr, hrm⟩
    refine ⟨r, hr, ?_⟩
    have hsum : (Module.add R) (Module.smul r a) (Module.smul r ((Module.neg R) a)) = (Module.zero R) := by
      rw [← Module.smul_add, Module.add_neg, prop_smul_zero]
    rw [hrm, Module.zero_add] at hsum
    exact hsum
  smul_mem t := by
    rintro a ⟨r, hr, hrm⟩
    refine ⟨r, hr, ?_⟩
    rw [← Module.mul_smul, CommRing.mul_comm r t, Module.mul_smul, hrm, prop_smul_zero]

-- =========================================================================
-- 2.5.1 捩れ部分加群と商の捩れなし性
-- =========================================================================

-- @begin:v2-c02-s05-prop-torsion-submodule
theorem prop_quot_torsion_free {R : Type u} [IntegralDomain R] {M : Type v} [Module R M]
    (q : QuotMod (torsionSubmod R M)) (r : R) (hr : r ≠ Ring.zero)
    (h : Module.smul r q = (Module.zero R)) : q = (Module.zero R) := by
  refine Quotient.inductionOn q (fun m hm => ?_) h
  have hmem : (torsionSubmod R M).carrier ((Module.add R) (Module.smul r m) ((Module.neg R) (Module.zero R))) :=
    Quotient.exact (s := submodSetoid (torsionSubmod R M)) hm
  have hz : (Module.neg R) ((Module.zero R) : M) = (Module.zero R) := by
    calc (Module.neg R) (Module.zero R) = (Module.add R) (Module.zero R) ((Module.neg R) (Module.zero R)) := (Module.zero_add _).symm
      _ = (Module.zero R) := Module.add_neg _
  rw [hz, Module.add_zero] at hmem
  obtain ⟨s, hs, hsrm⟩ := hmem
  have hm_tor : (torsionSubmod R M).carrier m := by
    refine ⟨Ring.mul s r, fun h0 => ?_, ?_⟩
    · cases IntegralDomain.mul_eq_zero _ _ h0 with
      | inl h1 => exact hs h1
      | inr h2 => exact hr h2
    · rw [Module.mul_smul]; exact hsrm
  apply Quotient.sound
  show (torsionSubmod R M).carrier ((Module.add R) m ((Module.neg R) (Module.zero R)))
  rw [hz, Module.add_zero]
  exact hm_tor
-- @end:v2-c02-s05-prop-torsion-submodule

-- =========================================================================
-- 2.5.2 互いに素な元による主成分分解 M[ab] ≅ M[a] × M[b]
-- =========================================================================

/-- `a`-捩れ部分加群 `M[a] = { m ∈ M | a • m = 0 }`。 -/
abbrev AnnMod (R : Type u) [CommRing R] (M : Type v) [Module R M] (a : R) : Type v :=
  { m : M // Module.smul a m = (Module.zero R) }

instance annModInst {R : Type u} [CommRing R] {M : Type v} [Module R M] (a : R) :
    Module R (AnnMod R M a) where
  add x y := ⟨(Module.add R) x.val y.val, by rw [Module.smul_add, x.property, y.property, Module.zero_add]⟩
  zero := ⟨(Module.zero R), prop_smul_zero a⟩
  neg x := ⟨(Module.neg R) x.val, by
    have hsum : (Module.add R) (Module.smul a x.val) (Module.smul a ((Module.neg R) x.val)) = (Module.zero R) := by
      rw [← Module.smul_add, Module.add_neg, prop_smul_zero]
    rw [x.property, Module.zero_add] at hsum; exact hsum⟩
  smul r x := ⟨Module.smul r x.val, by
    rw [← Module.mul_smul, CommRing.mul_comm a r, Module.mul_smul, x.property, prop_smul_zero]⟩
  add_assoc a b c := Subtype.ext (Module.add_assoc _ _ _)
  zero_add a := Subtype.ext (Module.zero_add _)
  add_zero a := Subtype.ext (Module.add_zero _)
  neg_add a := Subtype.ext (Module.neg_add _)
  add_neg a := Subtype.ext (Module.add_neg _)
  add_comm a b := Subtype.ext (Module.add_comm _ _)
  smul_add r a b := Subtype.ext (Module.smul_add r _ _)
  add_smul r s a := Subtype.ext (Module.add_smul r s _)
  mul_smul r s a := Subtype.ext (Module.mul_smul r s _)
  one_smul a := Subtype.ext (Module.one_smul _)

-- @begin:v2-c02-s05-thm-torsion-primary
theorem thm_torsion_primary_decomp {R : Type u} [CommRing R] {M : Type v} [Module R M]
    (a b u v : R) (hbez : Ring.add (Ring.mul u a) (Ring.mul v b) = Ring.one) :
    ∃ (φ : LinearMap R (AnnMod R M a × AnnMod R M b) (AnnMod R M (Ring.mul a b)))
      (ψ : LinearMap R (AnnMod R M (Ring.mul a b)) (AnnMod R M a × AnnMod R M b)),
      (∀ p, ψ.toFun (φ.toFun p) = p) ∧ (∀ m, φ.toFun (ψ.toFun m) = m) := by
  let φ : LinearMap R (AnnMod R M a × AnnMod R M b) (AnnMod R M (Ring.mul a b)) := {
    toFun := fun p => ⟨(Module.add R) p.1.val p.2.val, by
      rw [Module.smul_add, Module.mul_smul a b p.2.val, p.2.property, prop_smul_zero,
          CommRing.mul_comm a b, Module.mul_smul b a p.1.val, p.1.property, prop_smul_zero, Module.zero_add]⟩
    map_add := fun x y => Subtype.ext (by
      show (Module.add R) ((Module.add R) x.1.val y.1.val) ((Module.add R) x.2.val y.2.val)
        = (Module.add R) ((Module.add R) x.1.val x.2.val) ((Module.add R) y.1.val y.2.val)
      calc _ = (Module.add R) x.1.val ((Module.add R) ((Module.add R) y.1.val x.2.val) y.2.val) := by
            rw [Module.add_assoc, ← Module.add_assoc y.1.val]
        _ = (Module.add R) x.1.val ((Module.add R) ((Module.add R) x.2.val y.1.val) y.2.val) := by
            rw [Module.add_comm y.1.val x.2.val]
        _ = _ := by rw [Module.add_assoc x.2.val, ← Module.add_assoc])
    map_smul := fun r x => Subtype.ext (Module.smul_add r x.1.val x.2.val).symm
  }
  let ψ : LinearMap R (AnnMod R M (Ring.mul a b)) (AnnMod R M a × AnnMod R M b) := {
    toFun := fun m =>
      (⟨Module.smul (Ring.mul v b) m.val, by
          rw [← Module.mul_smul, ← Ring.mul_assoc, CommRing.mul_comm a v, Ring.mul_assoc,
              Module.mul_smul, m.property, prop_smul_zero]⟩,
       ⟨Module.smul (Ring.mul u a) m.val, by
          rw [← Module.mul_smul, ← Ring.mul_assoc, CommRing.mul_comm b u, Ring.mul_assoc, CommRing.mul_comm b a,
              Module.mul_smul, m.property, prop_smul_zero]⟩)
    map_add := fun x y => Prod.ext
      (Subtype.ext (Module.smul_add _ _ _))
      (Subtype.ext (Module.smul_add _ _ _))
    map_smul := fun r x => Prod.ext
      (Subtype.ext (by
        show Module.smul (Ring.mul v b) (Module.smul r x.val) = Module.smul r (Module.smul (Ring.mul v b) x.val)
        rw [← Module.mul_smul, CommRing.mul_comm _ r, Module.mul_smul]))
      (Subtype.ext (by
        show Module.smul (Ring.mul u a) (Module.smul r x.val) = Module.smul r (Module.smul (Ring.mul u a) x.val)
        rw [← Module.mul_smul, CommRing.mul_comm _ r, Module.mul_smul]))
  }
  refine ⟨φ, ψ, ?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      show Module.smul (Ring.mul v b) ((Module.add R) x y) = x
      rw [Module.smul_add, Module.mul_smul v b y, hy, prop_smul_zero, Module.add_zero]
      calc Module.smul (Ring.mul v b) x
          = (Module.add R) (Module.smul (Ring.mul u a) x) (Module.smul (Ring.mul v b) x) := by
            rw [Module.mul_smul u a x, hx, prop_smul_zero, Module.zero_add]
        _ = Module.smul (Ring.add (Ring.mul u a) (Ring.mul v b)) x := (Module.add_smul _ _ _).symm
        _ = x := by rw [hbez, Module.one_smul]
    · apply Subtype.ext
      show Module.smul (Ring.mul u a) ((Module.add R) x y) = y
      rw [Module.smul_add, Module.mul_smul u a x, hx, prop_smul_zero, Module.zero_add]
      calc Module.smul (Ring.mul u a) y
          = (Module.add R) (Module.smul (Ring.mul u a) y) (Module.smul (Ring.mul v b) y) := by
            rw [Module.mul_smul v b y, hy, prop_smul_zero, Module.add_zero]
        _ = Module.smul (Ring.add (Ring.mul u a) (Ring.mul v b)) y := (Module.add_smul _ _ _).symm
        _ = y := by rw [hbez, Module.one_smul]
  · intro ⟨m, hm⟩
    apply Subtype.ext
    show (Module.add R) (Module.smul (Ring.mul v b) m) (Module.smul (Ring.mul u a) m) = m
    rw [Module.add_comm, ← Module.add_smul, hbez, Module.one_smul]
-- @end:v2-c02-s05-thm-torsion-primary

end MathTextbook.Vol2.Ch02.PIDModule
