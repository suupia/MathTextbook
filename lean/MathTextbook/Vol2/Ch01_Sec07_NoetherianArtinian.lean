import MathTextbook.Vol2.Ch01_Sec04_PrimeMaximal

/-
  MathTextbook — 第2巻 第1章 1.7「ネーター環・アルティン環」
  ネーター環の同値条件（ACC ⟺ 極大元条件）・アルティン整域が体であることの形式証明。
-/

namespace MathTextbook.Vol2.Ch01.NoetherArtin

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal

universe u

/-- イデアルの包含順序 `I ⊆ J`。 -/
def IdealLe {R : Type u} [CommRing R] (I J : Ideal R) : Prop :=
  ∀ x, I.carrier x → J.carrier x

/-- 昇鎖条件（ACC）：ネーター環。 -/
def IsNoetherian (R : Type u) [CommRing R] : Prop :=
  ∀ f : Nat → Ideal R, (∀ n, IdealLe (f n) (f (n + 1))) →
    ∃ N, ∀ n, N ≤ n → ∀ x, (f n).carrier x → (f N).carrier x

/-- 降鎖条件（DCC）：アルティン環。 -/
def IsArtinian (R : Type u) [CommRing R] : Prop :=
  ∀ f : Nat → Ideal R, (∀ n, IdealLe (f (n + 1)) (f n)) →
    ∃ N, ∀ n, N ≤ n → ∀ x, (f N).carrier x → (f n).carrier x

/-- 極大元条件：任意の空でないイデアル族が極大元を持つ。 -/
def HasMaximalIdealCond (R : Type u) [CommRing R] : Prop :=
  ∀ S : Ideal R → Prop, (∃ I, S I) →
    ∃ M, S M ∧ ∀ J, S J → IdealLe M J → IdealLe J M

-- =========================================================================
-- 1.7.1 ネーター環の同値条件（ACC ⟺ 極大元条件）
-- =========================================================================

-- @begin:v2-c01-s07-thm-noetherian-equiv
private noncomputable def buildAscChain {R : Type u} [CommRing R]
    (S : Ideal R → Prop) (I0 : Ideal R) (hI0 : S I0)
    (hstep : ∀ M : Ideal R, S M → ∃ J : Ideal R, S J ∧ IdealLe M J ∧ ¬ IdealLe J M) :
    Nat → { I : Ideal R // S I }
  | 0 => ⟨I0, hI0⟩
  | n + 1 =>
    let prev := buildAscChain S I0 hI0 hstep n
    let hex := hstep prev.val prev.property
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

theorem thm_noetherian_iff_maximal {R : Type u} [CommRing R] :
    IsNoetherian R ↔ HasMaximalIdealCond R := by
  constructor
  · intro hacc S ⟨I0, hI0⟩
    apply Classical.byContradiction
    intro hno
    have hstep : ∀ M : Ideal R, S M → ∃ J : Ideal R, S J ∧ IdealLe M J ∧ ¬ IdealLe J M := by
      intro M hM
      exact Classical.byContradiction fun hall =>
        hno ⟨M, hM, fun J hJ hMJ =>
          Classical.byContradiction fun hnot => hall ⟨J, hJ, hMJ, hnot⟩⟩
    let seq := buildAscChain S I0 hI0 hstep
    have hmono : ∀ n, IdealLe (seq n).val (seq (n + 1)).val := by
      intro n
      dsimp only [seq, buildAscChain]
      exact (Classical.choose_spec (hstep (seq n).val (seq n).property)).2.1
    have hstrict : ∀ n, ¬ IdealLe (seq (n + 1)).val (seq n).val := by
      intro n
      dsimp only [seq, buildAscChain]
      exact (Classical.choose_spec (hstep (seq n).val (seq n).property)).2.2
    obtain ⟨N, hN⟩ := hacc (fun n => (seq n).val) hmono
    exact hstrict N (hN (N + 1) (Nat.le_succ N))
  · intro hmax f hmono
    let S : Ideal R → Prop := fun I => ∃ n, I = f n
    obtain ⟨M, ⟨N, hMN⟩, hMmax⟩ := hmax S ⟨f 0, ⟨0, rfl⟩⟩
    refine ⟨N, fun n hNn => ?_⟩
    have hle : IdealLe (f N) (f n) := by
      induction hNn with
      | refl => exact fun _ h => h
      | step _ ih => exact fun x hx => hmono _ x (ih x hx)
    rw [hMN] at hMmax
    exact hMmax (f n) ⟨n, rfl⟩ hle
-- @end:v2-c01-s07-thm-noetherian-equiv

-- =========================================================================
-- 1.7.2 アルティン整域は体である
-- =========================================================================

/-- 環の自然数べき乗 `aⁿ`。 -/
def rpow {R : Type u} [Ring R] (a : R) : Nat → R
  | 0 => Ring.one
  | n + 1 => Ring.mul a (rpow a n)

-- @begin:v2-c01-s07-thm-artinian-domain-field
theorem thm_artinian_domain_is_field {R : Type u} [IntegralDomain R]
    (hart : IsArtinian R) :
    ∀ a : R, a ≠ Ring.zero → ∃ b : R, Ring.mul a b = Ring.one := by
  intro a ha0
  let f : Nat → Ideal R := fun n => principalIdeal (rpow a n)
  have hdec : ∀ n, IdealLe (f (n + 1)) (f n) := by
    intro n x ⟨r, hr⟩
    refine ⟨Ring.mul r a, ?_⟩
    rw [hr]
    simp only [rpow]
    exact (Ring.mul_assoc r a (rpow a n)).symm
  obtain ⟨N, hN⟩ := hart f hdec
  have hmem : (f (N + 1)).carrier (rpow a N) :=
    hN (N + 1) (Nat.le_succ N) (rpow a N) ⟨Ring.one, (Ring.one_mul _).symm⟩
  obtain ⟨c, hc⟩ := hmem
  have hpow_nz : ∀ n, rpow a n ≠ Ring.zero := by
    intro n
    induction n with
    | zero => exact IntegralDomain.one_ne_zero
    | succ k ih =>
      intro hz
      cases IntegralDomain.mul_eq_zero _ _ hz with
      | inl h => exact ha0 h
      | inr h => exact ih h
  have hsub : Ring.mul (rpow a N) (Ring.add Ring.one (Ring.neg (Ring.mul c a))) = Ring.zero := by
    rw [Ring.left_distrib, Ring.mul_one, prop_ring_mul_neg]
    have heq : Ring.mul (rpow a N) (Ring.mul c a) = rpow a N := by
      calc Ring.mul (rpow a N) (Ring.mul c a)
          = Ring.mul c (Ring.mul a (rpow a N)) := by
            rw [← Ring.mul_assoc, CommRing.mul_comm (rpow a N) c, Ring.mul_assoc,
                CommRing.mul_comm (rpow a N) a]
        _ = rpow a N := hc.symm
    rw [heq, Ring.add_neg]
  cases IntegralDomain.mul_eq_zero _ _ hsub with
  | inl hz => exact False.elim (hpow_nz N hz)
  | inr h1 =>
    refine ⟨c, ?_⟩
    calc Ring.mul a c = Ring.mul c a := CommRing.mul_comm a c
      _ = Ring.add Ring.zero (Ring.mul c a) := (Ring.zero_add _).symm
      _ = Ring.add (Ring.add Ring.one (Ring.neg (Ring.mul c a))) (Ring.mul c a) := by rw [h1]
      _ = Ring.add Ring.one (Ring.add (Ring.neg (Ring.mul c a)) (Ring.mul c a)) := Ring.add_assoc _ _ _
      _ = Ring.add Ring.one Ring.zero := by rw [Ring.neg_add]
      _ = Ring.one := Ring.add_zero _
-- @end:v2-c01-s07-thm-artinian-domain-field

end MathTextbook.Vol2.Ch01.NoetherArtin
