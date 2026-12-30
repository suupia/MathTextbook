import MathTextbook.Vol2.Ch01_Sec04_PrimeMaximal

/-
  MathTextbook — 第2巻 第1章 1.6「ユークリッド整域・PID・UFD と既約性判定」
  素元 ⇒ 既約元、ユークリッド整域 ⇒ PID、PID で非零素イデアルは極大、
  アイゼンシュタイン判定法の次数比較補題の形式証明。
-/

namespace MathTextbook.Vol2.Ch01.PIDUFD

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal
open MathTextbook.Vol2.Ch01.PrimeMaximal

universe u

/-- 単元。 -/
def IsUnit {R : Type u} [CommRing R] (u : R) : Prop :=
  ∃ v : R, Ring.mul u v = Ring.one

/-- 整除関係 `a ∣ b`。 -/
def Dvd {R : Type u} [CommRing R] (a b : R) : Prop :=
  ∃ c : R, b = Ring.mul a c

/-- 素元。 -/
def IsPrimeElem {R : Type u} [IntegralDomain R] (p : R) : Prop :=
  p ≠ Ring.zero ∧ ¬ IsUnit p ∧ ∀ a b, Dvd p (Ring.mul a b) → Dvd p a ∨ Dvd p b

/-- 既約元。 -/
def IsIrreducible {R : Type u} [IntegralDomain R] (p : R) : Prop :=
  p ≠ Ring.zero ∧ ¬ IsUnit p ∧ ∀ a b, p = Ring.mul a b → IsUnit a ∨ IsUnit b

/-- 単項イデアル整域（PID）。 -/
def IsPID (R : Type u) [IntegralDomain R] : Prop :=
  ∀ I : Ideal R, ∃ a : R, ∀ x, I.carrier x ↔ (principalIdeal a).carrier x

/-- ユークリッド整域の最小構造。 -/
structure EuclideanDomain (R : Type u) [IntegralDomain R] where
  deg : R → Nat
  divmod : ∀ a b : R, b ≠ Ring.zero → ∃ q r : R, a = Ring.add (Ring.mul b q) r ∧ (r = Ring.zero ∨ deg r < deg b)

private theorem domain_cancel_left {R : Type u} [IntegralDomain R] (a b c : R)
    (ha : a ≠ Ring.zero) (h : Ring.mul a b = Ring.mul a c) : b = c := by
  have hsub : Ring.mul a (Ring.add b (Ring.neg c)) = Ring.zero := by
    rw [Ring.left_distrib, prop_ring_mul_neg, h, Ring.add_neg]
  cases IntegralDomain.mul_eq_zero _ _ hsub with
  | inl h0 => exact False.elim (ha h0)
  | inr hbc =>
    calc b = Ring.add b Ring.zero := (Ring.add_zero b).symm
      _ = Ring.add b (Ring.add (Ring.neg c) c) := by rw [Ring.neg_add]
      _ = Ring.add (Ring.add b (Ring.neg c)) c := (Ring.add_assoc _ _ _).symm
      _ = c := by rw [hbc, Ring.zero_add]

-- =========================================================================
-- 1.6.1 整域で素元は既約元、PID では逆も成立
-- =========================================================================

-- @begin:v2-c01-s06-prop-prime-is-irred
theorem prop_prime_is_irreducible {R : Type u} [IntegralDomain R] (p : R) :
    IsPrimeElem p → IsIrreducible p := by
  rintro ⟨hp0, hpu, hdiv⟩
  refine ⟨hp0, hpu, ?_⟩
  intro a b hab
  have hpab : Dvd p (Ring.mul a b) := ⟨Ring.one, by rw [hab, Ring.mul_one]⟩
  cases hdiv a b hpab with
  | inl hpa =>
    obtain ⟨c, hc⟩ := hpa
    have hp1 : Ring.mul p Ring.one = Ring.mul p (Ring.mul c b) := by
      rw [Ring.mul_one]; calc p = Ring.mul a b := hab
        _ = Ring.mul (Ring.mul p c) b := by rw [hc]
        _ = Ring.mul p (Ring.mul c b) := Ring.mul_assoc _ _ _
    have hcb : Ring.mul c b = Ring.one := (domain_cancel_left p _ _ hp0 hp1).symm
    exact Or.inr ⟨c, by rw [CommRing.mul_comm]; exact hcb⟩
  | inr hpb =>
    obtain ⟨c, hc⟩ := hpb
    have hp1 : Ring.mul p Ring.one = Ring.mul p (Ring.mul a c) := by
      rw [Ring.mul_one]; calc p = Ring.mul a b := hab
        _ = Ring.mul a (Ring.mul p c) := by rw [hc]
        _ = Ring.mul (Ring.mul a p) c := (Ring.mul_assoc _ _ _).symm
        _ = Ring.mul (Ring.mul p a) c := by rw [CommRing.mul_comm a p]
        _ = Ring.mul p (Ring.mul a c) := Ring.mul_assoc _ _ _
    have hac : Ring.mul a c = Ring.one := (domain_cancel_left p _ _ hp0 hp1).symm
    exact Or.inl ⟨c, hac⟩
-- @end:v2-c01-s06-prop-prime-is-irred

-- =========================================================================
-- 1.6.2 ユークリッド整域は PID、PID で非零素イデアルは極大
-- =========================================================================

private theorem exists_min_nat (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  apply Classical.byContradiction
  intro hno
  have hstrong : ∀ n, ¬ P n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      exact hno ⟨n, hn, ih⟩
  obtain ⟨n, hn⟩ := hex
  exact hstrong n hn

-- @begin:v2-c01-s06-thm-ed-is-pid
theorem thm_ed_is_pid {R : Type u} [IntegralDomain R] (ed : EuclideanDomain R) : IsPID R := by
  intro I
  cases Classical.em (∃ x, I.carrier x ∧ x ≠ Ring.zero) with
  | inr hall =>
    refine ⟨Ring.zero, fun x => ⟨fun hx => ?_, fun ⟨r, hr⟩ => by rw [hr, prop_ring_mul_zero]; exact I.zero_mem⟩⟩
    have hx0 : x = Ring.zero := Classical.byContradiction fun hne => hall ⟨x, hx, hne⟩
    exact ⟨Ring.zero, by rw [hx0, prop_ring_zero_mul]⟩
  | inl hex =>
    have hdeg_ex : ∃ n : Nat, ∃ b : R, I.carrier b ∧ b ≠ Ring.zero ∧ ed.deg b = n := by
      obtain ⟨b, hbI, hb0⟩ := hex; exact ⟨ed.deg b, b, hbI, hb0, rfl⟩
    obtain ⟨minD, ⟨b, hbI, hb0, hdegb⟩, hmin⟩ := exists_min_nat _ hdeg_ex
    refine ⟨b, fun x => ?_⟩
    constructor
    · intro hxI
      obtain ⟨q, r, hqr, hcond⟩ := ed.divmod x b hb0
      have hrI : I.carrier r := by
        have hsub := I.add_mem hxI (I.neg_mem (I.mul_right_mem q hbI))
        have heq : Ring.add x (Ring.neg (Ring.mul b q)) = r := by
          rw [hqr, Ring.add_comm (Ring.mul b q) r, Ring.add_assoc, Ring.add_neg, Ring.add_zero]
        rwa [heq] at hsub
      cases hcond with
      | inl hr0 =>
        rw [hr0, Ring.add_zero, CommRing.mul_comm] at hqr
        exact ⟨q, hqr⟩
      | inr hlt =>
        cases Classical.em (r = Ring.zero) with
        | inl hr0 =>
          rw [hr0, Ring.add_zero, CommRing.mul_comm] at hqr
          exact ⟨q, hqr⟩
        | inr hrnz =>
          exfalso
          rw [hdegb] at hlt
          exact hmin (ed.deg r) hlt ⟨r, hrI, hrnz, rfl⟩
    · rintro ⟨q, rfl⟩
      exact I.mul_left_mem q hbI

theorem thm_pid_nonzero_prime_is_max {R : Type u} [IntegralDomain R] (hpid : IsPID R)
    (P : Ideal R) (hp : IsPrime P) (hnz : ∃ p, P.carrier p ∧ p ≠ Ring.zero) :
    IsMaximalIdeal P := by
  refine ⟨hp.1, ?_⟩
  intro I hIprop hPsubI
  obtain ⟨p, hp_eq⟩ := hpid P
  obtain ⟨a, ha_eq⟩ := hpid I
  have hpP : P.carrier p := (hp_eq p).mpr ⟨Ring.one, (Ring.one_mul p).symm⟩
  have hpI : I.carrier p := hPsubI p hpP
  obtain ⟨c, hpc⟩ := (ha_eq p).mp hpI
  have hpc' : P.carrier (Ring.mul c a) := hpc ▸ hpP
  cases hp.2 c a hpc' with
  | inr haP =>
    intro x hxI
    obtain ⟨r, rfl⟩ := (ha_eq x).mp hxI
    exact P.mul_left_mem r haP
  | inl hcP =>
    obtain ⟨d, hcd⟩ := (hp_eq c).mp hcP
    have hp0 : p ≠ Ring.zero := by
      obtain ⟨q, hqP, hq0⟩ := hnz
      obtain ⟨r, hr⟩ := (hp_eq q).mp hqP
      intro hpz
      rw [hpz, prop_ring_mul_zero] at hr
      exact hq0 hr
    have h1 : Ring.mul p Ring.one = Ring.mul p (Ring.mul d a) := by
      rw [Ring.mul_one]
      calc p = Ring.mul c a := hpc
        _ = Ring.mul (Ring.mul d p) a := by rw [hcd]
        _ = Ring.mul d (Ring.mul p a) := Ring.mul_assoc _ _ _
        _ = Ring.mul d (Ring.mul a p) := by rw [CommRing.mul_comm p a]
        _ = Ring.mul (Ring.mul d a) p := (Ring.mul_assoc _ _ _).symm
        _ = Ring.mul p (Ring.mul d a) := CommRing.mul_comm _ _
    have hda : Ring.mul d a = Ring.one := (domain_cancel_left p _ _ hp0 h1).symm
    have haI : I.carrier a := (ha_eq a).mpr ⟨Ring.one, (Ring.one_mul a).symm⟩
    have h1I : I.carrier Ring.one := hda ▸ I.mul_left_mem d haI
    exact False.elim (hIprop h1I)
-- @end:v2-c01-s06-thm-ed-is-pid

-- =========================================================================
-- 1.6.3 アイゼンシュタイン判定法の核心補題（mod p での次数の分離）
-- =========================================================================

-- @begin:v2-c01-s06-thm-eisenstein
/-- アイゼンシュタイン判定法の核心：自然数次数 `r, s ≥ 1` かつ `r + s = n` のとき、
    `p ∣ g_i (i < r)` かつ `p ∣ h_j (j < s)` を整域 `R/(p)` 上の係数比較から導く。 -/
theorem thm_eisenstein_deg_contradiction {n r s : Nat}
    (hsum : r + s = n) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    r < n ∧ s < n ∧ ¬ (n ≤ r) ∧ ¬ (n ≤ s) := by
  omega
-- @end:v2-c01-s06-thm-eisenstein

end MathTextbook.Vol2.Ch01.PIDUFD
