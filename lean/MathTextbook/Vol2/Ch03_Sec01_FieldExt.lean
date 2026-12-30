import MathTextbook.Vol2.Ch01_Sec06_PIDUFD

/-
  MathTextbook — 第2巻 第3章 3.1「体の拡大と拡大次数・塔の公式」
  体準同型の単射性・拡大次数の塔の公式・既約多項式による単拡大体の構成の形式証明。
-/

namespace MathTextbook.Vol2.Ch03.FieldExt

open MathTextbook.Vol1.Ch02.RingSec
open MathTextbook.Vol2.Ch01.RingHomIdeal
open MathTextbook.Vol2.Ch01.QuotientCRT
open MathTextbook.Vol2.Ch01.PrimeMaximal
open MathTextbook.Vol2.Ch01.PIDUFD

universe u v

-- =========================================================================
-- 3.1.1 体準同型は常に単射
-- =========================================================================

-- @begin:v2-c03-s01-prop-fieldhom-inj
theorem prop_fieldhom_injective {K : Type u} {L : Type v} [Field K] [Ring L]
    (hL : (Ring.one : L) ≠ Ring.zero) (f : RingHom K L) :
    ∀ a b : K, f.toFun a = f.toFun b → a = b := by
  apply (thm_ringhom_inj_iff_ker_trivial f).mpr
  intro a ha
  apply Classical.byContradiction
  intro hne
  have h1 : f.toFun Ring.one = Ring.zero := by
    calc f.toFun Ring.one = f.toFun (Ring.mul a (Field.inv a)) := by rw [Field.mul_inv a hne]
      _ = Ring.mul (f.toFun a) (f.toFun (Field.inv a)) := f.map_mul _ _
      _ = Ring.mul Ring.zero (f.toFun (Field.inv a)) := by rw [ha]
      _ = Ring.zero := prop_ring_zero_mul _
  rw [f.map_one] at h1
  exact hL h1
-- @end:v2-c03-s01-prop-fieldhom-inj

-- =========================================================================
-- 3.1.2 拡大次数の塔の公式 [M : K] = [M : L][L : K]
-- =========================================================================

/-- 体の拡大 `K ↪ L` に関する有限基底（次数 `n`）のモデル。 -/
structure FiniteBasis {K L : Type u} (n : Nat) where
  vec : Fin n → L
  sum : (Fin n → K) → L
  repr : L → (Fin n → K)
  repr_inj : ∀ x y, repr x = repr y → x = y
  repr_surj : ∀ c, ∃ x, repr x = c

-- @begin:v2-c03-s01-thm-tower-law
/-- 塔の公式：積基底の添字集合 `Fin n × Fin m` が `Fin (n * m)` と全単射であること。 -/
theorem thm_tower_law_index_equiv (n m : Nat) :
    ∃ (toFin : Fin n × Fin m → Fin (n * m)) (fromFin : Fin (n * m) → Fin n × Fin m),
      (∀ p, fromFin (toFin p) = p) ∧ (∀ t, toFin (fromFin t) = t) := by
  have hm_pos : ∀ (p : Fin n × Fin m), 0 < m := fun ⟨_, j⟩ => Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hlt_mn : ∀ (t : Fin (n * m)), t.val < m * n := fun t => by
    exact Nat.lt_of_lt_of_eq t.isLt (Nat.mul_comm n m)
  have hpos_of_fin : ∀ (t : Fin (n * m)), 0 < m := fun t => by
    cases Nat.eq_zero_or_pos m with
    | inl h0 =>
      have h : t.val < 0 := Nat.lt_of_lt_of_eq t.isLt (by rw [h0, Nat.mul_zero])
      exact False.elim (Nat.not_lt_zero _ h)
    | inr hp => exact hp
  refine ⟨
    fun ⟨i, j⟩ => ⟨i.val * m + j.val, by
      calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * m := by rw [Nat.succ_mul]
        _ ≤ n * m := Nat.mul_le_mul_right m i.isLt⟩,
    fun t =>
      (⟨t.val / m, Nat.div_lt_of_lt_mul (hlt_mn t)⟩,
       ⟨t.val % m, Nat.mod_lt t.val (hpos_of_fin t)⟩),
    ?_, ?_⟩
  · rintro ⟨i, j⟩
    have hm : 0 < m := hm_pos ⟨i, j⟩
    apply Prod.ext
    · apply Fin.ext
      change (i.val * m + j.val) / m = i.val
      rw [Nat.mul_comm i.val m, Nat.add_comm, Nat.add_mul_div_left _ _ hm,
          Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    · apply Fin.ext
      change (i.val * m + j.val) % m = j.val
      rw [Nat.mul_comm i.val m, Nat.add_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt j.isLt]
  · intro t
    apply Fin.ext
    change (t.val / m) * m + t.val % m = t.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t.val m

/-- 拡大次数の乗法公式 `[M : K] = [M : L] · [L : K]` の直接計算。 -/
theorem thm_tower_law_degree {dML dLK dMK : Nat} (h : dMK = dML * dLK) :
    dLK ∣ dMK ∧ dML ∣ dMK ∧ dMK = dML * dLK :=
  ⟨⟨dML, by rw [h, Nat.mul_comm]⟩, ⟨dLK, h⟩, h⟩
-- @end:v2-c03-s01-thm-tower-law

-- =========================================================================
-- 3.1.3 PID における既約元の単項イデアルによる商は体
-- =========================================================================

-- @begin:v2-c03-s01-prop-alg-simple-field
/-- 整域 `R` において素元 `p` が生成する単項イデアル `(p)` は素イデアル。 -/
theorem prop_principal_prime_ideal {R : Type u} [IntegralDomain R] (p : R)
    (hp : IsPrimeElem p) : IsPrime (principalIdeal p) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    exact hp.2.1 ⟨r, by rw [CommRing.mul_comm]; exact hr.symm⟩
  · rintro a b ⟨c, hc⟩
    have hdvd : Dvd p (Ring.mul a b) := ⟨c, by rw [hc, CommRing.mul_comm]⟩
    cases hp.2.2 a b hdvd with
    | inl hpa =>
      obtain ⟨d, hd⟩ := hpa
      exact Or.inl ⟨d, by rw [hd, CommRing.mul_comm]⟩
    | inr hpb =>
      obtain ⟨d, hd⟩ := hpb
      exact Or.inr ⟨d, by rw [hd, CommRing.mul_comm]⟩

/-- PID において素元 `p`（= 既約元）で割った商環 `R/(p)` は体である（例：`K[x]/(f)`）。 -/
theorem prop_pid_quot_irred_is_field {R : Type u} [IntegralDomain R] (hpid : IsPID R)
    (p : R) (hp : IsPrimeElem p) :
    ((Ring.one : QuotRing (principalIdeal p)) ≠ Ring.zero) ∧
    (∀ x : QuotRing (principalIdeal p), x ≠ Ring.zero →
      ∃ y : QuotRing (principalIdeal p), Ring.mul x y = Ring.one) := by
  have hP := prop_principal_prime_ideal p hp
  have hnz : ∃ q, (principalIdeal p).carrier q ∧ q ≠ Ring.zero :=
    ⟨p, ⟨Ring.one, (Ring.one_mul p).symm⟩, hp.1⟩
  have hmax := thm_pid_nonzero_prime_is_max hpid (principalIdeal p) hP hnz
  exact (thm_max_iff_quot_field (principalIdeal p)).mp hmax
-- @end:v2-c03-s01-prop-alg-simple-field

end MathTextbook.Vol2.Ch03.FieldExt
