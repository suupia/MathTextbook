import MathTextbook.Vol1.Ch02_Sec08_NormalQuotient

/-
  MathTextbook — 第1巻 第2章 2.9「群の直積」
  直積群の普遍性・内部直積の判定・直積元の位数の形式証明。
-/

namespace MathTextbook.Vol1.Ch02

open MathTextbook.Vol1.Ch01

universe u v w

/-- 2 つの群 `G, H` の（外部）直積群 `G × H`。 -/
instance {G : Type u} {H : Type v} [Group G] [Group H] : Group (G × H) where
  mul p q := (p.1 * q.1, p.2 * q.2)
  one := (e, e)
  inv p := (p.1⁻¹, p.2⁻¹)
  mul_assoc a b c := Prod.ext (gmul_assoc a.1 b.1 c.1) (gmul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (one_gmul a.1) (one_gmul a.2)
  mul_one a := Prod.ext (gmul_one a.1) (gmul_one a.2)
  inv_mul a := Prod.ext (inv_gmul a.1) (inv_gmul a.2)
  mul_inv a := Prod.ext (gmul_inv a.1) (gmul_inv a.2)

/-- 第 1 射影準同型 `G × H → G`。 -/
def fstHom (G : Type u) (H : Type v) [Group G] [Group H] : GroupHom (G × H) G where
  toFun p := p.1
  map_mul _ _ := rfl

/-- 第 2 射影準同型 `G × H → H`。 -/
def sndHom (G : Type u) (H : Type v) [Group G] [Group H] : GroupHom (G × H) H where
  toFun p := p.2
  map_mul _ _ := rfl

-- =========================================================================
-- 2.9.1 直積群の普遍性
-- =========================================================================

-- @begin:v1-c02-s09-thm-direct-prod-universal
theorem thm_direct_prod_universal {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K]
    (φ : GroupHom K G) (ψ : GroupHom K H) :
    ∃ χ : GroupHom K (G × H),
      (fstHom G H).comp χ = φ ∧ (sndHom G H).comp χ = ψ ∧
        ∀ χ' : GroupHom K (G × H),
          (fstHom G H).comp χ' = φ → (sndHom G H).comp χ' = ψ → χ' = χ := by
  let χ : GroupHom K (G × H) :=
    { toFun := fun k => (φ.toFun k, ψ.toFun k)
      map_mul := fun a b => Prod.ext (φ.map_mul a b) (ψ.map_mul a b) }
  refine ⟨χ, rfl, rfl, ?_⟩
  intro χ' h1 h2
  apply GroupHom.ext
  intro k
  apply Prod.ext
  · exact congrFun (congrArg GroupHom.toFun h1) k
  · exact congrFun (congrArg GroupHom.toFun h2) k
-- @end:v1-c02-s09-thm-direct-prod-universal

-- =========================================================================
-- 2.9.2 内部直積の同型定理
-- =========================================================================

-- @begin:v1-c02-s09-thm-internal-direct-prod
theorem thm_internal_direct_prod {G : Type u} [Group G] (H K : Subgroup G)
    (hH : IsNormal H) (hK : IsNormal K)
    (hdisj : ∀ x : G, H.carrier x → K.carrier x → x = e)
    (hprod : ∀ g : G, ∃ h : G, H.carrier h ∧ ∃ k : G, K.carrier k ∧ g = h * k) :
    (∀ h k : G, H.carrier h → K.carrier k → h * k = k * h) ∧
      ∃ φ : GroupHom (H.Elem × K.Elem) G, IsGroupIso φ := by
  have hcomm : ∀ h k : G, H.carrier h → K.carrier k → h * k = k * h := by
    intro h k hh hk
    have hmemH : H.carrier (h * k * h⁻¹ * k⁻¹) := by
      have h1 : H.carrier (k * h⁻¹ * k⁻¹) := hH k h⁻¹ (H.inv_mem hh)
      have := H.mul_mem hh h1
      simpa only [gmul_assoc] using this
    have hmemK : K.carrier (h * k * h⁻¹ * k⁻¹) := by
      have h1 : K.carrier (h * k * h⁻¹) := hK h k hk
      exact K.mul_mem h1 (K.inv_mem hk)
    have hcomm_eq : h * k * h⁻¹ * k⁻¹ = e := hdisj _ hmemH hmemK
    calc
      h * k = (h * k) * e := (gmul_one _).symm
      _ = (h * k) * ((h⁻¹ * k⁻¹) * (k * h)) := by
        rw [gmul_assoc h⁻¹ k⁻¹ (k * h), ← gmul_assoc k⁻¹ k h, inv_gmul, one_gmul, inv_gmul]
      _ = (h * k * h⁻¹ * k⁻¹) * (k * h) := by simp only [gmul_assoc]
      _ = e * (k * h) := by rw [hcomm_eq]
      _ = k * h := one_gmul _
  let φ : GroupHom (H.Elem × K.Elem) G :=
    { toFun := fun p => p.1.val * p.2.val
      map_mul := fun p q => by
        show (p.1.val * q.1.val) * (p.2.val * q.2.val) = (p.1.val * p.2.val) * (q.1.val * q.2.val)
        have hc : q.1.val * p.2.val = p.2.val * q.1.val := hcomm q.1.val p.2.val q.1.property p.2.property
        calc
          (p.1.val * q.1.val) * (p.2.val * q.2.val)
              = p.1.val * ((q.1.val * p.2.val) * q.2.val) := by simp only [gmul_assoc]
          _ = p.1.val * ((p.2.val * q.1.val) * q.2.val) := by rw [hc]
          _ = (p.1.val * p.2.val) * (q.1.val * q.2.val) := by simp only [gmul_assoc] }
  refine ⟨hcomm, φ, ?_, ?_⟩
  · -- 単射性：核が自明
    apply (prop_hom_injective_iff_ker_trivial φ).mpr
    rintro ⟨h, k⟩ hker
    have hmul : h.val * k.val = e := hker
    have hkeq : k.val = h.val⁻¹ := prop_inv_unique hmul
    have hh_in_K : K.carrier h.val := by
      have := K.inv_mem (hkeq ▸ k.property)
      rwa [prop_inv_inv] at this
    have hh_e : h.val = e := hdisj h.val h.property hh_in_K
    have hk_e : k.val = e := by rw [hkeq, hh_e, prop_inv_one]
    exact Prod.ext (Subtype.ext hh_e) (Subtype.ext hk_e)
  · -- 全射性
    intro g
    obtain ⟨h, hh, k, hk, rfl⟩ := hprod g
    exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩
-- @end:v1-c02-s09-thm-internal-direct-prod

-- =========================================================================
-- 2.9.3 直積の元の位数
-- =========================================================================

-- @begin:v1-c02-s09-prop-direct-prod-order
theorem prop_prod_npow {G : Type u} {H : Type v} [Group G] [Group H]
    (a : G) (b : H) (k : Nat) :
    npow (a, b) k = (npow a k, npow b k) := by
  induction k with
  | zero => rfl
  | succ i ih =>
    change npow (a, b) i * (a, b) = (npow a i * a, npow b i * b)
    rw [ih]
    rfl

theorem prop_prod_order_coprime {G : Type u} {H : Type v} [Group G] [Group H]
    {a : G} {b : H} {m n : Nat}
    (ha : HasOrder a m) (hb : HasOrder b n) (hcop : Nat.gcd m n = 1) :
    HasOrder (a, b) (m * n) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_, ?_⟩
  · rw [prop_prod_npow]
    apply Prod.ext
    · exact (thm_order_divides ha (m * n)).mpr ⟨n, rfl⟩
    · exact (thm_order_divides hb (m * n)).mpr ⟨m, Nat.mul_comm m n⟩
  · intro k hk hlt heq
    rw [prop_prod_npow] at heq
    have hm_dvd : m ∣ k := (thm_order_divides ha k).mp (congrArg Prod.fst heq)
    have hn_dvd : n ∣ k := (thm_order_divides hb k).mp (congrArg Prod.snd heq)
    have hmn_dvd : m * n ∣ k := by
      have hcop' : Nat.Coprime m n := hcop
      exact hcop'.mul_dvd_of_dvd_of_dvd hm_dvd hn_dvd
    have hle : m * n ≤ k := Nat.le_of_dvd hk hmn_dvd
    exact Nat.not_lt_of_ge hle hlt
-- @end:v1-c02-s09-prop-direct-prod-order

end MathTextbook.Vol1.Ch02
