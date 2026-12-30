import MathTextbook.Vol1.Ch04_Sec05_Sylow

/-
  MathTextbook — 第1巻 第4章 4.8「有限アーベル群の基本定理」
  ベズーの等式に基づく主成分分解、互いに素な位数の元の積、最大位数元による整除性。
-/

namespace MathTextbook.Vol1.Ch04

open MathTextbook.Vol1.Ch01
open MathTextbook.Vol1.Ch02

universe u

-- =========================================================================
-- 補助：整数べき乗と可換群の基本性質
-- =========================================================================

theorem abelian_npow_mul {G : Type u} [Group G] (hab : ∀ x y : G, x * y = y * x)
    (a b : G) (k : Nat) : npow (a * b) k = npow a k * npow b k := by
  induction k with
  | zero => show e = e * e; rw [one_gmul]
  | succ k' ih =>
    show npow (a * b) k' * (a * b) = (npow a k' * a) * (npow b k' * b)
    rw [ih]
    calc
      (npow a k' * npow b k') * (a * b)
          = npow a k' * (npow b k' * (a * b)) := gmul_assoc _ _ _
      _ = npow a k' * ((npow b k' * a) * b) := by rw [gmul_assoc]
      _ = npow a k' * ((a * npow b k') * b) := by rw [hab (npow b k') a]
      _ = npow a k' * (a * (npow b k' * b)) := by rw [gmul_assoc]
      _ = (npow a k' * a) * (npow b k' * b) := (gmul_assoc _ _ _).symm

/-- 単位元の自然数べきは常に単位元。 -/
theorem npow_one_base {G : Type u} [Group G] (k : Nat) : npow (e : G) k = e := by
  induction k with
  | zero => rfl
  | succ k' ih => show npow (e : G) k' * e = e; rw [ih, gmul_one]

/-- 単位元の整数べきは常に単位元。 -/
theorem gpow_one_base {G : Type u} [Group G] (k : Int) : gpow (e : G) k = e := by
  cases k with
  | ofNat n => exact npow_one_base n
  | negSucc n => show (npow (e : G) (n + 1))⁻¹ = e; rw [npow_one_base, prop_inv_one]

/-- `n`-ねじれ部分群 `G[n] = { x ∈ G | x^n = e }`（可換群の場合）。 -/
def torsionSubgroup {G : Type u} [Group G] (hab : ∀ x y : G, x * y = y * x) (n : Nat) :
    Subgroup G where
  carrier x := npow x n = e
  one_mem := npow_one_base n
  mul_mem := fun {a b} ha hb => by
    show npow (a * b) n = e
    rw [abelian_npow_mul hab, ha, hb, one_gmul]
  inv_mem := fun {a} ha => by
    show npow a⁻¹ n = e
    have hinv : ∀ k, npow a⁻¹ k = (npow a k)⁻¹ := by
      intro k; induction k with
      | zero => exact prop_inv_one.symm
      | succ k' ih =>
        show npow a⁻¹ k' * a⁻¹ = (npow a k' * a)⁻¹
        rw [prop_inv_mul_rev, ih, hab a⁻¹ (npow a k')⁻¹]
    rw [hinv n, ha, prop_inv_one]

/-- 拡張ユークリッド互除法（自然数版）：`s * a + t * b = gcd(a, b)`。 -/
theorem gpow_one {G : Type u} [Group G] (a : G) : gpow a 1 = a := one_gmul a

theorem gpow_add_local {G : Type u} [Group G] (a : G) (j k : Int) :
    gpow a (j + k) = gpow a j * gpow a k := by
  have hcancel : ∀ (m n : Nat), npow a m * (npow a n)⁻¹ = gpow a ((m : Int) - (n : Int)) := by
    intro m n
    by_cases hle : n ≤ m
    · have hsub : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
      rw [hsub]
      show npow a m * (npow a n)⁻¹ = npow a (m - n)
      have hm_eq : m = (m - n) + n := by omega
      have hpow : npow a m = npow a (m - n) * npow a n := by rw [← prop_npow_add, ← hm_eq]
      rw [hpow, gmul_assoc, gmul_inv, gmul_one]
    · have hsub : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
      rw [hsub]
      show npow a m * (npow a n)⁻¹ = (npow a (n - m - 1 + 1))⁻¹
      have hnm : n - m - 1 + 1 = n - m := by omega
      rw [hnm]
      have hn_eq : n = (n - m) + m := by omega
      have hpow : npow a n = npow a (n - m) * npow a m := by rw [← prop_npow_add, ← hn_eq]
      rw [hpow, prop_inv_mul_rev, ← gmul_assoc, gmul_inv, one_gmul]
  have hcomm_inv : ∀ (m n : Nat), (npow a n)⁻¹ * npow a m = npow a m * (npow a n)⁻¹ := by
    intro m n
    have := prop_npow_comm a m n
    have h1 : npow a m * (npow a n)⁻¹ = (npow a n)⁻¹ * npow a m := by
      apply prop_mul_left_cancel (a := npow a n)
      calc
        npow a n * (npow a m * (npow a n)⁻¹)
            = (npow a n * npow a m) * (npow a n)⁻¹ := (gmul_assoc _ _ _).symm
        _ = (npow a m * npow a n) * (npow a n)⁻¹ := by rw [this]
        _ = npow a m * (npow a n * (npow a n)⁻¹) := gmul_assoc _ _ _
        _ = npow a m := by rw [gmul_inv, gmul_one]
        _ = (npow a n * (npow a n)⁻¹) * npow a m := by rw [gmul_inv, one_gmul]
        _ = npow a n * ((npow a n)⁻¹ * npow a m) := gmul_assoc _ _ _
    exact h1.symm
  cases j with
  | ofNat m =>
    cases k with
    | ofNat n =>
      show npow a (m + n) = npow a m * npow a n
      exact prop_npow_add a m n
    | negSucc n =>
      have : (m : Int) + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by omega
      change gpow a ((m : Int) + Int.negSucc n) = gpow a (m : Int) * gpow a (Int.negSucc n)
      rw [this]
      exact (hcancel m (n + 1)).symm
  | negSucc m =>
    cases k with
    | ofNat n =>
      have : Int.negSucc m + (n : Int) = (n : Int) - ((m + 1 : Nat) : Int) := by omega
      change gpow a (Int.negSucc m + (n : Int)) = gpow a (Int.negSucc m) * gpow a (n : Int)
      rw [this]
      show gpow a ((n : Int) - ((m + 1 : Nat) : Int)) = (npow a (m + 1))⁻¹ * npow a n
      rw [hcomm_inv]
      exact (hcancel n (m + 1)).symm
    | negSucc n =>
      have : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
      rw [this]
      show (npow a (m + n + 1 + 1))⁻¹ = (npow a (m + 1))⁻¹ * (npow a (n + 1))⁻¹
      have hsum : m + n + 1 + 1 = (n + 1) + (m + 1) := by omega
      rw [hsum, prop_npow_add, prop_inv_mul_rev]

theorem gpow_mul_local {G : Type u} [Group G] (a : G) (j k : Int) :
    gpow a (j * k) = gpow (gpow a j) k := by
  have hnat : ∀ (x : G) (n : Nat), gpow x (n : Int) = npow x n := fun _ _ => rfl
  have hnat_mul : ∀ (x : G) (m n : Nat), npow (npow x m) n = npow x (m * n) :=
    fun x m n => (prop_npow_mul x m n).symm
  have hinv_pow : ∀ (x : G) (n : Nat), npow x⁻¹ n = (npow x n)⁻¹ := by
    intro x n; induction n with
    | zero => exact prop_inv_one.symm
    | succ n' ih =>
      show npow x⁻¹ n' * x⁻¹ = (npow x n' * x)⁻¹
      rw [prop_inv_mul_rev, ih]
      have hcomm1 : npow x n' * x = x * npow x n' := by
        have := prop_npow_comm x n' 1
        have h1 : npow x 1 = x := one_gmul x
        rwa [h1] at this
      rw [← prop_inv_mul_rev, ← prop_inv_mul_rev, hcomm1]
  cases k with
  | ofNat n =>
    cases j with
    | ofNat m =>
      show npow a (m * n) = npow (npow a m) n
      exact (hnat_mul a m n).symm
    | negSucc m =>
      have : Int.negSucc m * Int.ofNat n = -(((m + 1) * n : Nat) : Int) := by
        show Int.negSucc m * (n : Int) = -(((m + 1) * n : Nat) : Int)
        rw [Int.negSucc_eq, Int.neg_mul, ← Int.natCast_succ, ← Int.natCast_mul]
      rw [this]
      show gpow a (-(((m + 1) * n : Nat) : Int)) = npow (npow a (m + 1))⁻¹ n
      rw [hinv_pow, hnat_mul]
      cases hmn : (m + 1) * n with
      | zero => show npow a 0 = (npow a 0)⁻¹; exact prop_inv_one.symm
      | succ r => rfl
  | negSucc n =>
    cases j with
    | ofNat m =>
      have : Int.ofNat m * Int.negSucc n = -((m * (n + 1) : Nat) : Int) := by
        show (m : Int) * Int.negSucc n = -((m * (n + 1) : Nat) : Int)
        rw [Int.negSucc_eq, Int.mul_neg, ← Int.natCast_succ, ← Int.natCast_mul]
      rw [this]
      show gpow a (-((m * (n + 1) : Nat) : Int)) = (npow (npow a m) (n + 1))⁻¹
      rw [hnat_mul]
      cases hmn : m * (n + 1) with
      | zero => show npow a 0 = (npow a 0)⁻¹; exact prop_inv_one.symm
      | succ r => rfl
    | negSucc m =>
      have : Int.negSucc m * Int.negSucc n = (((m + 1) * (n + 1) : Nat) : Int) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, ← Int.natCast_succ,
            ← Int.natCast_succ, ← Int.natCast_mul]
      rw [this]
      show npow a ((m + 1) * (n + 1)) = (npow (npow a (m + 1))⁻¹ (n + 1))⁻¹
      rw [hinv_pow, prop_inv_inv, hnat_mul]

theorem bezout_nat (a b : Nat) : ∃ s t : Int, s * (a : Int) + t * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha
      exact ⟨0, 1, by simp⟩
    · have hlt : b % a < a := Nat.mod_lt b (by omega)
      obtain ⟨s, t, hst⟩ := ih (b % a) hlt a
      have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
      have hdiv : (b : Int) = (a : Int) * ((b / a : Nat) : Int) + ((b % a : Nat) : Int) := by
        exact_mod_cast (Nat.div_add_mod b a).symm
      refine ⟨t - s * ((b / a : Nat) : Int), s, ?_⟩
      rw [hgcd, ← hst, hdiv]
      rw [Int.sub_mul, Int.mul_add]
      have hcomm : s * ((b / a : Nat) : Int) * (a : Int) = s * ((a : Int) * ((b / a : Nat) : Int)) := by
        rw [Int.mul_assoc, Int.mul_comm ((b / a : Nat) : Int) (a : Int)]
      rw [hcomm]
      omega

/-- 互いに素な `m, n` に対するベズーの等式 `s * m + t * n = 1`。 -/
theorem bezout_coprime {m n : Nat} (hcop : Nat.gcd m n = 1) :
    ∃ s t : Int, s * (m : Int) + t * (n : Int) = 1 := by
  obtain ⟨s, t, hst⟩ := bezout_nat m n
  exact ⟨s, t, by rw [hst, hcop]; rfl⟩

-- =========================================================================
-- 4.8.1 有限アーベル群の互いに素分解 G ≅ G[m] × G[n]
-- =========================================================================

-- @begin:v1-c04-s08-thm-abelian-primary-decomp
theorem thm_abelian_coprime_decomp {G : Type u} [Group G]
    (hab : ∀ x y : G, x * y = y * x)
    {m n : Nat} (hcop : Nat.gcd m n = 1)
    (hkill : ∀ x : G, npow x (m * n) = e) :
    let Gm := torsionSubgroup hab m
    let Gn := torsionSubgroup hab n
    ∃ φ : Gm.Elem × Gn.Elem → G,
      Bijective φ ∧ (∀ p q, φ (⟨p.1.val * q.1.val, Gm.mul_mem p.1.property q.1.property⟩,
        ⟨p.2.val * q.2.val, Gn.mul_mem p.2.property q.2.property⟩) = φ p * φ q) := by
  let Gm := torsionSubgroup hab m
  let Gn := torsionSubgroup hab n
  obtain ⟨s, t, hbez⟩ := bezout_coprime hcop
  let φ : Gm.Elem × Gn.Elem → G := fun p => p.1.val * p.2.val
  have hmul : ∀ p q, φ (⟨p.1.val * q.1.val, Gm.mul_mem p.1.property q.1.property⟩,
      ⟨p.2.val * q.2.val, Gn.mul_mem p.2.property q.2.property⟩) = φ p * φ q := fun p q => by
    show (p.1.val * q.1.val) * (p.2.val * q.2.val) = (p.1.val * p.2.val) * (q.1.val * q.2.val)
    calc
      (p.1.val * q.1.val) * (p.2.val * q.2.val)
          = p.1.val * (q.1.val * (p.2.val * q.2.val)) := gmul_assoc _ _ _
      _ = p.1.val * ((q.1.val * p.2.val) * q.2.val) := by rw [← gmul_assoc q.1.val]
      _ = p.1.val * ((p.2.val * q.1.val) * q.2.val) := by rw [hab q.1.val p.2.val]
      _ = p.1.val * (p.2.val * (q.1.val * q.2.val)) := by rw [gmul_assoc]
      _ = (p.1.val * p.2.val) * (q.1.val * q.2.val) := (gmul_assoc _ _ _).symm
  refine ⟨φ, ⟨?_, ?_⟩, hmul⟩
  · -- 単射性：G[m] ∩ G[n] = {e}
    intro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have heq' : a₁ * b₁ = a₂ * b₂ := heq
    have hinv_e : (a₁ * a₂⁻¹) * (b₁ * b₂⁻¹) = e := by
      have : (a₁ * b₁) * (a₂ * b₂)⁻¹ = e := by rw [heq', gmul_inv]
      rw [prop_inv_mul_rev] at this
      calc
        (a₁ * a₂⁻¹) * (b₁ * b₂⁻¹)
            = a₁ * (a₂⁻¹ * (b₁ * b₂⁻¹)) := gmul_assoc _ _ _
        _ = a₁ * ((a₂⁻¹ * b₁) * b₂⁻¹) := by rw [← gmul_assoc a₂⁻¹]
        _ = a₁ * ((b₁ * a₂⁻¹) * b₂⁻¹) := by rw [hab a₂⁻¹ b₁]
        _ = a₁ * (b₁ * (a₂⁻¹ * b₂⁻¹)) := by rw [gmul_assoc]
        _ = (a₁ * b₁) * (b₂⁻¹ * a₂⁻¹) := by rw [hab a₂⁻¹ b₂⁻¹, ← gmul_assoc]
        _ = e := this
    let a := a₁ * a₂⁻¹
    let b := b₁ * b₂⁻¹
    have ham_n : npow a m = e := Gm.mul_mem ha₁ (Gm.inv_mem ha₂)
    have hbn_n : npow b n = e := Gn.mul_mem hb₁ (Gn.inv_mem hb₂)
    have hab_e : a * b = e := hinv_e
    have ha_eq : a = b⁻¹ := by
      have := congrArg (fun z => z * b⁻¹) hab_e
      simpa only [gmul_assoc, gmul_inv, gmul_one, one_gmul] using this
    have ha_e : a = e := by
      have ham : gpow a (m : Int) = e := ham_n
      have han : gpow a (n : Int) = e := by
        rw [ha_eq]
        show npow b⁻¹ n = e
        exact Gn.inv_mem hbn_n
      calc
        a = gpow a 1 := (gpow_one a).symm
        _ = gpow a (s * (m : Int) + t * (n : Int)) := by rw [hbez]
        _ = gpow a (s * (m : Int)) * gpow a (t * (n : Int)) := gpow_add_local a _ _
        _ = gpow (gpow a (m : Int)) s * gpow (gpow a (n : Int)) t := by
            rw [← gpow_mul_local a (m : Int) s, ← gpow_mul_local a (n : Int) t,
                Int.mul_comm (m : Int) s, Int.mul_comm (n : Int) t]
        _ = gpow e s * gpow e t := by rw [ham, han]
        _ = e := by rw [gpow_one_base, gpow_one_base, one_gmul]
    have hb_e : b = e := by rw [ha_e, one_gmul] at hab_e; exact hab_e
    have ha12 : a₁ = a₂ := by
      have := congrArg (fun z => z * a₂) ha_e
      simpa only [a, gmul_assoc, inv_gmul, gmul_one, one_gmul] using this
    have hb12 : b₁ = b₂ := by
      have := congrArg (fun z => z * b₂) hb_e
      simpa only [b, gmul_assoc, inv_gmul, gmul_one, one_gmul] using this
    exact Prod.ext (Subtype.ext ha12) (Subtype.ext hb12)
  · -- 全射性：x = x^(tn) * x^(sm) ∈ G[m] * G[n]
    intro x
    have hxm : Gm.carrier (gpow x (t * (n : Int))) := by
      show gpow (gpow x (t * (n : Int))) (m : Int) = e
      rw [← gpow_mul_local]
      have hmn : t * (n : Int) * (m : Int) = t * ((m * n : Nat) : Int) := by
        rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm (n : Int) (m : Int)]
      rw [hmn, Int.mul_comm t _, gpow_mul_local]
      have hkx : gpow x ((m * n : Nat) : Int) = e := hkill x
      rw [hkx, gpow_one_base]
    have hxn : Gn.carrier (gpow x (s * (m : Int))) := by
      show gpow (gpow x (s * (m : Int))) (n : Int) = e
      rw [← gpow_mul_local]
      have hmn : s * (m : Int) * (n : Int) = s * ((m * n : Nat) : Int) := by
        rw [Int.natCast_mul, Int.mul_assoc]
      rw [hmn, Int.mul_comm s _, gpow_mul_local]
      have hkx : gpow x ((m * n : Nat) : Int) = e := hkill x
      rw [hkx, gpow_one_base]
    refine ⟨(⟨gpow x (t * (n : Int)), hxm⟩, ⟨gpow x (s * (m : Int)), hxn⟩), ?_⟩
    show gpow x (t * (n : Int)) * gpow x (s * (m : Int)) = x
    rw [← gpow_add_local, Int.add_comm, hbez, gpow_one]
-- @end:v1-c04-s08-thm-abelian-primary-decomp

-- =========================================================================
-- 4.8.2 アーベル群における互いに素な位数の積と lcm 位数元
-- =========================================================================

section AbelianOrder
local instance : Std.Associative (α := Int) (· * ·) := ⟨Int.mul_assoc⟩
local instance : Std.Commutative (α := Int) (· * ·) := ⟨Int.mul_comm⟩

/-- `p^f ∣ d` となる最大の指数 `f ≤ fuel` を返す補助関数。 -/
def maxPowExp (p d : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 => if p ^ (f + 1) ∣ d then f + 1 else maxPowExp p d f

theorem maxPowExp_spec (p d : Nat) :
    ∀ f : Nat, p ^ maxPowExp p d f ∣ d ∧ ∀ t : Nat, t ≤ f → p ^ t ∣ d → t ≤ maxPowExp p d f
  | 0 => ⟨Nat.one_dvd d, fun _ ht _ => by omega⟩
  | f' + 1 => by
    have ihf := maxPowExp_spec p d f'
    dsimp only [maxPowExp]
    by_cases hdvd : p ^ (f' + 1) ∣ d
    · rw [ite_eq_left hdvd]
      exact ⟨hdvd, fun _ ht _ => ht⟩
    · rw [ite_eq_right hdvd]
      refine ⟨ihf.1, fun t ht htd => ?_⟩
      by_cases hteq : t = f' + 1
      · subst hteq; exact False.elim (hdvd htd)
      · exact ihf.2 t (by omega) htd

-- @begin:v1-c04-s08-thm-abelian-max-order
theorem thm_abelian_order_mul_coprime {G : Type u} [Group G]
    (hab : ∀ x y : G, x * y = y * x)
    {a b : G} {m n : Nat} (ha : HasOrder a m) (hb : HasOrder b n) (hcop : Nat.gcd m n = 1) :
    HasOrder (a * b) (m * n) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, ?_, ?_⟩
  · rw [abelian_npow_mul hab]
    have h1 : npow a (m * n) = e := by rw [prop_npow_mul, ha.2.1, npow_one_base]
    have h2 : npow b (m * n) = e := by rw [Nat.mul_comm, prop_npow_mul, hb.2.1, npow_one_base]
    rw [h1, h2, one_gmul]
  · intro k hk hlt heq
    rw [abelian_npow_mul hab] at heq
    have hkn : npow a (k * n) = e := by
      have := congrArg (fun z => npow z n) heq
      rw [abelian_npow_mul hab, npow_one_base, ← prop_npow_mul, ← prop_npow_mul] at this
      have hbkn : npow b (k * n) = e := by
        rw [Nat.mul_comm, prop_npow_mul, hb.2.1, npow_one_base]
      rw [hbkn, gmul_one] at this
      exact this
    have hkm : npow b (k * m) = e := by
      have := congrArg (fun z => npow z m) heq
      rw [abelian_npow_mul hab, npow_one_base, ← prop_npow_mul, ← prop_npow_mul] at this
      have hakm : npow a (k * m) = e := by
        rw [Nat.mul_comm, prop_npow_mul, ha.2.1, npow_one_base]
      rw [hakm, one_gmul] at this
      exact this
    have hmdvd : m ∣ k * n := (thm_order_divides ha (k * n)).mp hkn
    have hndvd : n ∣ k * m := (thm_order_divides hb (k * m)).mp hkm
    obtain ⟨s, t, hbez⟩ := bezout_coprime hcop
    have hm_k : m ∣ k := by
      obtain ⟨q, hq⟩ := hmdvd
      have hq_int : (k : Int) * (n : Int) = (m : Int) * (q : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, hq]
      have hk_int : (k : Int) = (m : Int) * (s * (k : Int) + t * (q : Int)) := by
        calc
          (k : Int) = 1 * (k : Int) := (Int.one_mul _).symm
          _ = (s * (m : Int) + t * (n : Int)) * (k : Int) := by rw [hbez]
          _ = s * (m : Int) * (k : Int) + t * ((k : Int) * (n : Int)) := by
              rw [Int.add_mul, Int.mul_assoc t, Int.mul_comm (n : Int) (k : Int)]
          _ = s * (m : Int) * (k : Int) + t * ((m : Int) * (q : Int)) := by rw [hq_int]
          _ = (m : Int) * (s * (k : Int) + t * (q : Int)) := by
              rw [Int.mul_add]; congr 1 <;> ac_rfl
      exact Int.natCast_dvd_natCast.mp ⟨s * (k : Int) + t * (q : Int), hk_int⟩
    have hn_k : n ∣ k := by
      obtain ⟨q, hq⟩ := hndvd
      have hq_int : (k : Int) * (m : Int) = (n : Int) * (q : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul, hq]
      have hk_int : (k : Int) = (n : Int) * (s * (q : Int) + t * (k : Int)) := by
        calc
          (k : Int) = 1 * (k : Int) := (Int.one_mul _).symm
          _ = (s * (m : Int) + t * (n : Int)) * (k : Int) := by rw [hbez]
          _ = s * ((k : Int) * (m : Int)) + t * (n : Int) * (k : Int) := by
              rw [Int.add_mul, Int.mul_assoc s, Int.mul_comm (m : Int) (k : Int)]
          _ = s * ((n : Int) * (q : Int)) + t * (n : Int) * (k : Int) := by rw [hq_int]
          _ = (n : Int) * (s * (q : Int) + t * (k : Int)) := by
              rw [Int.mul_add]; congr 1 <;> ac_rfl
      exact Int.natCast_dvd_natCast.mp ⟨s * (q : Int) + t * (k : Int), hk_int⟩
    obtain ⟨q₁, hq₁⟩ := hm_k
    have hn_q1 : n ∣ q₁ := by
      obtain ⟨q₂, hq₂⟩ := hn_k
      have : (q₁ : Int) = (n : Int) * (s * (q₂ : Int) + t * (q₁ : Int)) := by
        have hmpos : (m : Int) ≠ 0 := by have := ha.1; omega
        have hq1_i : (k : Int) = (m : Int) * (q₁ : Int) := by rw [← Int.natCast_mul, hq₁]
        have hq2_i : (k : Int) = (n : Int) * (q₂ : Int) := by rw [← Int.natCast_mul, hq₂]
        have heq_mul : (m : Int) * (q₁ : Int) = (m : Int) * ((n : Int) * (s * (q₂ : Int) + t * (q₁ : Int))) := by
          calc
            (m : Int) * (q₁ : Int) = (k : Int) := hq1_i.symm
            _ = (s * (m : Int) + t * (n : Int)) * (k : Int) := by rw [hbez, Int.one_mul]
            _ = s * (m : Int) * (k : Int) + t * (n : Int) * (k : Int) := Int.add_mul _ _ _
            _ = s * (m : Int) * ((n : Int) * (q₂ : Int)) + t * (n : Int) * ((m : Int) * (q₁ : Int)) := by
                congr 1
                · rw [hq2_i]
                · rw [hq1_i]
            _ = (m : Int) * ((n : Int) * (s * (q₂ : Int) + t * (q₁ : Int))) := by
                rw [Int.mul_add (n : Int), Int.mul_add (m : Int)]; congr 1 <;> ac_rfl
        exact Int.eq_of_mul_eq_mul_left hmpos heq_mul
      exact Int.natCast_dvd_natCast.mp ⟨s * (q₂ : Int) + t * (q₁ : Int), this⟩
    have hmn_k : m * n ∣ k := by
      obtain ⟨r, hr⟩ := hn_q1
      exact ⟨r, by rw [hq₁, hr, Nat.mul_assoc]⟩
    have := Nat.le_of_dvd hk hmn_k
    omega
-- @end:v1-c04-s08-thm-abelian-max-order

-- =========================================================================
-- 4.8.3 最大位数元がすべての元の位数を割り切る（指数定理）
-- =========================================================================

-- @begin:v1-c04-s08-thm-finite-abelian-structure
theorem thm_abelian_max_order_divides {G : Type u} [Group G]
    (hab : ∀ x y : G, x * y = y * x)
    {a : G} {m : Nat} (ha : HasOrder a m)
    (hmax : ∀ x : G, ∀ k : Nat, HasOrder x k → k ≤ m) :
    ∀ x : G, ∀ k : Nat, HasOrder x k → k ∣ m := by
  intro x k hx
  apply Classical.byContradiction
  intro hndvd
  -- gcd で割り切れない素因子 p を見つけるため、k / gcd(m, k) を使う代わりに
  -- 素因数 p^e ∣ k かつ p^e ∤ m となる素数 p と指数 e を見つけて位数 lcm(m, k) の元を構成する
  have hex_prime : ∃ p : Nat, IsPrime p ∧ ∃ e : Nat, p ^ e ∣ k ∧ ¬ (p ^ e ∣ m) := by
    have aux : ∀ d : Nat, 1 ≤ d → (¬ (d ∣ m)) → ∃ p : Nat, IsPrime p ∧ ∃ e : Nat, p ^ e ∣ d ∧ ¬ (p ^ e ∣ m) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro hd1 hnd
        have hd_ge2 : 2 ≤ d := by
          by_cases h1 : d = 1
          · subst h1; exact False.elim (hnd (Nat.one_dvd m))
          · omega
        -- d の最小の 2 以上の約数は素数（strongRecOn で探索）
        have hex_prime_dvd : ∃ p : Nat, IsPrime p ∧ p ∣ d := by
          have hmin : ∀ t : Nat, 2 ≤ t → t ∣ d → ∃ p : Nat, IsPrime p ∧ p ∣ t := by
            intro t
            induction t using Nat.strongRecOn with
            | ind t iht =>
              intro ht2 _
              by_cases hp : ∀ u, u ∣ t → u = 1 ∨ u = t
              · exact ⟨t, ⟨ht2, hp⟩, Nat.dvd_refl t⟩
              · have hex : ∃ u, u ∣ t ∧ u ≠ 1 ∧ u ≠ t :=
                  Classical.byContradiction fun hne => hp fun u hu =>
                    Classical.byContradiction fun hn => hne ⟨u, hu, fun h1 => hn (Or.inl h1), fun h2 => hn (Or.inr h2)⟩
                obtain ⟨u, hu, hu1, hut⟩ := hex
                have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu (by omega)
                have hu_le : u ≤ t := Nat.le_of_dvd (by omega) hu
                have hu_ge2 : 2 ≤ u := by omega
                have hu_lt : u < t := by omega
                obtain ⟨p, hpp, hpu⟩ := iht u hu_lt hu_ge2 (Nat.dvd_trans hu ‹t ∣ d›)
                exact ⟨p, hpp, Nat.dvd_trans hpu hu⟩
          exact hmin d hd_ge2 (Nat.dvd_refl d)
        obtain ⟨p, hp_prime, hp_dvd_d⟩ := hex_prime_dvd
        -- p の最大べき p^e ∣ d を取り出す
        have hex_e : ∃ e : Nat, p ^ e ∣ d ∧ ¬ (p ^ (e + 1) ∣ d) := by
          have hpow_find : ∀ t : Nat, p ^ t ∣ d → t ≤ d := fun t ht => by
            have hle := Nat.le_of_dvd (by omega) ht
            have hlt : ∀ s : Nat, s < p ^ s := fun s => by
              induction s with
              | zero => simp
              | succ t' iht =>
                rw [Nat.pow_succ]
                have hp2 : 2 ≤ p := hp_prime.1
                have h1 : p ^ t' * 2 ≤ p ^ t' * p := Nat.mul_le_mul_left _ hp2
                have h2 : 1 ≤ p ^ t' := Nat.one_le_pow t' p (by omega)
                calc
                  t' + 1 < p ^ t' + 1 := Nat.add_lt_add_right iht 1
                  _ ≤ p ^ t' + p ^ t' := Nat.add_le_add_left h2 _
                  _ = p ^ t' * 2 := by omega
                  _ ≤ p ^ t' * p := h1
            exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hlt t) hle)
          refine ⟨maxPowExp p d d, (maxPowExp_spec p d d).1, fun hsucc => ?_⟩
          have := (maxPowExp_spec p d d).2 (maxPowExp p d d + 1) (hpow_find _ hsucc) hsucc
          omega
        obtain ⟨e, he_dvd, he_max⟩ := hex_e
        by_cases hpe_m : p ^ e ∣ m
        · obtain ⟨d', hd'⟩ := he_dvd
          have hd'_lt : d' < d := by
            have hpe_ge2 : 2 ≤ p ^ e := by
              cases e with
              | zero => exact False.elim (he_max (by
                  -- e = 0 contradicts p ∣ d
                  simpa using hp_dvd_d))
              | succ e' =>
                have : p ≤ p ^ (e' + 1) := by
                  rw [Nat.pow_succ]
                  have := Nat.one_le_pow e' p (by have := hp_prime.1; omega)
                  have := Nat.mul_le_mul_right p this
                  omega
                have := hp_prime.1; omega
            have hpos : 0 < d' := by cases d' with | zero => simp at hd'; omega | succ _ => omega
            have : d' * 1 < d' * p ^ e := Nat.mul_lt_mul_of_pos_left (by omega) hpos
            rw [Nat.mul_one, Nat.mul_comm] at this
            omega
          have hd'_not_dvd_m : ¬ (d' ∣ m) := by
            intro hdm
            apply hnd
            rw [hd']
            -- gcd(p^e, d') = 1 なので p^e ∣ m ∧ d' ∣ m → p^e * d' ∣ m
            have hcop_pd : Nat.gcd (p ^ e) d' = 1 := by
              apply Classical.byContradiction; intro hne1
              have hp_not_d' : ¬ (p ∣ d') := fun hpd' => he_max (by
                obtain ⟨q, hq⟩ := hpd'
                exact ⟨q, by rw [hd', hq, Nat.pow_succ, Nat.mul_assoc]⟩)
              have hg_ge2 : 2 ≤ Nat.gcd (p ^ e) d' := by
                have hpos : 0 < Nat.gcd (p ^ e) d' := Nat.gcd_pos_of_pos_right _ (by
                  cases d' with | zero => simp at hd'; omega | succ _ => omega)
                omega
              have hgd1 : Nat.gcd (p ^ e) d' ∣ p ^ e := Nat.gcd_dvd_left _ _
              have hgd2 : Nat.gcd (p ^ e) d' ∣ d' := Nat.gcd_dvd_right _ _
              have hp_dvd_g : p ∣ Nat.gcd (p ^ e) d' := prime_dvd_of_dvd_pow hp_prime hg_ge2 hgd1
              exact hp_not_d' (Nat.dvd_trans hp_dvd_g hgd2)
            obtain ⟨s, t, hbez⟩ := bezout_coprime hcop_pd
            obtain ⟨q1, hq1⟩ := hpe_m
            obtain ⟨q2, hq2⟩ := hdm
            have hm_int : (m : Int) = ((p ^ e * d' : Nat) : Int) * (s * (q2 : Int) + t * (q1 : Int)) := by
              have hq1_i : (m : Int) = ((p ^ e : Nat) : Int) * (q1 : Int) := by
                rw [← Int.natCast_mul, hq1]
              have hq2_i : (m : Int) = (d' : Int) * (q2 : Int) := by
                rw [← Int.natCast_mul, hq2]
              calc
                (m : Int) = (s * ((p ^ e : Nat) : Int) + t * (d' : Int)) * (m : Int) := by rw [hbez, Int.one_mul]
                _ = s * ((p ^ e : Nat) : Int) * (m : Int) + t * (d' : Int) * (m : Int) := Int.add_mul _ _ _
                _ = s * ((p ^ e : Nat) : Int) * ((d' : Int) * (q2 : Int)) +
                    t * (d' : Int) * (((p ^ e : Nat) : Int) * (q1 : Int)) := by
                    congr 1
                    · rw [hq2_i]
                    · rw [hq1_i]
                _ = ((p ^ e * d' : Nat) : Int) * (s * (q2 : Int) + t * (q1 : Int)) := by
                    rw [Int.natCast_mul, Int.mul_add]; congr 1 <;> ac_rfl
            exact Int.natCast_dvd_natCast.mp ⟨s * (q2 : Int) + t * (q1 : Int), hm_int⟩
          have hd'_ge1 : 1 ≤ d' := by cases d' with | zero => simp at hd'; omega | succ _ => omega
          obtain ⟨q, hqp, e', he'd', he'nm⟩ := ih d' hd'_lt hd'_ge1 hd'_not_dvd_m
          exact ⟨q, hqp, e', Nat.dvd_trans he'd' ⟨p ^ e, by rw [Nat.mul_comm]; exact hd'⟩, he'nm⟩
        · exact ⟨p, hp_prime, e, he_dvd, hpe_m⟩
    exact aux k hx.1 hndvd
  obtain ⟨p, hp, e, hpe_k, hpe_nm⟩ := hex_prime
  -- m = p^f * m' (p ∤ m') と分解し、e > f を得る
  have hex_f : ∃ f m' : Nat, m = p ^ f * m' ∧ ¬ (p ∣ m') := by
    have aux_f : ∀ t : Nat, ∀ s : Nat, 1 ≤ s → s ≤ t → ∃ f s' : Nat, s = p ^ f * s' ∧ ¬ (p ∣ s') := by
      intro t; induction t with
      | zero => intro s hs1 hs0; omega
      | succ t' iht =>
        intro s hs1 hst
        by_cases hps : p ∣ s
        · obtain ⟨s1, hs1eq⟩ := hps
          have hs1_pos : 1 ≤ s1 := by cases s1 with | zero => simp at hs1eq; omega | succ _ => omega
          have hs1_le : s1 ≤ t' := by
            have hp2 := hp.1
            have hmul : s1 * 2 ≤ s1 * p := Nat.mul_le_mul_left _ hp2
            have hs_eq : p * s1 = s1 * p := Nat.mul_comm p s1
            omega
          obtain ⟨f, s', hs'eq, hns'⟩ := iht s1 hs1_pos hs1_le
          refine ⟨f + 1, s', ?_, hns'⟩
          rw [hs1eq, hs'eq, Nat.pow_succ]
          ac_rfl
        · exact ⟨0, s, by simp, hps⟩
    exact aux_f m m ha.1 (Nat.le_refl m)
  obtain ⟨f, m', hm_eq, hp_nm'⟩ := hex_f
  have hfe : f < e := by
    apply Classical.byContradiction; intro hge
    have : p ^ e ∣ p ^ f := ⟨p ^ (f - e), by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]⟩
    exact hpe_nm (Nat.dvd_trans this ⟨m', hm_eq⟩)
  -- a^(p^f) は位数 m'、x^(k / p^e) は位数 p^e、gcd(m', p^e) = 1
  obtain ⟨k', hk_eq⟩ := hpe_k
  have hk'_pos : 0 < k' := by cases k' with | zero => simp at hk_eq; have := hx.1; omega | succ _ => omega
  have hm'_pos : 0 < m' := by cases m' with | zero => simp at hm_eq; have := ha.1; omega | succ _ => omega
  have ha'_ord : HasOrder (npow a (p ^ f)) m' := by
    refine ⟨hm'_pos, ?_, fun j hj hjm heq => ?_⟩
    · rw [← prop_npow_mul, ← hm_eq, ha.2.1]
    · rw [← prop_npow_mul] at heq
      have hdiv := (thm_order_divides ha _).mp heq
      rw [hm_eq] at hdiv
      have hpf_pos : 0 < p ^ f := Nat.pow_pos (by have := hp.1; omega)
      obtain ⟨q, hq⟩ := hdiv
      have hm'_j : m' ∣ j := ⟨q, Nat.eq_of_mul_eq_mul_left hpf_pos (by rw [← Nat.mul_assoc]; exact hq)⟩
      have := Nat.le_of_dvd hj hm'_j; omega
  have hx'_ord : HasOrder (npow x k') (p ^ e) := by
    refine ⟨Nat.pow_pos (by have := hp.1; omega), ?_, fun j hj hje heq => ?_⟩
    · rw [← prop_npow_mul, Nat.mul_comm, ← hk_eq, hx.2.1]
    · rw [← prop_npow_mul] at heq
      have hdiv := (thm_order_divides hx _).mp heq
      rw [hk_eq, Nat.mul_comm (p ^ e) k'] at hdiv
      obtain ⟨q, hq⟩ := hdiv
      have hpe_j : p ^ e ∣ j := ⟨q, Nat.eq_of_mul_eq_mul_left hk'_pos (by rw [← Nat.mul_assoc]; exact hq)⟩
      have := Nat.le_of_dvd hj hpe_j; omega
  have hcop : Nat.gcd m' (p ^ e) = 1 := by
    apply Classical.byContradiction; intro hne1
    have hpos : 0 < Nat.gcd m' (p ^ e) := Nat.gcd_pos_of_pos_left _ hm'_pos
    have hge2 : 2 ≤ Nat.gcd m' (p ^ e) := by omega
    have hp_dvd_g := prime_dvd_of_dvd_pow hp hge2 (Nat.gcd_dvd_right m' (p ^ e))
    exact hp_nm' (Nat.dvd_trans hp_dvd_g (Nat.gcd_dvd_left m' (p ^ e)))
  have hprod_ord : HasOrder (npow a (p ^ f) * npow x k') (m' * p ^ e) :=
    thm_abelian_order_mul_coprime hab ha'_ord hx'_ord hcop
  have hle_m : m' * p ^ e ≤ m := hmax _ _ hprod_ord
  have hgt_m : m < m' * p ^ e := by
    rw [hm_eq, Nat.mul_comm (p ^ f) m']
    have hlt_pow : p ^ f < p ^ e := by
      have hp2 : 2 ≤ p := hp.1
      have : p ^ (f + 1) ≤ p ^ e := Nat.pow_le_pow_right (by omega) hfe
      rw [Nat.pow_succ] at this
      have hpf_pos : 0 < p ^ f := Nat.pow_pos (by omega)
      have : p ^ f * 1 < p ^ f * p := Nat.mul_lt_mul_of_pos_left (by omega) hpf_pos
      omega
    exact Nat.mul_lt_mul_of_pos_left hlt_pow hm'_pos
  omega
-- @end:v1-c04-s08-thm-finite-abelian-structure

end AbelianOrder
end MathTextbook.Vol1.Ch04
