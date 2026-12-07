/-
Copyright (c) 2026 Ege Öztaş.
The definitions smoothComponent and f are from Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors.
Adapted file, distributed under Apache-2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform lower bounds for smooth components

The proof uses truncated labels, then two separate counting arguments.
See README.md for the statements, limitations and attribution.
-/

@[expose] public section

namespace Erdos461

/-- Multiply the prime factors of n strictly below t, counting multiplicity. -/
def smoothComponent (t n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (· < t)).prod

/-- Count the distinct smooth components in the interval from n + 1 to n + t. -/
def f (n t : ℕ) : ℕ :=
  ((Finset.Icc (n + 1) (n + t)).image (smoothComponent t)).card

/-- For each prime below t, take its largest power at most t and multiply these powers. -/
def truncLcm (t : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range t).filter Nat.Prime, p ^ Nat.log p t

/-- Truncate the smooth component by taking the gcd with the prime-power product. -/
def truncSmooth (t m : ℕ) : ℕ := Nat.gcd m (truncLcm t)

/-- Count the distinct truncated values in the window. -/
def fTrunc (n t : ℕ) : ℕ :=
  ((Finset.Icc (n + 1) (n + t)).image (truncSmooth t)).card

/-- The product is positive because each prime power is positive. -/
theorem truncLcm_pos (t : ℕ) : 0 < truncLcm t :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

/-- Every power of a prime below t with exponent at most the cutoff divides the product. -/
theorem prime_pow_dvd_truncLcm {p t k : ℕ} (hp : p.Prime) (hpt : p < t)
    (hk : k ≤ Nat.log p t) : p ^ k ∣ truncLcm t :=
  (Nat.pow_dvd_pow p hk).trans (Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q t)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpt, hp⟩))

/-- Every positive integer strictly below t divides the product. -/
theorem dvd_truncLcm_of_lt {d t : ℕ} (hd : 0 < d) (hdt : d < t) : d ∣ truncLcm t := by
  apply (Nat.factorization_prime_le_iff_dvd hd.ne' (truncLcm_pos t).ne').mp
  intro p hp
  by_cases hpt : p < t
  · apply (hp.pow_dvd_iff_le_factorization (truncLcm_pos t).ne').mp
    apply prime_pow_dvd_truncLcm hp hpt
    exact Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hd.ne').trans hdt.le)
  · rw [Nat.factorization_eq_zero_of_lt (by omega : d < p)]
    exact Nat.zero_le _

/-- Removing prime factors at least t preserves the gcd with the product. -/
theorem truncSmooth_smoothComponent {t m : ℕ} (hm : m ≠ 0) :
    truncSmooth t (smoothComponent t m) = truncSmooth t m := by
  let large := m.primeFactorsList.filter (fun p => ¬ p < t)
  have hsplit : smoothComponent t m * large.prod = m := by
    calc
      _ = m.primeFactorsList.prod := by
        simpa [smoothComponent, large] using
          List.prod_map_filter_mul_prod_map_filter_not (· < t) id m.primeFactorsList
      _ = m := Nat.prod_primeFactorsList hm
  have hcop : large.prod.Coprime (truncLcm t) := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp)
    have hlarge : ¬ p < t := by simpa using List.of_mem_filter hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hq, hprimeq⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp hq
    exact ((Nat.coprime_primes hprime hprimeq).mpr (by omega)).pow_right _
  exact (hcop.gcd_mul_right_cancel (smoothComponent t m)).symm.trans
    (congrArg (fun x => x.gcd (truncLcm t)) hsplit)

/-- Truncation cannot increase the number of distinct smooth components. -/
theorem fTrunc_le_f (n t : ℕ) : fTrunc n t ≤ f n t := by
  let W := Finset.Icc (n + 1) (n + t)
  have h : W.image (truncSmooth t) ⊆ (W.image (smoothComponent t)).image (truncSmooth t) := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    have := (Finset.mem_Icc.mp hm).1
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hm,
      truncSmooth_smoothComponent (by omega)⟩
  exact (Finset.card_le_card h).trans Finset.card_image_le

/-- A window of length at least 2d contains two consecutive multiples of d. -/
private theorem consecutive_multiples_in_window (n : ℕ) {d t : ℕ}
    (hd : 0 < d) (hdt : d ≤ t / 2) :
    ∃ m ∈ Finset.Icc (n + 1) (n + t), d ∣ m ∧ m + d ∈ Finset.Icc (n + 1) (n + t) := by
  let m := d * (n / d + 1)
  have hm : m = d * (n / d) + d := Nat.mul_succ _ _
  have := Nat.mod_add_div n d
  have := Nat.mod_lt n hd
  exact ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.dvd_mul_right _ _,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The gcd of the two truncated values is d because d divides the truncation modulus. -/
private theorem gcd_truncSmooth_consecutive {m d t : ℕ} (hm : d ∣ m)
    (hd : 0 < d) (hdt : d ≤ t / 2) :
    (truncSmooth t m).gcd (truncSmooth t (m + d)) = d := by
  unfold truncSmooth
  rw [Nat.gcd_gcd_gcd_right, Nat.add_comm m d, Nat.gcd_add_self_right, Nat.gcd_eq_right hm,
    Nat.gcd_eq_left (dvd_truncLcm_of_lt hd (by omega))]

/-- Each positive integer up to half the window length occurs as the gcd of an unordered pair. -/
theorem half_le_choose_fTrunc (n t : ℕ) : t / 2 ≤ (fTrunc n t + 1).choose 2 := by
  let V := (Finset.Icc (n + 1) (n + t)).image (truncSmooth t)
  let pairGcd : Sym2 ℕ → ℕ := Sym2.lift ⟨Nat.gcd, Nat.gcd_comm⟩
  have hsub : Finset.Icc 1 (t / 2) ⊆ V.sym2.image pairGcd := by
    intro d hd
    obtain ⟨hpos, hdt⟩ := Finset.mem_Icc.mp hd
    obtain ⟨m, hm, hdvd, hnext⟩ := consecutive_multiples_in_window n hpos hdt
    exact Finset.mem_image.mpr ⟨Sym2.mk (truncSmooth t m) (truncSmooth t (m + d)),
      Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_image_of_mem _ hm, Finset.mem_image_of_mem _ hnext⟩,
      gcd_truncSmooth_consecutive hdvd hpos hdt⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa only [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_sym2, V, fTrunc] using hcard

/-- The pair count implies the integer square-root bound when a nonempty window has a label. -/
theorem sqrt_le_of_half_choose {t k : ℕ} (h : t / 2 ≤ (k + 1).choose 2)
    (hk : 0 < t → 0 < k) : Nat.sqrt t ≤ k := by
  by_cases ht : t = 0
  · simp [ht]
  have hkpos := hk (Nat.pos_of_ne_zero ht)
  rw [Nat.choose_two_right, Nat.add_sub_cancel] at h
  have htbound : t ≤ (k + 1) * k + 1 := by omega
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt.mpr
  change t < (k + 1) * (k + 1)
  rw [Nat.mul_succ]
  omega

/-- Every window contains at least the integer square root of its length in distinct truncated values. -/
theorem sqrt_le_fTrunc (n t : ℕ) : Nat.sqrt t ≤ fTrunc n t := by
  apply sqrt_le_of_half_choose (half_le_choose_fTrunc n t)
  intro ht
  apply Finset.card_pos.mpr
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr
    ⟨le_rfl, show n + 1 ≤ n + t by omega⟩)⟩

/-- The same lower bound holds for the original smooth components. -/
theorem sqrt_le_f (n t : ℕ) : Nat.sqrt t ≤ f n t :=
  (sqrt_le_fTrunc n t).trans (fTrunc_le_f n t)

/-- If every member of P exceeds its size, any block of more than |P| consecutive integers
contains an integer divisible by none of them. -/
theorem exists_quotient_avoiding_band (P : Finset ℕ) (a H : ℕ)
    (hlarge : ∀ p ∈ P, P.card < p) (hH : P.card + 1 ≤ H) :
    ∃ q, a < q ∧ q ≤ a + H ∧ ∀ p ∈ P, ¬ p ∣ q := by
  classical
  by_contra! h
  have hbad (i : Fin (P.card + 1)) : ∃ p ∈ P, p ∣ a + i.val + 1 := by
    have hi := i.isLt
    exact h (a + i.val + 1) (by omega) (by omega)
  let divisor (i : Fin (P.card + 1)) : P :=
    ⟨(hbad i).choose, (hbad i).choose_spec.1⟩
  have divides (i : Fin (P.card + 1)) : (divisor i : ℕ) ∣ a + i.val + 1 :=
    (hbad i).choose_spec.2
  obtain ⟨i, j, hne, hsame⟩ := Fintype.exists_ne_map_eq_of_card_lt divisor (by simp)
  have hdi := divides i
  have hdj := divides j
  rw [← hsame] at hdj
  have hp := hlarge _ (divisor i).property
  have hi := i.isLt
  have hj := j.isLt
  have hij : i.val ≠ j.val := fun hij => hne (Fin.ext hij)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hmin := Nat.le_of_dvd (show 0 < (a + j.val + 1) - (a + i.val + 1) by omega)
      (Nat.dvd_sub hdj hdi)
    omega
  · have hmin := Nat.le_of_dvd (show 0 < (a + i.val + 1) - (a + j.val + 1) by omega)
      (Nat.dvd_sub hdi hdj)
    omega

/-- Among |P| + 1 consecutive multiples of d, one has a quotient divisible by no member of P
when every member exceeds |P|. -/
theorem exists_band_multiple (n t d : ℕ) (P : Finset ℕ)
    (hd : 0 < d) (hsize : (P.card + 1) * d ≤ t) (hlarge : ∀ p ∈ P, P.card < p) :
    ∃ q, d * q ∈ Finset.Icc (n + 1) (n + t) ∧ ∀ p ∈ P, ¬ p ∣ q := by
  obtain ⟨q, hlow, hhigh, hfree⟩ :=
    exists_quotient_avoiding_band P (n / d) (P.card + 1) hlarge (by rfl)
  have hsum := Nat.mod_add_div n d
  have hrem := Nat.mod_lt n hd
  have hl := Nat.mul_le_mul_left d (show n / d + 1 ≤ q by omega)
  have hu := Nat.mul_le_mul_left d hhigh
  rw [Nat.mul_add, Nat.mul_one] at hl
  rw [Nat.mul_add, Nat.mul_comm d (P.card + 1)] at hu
  exact ⟨q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hfree⟩

/-- Recover the selected primes from the truncated value when the quotient avoids
all the unselected primes in the band. -/
theorem band_filter_truncSmooth {P U : Finset ℕ} {t q : ℕ} (hU : U ⊆ P)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hsmall : ∀ p ∈ P, p < t)
    (hq : ∀ p ∈ P \ U, ¬p ∣ q) :
    P.filter (fun p => p ∣ truncSmooth t ((∏ p ∈ U, p) * q)) = U := by
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hpprime := hprime p hp
    have hmul := hdvd.trans (Nat.gcd_dvd_left _ _)
    by_contra hnot
    have hd := (hpprime.dvd_mul.mp hmul).resolve_right (hq p (Finset.mem_sdiff.mpr ⟨hp, hnot⟩))
    have hcop : p.Coprime (∏ r ∈ U, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply (Nat.coprime_primes hpprime (hprime r (hU hr))).mpr
      exact fun he => hnot (he ▸ hr)
    exact hpprime.coprime_iff_not_dvd.mp hcop hd
  · intro hp
    have hpP := hU hp
    have hd := Finset.dvd_prod_of_mem (fun r : ℕ => r) hp
    exact ⟨hpP, Nat.dvd_gcd (hd.trans (Nat.dvd_mul_right _ _))
      (dvd_truncLcm_of_lt (hprime p hpP).pos (hsmall p hpP))⟩

/-- Distinct admissible subsets of the prime band give distinct truncated values. -/
theorem band_family_card_le_fTrunc (n t : ℕ) (P : Finset ℕ) (F : Finset (Finset ℕ))
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpt : ∀ p ∈ P, p < t)
    (hsub : ∀ U ∈ F, U ⊆ P)
    (hsize : ∀ U ∈ F, ((P \ U).card + 1) * (∏ p ∈ U, p) ≤ t)
    (hlarge : ∀ U ∈ F, ∀ p ∈ P \ U, (P \ U).card < p) :
    F.card ≤ fTrunc n t := by
  let labels := (Finset.Icc (n + 1) (n + t)).image (truncSmooth t)
  let support := fun v : ℕ => P.filter (fun p => p ∣ v)
  have covers : F ⊆ labels.image support := by
    intro U hU
    have hd : 0 < ∏ p ∈ U, p := Finset.prod_pos fun p hp => (hprime p (hsub U hU hp)).pos
    obtain ⟨q, hwindow, hfree⟩ :=
      exists_band_multiple n t _ (P \ U) hd (hsize U hU) (hlarge U hU)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hwindow,
      band_filter_truncSmooth (hsub U hU) hprime hpt hfree⟩
  exact (Finset.card_le_card covers).trans Finset.card_image_le

/-- If every k-element subset is admissible, their binomial count gives a lower bound. -/
theorem choose_le_fTrunc_of_band (n t k : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hpt : ∀ p ∈ P, p < t)
    (hsize : ∀ U ∈ P.powersetCard k, ((P \ U).card + 1) * (∏ p ∈ U, p) ≤ t)
    (hlarge : ∀ U ∈ P.powersetCard k, ∀ p ∈ P \ U, (P \ U).card < p) :
    P.card.choose k ≤ fTrunc n t := by
  rw [← Finset.card_powersetCard]
  exact band_family_card_le_fTrunc n t P _ hprime hpt
    (fun _ hU => (Finset.mem_powersetCard.mp hU).1) hsize hlarge

/-- Choose half the primes up to m, rounding down, each larger than the number chosen. -/
theorem exists_counting_band (m : ℕ) (hm : 2 ≤ m) :
    ∃ P : Finset ℕ, P.card = m.primeCounting / 2 ∧ P.card < m ∧
      ∀ p ∈ P, P.card < p ∧ p ≤ m ∧ Nat.Prime p := by
  let r := m.primeCounting / 2
  have count_le (j : ℕ) : j.primesLE.card ≤ j := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    simpa using Finset.card_filter_le (Finset.Ioc 0 j) Nat.Prime
  have hrm : r < m := by
    have := count_le m
    rw [Nat.primesLE_card_eq_primeCounting] at this
    dsimp [r]
    omega
  have hsmall : r.primesLE ⊆ m.primesLE := Nat.primesLE_mono hrm.le
  have hroom : r ≤ (m.primesLE \ r.primesLE).card := by
    rw [Finset.card_sdiff_of_subset hsmall, Nat.primesLE_card_eq_primeCounting]
    have := count_le r
    dsimp [r] at *
    omega
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq hroom
  have hmem {p : ℕ} (hp : p ∈ P) : r < p ∧ p ≤ m ∧ Nat.Prime p := by
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp (hP hp)
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hin
    exact ⟨lt_of_not_ge (fun h => hout (Nat.mem_primesLE.mpr ⟨h, hprime⟩)), hle, hprime⟩
  exact ⟨P, hcard, hcard.trans_lt hrm, fun p hp => by simpa [hcard] using hmem hp⟩

/-- If m^(k+1) fits in the window, the prime count up to m gives a uniform binomial bound. -/
theorem primeCounting_choose_le_fTrunc (n t m k : ℕ) (hm : 2 ≤ m)
    (hk : 1 ≤ k) (hpow : m ^ (k + 1) ≤ t) :
    (m.primeCounting / 2).choose k ≤ fTrunc n t := by
  let r := m.primeCounting / 2
  obtain ⟨P, hcard, hbound, hraw⟩ := exists_counting_band m hm
  change P.card = r at hcard
  have hrm : r < m := hcard.symm.trans_lt hbound
  have hmem {p : ℕ} (hp : p ∈ P) : r < p ∧ p ≤ m ∧ Nat.Prime p := by
    simpa only [hcard] using hraw p hp
  have hmt : m < t :=
    calc
      m = m ^ 1 := (pow_one m).symm
      _ < m ^ (k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ t := hpow
  change r.choose k ≤ fTrunc n t
  rw [← hcard]
  apply choose_le_fTrunc_of_band n t k P (fun _ hp => (hmem hp).2.2)
    (fun _ hp => (hmem hp).2.1.trans_lt hmt)
  · intro U hU
    obtain ⟨hsub, hUcard⟩ := Finset.mem_powersetCard.mp hU
    have hprod : (∏ p ∈ U, p) ≤ m ^ k := by
      calc
        (∏ p ∈ U, p) ≤ ∏ _p ∈ U, m := Finset.prod_le_prod fun p hp => (hmem (hsub hp)).2.1
        _ = m ^ k := by rw [Finset.prod_const, hUcard]
    have hrest := Finset.card_le_card (Finset.sdiff_subset (s := P) (t := U))
    calc
      _ ≤ m * m ^ k := Nat.mul_le_mul (by omega) hprod
      _ = m ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ t := hpow
  · intro U _ p hp
    have hrest := Finset.card_le_card (Finset.sdiff_subset (s := P) (t := U))
    have hlow := (hmem (Finset.mem_sdiff.mp hp).1).1
    omega

open Filter

/-- The prime count eventually dominates every fixed positive multiple of a power below one. -/
private theorem scaled_rpow_le_primeCounting {a C : ℝ} (ha : a < 1) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop, C * (m : ℝ) ^ a ≤ m.primeCounting := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).bound (div_pos hlog2 hC)
  filter_upwards [eventually_ge_atTop 4, tendsto_natCast_atTop_atTop.eventually he]
    with m hm hlog
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  simp only [Real.norm_eq_abs, abs_of_pos hmlog, abs_of_pos (Real.rpow_pos_of_pos hmpos _)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_pos_of_pos hmpos a).le
  have hid : (m : ℝ) ^ a * (m : ℝ) ^ (1 - a) = m := by
    rw [← Real.rpow_add hmpos, show a + (1 - a) = 1 by ring, Real.rpow_one]
  apply le_trans _ (Chebyshev.pi_ge_of_four_le hm)
  apply (le_div_iff₀ hmlog).2
  calc
    C * (m : ℝ) ^ a * Real.log m = C * ((m : ℝ) ^ a * Real.log m) := by ring
    _ ≤ C * ((m : ℝ) ^ a * (Real.log 2 / C * (m : ℝ) ^ (1 - a))) :=
      mul_le_mul_of_nonneg_left hmul hC.le
    _ = m * Real.log 2 := by rw [show (m : ℝ) ^ a * (Real.log 2 / C * (m : ℝ) ^ (1 - a)) =
        Real.log 2 / C * ((m : ℝ) ^ a * (m : ℝ) ^ (1 - a)) by ring, hid]; field_simp

/-- For fixed positive k and a < 1, the number of k-element subsets of the band
eventually reaches at least (2m)^(ak). -/
private theorem scaled_rpow_le_band_choose {a : ℝ} (ha : a < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ m : ℕ in atTop, ((2 : ℝ) * m) ^ (a * k) ≤ (m.primeCounting / 2).choose k := by
  let C := 4 * (k.factorial : ℝ) * (2 : ℝ) ^ a
  have hC : 0 < C := by dsimp [C]; positivity
  filter_upwards [scaled_rpow_le_primeCounting ha hC, Nat.tendsto_primeCounting.eventually
    (eventually_ge_atTop (4 * k + 2)), eventually_ge_atTop 1] with m hcount hm hkone
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hkone
  let v := m.primeCounting / 2 + 1 - k
  have hv : m.primeCounting ≤ 4 * v := by dsimp [v]; omega
  have hvr : (m.primeCounting : ℝ) ≤ 4 * (v : ℝ) := by exact_mod_cast hv
  have hbase : (k.factorial : ℝ) * (2 * (m : ℝ)) ^ a ≤ v := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hmpos.le]
    dsimp [C] at hcount
    nlinarith only [hcount, hvr]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (k.factorial : ℝ) * (2 * (m : ℝ)) ^ a)
    hbase k
  have hfact : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast k.factorial_pos : (1 : ℝ) ≤ k.factorial) hk
  rw [mul_pow] at hpow
  apply le_trans _ (Nat.pow_le_choose (α := ℝ) k (m.primeCounting / 2))
  apply (le_div_iff₀ (by positivity : 0 < (k.factorial : ℝ))).2
  rw [Real.rpow_mul (by positivity), Real.rpow_natCast, mul_comm]
  exact (mul_le_mul_of_nonneg_right hfact (by positivity)).trans hpow

/-- For any fixed multiplier and minimum band size, sufficiently long windows admit
a band and subset size that yield the required power bound. -/
theorem eventually_exists_band_width (ε : ℝ) (hε : 0 < ε) (C R : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ m k : ℕ, 2 ≤ m ∧ 1 ≤ k ∧ R ≤ m.primeCounting / 2 ∧
      C * m ^ (k + 1) ≤ t ∧ (t : ℝ) ^ (1 - ε) ≤ (m.primeCounting / 2).choose k := by
  let e := min ε 1
  have he : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  let a := 1 - e / 2
  have ha : a < 1 := by dsimp [a]; linarith
  have hapos : 0 < a := by dsimp [a]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / e)
  have hkprod := (div_lt_iff₀ he).mp hk
  have hkn : 1 ≤ k := by
    have hkpos : 0 < (k : ℝ) := lt_trans (div_pos (by norm_num) he) hk
    exact_mod_cast hkpos
  let b := ((k : ℝ) + 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  have hbk : b * ((k : ℝ) + 2) = 1 := by dsimp [b]; field_simp
  have htarget : 1 - ε ≤ b * (a * k) := by
    dsimp [b]; rw [inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).2
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 1 - e) (by positivity))
    dsimp [a]; nlinarith only [hkprod, he]
  let root (t : ℕ) := (t : ℝ) ^ b
  let band (t : ℕ) := ⌊root t⌋₊
  have hlim : Tendsto band atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (scaled_rpow_le_band_choose ha hkn),
    hlim.eventually (eventually_ge_atTop (max 2 C)),
    (Nat.tendsto_primeCounting.comp hlim).eventually (eventually_ge_atTop (2 * R)),
    eventually_ge_atTop 1] with t hc hm hcount ht
  have htone : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hm2 : 2 ≤ band t := (le_max_left _ _).trans hm
  have hmC : C ≤ band t := (le_max_right _ _).trans hm
  have hmreal : (2 : ℝ) ≤ band t := by exact_mod_cast hm2
  have hx : 0 ≤ root t := Real.rpow_nonneg t.cast_nonneg _
  have hxupper : root t ≤ 2 * band t := by
    have h := Nat.lt_floor_add_one (root t)
    change root t < (band t : ℝ) + 1 at h
    linarith
  have hpow : (band t) ^ (k + 2) ≤ t := by
    have h := pow_le_pow_left₀ (band t).cast_nonneg (Nat.floor_le hx) (k + 2)
    have heq : (root t) ^ (k + 2) = (t : ℝ) := by
      dsimp [root]
      rw [← Real.rpow_natCast, ← Real.rpow_mul t.cast_nonneg]
      rw [show b * ((k + 2 : ℕ) : ℝ) = 1 by simpa using hbk, Real.rpow_one]
    rw [heq] at h
    exact_mod_cast h
  change 2 * R ≤ (band t).primeCounting at hcount
  refine ⟨band t, k, hm2, hkn, by omega, ?_, ?_⟩
  · calc
      C * band t ^ (k + 1) ≤ band t * band t ^ (k + 1) := Nat.mul_le_mul_right _ hmC
      _ = band t ^ (k + 2) := by rw [pow_succ (band t) (k + 1), Nat.mul_comm]
      _ ≤ t := hpow
  · calc
      (t : ℝ) ^ (1 - ε) ≤ (t : ℝ) ^ (b * (a * k)) :=
        Real.rpow_le_rpow_of_exponent_le htone htarget
      _ = (root t) ^ (a * k) := Real.rpow_mul t.cast_nonneg _ _
      _ ≤ (2 * (band t : ℝ)) ^ (a * k) := Real.rpow_le_rpow hx hxupper (by positivity)
      _ ≤ ((band t).primeCounting / 2).choose k := hc

/-- For each positive ε, the truncated count eventually reaches at least t^(1−ε)
uniformly in the starting point. -/
theorem eventually_rpow_one_sub_le_fTrunc (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, (t : ℝ) ^ (1 - ε) ≤ fTrunc n t := by
  filter_upwards [eventually_exists_band_width ε hε 1 0] with t ht n
  obtain ⟨m, k, hm, hk, _, hpow, hbound⟩ := ht
  exact hbound.trans (mod_cast primeCounting_choose_le_fTrunc n t m k hm hk (by simpa using hpow))

/-- The same asymptotic bound holds for the original smooth component count. -/
theorem eventually_rpow_one_sub_le_f (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, (t : ℝ) ^ (1 - ε) ≤ f n t := by
  filter_upwards [eventually_rpow_one_sub_le_fTrunc ε hε] with t ht n
  exact (ht n).trans (mod_cast fTrunc_le_f n t)

end Erdos461
