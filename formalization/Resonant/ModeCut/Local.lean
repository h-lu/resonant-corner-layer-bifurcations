module
public import Resonant.ModeCut.Test

@[expose] public noncomputable section
namespace Corner.ModeCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}

def gapCost (S : Scale) (δ : ℝ) := 1 + |S.d| / δ

lemma gap_pos (S : Scale) (hd : 0 < δ) : 0 < gapCost S δ := by
  unfold gapCost
  positivity

lemma compare (hd : 0 < δ) (he : δ ≤ |value S M h m q|) :
    symbol S M h q + S.d ≤ gapCost S δ * |value S M h m q| := by
  have hk := mul_le_mul_of_nonneg_left he (div_nonneg (abs_nonneg S.d) hd.le)
  rw [div_mul_cancel₀ _ hd.ne'] at hk
  rw [gapCost,add_mul,one_mul]
  have hb := le_abs_self (value S M h m q)
  unfold value at *
  linarith only [hb,hk,le_abs_self S.d,sq_nonneg (h*(m:ℝ))]

def Tested (M : Cylinder) (h : ℝ) (m : ℕ) (u : graph S.A) (I : Set Meridian.Index) (A : ℝ) :=
  ∀ w ∈ band S I, ‖⟪w,free S M h m u⟫_ℂ‖ ≤ A * normE M h w

lemma tested_sub (ht : Tested M h m u I A) (ha : 0 ≤ A) (hk : K ⊆ I) :
    |energy (free S M h m) (keep K u)| ≤ A * normE M h (keep I u) := by
  rw [energy,form_keep (mem K u)]
  exact (Complex.abs_re_le_norm _).trans ((ht _ (include_band (mem K u) hk)).trans
    (mul_le_mul_of_nonneg_left (monotone hk M h u) ha))

lemma invert (ht : Tested M h m u I A) (ha : 0 ≤ A) (hd : 0 < δ)
    (he : ∀ q ∈ I, δ ≤ |value S M h m q|) :
    normE M h (keep I u) ≤ 2*gapCost S δ*A := by
  let K := {q | 0 ≤ value S M h m q}
  have hp := gap_pos S hd
  have h₁ := upper_estimate (M := M) (h := h) (C := gapCost S δ)
    (mem (I ∩ K) u) m fun q hq => by
      have hc := compare hd (he q hq.1)
      rwa [abs_of_nonneg (show 0 ≤ value S M h m q from hq.2)] at hc
  have h₂ := upper_estimate (M := M) (h := h) (C := -gapCost S δ)
    (mem (I \ K) u) m fun q hq => by
      have hc := compare hd (he q hq.1)
      rw [abs_of_neg (lt_of_not_ge (show ¬0 ≤ value S M h m q from hq.2)),mul_neg] at hc
      rwa [neg_mul]
  have h₃ := mul_le_mul_of_nonneg_left
    (abs_le.mp (tested_sub ht ha (inter_subset_left (s := I) (t := K)))).2 hp.le
  have h₄ := mul_le_mul_of_nonneg_left
    (abs_le.mp (tested_sub ht ha (show I \ K ⊆ I from sdiff_subset))).1 hp.le
  have hh := weight_add (mem (I ∩ K) u) (mem (I \ K) u)
    (Set.disjoint_left.mpr fun _ hi hj => hj.2 hi.2) M h
  rw [partition I K,← normE_sq] at hh
  have hn := nn M h (keep I u)
  rcases hn.eq_or_lt with hz|hz
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_right _ hz
  linarith only [hh,h₁,h₂,h₃,h₄]

end Corner.ModeCut
