module
public import Resonant.AngularCut.Hit

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

lemma commutator (H : Window F) (hb : ∀ x, |deriv F x| ≤ B)
    (hm : ModelSmooth M) (hh : 0 ≤ h) (hD : Rungs.constant M ≤ D)
    (he : GroundForm.Estimates h C k (Strip.correction S M h))
    (hu : Mask F u u') (hw : Mask F w w') :
    |cross (patch S M h) u' w - cross (patch S M h) u w'| ≤
      2 * B * h * GroundForm.bound C D h k *
        Real.sqrt (Rungs.weight M h u) * Real.sqrt (Rungs.weight M h w) := by
  have hc := mul_nonneg he.pos.le (mul_nonneg hh
    (pow_nonneg (zero_le_one.trans (Trial.one_width h)) k))
  have ht (i j : Axis) := entry_bound H hb hm hh hc hD
    (he.slab i j).good (he.uniform hh i j) hu hw
  simp only [GroundBand.cross,patch,sum_apply,inner_sum,Complex.re_sum,← Finset.sum_sub_distrib]
  exact (GroundForm.sum_real ht).trans_eq (by unfold GroundForm.bound; ring)

lemma sq_bound (H : Window F) (hb : ∀ x, |F x| ≤ 1) (hw : Mask F w w') :
    ‖J S.A w'‖ ≤ ‖J S.A w‖ := by
  rw [hw.val]
  exact (H.norm_bound hb _).trans_eq (one_mul _)

lemma derivative_bound (H : Window F) (hb : ∀ x, |F x| ≤ 1) (hd : ∀ x, |deriv F x| ≤ B)
    (hw : Mask F w w') :
    ‖X S.A w'‖ ≤ ‖X S.A w‖ + B * ‖J S.A w‖ := by
  rw [hw.x]
  exact (norm_add_le ..).trans (add_le_add ((H.norm_bound hb _).trans_eq (one_mul _))
    (H.first.norm_bound hd _))

lemma weight_bound (H : Window F) (hb : ∀ x, |F x| ≤ 1) (hd : ∀ x, |deriv F x| ≤ B)
    (hw : Mask F w w') (M : Cylinder) (h : ℝ) :
    Rungs.weight M h w' ≤ (2 + 2*(h*M.ρ*B)^2) * Rungs.weight M h w := by
  have hz := (H.norm_bound hb (Meridian.Z S.A w)).trans_eq (one_mul _)
  have hn := (H.norm_bound hb (Meridian.B S.A w)).trans_eq (one_mul _)
  rw [← hw.z] at hz
  rw [← hw.normal] at hn
  have hx := pow_le_pow_left₀ (norm_nonneg _) (derivative_bound H hb hd hw) 2
  have hx' : (h*M.ρ)^2 * ‖X S.A w'‖^2 ≤ 2*(h*M.ρ)^2 * ‖X S.A w‖^2 +
      2*(h*M.ρ*B)^2 * ‖J S.A w‖^2 := by
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (h*M.ρ)),
      sq_nonneg (h*M.ρ*(‖X S.A w‖ - B*‖J S.A w‖))]
  have hv := mul_le_mul_of_nonneg_left (mass_weight M h w)
    (show 0 ≤ 2*(h*M.ρ*B)^2 by positivity)
  rw [Rayleigh.mass] at hv
  rw [Rungs.weight_eq] at hv
  rw [Rungs.weight_eq,Rungs.weight_eq]
  linarith only [hv,hx',pow_le_pow_left₀ (norm_nonneg _) hz 2,
    pow_le_pow_left₀ (norm_nonneg _) hn 2,pow_le_pow_left₀ (norm_nonneg _) (sq_bound H hb hw) 2,
    sq_nonneg ‖J S.A w‖,sq_nonneg ‖Meridian.Z S.A w‖,sq_nonneg ‖Meridian.B S.A w‖]

end Corner.AngularCut
